import CubicalSignatureKaposiKovacsDisplayedRecursiveArgument
import CubicalSignatureKaposiKovacsDisplayedDecodedSpineRuntime

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication (Input)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading PositiveInput)
open SignatureKaposiKovacsDisplayedCodePathField (DeclaredPath)

universe u

noncomputable section

/-- Package the checked cursor for a decoded member or universe path.
A saturated result retains its original native and displayed values. -/
structure MemberStage (host : Host.{u}) {current : Scope.{u}} {R : Context.{u}}
    (erase : Map R current.total) (source : RawTerm) where
  scope : Scope.{u}
  sourceType : RawType
  type : TypeForm scope.total
  shape : SignatureKaposiKovacsDisplayedDecodedSpine.Shape host scope sourceType type
  prefixContext : Context.{u}
  siteContext : Context.{u}
  over : Map prefixContext scope.total
  value : ValueOver type over siteContext
  plan : SignatureKaposiKovacsDisplayedDecodedSpine.Plan shape value
  cursor : SignatureKaposiKovacsDisplayedDecodedSpine.Cursor plan erase source

namespace MemberStage

open SignatureKaposiKovacsDisplayedDecodedSpine (Shape Plan Cursor)
open SignatureKaposiKovacsDisplayedMixedSpine.Shape (positiveArgument)

variable {host : Host.{u}} {scope current : Scope.{u}} {R P Q : Context.{u}}
  {erase : Map R current.total} {source argument : RawTerm}
  {written : RawType} {type : TypeForm scope.total} {shape : Shape host scope written type}
  {over : Map P scope.total} {value : ValueOver type over Q} {plan : Plan shape value}

def ofCursor (cursor : Cursor plan erase source) : MemberStage host erase source :=
  ⟨scope, written, type, shape, P, Q, over, value, plan, cursor⟩

def finish (stage : MemberStage host erase source) : Option (Reading host erase source) := by
  rcases stage with ⟨scope, written, type, shape, P, Q, over, value, plan, cursor⟩
  cases plan with
  | done _ => exact some cursor.finish
  | identity _ _ => exact none
  | external _ => exact none
  | positive _ _ => exact none

def finishCodePath (stage : MemberStage host erase source) :
    Option (DeclaredPath (host := host) (over := erase) source) := by
  rcases stage with ⟨scope, written, type, shape, P, Q, over, value, plan, cursor⟩
  cases plan with
  | identity _ canonical =>
    cases canonical with
    | none => exact none
    | some _ => exact some cursor.finishPath
  | done _ => exact none
  | external _ => exact none
  | positive _ _ => exact none

def external (stage : MemberStage host erase source) (token : Nat) :
    Option (MemberStage host erase (.externalApply source token)) := by
  rcases stage with ⟨scope, written, type, shape, P, Q, over, value, plan, cursor⟩
  cases plan with
  | done _ => exact none
  | identity _ _ => exact none
  | positive _ _ => exact none
  | @external scope typeToken written domain body read shape P Q over value tail =>
    exact (Input.find current host ((sourceDomain scope domain).reindex cursor.change) token).map
      fun input => ofCursor (cursor.externalStep input)

def positive (stage : MemberStage host erase source) (reading : Reading host erase argument) :
    Option (MemberStage host erase (.positiveApply source argument)) := by
  rcases stage with ⟨scope, written, type, shape, P, Q, over, value, plan, cursor⟩
  cases plan with
  | done _ => exact none
  | identity _ _ => exact none
  | external _ => exact none
  | @positive scope token written code body read shape P Q over value witness tail =>
    exact match Source.check reading code cursor.change with
    | none => none
    | some payload =>
      let native : PositiveInput host code cursor.change argument :=
        ⟨reading.lexical, reading.checked, reading.ordinaryCode, reading.ordinaryMember, reading.erases,
          payload.member, payload.converted⟩
      (runLift (Domain.ofValue (positiveArgument value) witness) payload (cursor.positiveSite native)
        (cursor.positive_site_read native)).map fun shown =>
          ofCursor (cursor.positiveStep native shown)

end MemberStage

/-- A saturated cursor reads back its actual native code, member or
path. Previously checked atomic members may also enter directly. -/
inductive Stage (host : Host.{u}) {current : Scope.{u}} {R : Context.{u}}
    (erase : Map R current.total) (source : RawTerm) where
  | code (value : CodeStage host erase source)
  | decoded (value : MemberStage host erase source)
  | member (value : Reading host erase source)

namespace Stage

variable {host : Host.{u}} {current : Scope.{u}} {R : Context.{u}}
  {erase : Map R current.total} {source argument : RawTerm}

def finishCode : Stage host erase source → Option (CheckedCode host erase source)
  | .code value => value.finish
  | .decoded _ | .member _ => none

def finishMember : Stage host erase source → Option (Reading host erase source)
  | .code _ => none
  | .decoded value => value.finish
  | .member value => some value

def finishCodePath : Stage host erase source → Option (DeclaredPath (host := host) (over := erase) source)
  | .decoded value => value.finishCodePath
  | .code _ | .member _ => none

def external (stage : Stage host erase source) (token : Nat) :
    Option (Stage host erase (.externalApply source token)) :=
  match stage with
  | .code value => (value.external token).map .code
  | .decoded value => (value.external token).map .decoded
  | .member _ => none

def positive (stage : Stage host erase source) (reading : Reading host erase argument) :
    Option (Stage host erase (.positiveApply source argument)) :=
  match stage with
  | .code value => (value.positive reading).map .code
  | .decoded value => (value.positive reading).map .decoded
  | .member _ => none

end Stage

abbrev Roots (host : Host.{u}) {current : Scope.{u}} {R : Context.{u}} (erase : Map R current.total) :=
  (slot : Nat) → Option (Stage host erase (.variable slot))

abbrev Members (host : Host.{u}) {current : Scope.{u}} {R : Context.{u}} (erase : Map R current.total) :=
  (source : RawTerm) → Option (Reading host erase source)

variable {host : Host.{u}} {current : Scope.{u}} {R : Context.{u}} {erase : Map R current.total}
  (roots : Roots host erase) (members : Members host erase)

/-- Read both immediate subterms of a positive application before
reusing the exact displayed result of the argument. The explicitly
available members supply atomic or already checked values. -/
def evaluate : (source : RawTerm) → Option (Stage host erase source)
  | .variable slot => (roots slot).orElse (fun _ => (members (.variable slot)).map .member)
  | .externalApply function token =>
    ((evaluate function).bind (fun stage => stage.external token)).orElse
      (fun _ => (members (.externalApply function token)).map .member)
  | .positiveApply function argument =>
    (do
      let fn ← evaluate function
      let arg ← evaluate argument
      let member ← arg.finishMember
      fn.positive member).orElse (fun _ => (members (.positiveApply function argument)).map .member)
  | source => (members source).map .member
termination_by structural source => source

def readCode (source : RawTerm) : Option (CheckedCode host erase source) :=
  (evaluate roots members source).bind Stage.finishCode

def readMember (source : RawTerm) : Option (Reading host erase source) :=
  (evaluate roots members source).bind Stage.finishMember

theorem read_code_exact {source : RawTerm} {result : CheckedCode host erase source}
    (_found : readCode roots members source = some result) :
    RawTerm.code host current source = some result.code :=
  result.checked

theorem read_member_exact {source : RawTerm} {result : Reading host erase source}
    (_found : readMember roots members source = some result) :
    RawTerm.elaborate host current source = some result.lexical :=
  result.checked

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities)
open SignatureKaposiKovacsDisplayedRecursiveArgument (MemberStage Stage)

universe u

variable {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}
  {last : Scope.{u}} {R : Context.{u}} {erase : Map R last.total}

noncomputable def FieldSuffix.openMemberStage (ref : FieldSuffix other identities last R erase) :
    Option (MemberStage host erase (.variable ref.rest.length)) :=
  ref.withDecodedSpine fun _ cursor => some (MemberStage.ofCursor cursor)

/-- The tracked field is opened in the native and displayed scope
at the end of its actual declaration suffix. -/
noncomputable def FieldSuffix.openRecursiveStage (ref : FieldSuffix other identities last R erase) :
    Option (Stage host erase (.variable ref.rest.length)) :=
  (ref.openCodeStage.map .code).orElse fun _ => ref.openMemberStage.map .decoded

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
