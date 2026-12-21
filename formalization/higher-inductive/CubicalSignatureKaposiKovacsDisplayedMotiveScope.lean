import CubicalSignatureKaposiKovacsDisplayedMemberWeakening
import CubicalSignatureKaposiKovacsDisplayedProofMotive
import CubicalSignatureKaposiKovacsDisplayedRecursiveAtomsRuntime
import CubicalSignatureKaposiKovacsDisplayedCodeScopes

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMotiveScope

open SignatureIdentityCompiler (Binder Context)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment lower)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Members Roots Stage CodeStage MemberStage)

universe u

noncomputable section

/-- A displayed opening over either native identity binder. Its
parameter projection and erasure lie over the same earlier scope. -/
structure Opening {scope : Scope.{u}} {P : Context.{u}} (over : Map P scope.total) where
  binder : Binder scope.total
  context : Context.{u}
  erase : Map context (scope.underMotive binder).total
  parameter : Map context P
  commutes : parameter.thenMap over = erase.thenMap binder.forget

namespace Opening

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  (opening : Opening over)

abbrev weakening := ScopeWeakening.motive scope opening.binder

def codes (base : Environment host over) : Environment host opening.erase :=
  base.weaken opening.weakening opening.parameter opening.commutes

def members (base : Members host over) : Members host opening.erase :=
  fun written => (lower 2 0 written).bind fun source =>
    (base source).bind fun reading =>
      reading.recheck opening.binder.forget opening.parameter opening.commutes written

open SignatureKaposiKovacsDisplayedDecodedSpine (Reading) in
theorem inherited_variable (base : Members host over) {slot : Nat}
    {member : Reading host over (.variable slot)} (found : base (.variable slot) = some member) :
    opening.members base (.variable (slot+2)) =
      some (member.weakenVariable opening.weakening opening.parameter opening.commutes) := by
  have lowered : lower 2 0 (.variable (slot + 2)) = some (.variable slot) :=
    SignatureKaposiKovacsDisplayedCodeScopes.lower_shift 2 0 (.variable slot)
  unfold members
  rw [lowered, Option.bind_some, found, Option.bind_some]
  exact member.recheck_of_exact _ _ _ (member.weakened_variable_checks opening.weakening)

private theorem opened_variable {slot : Nat} {value : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.variable slot) = some value) :
    RawTerm.elaborate host (scope.underMotive opening.binder) (.variable (slot+2)) =
      some (value.weaken opening.binder.forget) := by
  change (scope.underMotive opening.binder).locals[slot+2]? = _
  have read : scope.locals[slot]? = some value := accepted
  rw [Scope.underMotive_local, read]
  rfl

private def openCodeStage {slot : Nat} (stage : CodeStage host over (.variable slot)) :
    CodeStage host opening.erase (.variable (slot+2)) :=
  { stage with cursor :=
    { stage.cursor with
      change := opening.binder.forget.thenMap stage.cursor.change
      term := SignatureLargeApplication.weakenTerm opening.binder.forget stage.cursor.term
      atChange := fun entry => stage.cursor.atChange (opening.binder.forget.apply entry)
      sourceRead := opened_variable opening stage.cursor.sourceRead
      displayed := opening.parameter.thenMap stage.cursor.displayed
      reads := (congrArg opening.parameter.thenMap stage.cursor.reads).trans
        (congrArg (fun name => name.thenMap stage.cursor.term.name) opening.commutes) } }

private def openMemberStage {slot : Nat} (stage : MemberStage host over (.variable slot)) :
    MemberStage host opening.erase (.variable (slot+2)) :=
  { stage with cursor :=
    { stage.cursor with
      change := opening.binder.forget.thenMap stage.cursor.change
      term := SignatureLargeApplication.weakenTerm opening.binder.forget stage.cursor.term
      atChange := fun entry => stage.cursor.atChange (opening.binder.forget.apply entry)
      sourceRead := opened_variable opening stage.cursor.sourceRead
      displayed := opening.parameter.thenMap stage.cursor.displayed
      reads := (congrArg opening.parameter.thenMap stage.cursor.reads).trans
        (congrArg (fun name => name.thenMap stage.cursor.term.name) opening.commutes) } }

def stage {slot : Nat} : Stage host over (.variable slot) → Stage host opening.erase (.variable (slot+2))
  | .code staged => .code (openCodeStage opening staged)
  | .decoded staged => .decoded (openMemberStage opening staged)
  | .member member => .member (member.weakenVariable opening.weakening opening.parameter opening.commutes)

/-- Reopen inherited functions through the actual native binder.
The two fresh slots receive their own reads from the kind of identity. -/
def roots (prior : Roots host over) : Roots host opening.erase
  | 0 | 1 => none
  | slot+2 => (prior slot).map opening.stage

end Opening
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMotiveScope

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening Locals)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveArgument (identityDomain Members Roots Stage CodeStage)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember relativeAmbient)
open SignatureKaposiKovacsDisplayedDerivedJ (binder displayedPointed displayedPointedMap relativePointedMap)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Codes Readback evaluate evaluateWith readCode noMemberBetas)
open SignatureKaposiKovacsDisplayedVaryingJ (promote)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource pointSource : RawTerm} (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)

abbrev parameter : Map (displayedOpening domain point) P := ⟨fun value => value.parameter, fun _ _ => rfl⟩

abbrev openingForget := (binder domain point).forget

theorem opening_square : (parameter domain point).thenMap over = (eraseOpening domain point).thenMap (openingForget domain point) :=
  Map.equal_of_apply_eq fun _ => rfl

def endpointMember : MemberAt ((openingForget domain point).thenMap domain.code.name) :=
  SignatureLexical.member (openingForget domain point) domain.code.name (binder domain point).endpoint
    (binder domain point).endpoint_over

theorem endpoint_native : RawTerm.elaborate host (opened domain point) (.variable 1) =
    some (.core (.member _ (endpointMember domain point))) := rfl

theorem endpoint_projects : (displayedPointed domain point).endpointMap.thenMap
    ((identityDomain domain).family.projection.thenMap (identityDomain domain).ordinary) =
      (eraseOpening domain point).thenMap (binder domain point).endpoint := by
  let lifted := displayedPointedMap domain point
  let relative := relativePointedMap domain point
  apply Map.equal_of_apply_eq
  intro d entry
  exact ((lifted.values.value.thenMap relative.values.value).natural entry.path (CubeSub.close true)).symm

/-- Slot one of a member motive is the actual lifted endpoint of the
bound proof. Its display is still the predicate of the original code. -/
def endpointReading : Reading host (current := opened domain point) (eraseOpening domain point) (.variable 1) := by
  refine Reading.ofCore (identityDomain domain) (openingForget domain point) (endpointMember domain point)
    (endpoint_native domain point) (displayedPointed domain point).endpointMap ?_
  have reads : (endpointMember domain point).term.name.thenMap
      (SignatureLexical.decodedMap (openingForget domain point) domain.code.name).value = (binder domain point).endpoint :=
    Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads (openingForget domain point) domain.code.name
      (binder domain point).endpoint (binder domain point).endpoint_over entry
  exact (endpoint_projects domain point).trans (congrArg ((eraseOpening domain point).thenMap) reads.symm)

theorem endpoint_reading_native : (endpointReading domain point).lexical = .core (.member _ (endpointMember domain point)) := rfl

def opening : SignatureKaposiKovacsDisplayedMotiveScope.Opening over :=
  ⟨binder domain point, displayedOpening domain point, eraseOpening domain point,
    parameter domain point, opening_square domain point⟩

def openedCodes (base : Environment host over) : Environment host (scope := opened domain point) (eraseOpening domain point) :=
  (opening domain point).codes base

def inheritedMembers (base : Members host over) : Members host (current := opened domain point) (eraseOpening domain point) :=
  (opening domain point).members base

theorem inherited_variable (base : Members host over) {slot : Nat}
    {member : Reading host over (.variable slot)} (found : base (.variable slot) = some member) :
    inheritedMembers domain point base (.variable (slot+2)) =
      some (member.weakenVariable (ScopeWeakening.motive scope (binder domain point))
        (parameter domain point) (opening_square domain point)) :=
  (opening domain point).inherited_variable base found

def openStage {slot : Nat} : Stage host over (.variable slot) →
    Stage host (current := opened domain point) (eraseOpening domain point) (.variable (slot+2)) :=
  (opening domain point).stage

def openedRoots (prior : Roots host over) : Roots host (current := opened domain point) (eraseOpening domain point) :=
  (opening domain point).roots prior

def openedMembers (prior : Members host over)
    (proof : Reading host (current := opened domain point) (eraseOpening domain point) (.variable 0)) :
    Members host (current := opened domain point) (eraseOpening domain point)
  | .variable 0 => some proof
  | .variable 1 => some (endpointReading domain point)
  | written => inheritedMembers domain point prior written

/-- Evaluate the body using the ordinary recursive application rules
in the opened scope, with the original cursor and its checked inputs. -/
def openedCodeReads (prior : Environment host over) : Codes host (scope := opened domain point) (eraseOpening domain point)
  | .variable index => (openedCodes domain point prior).locals index
  | raw => (openedCodes domain point prior).codes raw

def readOpened (prior : Environment host over) (functions : Roots host over) (members : Members host over)
    (proof : Reading host (current := opened domain point) (eraseOpening domain point) (.variable 0))
    (body : RawTerm) : Option (CheckedCode host (scope := opened domain point) (eraseOpening domain point) body) :=
  readCode (openedRoots domain point functions) (openedCodeReads domain point prior) (openedMembers domain point members proof) body

/-- Two ordinary successful displayed cuts are the complete opened
code read for a motive using its bound endpoint and proof. -/
theorem read_opened_two_cuts (prior : Environment host over) (functions : Roots host over) (members : Members host over)
    (proof : Reading host (current := opened domain point) (eraseOpening domain point) (.variable 0)) {slot : Nat}
    {head : CodeStage host (current := opened domain point) (eraseOpening domain point) (.variable (slot+2))}
    {atPoint : CodeStage host (current := opened domain point) (eraseOpening domain point) (firstApplication slot)}
    {atProof : CodeStage host (current := opened domain point) (eraseOpening domain point) (motiveSource slot)}
    {code : CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot)}
    (function : openedRoots domain point functions (slot+2) = some (.code head))
    (notCode : openedCodeReads domain point prior (.variable (slot+2)) = none)
    (notMember : openedMembers domain point members proof (.variable (slot+2)) = none)
    (firstCut : head.positive (endpointReading domain point) = some atPoint)
    (secondCut : atPoint.positive proof = some atProof)
    (result : atProof.finish = some code) :
    readOpened domain point prior functions members proof (motiveSource slot) = some code := by
  let roots := openedRoots domain point functions
  let codes := openedCodeReads domain point prior
  let operands := openedMembers domain point members proof
  let run := evaluateWith roots codes operands (fun {_ _ _} => noMemberBetas)
  have atHead : run (.variable (slot+2)) = some (.stage (.code head)) := by
    change (((codes (.variable (slot+2))).map Readback.code).orElse fun _ =>
      ((operands (.variable (slot+2))).map Readback.member)).orElse (fun _ => (roots (slot+2)).map Readback.stage) = _
    dsimp only [codes, operands, roots]
    rw (config := { transparency := .default }) [notCode, notMember, function]
    rfl
  have atEndpoint : run (.variable 1) = some (.member (endpointReading domain point)) := rfl
  have atBoundProof : run (.variable 0) = some (.member proof) := rfl
  have first : run (firstApplication slot) = some (.stage (.code atPoint)) := by
    change evaluateWith roots codes operands (fun {_ _ _} => noMemberBetas) (.positiveApply (.variable (slot+2)) (.variable 1)) = _
    rw (config := { transparency := .default }) [evaluateWith, show evaluateWith roots codes operands (fun {_ _ _} => noMemberBetas) (.variable (slot+2)) = _ from atHead,
      show evaluateWith roots codes operands (fun {_ _ _} => noMemberBetas) (.variable 1) = _ from atEndpoint]
    simp only [Option.bind_eq_bind, Option.bind_some, Readback.asStage, Readback.asMember, Stage.positive, firstCut, Option.pure_def]
    rfl
  have second : run (motiveSource slot) = some (.stage (.code atProof)) := by
    change evaluateWith roots codes operands (fun {_ _ _} => noMemberBetas) (.positiveApply (firstApplication slot) (.variable 0)) = _
    rw (config := { transparency := .default }) [evaluateWith, show evaluateWith roots codes operands (fun {_ _ _} => noMemberBetas) (firstApplication slot) = _ from first,
      show evaluateWith roots codes operands (fun {_ _ _} => noMemberBetas) (.variable 0) = _ from atBoundProof]
    simp only [Option.bind_eq_bind, Option.bind_some, Readback.asStage, Readback.asMember, Stage.positive, secondCut, Option.pure_def]
    rfl
  change (run (motiveSource slot)).bind Readback.asCode = some code
  rw [second]
  exact result

/-- Use the exact selected application of the recursive reader to
construct the displayed motive data at the opened proof argument. -/
def ApplicationDisplay.ofCode {origin : Context.{u}} {code : Term origin russellUniverse.{u}} {slot : Nat}
    (branch : Branch host (opened domain point) (firstApplication slot) code)
    (conversion : host.identity.converts (proofCode domain point) branch.target)
    (body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot)) :
    ApplicationDisplay domain point branch conversion where
  application := body.witness.predicate.thenMap (promote body.witness.code).value
  projects := body.witness.over.trans (congrArg (eraseOpening domain point).thenMap
    (congrArg Term.name (Option.some.inj (body.checked.symm.trans (motive_reads domain point branch conversion)))))

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive
