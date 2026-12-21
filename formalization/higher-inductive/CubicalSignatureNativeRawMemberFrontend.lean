import CubicalSignatureNativeRawApplicationFrontend
import CubicalSignatureNativeRawReflexivity
import CubicalSignatureNativeRawMemberElimination
import CubicalSignatureNativeRawSmallApplicationRead
import CubicalSignatureNativePrefixRawCodeElimination
import CubicalSignatureNativeRawGuardedBoundaryFrontend
import CubicalSignatureNativeWrittenApplicationCharts

namespace NatCubical.Glue.Sections.SignatureNativeRawMemberFrontend

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism totals)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixArityLimits (pathShape)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixCheckedEndpointBoundaries (Target ValueRead)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeRawGuardedBoundaryFrontend (WrittenFace AtFace)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeRawApplicationFrontend (Bodies readCode)
open SignatureNativePrefixRawCodeElimination (FixedChart)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- A member result names the interpreted family and its actual whole
    motion together with the original checker read. -/
structure Result (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) where
  shape : Shape P.paths
  family : Endpoint shape
  motion : Motions family
  value : ValueRead motion host site source

namespace Result

variable {source : RawTerm} (result : Result host site source)

theorem checks : RawTerm.elaborate host scope source = some result.value.lexical := result.value.checked

def ofValue {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
    (value : ValueRead motion host site source) : Result host site source := ⟨D, entry, motion, value⟩

private abbrev Key (P : Prefix B) := Σ D : Shape P.paths, Σ entry : Endpoint D, Motions entry

private def asValue {D : Shape P.paths} {entry : Endpoint D} (motion : Motions entry) :
    Option (ValueRead motion host site source) := by
  classical
  let actual : Key P := ⟨result.shape, result.family, result.motion⟩
  let wanted : Key P := ⟨D, entry, motion⟩
  exact if same : actual = wanted then
    some (cast (congrArg (fun data : Key P => ValueRead data.2.2 host site source) same) result.value)
  else none

end Result

section Guard

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} {declared : RawTerm}
  (target : Target entry host site declared) (written : WrittenFace scope.base)
  (value : Result host (onFace site written.guard) written.value)

/-- The finite face checker accepts a computed member when its actual
    interpreted family, motion and result index match the written face. -/
def atFace : Option (AtFace (motion := motion) target written) := by
  classical
  exact (value.asValue motion).bind fun checked =>
    if same : checked.index = (guardInclusion site.input site.parameter written.guard).thenMap target.index then
      some ⟨checked, same⟩
    else none

end Guard

/-- These inputs represent proper operands at their reached sites. The
    frontend performs the parent kernel read, selection and motion tests. -/
structure Operands (host : Host.{u}) (site : Site P.paths scope) where
  bodies : Bodies host P
  codes : CodeSlots host site
  activeCode : (written : RawTerm) → Option (CodeRead host site written)
  activeMember : (written : RawTerm) → Option (Member host site written)
  motive : ∀ {domain point : RawTerm} (type : CodeRead host site domain)
    (start : SignatureNativePrefixSourceIdentity.Endpoint type point) (body : RawTerm),
    Option (CodeRead host (SignatureNativePrefixBasedMotiveSite.opened type start) body)
  proof : RawTerm → Option (Morphism site.input (pathShape (totals P.paths)))
  fixed : Option (FixedChart site)
  small : ∀ (_function : RawTerm) (_token : Nat), Option
    (Σ D : Shape P.paths, Σ entry : Endpoint D, Σ motion : Motions entry,
      SignatureNativeRawSmallApplicationRead.MemberBodies motion host)

variable (operands : Operands host site)

private def memberJ (domain point motive method endpoint proof : RawTerm) :
    Option (Result host site (.memberJ domain point motive method endpoint proof)) :=
  match operands.activeCode domain, operands.activeMember point, operands.activeMember method, operands.proof proof with
  | some type, some start, some base, some line =>
    (SignatureNativeRawMemberElimination.elaborateJ type
      (fun endpoint => operands.motive type endpoint motive) start base line).map fun chosen =>
        Result.ofValue (SignatureNativeWrittenApplicationCharts.nativeRead chosen)
  | _, _, _, _ => none

private def memberRefl (depth : Nat) (domain point : RawTerm) : Option (Result host site (.memberRefl domain point)) :=
  match readCode operands.bodies depth operands.codes domain with
  | none => none
  | some code => do
    let point ← operands.bodies.member code point
    let center ← point.select
    return Result.ofValue (SignatureNativeRawReflexivity.interpreted code.tree.evaluate
      (code.tree.motions code.leaves) center).value

private def codeElimination (written : RawTerm) : Option (Result host site written) :=
  match SignatureNativePrefixRawCodeElimination.read host scope written, operands.fixed with
  | some trace, some chart => some (Result.ofValue (trace.externalRead chart))
  | _, _ => none

/-- Select the represented value of the original raw root. Code and
    member eliminations use their own checked packets and the actual
    typed semantic charts required by those packets. -/
def read (depth : Nat) : (written : RawTerm) → Option (Result host site written)
  | .memberRefl domain point => memberRefl operands depth domain point
  | .memberJ domain point motive method endpoint proof => memberJ operands domain point motive method endpoint proof
  | .codeJ start motive method endpoint proof => codeElimination operands (.codeJ start motive method endpoint proof)
  | .codeBeta start motive method => codeElimination operands (.codeBeta start motive method)
  | .infinitaryApply function token => do
    let ⟨_, _, moves, bodies⟩ ← operands.small function token
    let value ← SignatureNativeRawSmallApplicationRead.readValue moves host bodies (depth + 1) site (.infinitaryApply function token)
    return Result.ofValue value
  | written => (operands.activeMember written).map (fun value => Result.ofValue (SignatureNativeWrittenApplicationCharts.nativeRead value))

theorem source_checks {depth : Nat} {written : RawTerm} {result : Result host site written}
    (_accepted : read operands depth written = some result) : RawTerm.elaborate host scope written = some result.value.lexical :=
  result.checks

structure MemberBeta (domain point motive method : RawTerm) where
  type : CodeRead host site domain
  value : SignatureNativeRawMemberElimination.Beta (point := point) (motive := motive) (method := method) type

def memberBeta (domain point motive method : RawTerm) : Option (MemberBeta (host := host) (site := site) domain point motive method) :=
  match operands.activeCode domain, operands.activeMember point, operands.activeMember method with
  | some type, some start, some base =>
    (SignatureNativeRawMemberElimination.readBeta type (fun opened => operands.motive type opened motive) start base).map
      fun result => ⟨type, result⟩
  | _, _, _ => none

/-- The native observation retains the original elaboration kind. A
    member beta computation already has a whole line in each evaluated
    model, independently of whether it is a strict result member. -/
inductive Trace (host : Host.{u}) (site : Site P.paths scope) : RawTerm → Type (u+3) where
  | code {source : RawTerm} : SignatureNativeRawCodeFrontend.Read host site source → Trace host site source
  | member {source : RawTerm} : Result host site source → Trace host site source
  | beta {domain point motive method : RawTerm} : MemberBeta (host := host) (site := site) domain point motive method →
      Trace host site (.memberBeta domain point motive method)
  | reflexiveCode {point : RawTerm} : SignatureNativeRawCodeFrontend.Read host site point → Trace host site (.codeRefl point)

/-- Dispatch by the original term constructor while retaining the same
    code and member readers used by the declaration and face compilers. -/
def trace (depth : Nat) : (written : RawTerm) → Option (Trace host site written)
  | .memberBeta domain point motive method => (memberBeta operands domain point motive method).map .beta
  | .codeRefl point => (readCode operands.bodies depth operands.codes point).map .reflexiveCode
  | written =>
    match read operands depth written with
    | some member => some (.member member)
    | none => (readCode operands.bodies depth operands.codes written).map .code

theorem Trace.accepted {source : RawTerm} (trace : Trace host site source) :
    (RawTerm.elaborate host scope source).isSome := by
  cases trace with
  | code read =>
    have someCode := Option.bind_eq_some_iff.mp read.tree.checked
    obtain ⟨value, selected, _⟩ := someCode
    rw [selected]
    rfl
  | member read => rw [read.checks]; rfl
  | beta read => rw [read.value.checks]; rfl
  | reflexiveCode read => rw [SignatureNativeRawReflexivity.code_checked read.tree.evaluate]; rfl

/-- A code reflexivity observation has the actual constant code-line
    display at every original model. -/
def Trace.reflexiveCylinder {point : RawTerm} : (trace : Trace host site (.codeRefl point)) →
    Option (∀ X : P.models.Obj, Σ code : SignatureSurface.Term scope.total russellUniverse.{u},
      SignatureNativeCodeLineGeometry.Realized
        (SignatureNativeCodeLineGeometry.changeIdentity (SignatureIdentityCompiler.CodeIdentity.reflexive code.name) (site.chart X)))
  | .reflexiveCode read => some fun X => ⟨read.tree.evaluate.code, SignatureNativeRawReflexivity.codeCylinder read.tree.evaluate X⟩
  | _ => none

section WrittenFaces

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} {declared : RawTerm}
  (target : Target entry host site declared)

/-- Run the represented member reader at each actual original guard
    before checking compatibility of the written system. -/
def faceReader (depth : Nat) (inputs : ∀ face : WrittenFace scope.base, Operands host (onFace site face.guard)) :
    SignatureNativeRawGuardedBoundaryFrontend.FaceResolver (motion := motion) target :=
  fun face => (read (inputs face) depth face.value).bind (atFace target face)

end WrittenFaces

end
end NatCubical.Glue.Sections.SignatureNativeRawMemberFrontend
