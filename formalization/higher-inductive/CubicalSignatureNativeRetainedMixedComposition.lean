import CubicalSignatureNativeRetainedPositiveComposition
import CubicalSignatureNativeRetainedExternalSection

namespace NatCubical.Glue.Sections.SignatureNativeRetainedMixedComposition

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (MemberAt)
open SignatureExternalProducts (Argument)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCheckedEndpointBoundaries (Target ValueRead cover)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeIndexedGeneratedTower (GeneratedRule)
open SignatureNativeRawAritySmallSupport (Supported)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeWrittenBinderCharts (SiteChart externalChart)
open SignatureNativeRawValueReads (Realization)
open SignatureNativeWrittenApplicationCharts (nativeRead)

open SignatureNativeNestedRetainedGuard (readMember reread_native readMember_index)
open SignatureNativeRetainedPositiveComposition (Operand Retained)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {result : Morphism site.input (indices P.paths)} (X : P.models.Obj)

private abbrev display := native P.paths

variable (arity : SiteChart site result (rawSeed (entry := (display (P := P)).endpoint) X))

/-- The external head retains the actual written token and the host's
    selected argument, together with the checked opened body at its
    original result slice. -/
structure External (function : RawTerm) (token : Nat) where
  domain : Fibrant.{u+1,u} scope.base
  argument : Argument domain
  selected : host.external.term scope.base token = some ⟨domain, argument⟩
  bodySource : RawTerm
  body : ValueRead (display (P := P)).motions host (site.externalBinder domain) bodySource
  bodyIndex : body.index = (oldInput site.parameter domain).thenMap result
  bodyRaw : Realization X body (externalChart arity domain).comparison.cells.forward
  lexical : Value scope.total
  checked : RawTerm.elaborate host scope function = some lexical
  implements : (SignatureNativeRetainedExternalSection.sectionOfBody body).abstractExternal.At (Map.identityMap scope.total) lexical

namespace External

variable {X arity} {function : RawTerm} {token : Nat} (fn : External (host := host) X arity function token)
  {outcome : Value scope.total} (accepted : RawTerm.elaborate host scope (.externalApply function token) = some outcome)

/-- Recover the actual selected external application's full member. -/
def value : ValueRead (display (P := P)).motions host site (.externalApply function token) :=
  SignatureNativeRetainedExternalSection.value fn.argument fn.selected fn.body fn.checked accepted fn.implements

private theorem value_index : (fn.value accepted).index = result := by
  apply Morphism.ext
  funext Y
  have before := Substitution.externalArgument_prior site fn.argument Y
  have bodyIndex := congrArg (fun map => map.map Y) fn.bodyIndex
  exact (congrArg (((Substitution.external site fn.argument).arity.map Y).thenMap) bodyIndex).trans
    (congrArg (fun map => map.thenMap (result.map Y)) before)

/-- An actual external application is now a recursive operand for a
    positive cut in the same original written program. -/
def applyChecked : Operand (host := host) X arity (.externalApply function token) where
  member := readMember (fn.value accepted)
  index := (readMember_index (fn.value accepted)).trans (fn.value_index accepted)
  raw := by
    let interpreted := SignatureNativeRetainedExternalSection.interpreted fn.argument fn.selected fn.body fn.checked accepted
      fn.implements X arity fn.bodyRaw
    exact ⟨interpreted.expression, interpreted.agrees.trans
      ((congrArg (fun map => map.map X) (reread_native (fn.value accepted))).symm)⟩

theorem apply_code : (fn.applyChecked accepted).member.code = (Substitution.external site fn.argument).lexical.thenMap fn.body.code :=
  SignatureNativeRetainedExternalSection.value_code fn.argument fn.selected fn.body fn.checked accepted fn.implements

/-- When the original function slot reads the actual abstraction, the
    selected token derives acceptance without a supplied cut outcome. -/
theorem accepts
    (read : RawTerm.elaborate host scope function =
      some ((SignatureNativeRetainedExternalSection.sectionOfBody fn.body).abstractExternal.value (Map.identityMap _))) :
    (RawTerm.elaborate host scope (.externalApply function token)).isSome :=
  Option.isSome_of_eq_some (SignatureNativeRetainedExternalSection.executes_checked fn.argument fn.selected fn.body read)

end External

section Compiler

variable {X arity}
  (leaves : ∀ source, Option (Operand (host := host) X arity source))
  (positives : ∀ function, Option (Retained (host := host) X arity function))
  (externals : ∀ function token, Option (External (host := host) X arity function token))

/-- Interpret a checked mixed written term. External functions are
    recovered at their original written heads and selected tokens;
    positive arguments can themselves be either kind of application. -/
def compile : (source : RawTerm) → Option (Operand (host := host) X arity source)
  | .positiveApply f arg => do
      let operand ← compile arg
      let fn ← positives f
      let checked ← (RawTerm.elaborate host scope (.positiveApply f arg)).attach
      return fn.applyChecked operand checked.property
  | .externalApply f token => do
      let fn ← externals f token
      let checked ← (RawTerm.elaborate host scope (.externalApply f token)).attach
      return fn.applyChecked checked.property
  | other => leaves other

theorem compile_positive {f arg : RawTerm} {operand : Operand (host := host) X arity arg} {fn : Retained (host := host) X arity f}
    {outcome : Value scope.total} (argAt : compile leaves positives externals arg = some operand)
    (fnAt : positives f = some fn) (checked : RawTerm.elaborate host scope (.positiveApply f arg) = some outcome) :
    compile leaves positives externals (.positiveApply f arg) = some (fn.applyChecked operand checked) := by
  rw [compile, argAt, fnAt]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.attach_eq_some _ ⟨outcome, checked⟩]
  rfl

theorem compile_external {f : RawTerm} {token : Nat} {fn : External (host := host) X arity f token}
    {outcome : Value scope.total} (fnAt : externals f token = some fn)
    (checked : RawTerm.elaborate host scope (.externalApply f token) = some outcome) :
    compile leaves positives externals (.externalApply f token) = some (fn.applyChecked checked) := by
  rw [compile, fnAt]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.attach_eq_some _ ⟨outcome, checked⟩]
  rfl

/-- Only the selected retained head, the original host token and the
    original native leaves have to be available. -/
def Covered (leaves : ∀ source, Option (Operand (host := host) X arity source))
    (positives : ∀ function, Option (Retained (host := host) X arity function))
    (externals : ∀ function token, Option (External (host := host) X arity function token)) : RawTerm → Prop
  | .positiveApply f arg => (positives f).isSome ∧ Covered leaves positives externals arg
  | .externalApply f token => (externals f token).isSome
  | other => (leaves other).isSome

/-- One original checker success supplies every intermediate checked
    outcome of a covered mixed program. -/
theorem complete {source : RawTerm} {outcome : Value scope.total}
    (accepted : RawTerm.elaborate host scope source = some outcome) (covered : Covered leaves positives externals source) :
    (compile leaves positives externals source).isSome := by
  induction source generalizing outcome <;> try exact covered
  case positiveApply f arg _ child =>
    obtain ⟨_, operandValue, _, acceptedArg, _⟩ := (RawTerm.positive_apply_iff host scope f arg outcome).mp accepted
    obtain ⟨operand, argAt⟩ := Option.isSome_iff_exists.mp (child acceptedArg covered.2)
    obtain ⟨fn, fnAt⟩ := Option.isSome_iff_exists.mp covered.1
    exact Option.isSome_of_eq_some (compile_positive leaves positives externals argAt fnAt accepted)
  case externalApply f token _ =>
    obtain ⟨fn, fnAt⟩ := Option.isSome_iff_exists.mp covered
    exact Option.isSome_of_eq_some (compile_external leaves positives externals fnAt accepted)

/-- The completed native reading agrees with the actual original
    checker result, even when the positive operand comes from a host token. -/
theorem exact {source : RawTerm} {outcome : Value scope.total}
    (accepted : RawTerm.elaborate host scope source = some outcome) (covered : Covered leaves positives externals source) :
    ∃ answer, compile leaves positives externals source = some answer ∧ answer.member.lexical = outcome := by
  obtain ⟨answer, compiled⟩ := Option.isSome_iff_exists.mp (complete leaves positives externals accepted covered)
  exact ⟨answer, compiled, Option.some.inj (answer.member.checked.symm.trans accepted)⟩

/-- In particular a checked original external application can be the
    nested operand of a retained positive head. Acceptance of the whole
    expression supplies the external outcome through the original cut. -/
theorem complete_positive_external {positive external : RawTerm} {token : Nat} {outcome : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.positiveApply positive (.externalApply external token)) = some outcome)
    (positiveAvailable : (positives positive).isSome) (externalAvailable : (externals external token).isSome) :
    ∃ answer, compile leaves positives externals (.positiveApply positive (.externalApply external token)) = some answer ∧
      answer.member.lexical = outcome :=
  exact leaves positives externals accepted ⟨positiveAvailable, externalAvailable⟩

section Guards

variable {source declared : RawTerm} {outcome : Value scope.total}
  (accepted : RawTerm.elaborate host scope source = some outcome) (covered : Covered leaves positives externals source)
  (target : Target (display (P := P)).endpoint host site declared) (targetIndex : target.index = result)
  {selected : MemberAt target.code.name} (checkedValue : host.atMember target.code outcome = some selected)
  (guards : List (Guard scope.base))

/-- The native operand reconstructed from the original accepted syntax. -/
def acceptedOperand := Classical.choose (exact leaves positives externals accepted covered)

theorem compile_accepted : compile leaves positives externals source = some (acceptedOperand leaves positives externals accepted covered) :=
  (Classical.choose_spec (exact leaves positives externals accepted covered)).1

private theorem lexical : (acceptedOperand leaves positives externals accepted covered).member.lexical = outcome :=
  (Classical.choose_spec (exact leaves positives externals accepted covered)).2

include checkedValue in
private theorem admitted : host.identity.converts (acceptedOperand leaves positives externals accepted covered).member.code target.code.name := by
  have conversion := checkedValue
  rw [← lexical leaves positives externals accepted covered] at conversion
  unfold Host.atMember at conversion
  rw [(acceptedOperand leaves positives externals accepted covered).member.erased] at conversion
  exact ((host.identity.member_eq_some _ _).mp conversion).1

abbrev compiled := SignatureNativeRetainedPositiveComposition.compiled (acceptedOperand leaves positives externals accepted covered)
  target targetIndex (admitted leaves positives externals accepted covered target checkedValue) guards

/-- The original accepted mixed expression and its original result-code
    check determine the guarded rule, with the raw cut compiled above. -/
def generated : GeneratedRule (compiled leaves positives externals accepted covered target targetIndex checkedValue guards).native X :=
  SignatureNativeRetainedPositiveComposition.generated (acceptedOperand leaves positives externals accepted covered)
    target targetIndex (admitted leaves positives externals accepted covered target checkedValue) guards

theorem supported {Support : Type u} (support : Supported Support arity.generated) :
    Supported Support (generated leaves positives externals accepted covered target targetIndex checkedValue guards).arity := support

/-- Reaching a source face reads the actual checked mixed term, including
    the native result of its externally selected arguments. -/
theorem reads_value (i : Fin (compiled leaves positives externals accepted covered target targetIndex checkedValue guards).checked.length) :
    let installed := compiled leaves positives externals accepted covered target targetIndex checkedValue guards
    (enter site.parameter (cover installed.checked) i).thenMap installed.native.boundary =
      (guardInclusion site.input site.parameter (installed.checked.get i).face).thenMap
        (nativeRead (acceptedOperand leaves positives externals accepted covered).member).native :=
  SignatureNativeRetainedPositiveComposition.reads_value (acceptedOperand leaves positives externals accepted covered)
    target targetIndex (admitted leaves positives externals accepted covered target checkedValue) guards i

end Guards

end Compiler
end
end NatCubical.Glue.Sections.SignatureNativeRetainedMixedComposition
