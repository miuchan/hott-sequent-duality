import CubicalSignatureNativeRetainedPositiveSection
import CubicalSignatureNativeNestedRetainedGuard

namespace NatCubical.Glue.Sections.SignatureNativeRetainedPositiveComposition

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member Substitution)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead Target cover)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeWrittenBinderCharts (SiteChart positiveChart nativeCarrierChart)
open SignatureNativeWrittenApplicationCharts (nativeRead)
open SignatureNativeRawValueReads (Realization)
open SignatureNativeRetainedPositiveSection (sectionOfBody)
open SignatureNativeNestedRetainedGuard (readMember reread_native readMember_index nativeRead_index)
open SignatureNativeIndexedGeneratedTower (GeneratedRule)
open SignatureNativeRawAritySmallSupport (Supported)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {result : Morphism site.input (indices P.paths)} (X : P.models.Obj)

private abbrev display := native P.paths

variable (arity : SiteChart site result (rawSeed (entry := (display (P := P)).endpoint) X))

/-- Retag only the proven result index of the same interpreted arity.
    In particular this retains every original argument and profile map. -/
def atIndex {next : Morphism site.input (indices P.paths)} (same : next = result) :
    SiteChart site next (rawSeed (entry := (display (P := P)).endpoint) X) where
  arity := arity.arity
  generated := arity.generated
  parameter := arity.parameter
  comparison := ⟨arity.comparison.cells, arity.comparison.result.trans (congrArg (fun map => map.map X) same.symm)⟩
  profile := arity.profile

/-- The actual lexical retained implementation at the common result
    slice. Its checked body is a native term over the real positive binder. -/
structure Retained (function : RawTerm) where
  domainSource : RawTerm
  domain : CodeRead host site domainSource
  domainIndex : domain.index = result
  bodySource : RawTerm
  body : ValueRead (display (P := P)).motions host (site.positiveBinder domain.code domain.index domain.agrees) bodySource
  bodyIndex : body.index = (site.selectedOld domain.index).thenMap domain.index
  bodyRaw : Realization X body
    (positiveChart domain (atIndex X arity domainIndex) (nativeCarrierChart (P := P.paths) (X := X))).comparison.cells.forward
  lexical : Value scope.total
  checked : RawTerm.elaborate host scope function = some lexical
  implements : (sectionOfBody domain body).abstractPositive.At (Map.identityMap scope.total) lexical

/-- A recursively compiled argument has its exact written read and its
    full original raw interpretation at the common arity chart. -/
structure Operand (source : RawTerm) where
  member : Member host site source
  index : member.index = result
  raw : Realization X (nativeRead member) arity.comparison.cells.forward

namespace Retained

variable {X arity} {function argument : RawTerm} (fn : Retained (host := host) X arity function) (arg : Operand (host := host) X arity argument)
  {outcome : Value scope.total} (accepted : RawTerm.elaborate host scope (.positiveApply function argument) = some outcome)

include accepted in
private theorem hasSelected : ∃ picked, host.atMember fn.domain.code arg.member.lexical = some picked := by
  have cut := SignatureNativeAcceptedPositiveGuard.checkedCut arg.member fn.checked accepted
  obtain ⟨_, _, selected, erased, converted, _⟩ :=
    (sectionOfBody fn.domain fn.body).positive_cut host.identity (Map.identityMap scope.total) fn.implements cut
  refine ⟨selected, ?_⟩
  unfold Host.atMember
  rw [erased]
  exact converted

private def selected := Classical.choose (fn.hasSelected arg accepted)

private theorem selected_exact : host.atMember fn.domain.code arg.member.lexical = some (fn.selected arg accepted) :=
  Classical.choose_spec (fn.hasSelected arg accepted)

private theorem argument_index (Y : P.models.Obj) : arg.member.index.map Y = fn.domain.index.map Y :=
  congrArg (fun map => map.map Y) (arg.index.trans fn.domainIndex.symm)

/-- The actual member selected by the original checker, after
    interpreting the retained body on its original argument. -/
def value : ValueRead (display (P := P)).motions host site (.positiveApply function argument) :=
  SignatureNativeRetainedPositiveSection.value fn.domain arg.member (fn.selected_exact arg accepted)
    (fn.argument_index arg) fn.checked fn.body fn.implements accepted

private theorem value_index : (fn.value arg accepted).index = result := by
  apply Morphism.ext
  funext Y
  have before := Substitution.positiveArgument_prior fn.domain arg.member (fn.argument_index arg) Y
  have bodyIndex := congrArg (fun map => map.map Y) fn.bodyIndex
  exact (congrArg (((Substitution.positive fn.domain arg.member (fn.selected_exact arg accepted)
    (fn.argument_index arg)).arity.map Y).thenMap) bodyIndex).trans
    ((congrArg (fun map => map.thenMap (fn.domain.index.map Y)) before).trans
      (congrArg (fun map => map.map Y) fn.domainIndex))

/-- A complete application can be passed as the original operand of
    another retained function. No intermediate observation is supplied. -/
def applyChecked : Operand (host := host) X arity (.positiveApply function argument) where
  member := readMember (fn.value arg accepted)
  index := (readMember_index (fn.value arg accepted)).trans (fn.value_index arg accepted)
  raw := by
    let interpreted := SignatureNativeRetainedPositiveSection.interpreted fn.domain arg.member (fn.selected_exact arg accepted)
      (fn.argument_index arg) fn.checked fn.body fn.implements accepted X (atIndex X arity fn.domainIndex) arg.raw fn.bodyRaw
    exact ⟨interpreted.expression, interpreted.agrees.trans
      ((congrArg (fun map => map.map X) (reread_native (fn.value arg accepted))).symm)⟩

/-- The actual result code is the written body's code read in the
    original converted argument. -/
theorem apply_code : (fn.applyChecked arg accepted).member.code =
    (fn.selected arg accepted).term.name.thenMap fn.body.code :=
  SignatureNativeRetainedPositiveSection.value_code fn.domain arg.member (fn.selected_exact arg accepted)
    (fn.argument_index arg) fn.checked fn.body fn.implements accepted

include accepted in
/-- For an endomorphism the unchanged result code follows from the
    actual binder projection, independently of the function's result value. -/
theorem preserves_code
    (bodyCode : fn.body.code = (Russell.decodeFibrant fn.domain.code.name).family.projection.thenMap fn.domain.code.name) :
    (fn.applyChecked arg accepted).member.code = fn.domain.code.name :=
  (fn.apply_code arg accepted).trans ((congrArg (fn.selected arg accepted).term.name.thenMap bodyCode).trans
    (Map.equal_of_apply_eq fun point => congrArg fn.domain.code.name.apply ((fn.selected arg accepted).atParameter point)))

/-- A retained abstraction whose original operand already has its
    declared domain code succeeds at the ordinary raw checker. -/
theorem accepts (sameCode : arg.member.code = fn.domain.code.name)
    (self : host.identity.converts fn.domain.code.name fn.domain.code.name)
    (read : RawTerm.elaborate host scope function =
      some ((SignatureNativeRetainedPositiveSection.sectionOfBody fn.domain fn.body).abstractPositive.value (Map.identityMap _))) :
    (RawTerm.elaborate host scope (.positiveApply function argument)).isSome := by
  let picked : MemberAt fn.domain.code.name := sameCode ▸ arg.member.member
  have converted : host.atMember fn.domain.code arg.member.lexical = some picked := by
    unfold Host.atMember
    rw [arg.member.erased]
    exact (host.identity.member_eq_some _ _).mpr ⟨sameCode.symm ▸ self, rfl⟩
  exact Option.isSome_of_eq_some
    (SignatureNativeRetainedPositiveSection.executes_checked fn.domain arg.member converted fn.body read)

end Retained

section Compile

variable {X arity}
  (leaves : ∀ source, Option (Operand (host := host) X arity source))
  (functions : ∀ function, Option (Retained (host := host) X arity function))

/-- Recursively read a written positive application spine. At each node
    the original checker supplies the actual successful result. Each
    function may have its own code, retained body, and interpretation. -/
def compile : (source : RawTerm) → Option (Operand (host := host) X arity source)
  | .positiveApply f arg => do
      let operand ← compile arg
      let fn ← functions f
      let checked ← (RawTerm.elaborate host scope (.positiveApply f arg)).attach
      return fn.applyChecked operand checked.property
  | other => leaves other

theorem compile_apply {f arg : RawTerm} {operand : Operand (host := host) X arity arg} {fn : Retained (host := host) X arity f}
    {outcome : Value scope.total} (argAt : compile leaves functions arg = some operand)
    (fnAt : functions f = some fn) (checked : RawTerm.elaborate host scope (.positiveApply f arg) = some outcome) :
    compile leaves functions (.positiveApply f arg) = some (fn.applyChecked operand checked) := by
  rw [compile, argAt, fnAt]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.attach_eq_some _ ⟨outcome, checked⟩]
  rfl

/-- All function heads and leaves needed by the original nested syntax
    have their actual retained or native certificates. -/
def Covered (leaves : ∀ source, Option (Operand (host := host) X arity source))
    (functions : ∀ function, Option (Retained (host := host) X arity function)) : RawTerm → Prop
  | .positiveApply f arg => (functions f).isSome ∧ Covered leaves functions arg
  | other => (leaves other).isSome

/-- A single success of the original checker supplies all the actual
    intermediate application outcomes of a covered written expression. -/
theorem complete {source : RawTerm} {outcome : Value scope.total}
    (accepted : RawTerm.elaborate host scope source = some outcome) (covered : Covered leaves functions source) :
    (compile leaves functions source).isSome := by
  induction source generalizing outcome <;> try exact covered
  case positiveApply f arg _ child =>
    obtain ⟨_, operandValue, _, acceptedArg, _⟩ := (RawTerm.positive_apply_iff host scope f arg outcome).mp accepted
    obtain ⟨operand, argAt⟩ := Option.isSome_iff_exists.mp (child acceptedArg covered.2)
    obtain ⟨fn, fnAt⟩ := Option.isSome_iff_exists.mp covered.1
    exact Option.isSome_of_eq_some (compile_apply leaves functions argAt fnAt accepted)

/-- The recovered complete reading has exactly the same lexical result
    as the original accepted unannotated expression. -/
theorem exact {source : RawTerm} {outcome : Value scope.total}
    (accepted : RawTerm.elaborate host scope source = some outcome) (covered : Covered leaves functions source) :
    ∃ answer, compile leaves functions source = some answer ∧ answer.member.lexical = outcome := by
  obtain ⟨answer, compiled⟩ := Option.isSome_iff_exists.mp (complete leaves functions accepted covered)
  exact ⟨answer, compiled, Option.some.inj (answer.member.checked.symm.trans accepted)⟩

end Compile

section Guarded

variable {X arity} {source declared : RawTerm} (operand : Operand (host := host) X arity source)
  (target : Target (display (P := P)).endpoint host site declared) (targetIndex : target.index = result)
  (admitted : host.identity.converts operand.member.code target.code.name) (guards : List (Guard scope.base))

include targetIndex in

private theorem target_exact : (nativeRead operand.member).index = target.index :=
  (nativeRead_index operand.member).trans (operand.index.trans targetIndex.symm)

abbrev compiled := SignatureNativeAcceptedExpressionGuards.compiled target (nativeRead operand.member)
  (target_exact operand target targetIndex) admitted guards

/-- The guarded rule is compiled from the complete original expression
    returned by the recursive reader. -/
def generated : GeneratedRule (compiled operand target targetIndex admitted guards).native X :=
  SignatureNativeAcceptedExpressionGuards.generated target (nativeRead operand.member)
    (target_exact operand target targetIndex) admitted guards X (atIndex X arity targetIndex) operand.raw

theorem supported {Support : Type u} (support : Supported Support arity.generated) :
    Supported Support (generated operand target targetIndex admitted guards).arity := support

theorem reads_value (i : Fin (compiled operand target targetIndex admitted guards).checked.length) :
    (enter site.parameter (cover (compiled operand target targetIndex admitted guards).checked) i).thenMap
      (compiled operand target targetIndex admitted guards).native.boundary =
      (guardInclusion site.input site.parameter ((compiled operand target targetIndex admitted guards).checked.get i).face).thenMap
        (nativeRead operand.member).native :=
  SignatureNativeAcceptedExpressionGuards.reads_value target (nativeRead operand.member)
    (target_exact operand target targetIndex) admitted guards i

end Guarded
end
end NatCubical.Glue.Sections.SignatureNativeRetainedPositiveComposition
