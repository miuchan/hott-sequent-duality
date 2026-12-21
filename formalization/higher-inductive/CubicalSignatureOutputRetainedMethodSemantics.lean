import CubicalSignatureOutputRetainedMethod
import CubicalSignatureConstructorObservation

namespace NatCubical.Glue.Sections.SignatureOutputRetainedMethod

open SignatureIdentityCompiler (Context Binder MotiveJudgement Expr)
open SignatureSurface (Host Term Synthesized MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations
open SignatureBasedJReplay (CheckedBetaWithOutput)
open SignatureOutputInferredSites (Request)
open SignatureConstructorObservation (memberAt)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

noncomputable section

section Prepared

variable {Γ : Context.{u}} {binder : Binder Γ}
  (host : Host.{u}) (body : Term binder.scope russellUniverse.{u}) (supplied : Synthesized Γ)
  {data : MotiveJudgement binder} {bodyExpr : Expr data.code} {methodExpr : Expr data.method}

/-- Invert the actual motive preparation. Its method is the converted
    term itself, projected along the real reflexivity substitution. -/
theorem prepared_method_reads
    (prepared : SignatureSurface.Binding.motive host binder body supplied = some ⟨data, bodyExpr, methodExpr⟩) :
    ∃ (originalCode : Map Γ russellUniverse.{u}) (original : MemberAt originalCode)
      (converted : MemberAt (binder.refl.thenMap data.code)),
      supplied = .member originalCode original ∧
      host.member original = some converted ∧
      converted.term.name.thenMap (SignatureLexical.decodedMap binder.refl data.code).value = data.method := by
  cases supplied with
  | code value => cases prepared
  | codePath identity proof => cases prepared
  | member originalCode original =>
    simp only [SignatureSurface.Binding.motive, Option.bind_eq_bind] at prepared
    obtain ⟨converted, observed, exactMotive⟩ := Option.bind_eq_some_iff.mp prepared
    cases Option.some.inj exactMotive
    exact ⟨originalCode, original, converted, rfl, observed, rfl⟩

end Prepared

section Observation

variable {Γ : Context.{m}} {binder : Binder Γ}
  (host : Host.{m}) (body : Term binder.scope russellUniverse.{m}) (supplied : Synthesized Γ)
  {data : MotiveJudgement binder} {bodyExpr : Expr data.code} {methodExpr : Expr data.method}
  {A : Presheaf.{m}} (interpretation : Map data.family.family.total A)

def projectedMethod : Map (Russell.decodeFibrant (binder.refl.thenMap data.code)).family.total A :=
  (SignatureLexical.decodedMap binder.refl data.code).value.thenMap interpretation

/-- Observing the original lexical member through the selected
    result chart at reflexivity returns the actual native method. -/
theorem read_prepared_method
    (prepared : SignatureSurface.Binding.motive host binder body supplied = some ⟨data, bodyExpr, methodExpr⟩)
    (atPoint : Γ.At d) :
    memberAt host (binder.refl.thenMap data.code) (projectedMethod interpretation) atPoint supplied =
      some (interpretation.apply (data.method.apply atPoint)) := by
  obtain ⟨name, original, converted, rfl, observed, projected⟩ :=
    prepared_method_reads host body supplied prepared
  change (host.member (expected := binder.refl.thenMap data.code) original).map
    (fun term => (projectedMethod interpretation).apply (term.term.name.apply atPoint)) = _
  rw [observed, Option.map_some]
  exact congrArg (fun map : Map Γ data.family.family.total => some (interpretation.apply (map.apply atPoint))) projected

end Observation


section Inferred

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} domains rows}
  {external : SignatureExternalProducts.Host.{m}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj}
  {state : State.{m} Value} {center motive : SignatureCompleteTerms.Raw registry}
  {index : Nat} {value : Value state.context}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable (beta : CheckedBetaWithOutput registry environment external full supplier Adapter output state.locals center motive (.localVar index) value)
  {request : Request sorts Y VarLabel state (.computation beta)} (checked : request.Checked)
  (fit : Fit checked index) (provides : request.ProvidesInputs)

set_option hygiene false in
local notation "Host" => environment.localCompiler.identity
set_option hygiene false in
local notation "Motive" => beta.inputs.motiveJudgement
set_option hygiene false in
local notation "ActualCode" => beta.inputs.binder.refl.thenMap (Motive).code
set_option hygiene false in
local notation "ObserveMethod" => memberAt Host ActualCode (projectedMethod checked.interpretation) request.parameter.2

theorem selected_method_chart :
    ObserveMethod beta.inputs.methodValue =
      some (checked.interpretation.apply ((Motive).method.apply request.parameter.2)) :=
  read_prepared_method Host beta.inputs.type beta.inputs.methodValue checked.interpretation beta.inputs.preparedRead request.parameter.2

private theorem transport_read {a b : J.Obj × Nat} (same : a = b) (core : Synthesized state.context)
    (cube : (Y.carrier a.1).At a.2)
    (found : (environment.host state.context).read (i := a.1) (d := a.2) core = some cube) :
    (environment.host state.context).read (i := b.1) (d := b.2) core =
      some (cast (congrArg (fun profile : J.Obj × Nat => (Y.carrier profile.1).At profile.2) same) cube) := by
  cases same
  exact found

/-- This is the actual retained operand read at the upper endpoint
    grade, using the same original method from beta's scope. -/
theorem retained_method_read :
    (environment.host state.context).read (i := checked.site.resultSort) (d := request.parameter.1) beta.inputs.methodValue =
      some (cast (congrArg (fun profile : J.Obj × Nat => (Y.carrier profile.1).At profile.2) fit.profile)
        (checked.operandTuple provides fit.slot)) :=
  transport_read fit.profile beta.inputs.methodValue _
    (((environment.host state.context).read_exact _ _).mpr (retained_method_operand beta checked fit provides))

/-- If the operand host observes the method through the actual
    reindexed motive chart, the retained cube is exactly the upper
    beta value. Only the host's comparison on this source is needed. -/
theorem retained_cube_is_method
    (agrees : (environment.host state.context).read (i := checked.site.resultSort) (d := request.parameter.1)
      beta.inputs.methodValue = ObserveMethod beta.inputs.methodValue) :
    cast (congrArg (fun profile : J.Obj × Nat => (Y.carrier profile.1).At profile.2) fit.profile)
      (checked.operandTuple provides fit.slot) =
        checked.interpretation.apply ((Motive).method.apply request.parameter.2) :=
  Option.some.inj ((retained_method_read beta checked fit provides).symm.trans
    (agrees.trans (selected_method_chart beta checked)))


section Upper

open SignatureGeneratedComputationGuards (NamesAtBeta)

variable {Token Index : Type m} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  (sites : Index → Site.{m,m} (VarLabel := VarLabel) sorts registry)
  (position : Index) (atSite : sites position = checked.site)

set_option hygiene false in
local notation "Pair" => pair beta checked sites position atSite
set_option hygiene false in
local notation "Expanded" => withCompanions sites

def methodValueAtUpper : (Y.carrier (Pair).sort).At (Pair).degree :=
  cast (congrArg (fun grade : J.Obj × Nat => (Y.carrier grade.1).At grade.2)
    (congrArg (fun site => (site.resultSort, site.parameter.1))
      (beta_site_exact beta checked sites position atSite).symm))
    (checked.interpretation.apply ((Motive).method.apply request.parameter.2))

theorem upperSlotValue_eq_method
    (agrees : (environment.host state.context).read (i := checked.site.resultSort) (d := request.parameter.1)
      beta.inputs.methodValue = ObserveMethod beta.inputs.methodValue) :
    upperSlotValue beta checked fit sites position atSite (checked.operandTuple provides) =
      methodValueAtUpper beta checked sites position atSite := by
  let carrier := fun grade : J.Obj × Nat => (Y.carrier grade.1).At grade.2
  let nominal := congrArg (fun site => (site.resultSort, site.parameter.1))
    (beta_site_exact beta checked sites position atSite).symm
  let moved := cast (congrArg carrier fit.profile) (checked.operandTuple provides fit.slot)
  have retags : upperSlotValue beta checked fit sites position atSite (checked.operandTuple provides) =
      cast (congrArg carrier nominal) moved := by
    exact (cast_cast (congrArg carrier fit.profile) (congrArg carrier nominal)
      (checked.operandTuple provides fit.slot)).symm
  exact retags.trans (congrArg (cast (congrArg carrier nominal))
    (retained_cube_is_method beta checked fit provides agrees))

/-- In the actual inferred tuple, the generated upper boundary
    computes the projected native method at its original parameter. -/
theorem upper_evaluates_method
    (spelling : NamesAtBeta (Token := Token) Expanded Pair)
    (targetRows : DemandInterpretation ((Allocated.appendedHeader (Token := Token) Expanded earlier.compiled.headers).signature.profile C) Y)
    (agrees : (environment.host state.context).read (i := checked.site.resultSort) (d := request.parameter.1)
      beta.inputs.methodValue = ObserveMethod beta.inputs.methodValue) :
    DemandTerm.Eval targetRows (targetTuple beta checked earlier sites position atSite (checked.operandTuple provides))
      ((upperWithSpelling beta checked fit earlier sites position atSite spelling).code.lower C)
      (methodValueAtUpper beta checked sites position atSite) :=
  (upperSlotValue_eq_method beta checked fit provides sites position atSite agrees) ▸
    upperWithSpelling_evaluates beta checked fit earlier sites position atSite spelling targetRows
      (checked.operandTuple provides)

end Upper

end Inferred

end
end NatCubical.Glue.Sections.SignatureOutputRetainedMethod
