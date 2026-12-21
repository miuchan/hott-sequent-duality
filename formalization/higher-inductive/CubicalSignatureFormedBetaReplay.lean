import CubicalSignatureFormedValueReplay
import CubicalSignatureBasedInputCharts
import CubicalSignatureKaposiKovacsDisplayedConstantMotiveBetaChart

namespace NatCubical.Glue.Sections.SignatureFormedBetaReplay

open SignatureIdentityCompiler (Context Binder MotiveJudgement Expr)
open SignatureSurface (SectionAt MemberAt)
open SignatureBasedSourceReindex (universeRead values motiveMap)
open SignatureFormedValueReplay (CoreChart)
open SignatureLexicalChartReindex (observeMember)
open SignatureKaposiKovacsDisplayedPathOverChange
  (ambientMap ambient_universal reindex_fibrant encoded_reindex_coordinates classify_decoded)
open BasedIdentity (PointedMap)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Binder Γ} {second : Binder Δ}
  (base : PointedMap second.pointed first.pointed change)
  {old : MotiveJudgement first} {next : MotiveJudgement second}
  (codes : base.basedMap.thenMap old.code = next.code)
  (methods : next.method.thenMap (universeRead next.code) =
    (change.thenMap old.method).thenMap (universeRead old.code))

include codes in

theorem motive_family_along : old.family.reindex base.basedMap = next.family :=
  (Russell.decodeFibrant_reindex old.code base.basedMap).trans (congrArg Russell.decodeFibrant codes)

private theorem beta_base {d : Nat} (parameter : Δ.At d) :
    base.basedMap.apply (next.decoded.motive.betaLine.line parameter) =
      old.decoded.motive.betaLine.line (change.apply parameter) :=
  (base.basedMap.natural (second.pointed.reflValue parameter) CubeSub.weaken).symm.trans
    (congrArg (fun point => first.scope.restrict point CubeSub.weaken) (base.refl parameter))

include codes methods in
private theorem beta_end {d : Nat} (parameter : Δ.At d) (side : Bool) :
    (values base old next codes).value.apply ((next.decoded.motive.betaLine.endpoint side).apply parameter) =
      (old.decoded.motive.betaLine.endpoint side).apply (change.apply parameter) := by
  let comparison := motiveMap base old next codes methods
  cases side
  · exact (comparison.eliminate (second.pointed.reflValue parameter)).trans
      (congrArg old.decoded.motive.eliminate (base.refl parameter))
  · exact comparison.method parameter

include codes methods in
/-- The actual J computation type pulls back strictly, including its
complete compact identity family and chosen Kan structure. -/
theorem betaFamily_along : old.betaFamily.reindex change = next.betaFamily :=
  reindex_fibrant old.family next.family old.decoded.motive.betaLine next.decoded.motive.betaLine change
    base.basedMap (motive_family_along base codes) (beta_base base (old := old) (next := next))
    (beta_end base codes methods)

include codes methods in
theorem betaCode_along : next.betaCode = change.thenMap old.betaCode :=
  (congrArg Fibrant.classify (betaFamily_along base codes methods)).symm.trans
    (StrictSmallDisplayedPaths.classify_change old.betaFamily change)

include codes methods in
def betaProjection :
    FamilyMap next.betaFamily.family.projection old.betaFamily.family.projection change :=
  old.betaFamily.family.realizedMap change (congrArg Fibrant.family (betaFamily_along base codes methods))

include codes methods in
/-- The strict compact family comparison projects the actual selected
beta cube. The path direction and all contextual dimensions are kept. -/
theorem betaCube_along {d : Nat} (parameter : Δ.At d) :
    old.betaLineValue ((betaProjection base codes methods).value.apply (next.computation.apply parameter)) =
      (values base old next codes).value.apply (next.betaLineValue (next.computation.apply parameter)) := by
  exact encoded_reindex_coordinates old.family next.family old.decoded.motive.betaLine next.decoded.motive.betaLine
    change base.basedMap (motive_family_along base codes) (beta_base base (old := old) (next := next))
    (beta_end base codes methods) (next.computation.apply parameter)

include codes methods in
theorem betaComputation_along :
    next.computation.thenMap (betaProjection base codes methods).value = change.thenMap old.computation := by
  apply Map.equal_of_apply_eq
  intro d parameter
  let project := betaProjection base codes methods
  let firstValue := project.value.apply (next.computation.apply parameter)
  let lastValue := old.computation.apply (change.apply parameter)
  let encode := SmallDisplayedPaths.encodeMap old.family old.decoded.motive.betaLine
  let decode := SmallDisplayedPaths.decodeMap old.family old.decoded.motive.betaLine
  have baseName : firstValue.1 = lastValue.1 :=
    (project.over (next.computation.apply parameter)).trans
      ((congrArg change.apply (next.computation_at parameter)).trans (old.computation_at (change.apply parameter)).symm)
  have cube : old.betaLineValue firstValue = old.betaLineValue lastValue :=
    (betaCube_along base codes methods parameter).trans
      ((congrArg (values base old next codes).value.apply (next.computation_line parameter)).trans
        (((motiveMap base old next codes methods).beta parameter).trans
          (old.computation_line (change.apply parameter)).symm))
  have selected : encode.apply firstValue = encode.apply lastValue :=
    Sigma.ext baseName (PathLine.Member.heq_value baseName cube)
  have restore (value : old.betaFamily.family.total.At d) : decode.apply (encode.apply value) = value :=
    Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.decode_encode value.2))
  exact (restore firstValue).symm.trans ((congrArg decode.apply selected).trans (restore lastValue))

private theorem transferred_observe {A : Context.{u}} {code : Map A russellUniverse.{u}} {type : Fibrant.{u+1,u} A}
    (same : Russell.decodeFibrant code = type) (member : SectionAt type) :
    observeMember (cast (congrArg SectionAt same.symm) member) =
      member.term.name.thenMap (Russell.classifyTotal type).value := by
  cases same
  exact congrArg member.term.name.thenMap (classify_decoded code).symm

include codes methods in
/-- Native Binding.beta elaborates a member of the strictly reindexed
Russell code and retains the complete computation in its erasure. -/
theorem beta_coreChart (oldBody : Expr old.code) (oldMethod : Expr old.method)
    (newBody : Expr next.code) (newMethod : Expr next.method) :
    CoreChart change (SignatureSurface.Binding.beta old oldBody oldMethod)
      (SignatureSurface.Binding.beta next newBody newMethod) := by
  let first : SectionAt old.betaFamily :=
    ⟨⟨old.computation, Expr.computation old oldBody oldMethod⟩, old.computation_at⟩
  let second : SectionAt next.betaFamily :=
    ⟨⟨next.computation, Expr.computation next newBody newMethod⟩, next.computation_at⟩
  refine .member ⟨betaCode_along base codes methods, ?_⟩
  change observeMember (cast (congrArg SectionAt next.betaCode_decodes.symm) second) =
    change.thenMap (observeMember (cast (congrArg SectionAt old.betaCode_decodes.symm) first))
  rw [transferred_observe next.betaCode_decodes second, transferred_observe old.betaCode_decodes first]
  apply Map.equal_of_apply_eq
  intro d parameter
  have observations := ambient_universal old.betaFamily next.betaFamily change (betaFamily_along base codes methods)
  exact (congrArg (fun map => map.apply (next.computation.apply parameter)) observations).symm.trans
    (congrArg (Russell.classifyTotal old.betaFamily).value.apply
      (congrArg (fun map => map.apply parameter) (betaComputation_along base codes methods)))


section Checked

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureBasedJReplay (CheckedBetaWithOutput)
open SignatureBasedInputCharts (InputChartReindex)
open SignatureLexicalTypeClosure (Value)
open SignatureFormedValueReplay (ValueChart)

universe m

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "BetaRead" => CheckedBetaWithOutput registry environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output

/-- Two actual output-aware native beta certificates retain the same
result chart once their checked inputs have been compared. -/
theorem checkedBeta_valueChart (change : Map Δ Γ)
    {locals : List (Value Γ)} {shifted : List (Value Δ)}
    {point motive method : SignatureCompleteTerms.Raw registry}
    {before : Value Γ} {after : Value Δ}
    (first : BetaRead locals point motive method before) (next : BetaRead shifted point motive method after)
    (paired : InputChartReindex change first.inputs next.inputs) :
    ValueChart change before after := by
  rw [← first.exactOutput, ← next.exactOutput]
  exact .core (beta_coreChart paired.base paired.motive_codes paired.motive_methods
    first.inputs.bodyExpr first.inputs.methodExpr next.inputs.bodyExpr next.inputs.methodExpr)

end Checked

end
end NatCubical.Glue.Sections.SignatureFormedBetaReplay
