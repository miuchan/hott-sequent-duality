import CubicalSignatureOutputValueReindex

namespace NatCubical.Glue.Sections.SignatureSelectedOutputChart

open PrincipalMatching PrincipalMatching.DecodedConstructors
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureIdentityCompiler SignatureSurface
open SignatureBasedSourceReindex (values)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputInferredSites (Request)
open SignatureInferredResultSorts (Candidate Match)
open SignatureOutputValueReindex (ReadingReindex)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {before after : State.{u} Value} {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj}
  {X : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "NativeHost" => environment.localCompiler.identity
set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter NativeHost external
set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier Adapter output

private theorem match_eq_of_candidate {Γ : Context.{u}} (host : Host.{u})
    {motive : Map Γ russellUniverse.{u}} {old next : Match host motive sorts X}
    (same : old.candidate = next.candidate) : old = next := by
  rcases old with ⟨old, before⟩
  rcases next with ⟨next, after⟩
  cases same
  rfl

private theorem interpret_of_match {Γ : Context.{u}} (host : Host.{u})
    {first next : Map Γ russellUniverse.{u}} (same : first = next)
    (old : Match host first sorts X) (new : Match host next sorts X)
    (candidate : new.candidate = old.candidate) : HEq new.interpret old.interpret := by
  cases same
  cases match_eq_of_candidate host candidate
  rfl

variable {change : Map after.context before.context} {occurrence : Occurrence registry}
  {firstReading : ReadingAt before.locals occurrence} {nextReading : ReadingAt after.locals occurrence}

/-- Two chart witnesses give the same binder map exactly when their
    underlying maps agree on the actual based paths. Agreement on the
    common context map and chosen initial point is already built in. -/
theorem binderMap_eq_iff_paths (first second : ReadingReindex change firstReading nextReading) :
    first.binderMap = second.binderMap ↔
      ∀ {degree : Nat} (input : nextReading.binder.pointed.Based degree),
        first.base.values.value.apply input.path = second.base.values.value.apply input.path := by
  constructor
  · intro same degree input
    exact congrArg (fun point : firstReading.binder.pointed.Based degree => point.path)
      (congrArg (fun map : Map nextReading.binder.scope firstReading.binder.scope => map.apply input) same)
  · intro paths
    apply Map.equal_of_apply_eq
    intro degree input
    exact BasedIdentity.PointedFamily.Based.equal rfl (paths input)

variable
  (charts : ReadingReindex change firstReading nextReading)
  {source : Request sorts X VarLabel before firstReading}
  {target : Request sorts X VarLabel after nextReading}
  (original : source.Checked) (selected : target.Checked)

set_option hygiene false in
local notation "OriginalProjection" =>
  (((Russell.decodeFibrant firstReading.motive.code).family.reindexFamilyMap charts.binderMap).value.thenMap
    original.interpretation)

/-- For an already selected result, agreement of its one actual
    catalogue entry suffices to compare the interpretations. Both
    conversions come from the actual checked results. -/
theorem interpretation_of_candidate_exact
    (candidate : selected.result.candidate = original.result.candidate.reindex charts.binderMap) :
    HEq selected.interpretation
      ((values charts.base firstReading.motive nextReading.motive charts.motive_codes).value.thenMap
        original.interpretation) := by
  have codes := congrArg Candidate.code candidate
  change selected.result.candidate.code = charts.binderMap.thenMap original.result.candidate.code at codes
  have preserved : (NativeHost).converts (charts.binderMap.thenMap firstReading.motive.code)
      (charts.binderMap.thenMap original.result.candidate.code) := by
    rw [charts.motive_codes, ← codes]
    exact selected.result.converts
  let projected := original.result.reindex charts.binderMap preserved
  have retained : HEq selected.interpretation projected.interpret :=
    interpret_of_match (NativeHost) charts.motive_codes projected selected.result candidate
  let mapType (view : Fibrant.{u+1,u} nextReading.binder.scope) :=
    Map view.family.total (X.carrier original.result.candidate.sort)
  have canonical := Russell.decodeFibrant_reindex firstReading.motive.code charts.binderMap
  have reindexed :
      projected.interpret = cast (congrArg mapType canonical) (OriginalProjection) :=
    original.result.interpret_reindex charts.binderMap preserved
  have compared := congrArg Russell.decodeFibrant charts.motive_codes
  have square := SignatureComputedSourceReindex.interpretation_square charts.base firstReading.motive
    nextReading.motive charts.motive_codes original.interpretation
  exact retained.trans ((heq_of_eq reindexed).trans
    ((cast_heq (congrArg mapType canonical) (OriginalProjection)).trans
      ((cast_heq (congrArg mapType (canonical.trans compared)) (OriginalProjection)).symm.trans (heq_of_eq square))))

private theorem evaluate_transport {old new : Presheaf.{m}} (same : new = old)
    {degree nextDegree : Nat} (grade : nextDegree = degree)
    (first : Map nextReading.target old) (next : Map nextReading.target new)
    (interpretation : HEq next first) (point : after.context.At nextDegree) :
    HEq (nextReading.evaluate next point) (nextReading.evaluate first (grade ▸ point)) := by
  cases same
  cases grade
  cases eq_of_heq interpretation
  rfl

/-- Compare the actual selected output cubes at corresponding samples.
    This uses only the chosen candidate at the chart's binder map. -/
theorem evaluated_of_candidate_exact
    (candidate : selected.result.candidate = original.result.candidate.reindex charts.binderMap)
    (grade : target.parameter.1 = source.parameter.1)
    (sample : change.apply (grade ▸ target.parameter.2) = source.parameter.2) :
    HEq (nextReading.evaluate selected.interpretation selected.site.parameter.2)
      (firstReading.evaluate original.interpretation original.site.parameter.2) := by
  have sorts := congrArg (fun candidate => X.carrier candidate.sort) candidate
  let maps := (values charts.base _ _ charts.motive_codes).value.thenMap original.interpretation
  have along := evaluate_transport (nextReading := nextReading) sorts grade maps selected.interpretation
    (interpretation_of_candidate_exact charts original selected candidate) selected.site.parameter.2
  have compute := charts.evaluate_projected original.interpretation (grade ▸ target.parameter.2)
  exact along.trans (heq_of_eq (compute.trans (congrArg (firstReading.evaluate original.interpretation) sample)))

variable {used : Map nextReading.binder.scope firstReading.binder.scope}
  (data : Request.Pullback source target original change used)

/-- Independent binder maps may suffice when they pull the chosen
    catalogue entry to the same candidate. -/
theorem evaluated_of_candidate_agreement
    (candidate : original.result.candidate.reindex used = original.result.candidate.reindex charts.binderMap) :
    HEq (nextReading.evaluate data.checked.interpretation data.checked.site.parameter.2)
      (firstReading.evaluate original.interpretation original.site.parameter.2) :=
  evaluated_of_candidate_exact charts original data.checked (data.candidate_exact.trans candidate) data.grade data.sample

end

end NatCubical.Glue.Sections.SignatureSelectedOutputChart
