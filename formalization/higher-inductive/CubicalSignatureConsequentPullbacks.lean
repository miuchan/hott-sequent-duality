import CubicalSignatureModelPullbacks
import CubicalSignatureConsequentDisplayedElimination

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentLaws

open LedgerIteration ConstructorCharts ScheduledTarget

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Signature.Presentation sig)

section Pullback

variable {X Y Z : Diagram.{m,m,m} J} {f : DiagramMap X Z} {g : DiagramMap Y Z}
  {x : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X}
  {y : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y}
  {z : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Z}
  (fx : DemandInterpretation.Map x z f) (gy : DemandInterpretation.Map y z g)
  (functional : TargetEvaluation.Functional z)

local notation "Records" => DemandInterpretation.Pullback.records fx gy functional

/-- The original written computations are stable under the strict
    pullback, with the input table and output observation taken from
    the same actual pair of rows. -/
theorem pullback_computes (first : written.RowsCompute x) (second : written.RowsCompute y) :
    written.RowsCompute Records := by
  intro i d law
  dsimp only
  intro row
  exact (DemandInterpretation.Pullback.eval_iff fx gy functional ((written.equation law).result.lower C) _).mpr
    ⟨first law row.left, second law row.right⟩

/-- Thus all source models of a presentation with typed guard derivations
    are closed under pullback along strict row-preserving maps. The common
    model only needs functionality for the pullback construction. -/
theorem pullback_model (typed : Typed (C := C) written)
    (first : FullTarget x (written.domains.templates C)) (second : FullTarget y (written.domains.templates C))
    (firstLaws : written.RowsCompute x) (secondLaws : written.RowsCompute y) :
    FullTarget Records (written.domains.templates C) ∧
      ((written.lower C).compile (written.domains.templates C)).withDefinedPremises.Models Records := by
  have full := DemandInterpretation.Pullback.full fx gy functional first second
  exact ⟨full, (rows_compute_iff written Records full typed).mp
    (pullback_computes written fx gy functional firstLaws secondLaws)⟩

/-- A changed argument context may supply arbitrary typed expressions
    for the entire original input table, including infinite tables. The
    observed result is still the observation of the paired output. -/
theorem pullback_law_substitute (first : FullTarget x (written.domains.templates C))
    (second : FullTarget y (written.domains.templates C))
    (firstLaws : written.RowsCompute x) (secondLaws : written.RowsCompute y)
    {i d} (law : written.Law i d) (row : (Records).Row (written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env (DiagramPullback.diagram f g))
    (entries : Signature.Code.Substitution sig (sig.head (written.equation law).op).inputs.scope scope)
    (evaluate : ∀ slot, DemandTerm.Eval Records env ((entries slot).lower C) ((Records).input row slot)) :
    let eq := written.equation law
    DemandTerm.Eval Records env ((eq.result.substitute entries).lower C) ((eq.lower C).observe ((Records).output row)) := by
  let eq := written.equation law
  exact (Signature.Code.substitution_evaluates_iff Records
    (DemandInterpretation.Pullback.full fx gy functional first second).functional
    entries eq.result evaluate ((eq.lower C).observe ((Records).output row))).mpr
    (pullback_computes written fx gy functional firstLaws secondLaws law row)

end Pullback

section DependentBaseChange

variable {smallSeed largeSeed : Diagram.{m,m,m} J}
  (rules : Signature.Presentation.DisplayedRules C written largeSeed)
  (typed : Typed (C := C) written) (seedChange : DiagramMap smallSeed largeSeed)

private noncomputable abbrev theoryAt (C : DiagramChain.{m,m,m,m} S J) (base : Diagram.{m,m,m} J) :=
  (written.lower C).canonicalTheory (written.domains.seed C base)

noncomputable abbrev canonicalAt (C : DiagramChain.{m,m,m,m} S J) (base : Diagram.{m,m,m} J) :=
  CanonicalDisplayed.canonical (theoryAt written C base) (written.domains.seed C base)

noncomputable def seedInclusion (C : DiagramChain.{m,m,m,m} S J) (base : Diagram.{m,m,m} J) :
    DiagramMap base (canonicalAt written C base) :=
  ((theoryAt written C base).canonicalSeed (written.domains.seed C base)).map

/-- A change of the original seed induces a strict comparison of the
    corresponding canonical source models. -/
structure SeedComparison (C : DiagramChain.{m,m,m,m} S J)
    {smallSeed largeSeed : Diagram.{m,m,m} J} (change : DiagramMap smallSeed largeSeed) where
  map : DiagramMap (canonicalAt written C smallSeed) (canonicalAt written C largeSeed)
  rows : DemandInterpretation.Map (written.model C smallSeed) (written.model C largeSeed) map
  onSeed : composeMap (seedInclusion written C smallSeed) map =
    composeMap change (seedInclusion written C largeSeed)

include typed in
theorem seed_comparison_exists : Nonempty (SeedComparison written C seedChange) := by
  let theory := theoryAt written C largeSeed
  let seed := written.domains.seed C largeSeed
  obtain ⟨map, ⟨rows⟩, agrees, _⟩ := initial_over_original_seed written smallSeed typed
    (written.model C largeSeed) (theory.canonical_full seed)
    (canonical_computes written largeSeed typed) (composeMap seedChange (seedInclusion written C largeSeed))
  exact ⟨⟨map, rows, agrees⟩⟩

noncomputable def compareSeeds : SeedComparison written C seedChange :=
  Classical.choice (seed_comparison_exists written typed seedChange)

local notation "Original" => Signature.Domains.seed C written.domains smallSeed
local notation "Enlarged" => Signature.Domains.seed C written.domains largeSeed
local notation "OriginalModel" => written.model C smallSeed
local notation "Section" => rules.eliminate typed

variable {comparison : DiagramMap (canonicalAt written C smallSeed)
    (canonicalAt written C largeSeed)}
  (comparisonRows : DemandInterpretation.Map (written.model C smallSeed) (written.model C largeSeed) comparison)
  (onSeed : composeMap (seedInclusion written C smallSeed) comparison = composeMap seedChange ((seedInclusion written C largeSeed)))

set_option quotPrecheck false in
local notation "TotalComparison" => composeMap comparison (Section).graph
noncomputable def displayedPullbackRecords :
    DemandInterpretation (sig.profile C) (DiagramPullback.diagram comparison rules.motive.projection) :=
  DemandInterpretation.Pullback.records comparisonRows rules.methods.projectRows
    ((theoryAt written C largeSeed).canonical_full Enlarged).functional

local notation "PullbackModel" => displayedPullbackRecords written rules comparisonRows

include typed in
/-- The base change of a checked displayed algebra along a strict
    comparison of canonical models is a full model of the original
    laws, with no reflection assumption on the comparison map. -/
theorem displayed_base_change_model :
    FullTarget PullbackModel (written.domains.templates C) ∧ written.RowsCompute PullbackModel := by
  let functional : TargetEvaluation.Functional (written.model C largeSeed) :=
    ((theoryAt written C largeSeed).canonical_full Enlarged).functional
  exact ⟨DemandInterpretation.Pullback.full comparisonRows rules.methods.projectRows functional
    ((theoryAt written C smallSeed).canonical_full Original) rules.full,
    pullback_computes written comparisonRows rules.methods.projectRows functional
      (canonical_computes written smallSeed typed) rules.equations⟩

private theorem square_over_comparison :
    composeMap (DefinitionalInterpretation.identityDiagram _) comparison =
      composeMap TotalComparison rules.motive.projection :=
  DiagramMap.ext_components fun _ _ _ => rfl

/-- The large eliminator gives a strict lift into the pulled-back total
    model over the identity of the smaller canonical model. -/
noncomputable def pullbackSection :
    DiagramMap (canonicalAt written C smallSeed)
      (DiagramPullback.diagram comparison rules.motive.projection) :=
  DiagramPullback.lift comparison rules.motive.projection (DefinitionalInterpretation.identityDiagram _)
    TotalComparison (square_over_comparison written rules typed)

noncomputable def pullbackSectionRows :
    DemandInterpretation.Map OriginalModel PullbackModel (pullbackSection written rules typed) :=
  DemandInterpretation.Pullback.liftRows comparisonRows rules.methods.projectRows
    ((theoryAt written C largeSeed).canonical_full Enlarged).functional ⟨fun row => row, fun _ _ => rfl, fun _ => rfl⟩
    (composeRows comparisonRows (rules.methods.graphRows (rules.eliminate_computes typed)))
    (square_over_comparison written rules typed)

theorem pullback_section_over_identity :
    composeMap (pullbackSection written rules typed) (DiagramPullback.left comparison rules.motive.projection) =
      DefinitionalInterpretation.identityDiagram _ :=
  DiagramMap.ext_components fun _ _ _ => rfl

theorem pullback_section_large_eliminator :
    composeMap (pullbackSection written rules typed) (DiagramPullback.right comparison rules.motive.projection) =
      TotalComparison :=
  DiagramMap.ext_components fun _ _ _ => rfl

include onSeed in
private theorem square_over_seed :
    composeMap (seedInclusion written C smallSeed) comparison =
      composeMap (composeMap seedChange rules.seedLift) rules.motive.projection := by
  rw [onSeed]
  exact DiagramMap.ext_components fun i _ p => (rules.seedOver i _ ((seedChange.component i).apply p)).symm

/-- The reindexed seed lift pairs the original seed inclusion with the
    given extension of the large seed lift. -/
noncomputable def pullbackSeedLift : DiagramMap smallSeed (DiagramPullback.diagram comparison rules.motive.projection) :=
  DiagramPullback.lift comparison rules.motive.projection (seedInclusion written C smallSeed)
    (composeMap seedChange rules.seedLift) (square_over_seed written rules seedChange onSeed)

theorem pullback_section_seed :
    composeMap (seedInclusion written C smallSeed) (pullbackSection written rules typed) =
      pullbackSeedLift written rules seedChange onSeed := by
  apply DiagramMap.ext_components
  intro i d p
  apply Subtype.ext
  apply Prod.ext
  · rfl
  have onComparison := congrArg
    (fun map : DiagramMap smallSeed (canonicalAt written C largeSeed) =>
      (map.component i).apply p) onSeed
  have onLarge := congrArg (fun map : DiagramMap largeSeed rules.motive.total =>
    (map.component i).apply ((seedChange.component i).apply p)) (rules.eliminate_seed typed)
  exact (congrArg ((Section).graph.component i).apply onComparison).trans onLarge

/-- The pulled-back section is forced by the transported seed and its
    constructor computations. Its second projection is the old
    eliminator evaluated on the canonical comparison. -/
theorem pullback_section_unique
    (other : DiagramMap (canonicalAt written C smallSeed)
      (DiagramPullback.diagram comparison rules.motive.projection))
    (rows : DemandInterpretation.Map OriginalModel PullbackModel other)
    (onOriginal : composeMap (seedInclusion written C smallSeed) other = pullbackSeedLift written rules seedChange onSeed) :
    other = pullbackSection written rules typed := by
  have model := displayed_base_change_model written rules typed comparisonRows
  obtain ⟨initial, _, _, unique⟩ := initial_over_original_seed written smallSeed typed PullbackModel
    model.1 model.2 (pullbackSeedLift written rules seedChange onSeed)
  exact (unique other rows onOriginal).trans
    (unique (pullbackSection written rules typed) (pullbackSectionRows written rules typed comparisonRows)
      (pullback_section_seed written rules typed seedChange onSeed)).symm

/-- The base-changed section computes the original source law after
    simultaneous well-typed argument replacement, using its actual
    pair of rows at the new output. -/
theorem pullback_section_computes {i d} (law : written.Law i d)
    (row : (OriginalModel).Row (written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env (canonicalAt written C smallSeed))
    (entries : Signature.Code.Substitution sig (sig.head (written.equation law).op).inputs.scope scope)
    (evaluate : ∀ slot, DemandTerm.Eval OriginalModel env ((entries slot).lower C) ((OriginalModel).input row slot)) :
    let eq := written.equation law
    let lifted := (pullbackSectionRows written rules typed comparisonRows).row row
    DemandTerm.Eval PullbackModel (env.map (pullbackSection written rules typed))
      ((eq.result.substitute entries).lower C) ((eq.lower C).observe ((PullbackModel).output lifted)) := by
  let rows := pullbackSectionRows written rules typed comparisonRows
  let functional : TargetEvaluation.Functional (written.model C largeSeed) :=
    ((theoryAt written C largeSeed).canonical_full Enlarged).functional
  exact pullback_law_substitute written comparisonRows rules.methods.projectRows functional
    ((theoryAt written C smallSeed).canonical_full Original) rules.full
    (canonical_computes written smallSeed typed) rules.equations law (rows.row row)
    (env.map (pullbackSection written rules typed)) entries
    (fun slot => (rows.input row slot).symm ▸ (evaluate slot).map rows)

end DependentBaseChange

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentLaws
