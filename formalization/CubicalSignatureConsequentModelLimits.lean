import CubicalSignatureIndexedModelLimits
import CubicalSignatureConsequentPullbacks

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentLaws

open LedgerIteration ConstructorCharts ScheduledTarget

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {Index : Type m} {Edge : Index → Index → Type m}
  {family : DiagramFamily J Edge} (written : Signature.Presentation sig)
  (models : DemandInterpretation.ModelFamily (sig.profile C) family)

section Laws

/-- Every original result-index and endpoint law holds at the
    observation of the coherent output of its actual limit row. -/
theorem limit_computes (laws : ∀ a, written.RowsCompute (models.vertex a)) :
    written.RowsCompute models.limit := by
  intro i d law
  dsimp only
  intro row
  exact (models.eval_iff ((written.equation law).result.lower C) _).mpr (fun a => laws a law (row.entry a))

theorem limit_model (typed : Typed (C := C) written)
    (full : ∀ a, FullTarget (models.vertex a) (written.domains.templates C))
    (laws : ∀ a, written.RowsCompute (models.vertex a)) :
    FullTarget models.limit (written.domains.templates C) ∧
      ((written.lower C).compile (written.domains.templates C)).withDefinedPremises.Models models.limit := by
  have complete := models.full full
  exact ⟨complete, (rows_compute_iff written models.limit complete typed).mp (limit_computes written models laws)⟩

/-- Every original law computes at the same observed row after changing
    context and substituting actual expressions in all input slots. -/
theorem limit_law_substitute (full : ∀ a, FullTarget (models.vertex a) (written.domains.templates C))
    (laws : ∀ a, written.RowsCompute (models.vertex a))
    {i d} (law : written.Law i d) (row : models.limit.Row (written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env family.limit)
    (entries : Signature.Code.Substitution sig (sig.head (written.equation law).op).inputs.scope scope)
    (read : ∀ slot, DemandTerm.Eval models.limit env ((entries slot).lower C) (models.limit.input row slot)) :
    let eq := written.equation law
    DemandTerm.Eval models.limit env ((eq.result.substitute entries).lower C)
      ((eq.lower C).observe (models.limit.output row)) := by
  let eq := written.equation law
  exact (Signature.Code.substitution_evaluates_iff models.limit (models.full full).functional
    entries eq.result read ((eq.lower C).observe (models.limit.output row))).mpr
    (limit_computes written models laws law row)

end Laws

section SeedCone

variable {seed : Diagram.{m,m,m} J} (seedCone : family.Cone seed)
  (typed : Typed (C := C) written)
  (full : ∀ a, FullTarget (models.vertex a) (written.domains.templates C))
  (laws : ∀ a, written.RowsCompute (models.vertex a))

local notation "Canonical" => canonicalAt written C seed
local notation "Inclusion" => seedInclusion written C seed
local notation "CanonicalRows" => written.model C seed

include typed full laws in
private theorem coordinate_exists (a : Index) :
    ∃ map : DiagramMap Canonical (family.vertex a),
      Nonempty (DemandInterpretation.Map CanonicalRows (models.vertex a) map) ∧
      composeMap Inclusion map = seedCone.leg a ∧
      ∀ candidate : DiagramMap Canonical (family.vertex a),
        DemandInterpretation.Map CanonicalRows (models.vertex a) candidate →
        composeMap Inclusion candidate = seedCone.leg a → candidate = map :=
  initial_over_original_seed written seed typed (models.vertex a) (full a) (laws a) (seedCone.leg a)

noncomputable def coordinateMap (a : Index) : DiagramMap Canonical (family.vertex a) :=
  Classical.choose (coordinate_exists written models seedCone typed full laws a)

local notation "Coordinate" => coordinateMap written models seedCone typed full laws

noncomputable def coordinateRows (a : Index) : DemandInterpretation.Map CanonicalRows (models.vertex a) (Coordinate a) :=
  Classical.choice (Classical.choose_spec (coordinate_exists written models seedCone typed full laws a)).1

theorem coordinate_seed (a : Index) : composeMap Inclusion (Coordinate a) = seedCone.leg a :=
  (Classical.choose_spec (coordinate_exists written models seedCone typed full laws a)).2.1

theorem coordinate_unique (a : Index) {candidate : DiagramMap Canonical (family.vertex a)}
    (rows : DemandInterpretation.Map CanonicalRows (models.vertex a) candidate)
    (agrees : composeMap Inclusion candidate = seedCone.leg a) :
    candidate = Coordinate a :=
  (Classical.choose_spec (coordinate_exists written models seedCone typed full laws a)).2.2 candidate rows agrees

/-- Coordinate interpretations of a literal seed cone are automatically
    compatible by strict initiality, regardless of the choices of rows. -/
theorem coordinates_commute {a b : Index} (arrow : Edge a b) :
    composeMap (Coordinate a) (family.edge arrow) = Coordinate b := by
  apply coordinate_unique written models seedCone typed full laws b
    (composeRows (coordinateRows written models seedCone typed full laws a) (models.edge arrow))
  change composeMap (composeMap Inclusion (Coordinate a)) (family.edge arrow) = seedCone.leg b
  rw [coordinate_seed]
  exact seedCone.commutes arrow

noncomputable def canonicalCone : family.Cone Canonical where
  leg := Coordinate
  commutes arrow := coordinates_commute written models seedCone typed full laws arrow

/-- Canonical comparison into the actual limit diagram, with every
    coordinate the corresponding canonical seed interpretation. -/
noncomputable def limitComparison : DiagramMap Canonical family.limit :=
  (canonicalCone written models seedCone typed full laws).lift

local notation "Compare" => limitComparison written models seedCone typed full laws

noncomputable def limitComparisonRows : DemandInterpretation.Map CanonicalRows models.limit Compare :=
  models.liftRows (canonicalCone written models seedCone typed full laws)
    (coordinateRows written models seedCone typed full laws)

theorem limit_comparison_coordinate (a : Index) :
    composeMap Compare (family.projection a) = Coordinate a :=
  (canonicalCone written models seedCone typed full laws).lift_projection a

theorem limit_comparison_seed : composeMap Inclusion Compare = seedCone.lift :=
  DiagramMap.ext_components fun i _ point => Subtype.ext (funext fun a =>
    congrArg (fun map : DiagramMap seed (family.vertex a) => (map.component i).apply point)
      (coordinate_seed written models seedCone typed full laws a))

/-- The comparison is the unique strict interpretation extending the
    given seed cone. Uniqueness is for the underlying diagram map. -/
theorem limit_comparison_unique (other : DiagramMap Canonical family.limit)
    (rows : DemandInterpretation.Map CanonicalRows models.limit other)
    (agrees : composeMap Inclusion other = seedCone.lift) :
    other = Compare := by
  apply (canonicalCone written models seedCone typed full laws).lift_unique other
  intro a
  apply coordinate_unique written models seedCone typed full laws a (composeRows rows (models.projection a))
  change composeMap (composeMap Inclusion other) (family.projection a) = seedCone.leg a
  rw [agrees]
  exact seedCone.lift_projection a

/-- The comparison preserves the actual written source computation
    after arbitrary well-typed simultaneous replacement of arguments. -/
theorem limit_comparison_computes {i d} (law : written.Law i d)
    (row : (CanonicalRows).Row (written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env Canonical)
    (entries : Signature.Code.Substitution sig (sig.head (written.equation law).op).inputs.scope scope)
    (read : ∀ slot, DemandTerm.Eval CanonicalRows env ((entries slot).lower C) ((CanonicalRows).input row slot)) :
    let eq := written.equation law
    let lifted := (limitComparisonRows written models seedCone typed full laws).row row
    DemandTerm.Eval models.limit (env.map Compare) ((eq.result.substitute entries).lower C)
      ((eq.lower C).observe (models.limit.output lifted)) := by
  let rows := limitComparisonRows written models seedCone typed full laws
  exact limit_law_substitute written models full laws law (rows.row row)
    (env.map Compare) entries (fun slot => (rows.input row slot).symm ▸ (read slot).map rows)

end SeedCone

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentLaws
