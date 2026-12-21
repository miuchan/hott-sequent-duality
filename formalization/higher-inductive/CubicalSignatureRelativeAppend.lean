import CubicalSignaturePositiveAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.Signature.Append.Additions

open LedgerIteration ConstructorCharts ScheduledTarget

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {old extra : Signature J} (new : Append.Additions extra old) (written : Presentation old)
  {X Y : Diagram.{m,m,m} J} (before : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (old.profile C) X)

namespace Relative

/-- The enlarged seed already contains every actual old operation row.
    The new constructors have yet to be assigned. -/
def seedRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((combined extra old).profile C) X where
  Row
    | ⟨.inl head, tag⟩ => before.Row ⟨head, tag⟩
    | ⟨.inr _, _⟩ => PEmpty
  input {op} row slot := by
    rcases op with ⟨head, tag⟩
    cases head with
    | inl head => exact before.input (op := ⟨head, tag⟩) row slot
    | inr _ => exact row.elim
  output {op} row := by
    rcases op with ⟨head, tag⟩
    cases head with
    | inl head => exact before.output (op := ⟨head, tag⟩) row
    | inr _ => exact row.elim

def seed : State ((combined extra old).profile C) where
  carrier := X
  live := { records := seedRows (extra := extra) before
            templates := (new.domainsOf written).templates C
            prior := ⟨fun _ _ => False⟩ }

variable {before}

/-- A strict interpretation of the old assigned rows supplies exactly
    the seed map needed for adjoining the new cells. -/
def liftSeed {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((combined extra old).profile C) Y}
    {map : DiagramMap X Y} (oldRows : DemandInterpretation.Map before (reduct extra target) map) :
    SoundStage (seed new written before) target where
  map := map
  rows := {
    row := by
      rintro ⟨head, tag⟩ row
      cases head with
      | inl head => exact oldRows.row (op := ⟨head, tag⟩) row
      | inr _ => exact row.elim
    input := by
      rintro ⟨head, tag⟩ row slot
      cases head with
      | inl head => exact oldRows.input (op := ⟨head, tag⟩) row slot
      | inr _ => exact row.elim
    output := by
      rintro ⟨head, tag⟩ row
      cases head with
      | inl head => exact oldRows.output (op := ⟨head, tag⟩) row
      | inr _ => exact row.elim }
  sound impossible := impossible.elim

end Relative

open Relative

local notation "Seed" => Relative.seed new written before
local notation "Presentation" => new.presentation written
local notation "Theory" => MultiSortedBoundaries.canonicalTheory (Signature.Presentation.lower C Presentation) Seed

/-- Free extension over the old model with its actual rows rather than
    over its underlying unstructured carrier. -/
noncomputable abbrev Free := (Theory).canonicalChain Seed |>.colimit

noncomputable abbrev records := (Theory).canonicalRecords Seed

noncomputable def unit : DiagramMap X (Free new written before) :=
  ((Theory).canonicalSeed Seed).map

noncomputable def unitRows :
    DemandInterpretation.Map before (reduct extra (records new written before)) (unit new written before) where
  row {op} row := ((Theory).canonicalSeed Seed).rows.row (op := original extra op) row
  input {op} row slot := ((Theory).canonicalSeed Seed).rows.input (op := original extra op) row slot
  output {op} row := ((Theory).canonicalSeed Seed).rows.output (op := original extra op) row

theorem free_full :
    FullTarget (records new written before) ((new.domainsOf written).templates C) :=
  (Theory).canonical_full Seed

theorem free_laws (typed : ConsequentLaws.Typed (C := C) Presentation) :
    (Presentation).RowsCompute (records new written before) :=
  (ConsequentLaws.rows_compute_iff _ _ (free_full new written before) typed).mpr
    ((Theory).canonical_guarded_model Seed)

theorem free_old_laws (typed : ConsequentLaws.Typed (C := C) Presentation) :
    written.RowsCompute (reduct extra (records new written before)) :=
  new.reduct_laws written _ (free_laws new written before typed)

/-- A strict old-model interpretation into the reduct of a full widened
    model extends uniquely through the actual widened unit. -/
theorem initial_over_old_rows (typed : ConsequentLaws.Typed (C := C) Presentation)
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((combined extra old).profile C) Y)
    (full : FullTarget target ((new.domainsOf written).templates C))
    (laws : (Presentation).RowsCompute target)
    (map : DiagramMap X Y) (oldRows : DemandInterpretation.Map before (reduct extra target) map) :
    ∃ extended : DiagramMap (Free new written before) Y,
      Nonempty (DemandInterpretation.Map (records new written before) target extended) ∧
      composeMap (unit new written before) extended = map ∧
      ∀ other, DemandInterpretation.Map (records new written before) target other →
        composeMap (unit new written before) other = map → other = extended :=
  (Theory).initial_over_seed Seed target full (Relative.liftSeed new written oldRows)
    ((ConsequentLaws.rows_compute_iff _ target full typed).mp laws)

/-- The written old calculation after a simultaneous typed replacement
    takes place on the image of the very same old constructor row. -/
theorem uses_old_row (functional : TargetEvaluation.Functional before)
    (computations : written.RowsCompute before) {i d} (law : written.Law i d)
    (row : before.Row (written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env X)
    (arguments : Code.Substitution old (old.head (written.equation law).op).inputs.scope scope)
    (evaluate : ∀ slot, DemandTerm.Eval before env ((arguments slot).lower C) (before.input row slot)) :
    let eq := written.equation law
    let grown := records new written before
    let lifted := (unitRows new written before).row row
    DemandTerm.Eval grown (env.map (unit new written before)) ((code extra (eq.result.substitute arguments)).lower C)
      ((eq.lower C).observe ((reduct extra grown).output lifted)) := by
  let eq := written.equation law
  let grown := records new written before
  let send := unitRows new written before
  have read := (Code.substitution_evaluates_iff before functional arguments eq.result evaluate
    ((eq.lower C).observe (before.output row))).mpr (computations law row)
  have moved := (read.map send)
  have agrees : (eq.lower C).observe ((reduct extra grown).output (send.row row)) =
      ((unit new written before).component i).apply ((eq.lower C).observe (before.output row)) :=
    (congrArg (eq.lower C).observe (send.output row)).trans ((eq.lower C).observe_map _ (before.output row))
  change DemandTerm.Eval grown (env.map (unit new written before))
    ((code extra (eq.result.substitute arguments)).lower C) ((eq.lower C).observe ((reduct extra grown).output (send.row row)))
  exact (code_lower extra _).symm ▸ (eval_iff extra grown _ _).mp (agrees.symm ▸ moved)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.Signature.Append.Additions
