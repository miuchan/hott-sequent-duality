import CubicalFreeCircleInterpretation
import CubicalRecursiveCircleScopedReflection

namespace NatCubical.Glue.Sections.FreeCircleInterpretation

open BoundSides (CubeSub Profile profileDimension liftProfile)
open NatCubical.DependentVectors.RecursiveCircle
  (Expr Rows SystemTyped SystemEquation ContextualEquation ContextualRowsEquation
    TypedEditPath typedEditPath_equation checkScopedContextualEq checkScopedContextualEq_iff)
open ScheduledCircleSystems (WholeRow TableNode pullOutcome systemExtent systemExtent_iff systemExtent_pull)
open SimpleFunctions (ChartImage)
open ScheduledCircleMotive (Outcome)

universe u
variable {circle motive : Presheaf.{u}} {over : Map motive circle}

theorem rows_same_guards {chart : Profile d} {first next : Rows d}
    (equation : ContextualRowsEquation chart first next) :
    first.entries.map Prod.fst = next.entries.map Prod.fst :=
  match equation with
  | .empty => rfl
  | .cons face _ tail => congrArg (List.cons face) (rows_same_guards tail)

namespace Model

variable (model : Model over)

noncomputable abbrev writtenTable (rows : Rows d) : List (WholeRow motive d) :=
  interpretedRows (fun term => model.eliminate term) rows

private theorem table_coverage {first next : Rows d}
    (same : first.entries.map Prod.fst = next.entries.map Prod.fst) (sub : CubeSub d e) :
    (systemExtent (model.writtenTable first)).holds sub ↔ (systemExtent (model.writtenTable next)).holds sub := by
  have coverage (rows : Rows d) :
      (systemExtent (model.writtenTable rows)).holds sub ↔
        ∃ guard ∈ rows.entries.map Prod.fst, (Extent.formula (profileDimension guard)).holds sub := by
    rw [systemExtent_iff]
    constructor
    · rintro ⟨row, found, active⟩
      obtain ⟨original, listed, rfl⟩ := List.mem_map.mp found
      exact ⟨original.1, List.mem_map.mpr ⟨original, listed, rfl⟩, active⟩
    · rintro ⟨guard, found, active⟩
      obtain ⟨row, listed, rfl⟩ := List.mem_map.mp found
      exact ⟨⟨profileDimension row.1, (model.eliminate row.2).value⟩,
        List.mem_map.mpr ⟨row, listed, rfl⟩, active⟩
  rw [coverage, coverage, same]

/-- Compare two recursively evaluated boxes on one chart. Matching
lines may use any row with the same active face, by overlap in the next box. -/
private theorem compare_contextual_boxes {firstCap nextCap : Expr d} {firstRows nextRows : Rows d}
    (firstTyped : SystemTyped (.hcomp firstCap firstRows)) (nextTyped : SystemTyped (.hcomp nextCap nextRows))
    (sub : CubeSub d e)
    (capEq : motive.restrict (model.eliminate firstCap).value sub =
      motive.restrict (model.eliminate nextCap).value sub)
    (guards : firstRows.entries.map Prod.fst = nextRows.entries.map Prod.fst)
    (matched : ∀ {f} (probe : CubeSub e f) (row : Profile d × Expr (d+1)), row ∈ firstRows.entries →
      (Extent.formula (profileDimension row.1)).holds (sub.thenDo probe) →
      ∃ other ∈ nextRows.entries, row.1 = other.1 ∧
        motive.restrict (model.eliminate row.2).value (sub.thenDo probe).lift =
          motive.restrict (model.eliminate other.2).value (sub.thenDo probe).lift) :
    motive.restrict (model.eliminate (.hcomp firstCap firstRows)).value sub =
      motive.restrict (model.eliminate (.hcomp nextCap nextRows)).value sub := by
  obtain ⟨first, oldValue⟩ := model.recursor.hcomp firstCap firstRows firstTyped
  obtain ⟨next, newValue⟩ := model.recursor.hcomp nextCap nextRows nextTyped
  change model.eliminate (.hcomp firstCap firstRows) = _ at oldValue
  change model.eliminate (.hcomp nextCap nextRows) = _ at newValue
  rw [oldValue, newValue, (node first).outcome_natural, (node next).outcome_natural]
  apply model.nodes_eq ((node first).pull sub) ((node next).pull sub) capEq
  · rw [← systemExtent_pull, ← systemExtent_pull]
    apply Extent.ext_holds
    intro f probe
    exact model.table_coverage guards (sub.thenDo probe)
  · intro f probe firstRow firstListed nextRow nextListed firstLive nextLive
    obtain ⟨left, leftListed, rfl⟩ := List.mem_map.mp firstListed
    obtain ⟨right, rightListed, rfl⟩ := List.mem_map.mp nextListed
    obtain ⟨a, seen, rfl⟩ := List.mem_map.mp leftListed
    obtain ⟨b, registered, rfl⟩ := List.mem_map.mp rightListed
    have oldActive : (Extent.formula (profileDimension a.1)).holds (sub.thenDo probe) := by
      change (Extent.formula ((profileDimension a.1).subst sub)).holds probe at firstLive
      rwa [← Extent.formula_pull] at firstLive
    have newActive : (Extent.formula (profileDimension b.1)).holds (sub.thenDo probe) := by
      change (Extent.formula ((profileDimension b.1).subst sub)).holds probe at nextLive
      rwa [← Extent.formula_pull] at nextLive
    obtain ⟨paired, existsHere, sameGuard, lineEq⟩ := matched probe a seen oldActive
    have pairedActive : (Extent.formula (profileDimension paired.1)).holds (sub.thenDo probe) :=
      sameGuard ▸ oldActive
    have overlap := next.overlap
      ⟨profileDimension paired.1, (model.eliminate paired.2).value⟩
      (List.mem_map.mpr ⟨paired, existsHere, rfl⟩)
      ⟨profileDimension b.1, (model.eliminate b.2).value⟩
      (List.mem_map.mpr ⟨b, registered, rfl⟩) (sub.thenDo probe) pairedActive newActive
    change motive.restrict (motive.restrict (model.eliminate a.2).value sub.lift) probe.lift =
      motive.restrict (motive.restrict (model.eliminate b.2).value sub.lift) probe.lift
    rw [motive.compose, motive.compose, CubeSub.lift_compose]
    exact lineEq.trans overlap

mutual

/-- Every checked contextual equation has an equality of actual
motive values on every signed cube forcing its context. -/
theorem contextualEquation_sound : ∀ {d e : Nat} {chart : Profile d} {first next : Expr d},
    ContextualEquation chart first next → (probe : CubeSub d e) → ChartImage probe chart [] →
    motive.restrict (model.eliminate first).value probe = motive.restrict (model.eliminate next).value probe
  | _, _, _, _, _, .root equation, probe, active => model.systemEquation_sound equation probe active
  | _, _, _, _, _, .symm equation, probe, active => (contextualEquation_sound equation probe active).symm
  | _, _, _, _, _, .trans first next, probe, active =>
    (contextualEquation_sound first probe active).trans (contextualEquation_sound next probe active)
  | _, _, _, _, _, .hcomp firstTyped nextTyped cap sides, probe, active =>
    model.compare_contextual_boxes firstTyped nextTyped probe
      (contextualEquation_sound cap probe active) (rows_same_guards sides)
      (fun deeper row listed rowActive =>
        contextualRows_matches sides (probe.thenDo deeper)
          (forcing_compose active deeper) row listed rowActive)

private theorem contextualRows_matches : ∀ {d e : Nat} {chart : Profile d} {first next : Rows d},
    ContextualRowsEquation chart first next → (probe : CubeSub d e) → ChartImage probe chart [] →
    (row : Profile d × Expr (d+1)) → row ∈ first.entries → (Extent.formula (profileDimension row.1)).holds probe →
    ∃ other ∈ next.entries, row.1 = other.1 ∧
      motive.restrict (model.eliminate row.2).value probe.lift =
        motive.restrict (model.eliminate other.2).value probe.lift
  | _, _, _, _, _, .empty, _, _, _, listed, _ => by cases listed
  | _, _, _, _, _, .cons face line tail, probe, active, row, listed, rowActive => by
    change row ∈ _ :: _ at listed
    rcases List.mem_cons.mp listed with head | later
    · subst row
      exact ⟨_, List.mem_cons_self, rfl, contextualEquation_sound line probe.lift
        (forcing_image_lift (forces_append active ((force_iff face probe).mp rowActive)))⟩
    · obtain ⟨other, found, guard, same⟩ := contextualRows_matches tail probe active row later rowActive
      exact ⟨other, List.mem_cons_of_mem _ found, guard, same⟩

end

theorem checked_conversion_sound {first next : Expr d} {chart : Profile d}
    (a : SystemTyped first) (b : SystemTyped next)
    (accept : checkScopedContextualEq chart first next = true)
    (probe : CubeSub d e) (active : ChartImage probe chart []) :
    motive.restrict (model.eliminate first).value probe = motive.restrict (model.eliminate next).value probe :=
  model.contextualEquation_sound ((checkScopedContextualEq_iff a b).mp accept) probe active

theorem typed_reduction_sound {first next : Expr d} {chart : Profile d} {mode}
    (path : TypedEditPath mode chart first next) (typed : SystemTyped first)
    (probe : CubeSub d e) (active : ChartImage probe chart []) :
    motive.restrict (model.eliminate first).value probe = motive.restrict (model.eliminate next).value probe :=
  model.contextualEquation_sound (typedEditPath_equation path typed) probe active

end Model

end NatCubical.Glue.Sections.FreeCircleInterpretation
