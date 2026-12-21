import CubicalRecursiveCircleScopedNormalComparison

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Dimension Profile liftProfile pullCube signed)
open SimpleFunctions (ChartImage)
open CCHMGeometry (Consistent)

private theorem coversUnion {scope first next : Profile d} (a : Covers scope first) (b : Covers scope next) :
    Covers scope (first ++ next) := by
  intro literal belongs
  exact (List.mem_append.mp belongs).elim (a literal) (b literal)

private theorem image_covered {source : Profile d} {target scope : Profile e} {sub : CubeSub d e}
    (image : ChartImage sub source target) (covered : Covers scope target) :
    ChartImage sub source scope := by
  obtain ⟨pulled, belongs, shows⟩ := image
  exact ⟨pulled, belongs, covered.trans shows⟩

private theorem close_lifted_chart (profile : Profile d) (sub : CubeSub d e) (side : Bool) :
    pullCube (sub.lift.thenDo (CubeSub.close side)) (liftProfile profile) = pullCube sub profile := by
  unfold pullCube
  rw [BoundSides.profileDimension_liftProfile, Dimension.subst_compose]
  have outside : CubeSub.weaken.thenDo (sub.lift.thenDo (CubeSub.close side)) = sub := by
    rw [CubeSub.lift_close]
    rfl
  rw [outside]

private theorem image_of_active_end {source : Profile d} {target : Profile e} {sub : CubeSub d e}
    (image : ChartImage sub source target) (side : Bool) :
    ChartImage (sub.lift.thenDo (CubeSub.close side)) (liftProfile source) target := by
  rw [ChartImage, close_lifted_chart]
  exact image

private theorem rowKept (rows : Rows d) (sub : CubeSub d e)
    (row : Profile d × Expr (d+1)) (member : row ∈ rows.entries)
    (face : Profile e) (hit : face ∈ pullCube sub row.1) :
    (face, row.2.reindex sub.lift) ∈ (rows.reindex sub).entries := by
  rw [Rows.reindexed_entries]
  exact List.mem_flatMap.mpr ⟨row, member, List.mem_map.mpr ⟨face, hit, rfl⟩⟩

/-- Equality of observations after each actual name substitution and
    each compatible choice of target chart. -/
def ScopedCodeEq (chart : Profile d) (left right : Expr d) : Prop :=
  ∀ {e : Nat} (sub : CubeSub d e) {scope : Profile e}, ChartImage sub chart scope →
    scopedCircleCode scope (left.reindex sub) = scopedCircleCode scope (right.reindex sub)

namespace ScopedCodeEq

theorem symm {chart : Profile d} {left right : Expr d} (same : ScopedCodeEq chart left right) :
    ScopedCodeEq chart right left :=
  fun {_} sub {_} forced => (same sub forced).symm

theorem trans {chart : Profile d} {left middle right : Expr d}
    (one : ScopedCodeEq chart left middle) (two : ScopedCodeEq chart middle right) :
    ScopedCodeEq chart left right :=
  fun {_} sub {_} forced => (one sub forced).trans (two sub forced)

end ScopedCodeEq

private def ScopedRowMatch (chart : Profile d) (first next : Rows d) : Prop :=
  ∀ row ∈ first.entries, ∃ mate,
    (row.1, mate) ∈ next.entries ∧ ScopedCodeEq (liftProfile (chart ++ row.1)) row.2 mate

private theorem matchingRows_active {chart : Profile d} {first next : Rows d} {scope : Profile e}
    (matchRows : ScopedRowMatch chart first next) (sub : CubeSub d e)
    (active : hasGuard (first.reindex sub) scope) : hasGuard (next.reindex sub) scope := by
  obtain ⟨row, found, visible⟩ := active
  obtain ⟨old, belongs, guard, hit, rfl⟩ := Rows.reindex_origin found
  obtain ⟨mate, mateMember, _⟩ := matchRows old belongs
  exact ⟨(guard, mate.reindex sub.lift), rowKept next sub (old.1, mate) mateMember guard hit, visible⟩

/-- Active cases use the actual upper restriction of the matched row,
    and dormant cases compare its observation at every refining
    coordinate of the finite table. -/
private theorem scopedCode_box {chart : Profile d} {first next : Expr d} {firstRows nextRows : Rows d}
    (firstTyped : SystemTyped (.hcomp first firstRows)) (nextTyped : SystemTyped (.hcomp next nextRows))
    (caps : ScopedCodeEq chart first next) (rows : ScopedRowMatch chart firstRows nextRows)
    (back : ScopedRowMatch chart nextRows firstRows) :
    ScopedCodeEq chart (.hcomp first firstRows) (.hcomp next nextRows) := by
  intro e sub scope image
  let a := first.reindex sub
  let b := next.reindex sub
  let aRows := firstRows.reindex sub
  let bRows := nextRows.reindex sub
  have aTyped : SystemTyped (.hcomp a aRows) := systemTyped_reindex _ firstTyped sub
  have bTyped : SystemTyped (.hcomp b bRows) := systemTyped_reindex _ nextTyped sub
  change scopedCircleCode scope (.hcomp a aRows) = scopedCircleCode scope (.hcomp b bRows)
  by_cases valid : Consistent (signed scope)
  · by_cases enabled : hasGuard aRows scope
    · obtain ⟨row, member, active⟩ := enabled
      obtain ⟨origin, belongs, guard, hit, rfl⟩ := Rows.reindex_origin member
      obtain ⟨mate, mateMember, agree⟩ := rows origin belongs
      let newRow := (guard, mate.reindex sub.lift)
      have inOther : newRow ∈ bRows.entries := rowKept nextRows sub (origin.1, mate) mateMember guard hit
      rw [scopedCircleCode_full aTyped member active, scopedCircleCode_full bTyped inOther active]
      change scopedCircleCode scope ((origin.2.reindex sub.lift).endpoint true) =
        scopedCircleCode scope ((mate.reindex sub.lift).endpoint true)
      rw [Expr.endpoint_reindex_comp, Expr.endpoint_reindex_comp]
      exact agree (sub.lift.thenDo (CubeSub.close true))
        (image_of_active_end (image_covered (BoundSides.pullCube_append_coverage sub image hit)
          (coversUnion (fun _ known => known) active)) true)
    · have otherDormant : ¬ hasGuard bRows scope := fun there => enabled (matchingRows_active back sub there)
      rw [scopedCircleCode_dormant valid aTyped enabled, scopedCircleCode_dormant valid bTyped otherDormant,
        caps sub image]
      apply congrArg (ScopedCircleCode.box (scopedCircleCode scope b))
      unfold scopedSideTable
      apply congrArg (fun values : Profile e → Option ScopedCircleCode => (partialProfiles e).map values)
      funext bounds
      let coordinate := scope ++ bounds
      change scopedSideCode coordinate aRows = scopedSideCode coordinate bRows
      by_cases live : Consistent (signed coordinate)
      · by_cases atSide : hasGuard aRows coordinate
        · obtain ⟨row, member, active⟩ := atSide
          obtain ⟨origin, belongs, guard, hit, rfl⟩ := Rows.reindex_origin member
          obtain ⟨mate, mateMember, agree⟩ := rows origin belongs
          let newRow := (guard, mate.reindex sub.lift)
          have inOther : newRow ∈ bRows.entries := rowKept nextRows sub (origin.1, mate) mateMember guard hit
          rw [scopedSideCode_of_active live aTyped _ member active, scopedSideCode_of_active live bTyped _ inOther active]
          apply congrArg some
          exact agree sub.lift (BoundSides.pullCube_lift_coverage sub
            (image_covered (BoundSides.pullCube_append_coverage sub image hit)
              (coversUnion (BoundSides.covers_append_left scope bounds) active)))
        · have otherNone : ¬ hasGuard bRows coordinate := fun found => atSide (matchingRows_active back sub found)
          exact (scopedSideCode_of_dormant atSide).trans (scopedSideCode_of_dormant otherNone).symm
      · exact (scopedSideCode_of_inconsistent live).trans (scopedSideCode_of_inconsistent live).symm
  · exact (scopedCircleCode_inconsistent valid _).trans (scopedCircleCode_inconsistent valid _).symm

private theorem scopedRowMatch_cons {chart face : Profile d} {leftLine rightLine : Expr (d+1)} {leftRows rightRows : Rows d}
    (line : ScopedCodeEq (liftProfile (chart ++ face)) leftLine rightLine)
    (tail : ScopedRowMatch chart leftRows rightRows) :
    ScopedRowMatch chart (.cons face leftLine leftRows) (.cons face rightLine rightRows) := by
  intro row member
  simp only [Rows.entries, List.mem_cons] at member
  rcases member with rfl | old
  · exact ⟨rightLine, List.mem_cons_self, line⟩
  · obtain ⟨other, member, compatible⟩ := tail row old
    exact ⟨other, List.mem_cons_of_mem _ member, compatible⟩

private theorem systemEquation_scopedCodeEq {chart : Profile d} {left right : Expr d}
    (equation : SystemEquation chart left right) : ScopedCodeEq chart left right := by
  intro e sub scope forced
  exact equation.scopedCircleCode_reindex sub forced

mutual
  /-- Every original contextual equation preserves the finite code on
      every actual substitution and its compatible target charts. -/
  theorem ContextualEquation.scopedCodeEq {chart : Profile d} {left right : Expr d}
      (equation : ContextualEquation chart left right) : ScopedCodeEq chart left right :=
    match equation with
    | .root root => systemEquation_scopedCodeEq root
    | .hcomp first next caps rows =>
      have alignment := rows.scopedRowMatches
      scopedCode_box first next caps.scopedCodeEq alignment.1 alignment.2
    | .symm previous => ScopedCodeEq.symm (@ContextualEquation.scopedCodeEq _ _ _ _ previous)
    | .trans first next => ScopedCodeEq.trans (@ContextualEquation.scopedCodeEq _ _ _ _ first)
      (@ContextualEquation.scopedCodeEq _ _ _ _ next)
  termination_by structural equation

  private theorem ContextualRowsEquation.scopedRowMatches {chart : Profile d} {left right : Rows d}
      (equation : ContextualRowsEquation chart left right) :
      ScopedRowMatch chart left right ∧ ScopedRowMatch chart right left :=
    match equation with
    | .empty => by
      constructor <;> intro row impossible <;> cases impossible
    | .cons face line rest =>
      have lineEq : ScopedCodeEq (liftProfile (chart ++ face)) _ _ :=
        @ContextualEquation.scopedCodeEq _ _ _ _ line
      have tail := rest.scopedRowMatches
      ⟨scopedRowMatch_cons lineEq tail.1, scopedRowMatch_cons (ScopedCodeEq.symm lineEq) tail.2⟩
  termination_by structural equation
end

theorem ContextualEquation.scopedCircleCode_reindex {chart : Profile d} {scope : Profile e} {left right : Expr d}
    (equation : ContextualEquation chart left right) (sub : CubeSub d e) (forced : ChartImage sub chart scope) :
    scopedCircleCode scope (left.reindex sub) = scopedCircleCode scope (right.reindex sub) :=
  equation.scopedCodeEq sub forced

theorem ContextualEquation.scopedCircleCode_eq {chart : Profile d} {left right : Expr d}
    (equation : ContextualEquation chart left right) :
    scopedCircleCode chart left = scopedCircleCode chart right := by
  simpa only [Expr.reindex_identity] using equation.scopedCircleCode_reindex CubeSub.identity
    (imageIdentity (source := chart) (target := chart) (fun _ known => known))

/-- Arbitrary directed descendants of two contextually equal original
    expressions have the same observables at every actual restriction. -/
theorem ContextualEquation.scoped_descendants_reindex {chart : Profile d} {scope : Profile e}
    {first next left right : Expr d} (same : ContextualEquation chart first next)
    (leftPath : HereditaryPath chart first left) (rightPath : HereditaryPath chart next right)
    (sub : CubeSub d e) (forced : ChartImage sub chart scope) :
    scopedCircleCode scope (left.reindex sub) = scopedCircleCode scope (right.reindex sub) := by
  obtain ⟨leftTyped, rightTyped⟩ := same.typed
  have leftCode := scopedCircleCode_of_strict_traces_reindex leftTyped leftTyped
    (systemEq_refl chart first leftTyped) leftPath.toRawSync (.refl _) sub forced
  have rightCode := scopedCircleCode_of_strict_traces_reindex rightTyped rightTyped
    (systemEq_refl chart next rightTyped) (.refl _) rightPath.toRawSync sub forced
  exact leftCode.trans ((same.scopedCircleCode_reindex sub forced).trans rightCode)

end NatCubical.DependentVectors.RecursiveCircle
