import CubicalRecursiveCircleHereditarySoundness

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile liftProfile signed)
open SimpleFunctions (ChartImage)
open CCHMGeometry (consistentB consistentB_iff)

private theorem coversBoth {scope a b : Profile d} (first : Covers scope a) (next : Covers scope b) :
    Covers scope (a ++ b) := by
  intro literal member
  exact (List.mem_append.mp member).elim (first literal) (next literal)

private theorem rightComparisonChart (chart first next : Profile d) :
    Covers ((chart ++ first) ++ next) (chart ++ next) :=
  coversBoth ((BoundSides.covers_append_left (chart ++ first) next).trans
    (BoundSides.covers_append_left chart first)) (BoundSides.covers_append_right (chart ++ first) next)

/-- A subsystem of actual rows with the same extent retains all
    hereditary certificates and represents the same relative box. -/
theorem HereditaryTyped.subsystem {chart : Profile d} {cap : Expr d} {rows kept : Rows d}
    (old : HereditaryTyped chart (.hcomp cap rows))
    (retained : ∀ row ∈ kept.entries, row ∈ rows.entries) (extent : SameExtent chart rows kept) :
    HereditaryTyped chart (.hcomp cap kept) ∧ HereditaryEquation chart (.hcomp cap rows) (.hcomp cap kept) := by
  cases old with
  | hcomp capTyped lines lower overlap =>
    let old := HereditaryTyped.hcomp capTyped lines lower overlap
    let new := HereditaryTyped.hcomp capTyped (fun row member => lines row (retained row member))
      (fun row member => lower row (retained row member))
      (fun l inLeft r inRight => overlap l (retained l inLeft) r (retained r inRight))
    exact ⟨new, .extensional old new (.reflexive capTyped) extent
      (fun left member right inRight => overlap left member right (retained right inRight))⟩

private def checkJoinOnChart (chart : Profile d) (left right : Expr d) : Bool :=
  !consistentB (signed chart) || checkHereditaryJoin chart left right

private theorem checkJoinOnChart_sound {chart : Profile d} {left right : Expr d}
    (first : HereditaryTyped chart left) (next : HereditaryTyped chart right)
    (accepts : checkJoinOnChart chart left right = true) : HereditaryEquation chart left right := by
  unfold checkJoinOnChart at accepts
  rw [Bool.or_eq_true] at accepts
  rcases accepts with inconsistent | joins
  · exact .empty (fun valid => by rw [(consistentB_iff _).mpr valid] at inconsistent; contradiction) first next
  · obtain ⟨_, leftPath, rightPath⟩ := (checkHereditaryJoin_iff chart left right).mp joins
    exact (hereditaryPath_certificate leftPath first).2.trans (hereditaryPath_certificate rightPath next).2.symm

/-- Compare same-extent relative boxes by reducing both actual side
    lines at their common scope, where additional walls can become full. -/
def checkHereditarySystems (chart : Profile d) (leftCap rightCap : Expr d) (leftRows rightRows : Rows d) : Bool :=
  (checkJoinOnChart chart leftCap rightCap && checkSameExtent chart leftRows rightRows) &&
    leftRows.entries.all (fun before => rightRows.entries.all (fun after =>
      checkJoinOnChart (liftProfile ((chart ++ before.1) ++ after.1)) before.2 after.2))

theorem checkHereditarySystems_sound {chart : Profile d} {leftCap rightCap : Expr d} {leftRows rightRows : Rows d}
    (left : HereditaryTyped chart (.hcomp leftCap leftRows))
    (right : HereditaryTyped chart (.hcomp rightCap rightRows))
    (accepts : checkHereditarySystems chart leftCap rightCap leftRows rightRows = true) :
    HereditaryEquation chart (.hcomp leftCap leftRows) (.hcomp rightCap rightRows) := by
  simp only [checkHereditarySystems, Bool.and_eq_true, checkSameExtent_iff, List.all_eq_true] at accepts
  obtain ⟨⟨cap, extent⟩, overlaps⟩ := accepts
  have capCheck : HereditaryEquation chart leftCap rightCap := by
    cases left with
    | hcomp leftCapTyped _ _ _ =>
      cases right with
      | hcomp rightCapTyped _ _ _ => exact checkJoinOnChart_sound leftCapTyped rightCapTyped cap
  refine .extensional left right capCheck extent ?_
  intro one oneMember two twoMember
  cases left with
  | hcomp _ lines _ _ =>
    cases right with
    | hcomp _ more _ _ =>
      exact checkJoinOnChart_sound
        ((lines one oneMember).refine (BoundSides.covers_append_left (chart ++ one.1) two.1).lift)
        ((more two twoMember).refine (rightComparisonChart chart one.1 two.1).lift)
        (overlaps _ oneMember _ twoMember)

private theorem checkJoinOnChart_reindex {source : Profile d} {target : Profile e}
    {first next : Expr d} (accepts : checkJoinOnChart source first next = true)
    (sub : CubeSub d e) (forced : ChartImage sub source target) :
    checkJoinOnChart target (first.reindex sub) (next.reindex sub) = true := by
  unfold checkJoinOnChart at accepts ⊢
  rw [Bool.or_eq_true] at accepts ⊢
  rcases accepts with impossible | joins
  · left
    have invalid : ¬ CCHMGeometry.Consistent (signed source) := by
      intro valid
      rw [(consistentB_iff _).mpr valid] at impossible
      contradiction
    have stillInvalid := BoundSides.pullCube_inconsistent sub invalid forced
    cases test : consistentB (signed target) with
    | false => rfl
    | true => exact (stillInvalid ((consistentB_iff _).mp test)).elim
  · right
    obtain ⟨value, fromFirst, fromNext⟩ := (checkHereditaryJoin_iff source first next).mp joins
    exact (checkHereditaryJoin_iff _ _ _).mpr
      ⟨value.reindex sub, hereditaryPath_reindex fromFirst sub forced, hereditaryPath_reindex fromNext sub forced⟩

/-- The sufficient computational comparison is stable under all
    signed substitutions, including substitutions that replicate rows. -/
theorem checkHereditarySystems_reindex {source : Profile d} {target : Profile e}
    {leftCap rightCap : Expr d} {leftRows rightRows : Rows d}
    (accepts : checkHereditarySystems source leftCap rightCap leftRows rightRows = true)
    (sub : CubeSub d e) (forced : ChartImage sub source target) :
    checkHereditarySystems target (leftCap.reindex sub) (rightCap.reindex sub)
      (leftRows.reindex sub) (rightRows.reindex sub) = true := by
  simp only [checkHereditarySystems, Bool.and_eq_true, checkSameExtent_iff, List.all_eq_true] at accepts ⊢
  refine ⟨⟨checkJoinOnChart_reindex accepts.1.1 sub forced, accepts.1.2.reindex sub forced⟩, ?_⟩
  intro left leftMember right rightMember
  obtain ⟨a, belongsA, guardA, hitA, rfl⟩ := Rows.reindex_origin leftMember
  obtain ⟨b, belongsB, guardB, hitB, rfl⟩ := Rows.reindex_origin rightMember
  have scope := BoundSides.pullCube_append_coverage sub
    (BoundSides.pullCube_append_coverage sub forced hitA) hitB
  exact checkJoinOnChart_reindex (accepts.2 a belongsA b belongsB) sub.lift
    (BoundSides.pullCube_lift_coverage sub scope)

private theorem checkJoinOnChart_strict {chart : Profile d} {left right : Expr d}
    (first : SystemTyped left) (next : SystemTyped right) (accepts : checkJoinOnChart chart left right = true) :
    ContextualEquation chart left right := by
  unfold checkJoinOnChart at accepts
  rw [Bool.or_eq_true] at accepts
  rcases accepts with impossible | joins
  · exact .root (.extensional first next (.empty (fun valid => by
      rw [(consistentB_iff _).mpr valid] at impossible
      contradiction)))
  · exact checkHereditaryJoin_strict first next joins

private theorem orderedOverlaps_strict (chart : Profile d) (left right : Rows d)
    (guards : left.entries.map Prod.fst = right.entries.map Prod.fst)
    (leftTyped : ∀ row ∈ left.entries, SystemTyped row.2)
    (rightTyped : ∀ row ∈ right.entries, SystemTyped row.2)
    (overlaps : ∀ a ∈ left.entries, ∀ b ∈ right.entries,
      checkJoinOnChart (liftProfile ((chart ++ a.1) ++ b.1)) a.2 b.2 = true) :
    ContextualRowsEquation chart left right :=
  match left, right with
  | .empty, .empty => .empty
  | .cons _ _ _, .empty => by simp [Rows.entries] at guards
  | .empty, .cons _ _ _ => by simp [Rows.entries] at guards
  | .cons fa la tailA, .cons fb lb tailB => by
    have both : fa = fb ∧ tailA.entries.map Prod.fst = tailB.entries.map Prod.fst := List.cons.inj guards
    rcases both with ⟨rfl, rest⟩
    have before := leftTyped (fa, la) List.mem_cons_self
    have after := rightTyped (fa, lb) List.mem_cons_self
    have check := overlaps (fa, la) List.mem_cons_self (fa, lb) List.mem_cons_self
    refine .cons fa ((checkJoinOnChart_strict before after check).refineChart ?_) ?_
    · exact (coversBoth (fun _ known => known) (BoundSides.covers_append_right chart fa)).lift
    · exact orderedOverlaps_strict chart tailA tailB rest
        (fun row member => leftTyped row (List.mem_cons_of_mem _ member))
        (fun row member => rightTyped row (List.mem_cons_of_mem _ member))
        (fun a inA b inB => overlaps a (List.mem_cons_of_mem _ inA) b (List.mem_cons_of_mem _ inB))
termination_by structural left

/-- With the same ordered guard presentation, acceptance by the
    overlap checker also reflects into the original strict equation
    when both input boxes are strictly typed. -/
theorem checkHereditarySystems_strict {chart : Profile d} {leftCap rightCap : Expr d} {leftRows rightRows : Rows d}
    (left : SystemTyped (.hcomp leftCap leftRows))
    (right : SystemTyped (.hcomp rightCap rightRows))
    (guards : leftRows.entries.map Prod.fst = rightRows.entries.map Prod.fst)
    (accepts : checkHereditarySystems chart leftCap rightCap leftRows rightRows = true) :
    ContextualEquation chart (.hcomp leftCap leftRows) (.hcomp rightCap rightRows) := by
  simp only [checkHereditarySystems, Bool.and_eq_true, List.all_eq_true] at accepts
  let old := (systemTyped_hcomp_iff leftCap leftRows).mp left
  let new := (systemTyped_hcomp_iff rightCap rightRows).mp right
  exact .hcomp left right (checkJoinOnChart_strict old.1.1 new.1.1 accepts.1.1)
    (orderedOverlaps_strict _ _ _ guards
      (fun row member => (old.1.2 row member).1.1) (fun row member => (new.1.2 row member).1.1) accepts.2)

end NatCubical.DependentVectors.RecursiveCircle
