import CubicalRecursiveCircleReanchoredNormalization

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Dimension Profile liftProfile pullCube signed)
open CCHMGeometry (Consistent consistentB consistentB_iff)
open SimpleFunctions (ChartImage)

private theorem coverBoth {target a b : Profile d} (first : Covers target a) (next : Covers target b) :
    Covers target (a ++ b) := by
  intro literal member
  rcases List.mem_append.mp member with left | right
  · exact first literal left
  · exact next literal right

private theorem coverSelf (scope : Profile d) : Covers scope scope := fun _ h => h

private theorem imageClose {scope target : Profile d} (covers : Covers target scope) (side : Bool) :
    ChartImage (CubeSub.close side) (liftProfile scope) target := by
  refine ⟨scope, ?_, covers⟩
  rw [← CubeSub.close_fromBasic, BoundSides.pullCube_basic, BoundSides.pull_close_liftProfile]
  exact List.mem_cons_self

/-- All written guards carry the ambient assumptions and remain live
    on that scope. Under a line, the written guard itself gives the next scope. -/
def LiveScoped (chart : Profile d) (value : Expr d) : Prop :=
  match value with
  | .atom _ => True
  | .hcomp cap rows =>
    LiveScoped chart cap ∧ ∀ row ∈ rows.entries, Covers row.1 chart ∧ Consistent (signed row.1) ∧
      LiveScoped (liftProfile row.1) row.2
termination_by value.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box ‹_›

private theorem keepRows (chart : Profile d) (rows : Rows d) : RawRowsSync chart rows rows :=
  match rows with
  | .empty => .empty
  | .cons face line tail => .cons face (.keep line) (keepRows chart tail)
termination_by structural rows

private theorem RawRowStep.parallel {chart : Profile d} {first next : Rows d}
    (step : RawRowStep chart first next) : RawRowsSync chart first next :=
  match step with
  | .line face step => .cons face (.contract step) (keepRows chart _)
  | .tail face step => .cons face (.keep _) step.parallel
termination_by structural step

theorem boxRawCases {chart : Profile d} {cap next : Expr d} {rows : Rows d}
    (move : RawSync chart (.hcomp cap rows) next) :
    (∃ row ∈ rows.entries, Covers chart row.1 ∧ next = row.2.endpoint true) ∨
    ∃ newCap newRows, RawSync chart cap newCap ∧ RawRowsSync chart rows newRows ∧ next = .hcomp newCap newRows := by
  cases move with
  | keep => exact .inr ⟨_, _, .keep _, keepRows _ _, rfl⟩
  | hcomp cap rows => exact .inr ⟨_, _, cap, rows, rfl⟩
  | contract step =>
    cases step with
    | full member visible => exact .inl ⟨_, member, visible, rfl⟩
    | cap move => exact .inr ⟨_, _, .contract move, keepRows _ _, rfl⟩
    | rows move => exact .inr ⟨_, _, .keep _, move.parallel, rfl⟩

private theorem RawRowsSync.map_guards {chart : Profile d} {left right : Rows d}
    (move : RawRowsSync chart left right) :
    left.entries.map Prod.fst = right.entries.map Prod.fst :=
  match move with
  | .empty => rfl
  | .cons guard _ tail => by simp only [Rows.entries, List.map_cons, tail.map_guards]
termination_by structural move

private theorem RawRowsSync.side_of_old {chart : Profile d} {left right : Rows d}
    (move : RawRowsSync chart left right) (row : Profile d × Expr (d+1)) (member : row ∈ left.entries) :
    ∃ next, (row.1, next) ∈ right.entries ∧ RawSync (liftProfile (chart ++ row.1)) row.2 next :=
  match move with
  | .empty => nomatch member
  | .cons guard line tail => by
    simp only [Rows.entries, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨_, List.mem_cons_self, line⟩
    · obtain ⟨next, belongs, step⟩ := tail.side_of_old row member
      exact ⟨next, List.mem_cons_of_mem _ belongs, step⟩
termination_by structural move

private theorem rowExtentFixed {chart : Profile d} {a b c out : Rows d}
    (left : a.entries.map Prod.fst = b.entries.map Prod.fst)
    (right : c.entries.map Prod.fst = out.entries.map Prod.fst) (ext : SameExtent chart a c) :
    SameExtent chart b out := by
  have guardEq (rows next : Rows d) (faces : rows.entries.map Prod.fst = next.entries.map Prod.fst)
      (p : Profile d) : hasGuard rows p ↔ hasGuard next p := by
    have same (profile : Profile d) :
        hasGuard rows profile ↔ ∃ face ∈ rows.entries.map Prod.fst, Covers profile face := by
      simp only [hasGuard, List.mem_map]
      constructor
      · rintro ⟨row, member, covered⟩
        exact ⟨row.1, ⟨row, member, rfl⟩, covered⟩
      · rintro ⟨face, ⟨row, member, rfl⟩, covered⟩
        exact ⟨row, member, covered⟩
    have both (profile : Profile d) :
        hasGuard next profile ↔ ∃ face ∈ next.entries.map Prod.fst, Covers profile face := by
      simp only [hasGuard, List.mem_map]
      constructor
      · rintro ⟨row, member, covered⟩
        exact ⟨row.1, ⟨row, member, rfl⟩, covered⟩
      · rintro ⟨face, ⟨row, member, rfl⟩, covered⟩
        exact ⟨row, member, covered⟩
    exact (same p).trans (faces.symm ▸ (both p).symm)
  exact (sameExtent_iff_profiles _ _ _).mpr (fun p valid onChart =>
    (guardEq _ _ left p).symm.trans (((sameExtent_iff_profiles _ _ _).mp ext p valid onChart).trans (guardEq _ _ right p)))

private theorem buildUpdatedRows {chart : Profile d} (rows : Rows d) (P : (Profile d × Expr (d+1)) → Prop)
    (update : ∀ row ∈ rows.entries, ∃ next, RawSync (liftProfile (chart ++ row.1)) row.2 next ∧ P (row.1, next)) :
    ∃ newRows, RawRowsSync chart rows newRows ∧ ∀ row ∈ newRows.entries, P row :=
  match rows with
  | .empty => ⟨.empty, .empty, fun _ member => nomatch member⟩
  | .cons face line rest => by
    obtain ⟨next, sync, property⟩ := update (face, line) List.mem_cons_self
    obtain ⟨tail, tailSync, tailProp⟩ := buildUpdatedRows rest P
      (fun row member => update row (List.mem_cons_of_mem _ member))
    refine ⟨.cons face next tail, .cons face sync tailSync, ?_⟩
    intro row member
    simp only [Rows.entries, List.mem_cons] at member
    rcases member with rfl | member
    · exact property
    · exact tailProp row member
termination_by structural rows

private theorem pullCube_identity (face : Profile d) : pullCube CubeSub.identity face = [face] := by
  unfold pullCube
  rw [Dimension.subst_identity]
  induction face with
  | nil => rfl
  | cons first tail ih =>
    rcases first with ⟨name, side⟩
    simp [BoundSides.profileDimension, Dimension.clauses, ih]

private theorem RawSync.refineChart {source target : Profile d} {left right : Expr d}
    (move : RawSync source left right) (refines : Covers target source) : RawSync target left right := by
  have image : ChartImage CubeSub.identity source target := by
    exact ⟨source, by rw [pullCube_identity]; exact List.mem_cons_self, refines⟩
  simpa only [Expr.reindex_identity] using move.reindex CubeSub.identity image

theorem RawSync.match_live {chart : Profile d} {left after right : Expr d}
    (move : RawSync chart left after) (same : SystemEq chart left right)
    (typedAfter : SystemTyped after) (typedRight : SystemTyped right) (scopeValid : LiveScoped chart right) :
    ∃ result, RawSync chart right result ∧ SystemTyped result ∧ SystemEq chart after result :=
  match same with
  | .empty invalid => ⟨right, .keep right, typedRight, .empty invalid⟩
  | .atom (left := a) (right := b) atoms => by
    cases move with
    | keep => exact ⟨_, .keep _, typedRight, .atom atoms⟩
    | contract move =>
      cases move with
      | atomic changed =>
        have bMoves : RawSync chart (.atom b) (.atom (b.observe chart)) := by
          by_cases stays : b.observe chart = b
          · rw [stays]; exact .keep _
          · exact .contract (.atomic stays)
        refine ⟨_, bMoves, systemTyped_atom _, .atom ?_⟩
        rw [atoms.observe_eq]
        exact .refl _
  | .hcomp (leftRows := oldRows) (rightRows := targetRows) (leftCap := oldCap) (rightCap := targetCap) caps extent cross => by
    by_cases valid : Consistent (signed chart)
    · rcases boxRawCases move with root | interior
      · obtain ⟨wall, member, active, rfl⟩ := root
        obtain ⟨targetWall, targetMember, targetActive⟩ :=
          ((sameExtent_iff_profiles _ _ _).mp extent chart valid (coverSelf _)).mp ⟨wall, member, active⟩
        have upperTyped := (((systemTyped_hcomp_iff targetCap targetRows).mp typedRight).1.2
          targetWall targetMember).1.2.2
        exact ⟨_, .contract (.full targetMember targetActive), upperTyped,
          (SystemEq.hcomp caps extent cross).cross_upper_of_active member targetMember active targetActive⟩
      · obtain ⟨movedCap, movedRows, capMove, rowMove, rfl⟩ := interior
        rw [LiveScoped.eq_def] at scopeValid
        obtain ⟨capScoped, rowsScoped⟩ := scopeValid
        obtain ⟨⟨movedCapTyped, movedSides⟩, movedOverlap⟩ := (systemTyped_hcomp_iff movedCap movedRows).mp typedAfter
        obtain ⟨⟨targetCapTyped, targetSides⟩, _⟩ := (systemTyped_hcomp_iff targetCap targetRows).mp typedRight
        obtain ⟨finalCap, capSync, finalCapTyped, capEqual⟩ :=
          capMove.match_live caps movedCapTyped targetCapTyped capScoped
        let matched (row : Profile d × Expr (d+1)) :=
          Covers row.1 chart ∧ SystemTyped row.2 ∧
          ∃ image ∈ movedRows.entries, Covers row.1 image.1 ∧ SystemEq (liftProfile row.1) image.2 row.2
        have plan (row : Profile d × Expr (d+1)) (member : row ∈ targetRows.entries) :
            ∃ next, RawSync (liftProfile (chart ++ row.1)) row.2 next ∧ matched (row.1, next) := by
          obtain ⟨ambient, rowValid, lineScoped⟩ := rowsScoped row member
          have joined := (coverBoth ambient (coverSelf row.1)).consistent rowValid
          obtain ⟨before, earlier, forced⟩ := extent.2 row member joined
          have rowCovers : Covers row.1 before.1 := (coverBoth ambient (coverSelf row.1)).trans forced
          obtain ⟨line, inMoved, lineMove⟩ := rowMove.side_of_old before earlier
          have scopeIncludes := coverBoth ambient rowCovers
          have lineEqual := (cross before earlier row member).refine (coverBoth scopeIncludes (coverSelf row.1)).lift
          obtain ⟨result, resultSync, resultTyped, resultEq⟩ :=
            (lineMove.refineChart scopeIncludes.lift).match_live lineEqual (movedSides (before.1, line) inMoved).1.1
              (targetSides row member).1.1 lineScoped
          exact ⟨result, resultSync.refineChart (BoundSides.covers_append_right _ _).lift,
            ambient, resultTyped, (before.1, line), inMoved, rowCovers, resultEq⟩
        obtain ⟨finalRows, finalSync, fields⟩ := buildUpdatedRows targetRows matched plan
        have finalTyped : SystemTyped (.hcomp finalCap finalRows) := by
          apply (systemTyped_hcomp_iff finalCap finalRows).mpr
          refine ⟨⟨finalCapTyped, ?_⟩, ?_⟩
          · intro row member
            obtain ⟨ambient, lineTyped, image, imageMember, cover, lineEq⟩ := fields row member
            exact ⟨⟨lineTyped, systemTyped_reindex _ lineTyped (CubeSub.close false),
              systemTyped_reindex _ lineTyped (CubeSub.close true)⟩,
                (capEqual.refine ambient).symm.trans (((movedSides image imageMember).2.refine cover).trans
                  (lineEq.reindex (CubeSub.close false) (imageClose (coverSelf _) false)))⟩
          · intro first firstIn second secondIn
            obtain ⟨_, _, firstImage, firstImageIn, firstCover, firstEq⟩ := fields first firstIn
            obtain ⟨_, _, secondImage, secondImageIn, secondCover, secondEq⟩ := fields second secondIn
            exact ((firstEq.refine (BoundSides.covers_append_left first.1 second.1).lift).symm.trans
              ((movedOverlap firstImage firstImageIn secondImage secondImageIn).refine
                (firstCover.append secondCover).lift)).trans
                  (secondEq.refine (BoundSides.covers_append_right first.1 second.1).lift)
        refine ⟨_, .hcomp capSync finalSync, finalTyped,
          .hcomp capEqual (rowExtentFixed rowMove.map_guards finalSync.map_guards extent) ?_⟩
        intro left afterMember right rightMember
        obtain ⟨_, _, image, imageMem, covered, lineEq⟩ := fields right rightMember
        exact ((movedOverlap left afterMember image imageMem).refine
          ((BoundSides.covers_append_right chart left.1).append covered).lift).trans
          (lineEq.refine (BoundSides.covers_append_right (chart ++ left.1) right.1).lift)
    · exact ⟨_, .keep _, typedRight, .empty valid⟩
termination_by left.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box earlier

private theorem anchorGuard_again (chart face : Profile d) :
    anchorGuard chart (anchorGuard chart face) = anchorGuard chart face := by
  simp [anchorGuard, List.filter_append, List.filter_filter, Bool.and_self]

mutual
  theorem Expr.anchorFixed_after_prune (term : Expr d) (chart pruning : Profile d) :
      (((term.anchorDeep chart).pruneDeep pruning).anchorDeep chart) =
        (term.anchorDeep chart).pruneDeep pruning :=
    match term with
    | .atom _ => rfl
    | .hcomp cap rows => by
      simp only [Expr.anchorDeep, Expr.pruneDeep, cap.anchorFixed_after_prune, rows.anchorFixed_after_prune]
  termination_by structural term

  theorem Rows.anchorFixed_after_prune (rows : Rows d) (chart pruning : Profile d) :
      (((rows.anchorDeep chart).pruneDeep pruning).anchorDeep chart) =
        (rows.anchorDeep chart).pruneDeep pruning :=
    match rows with
    | .empty => rfl
    | .cons face line rest => by
      let guard := anchorGuard chart face
      cases test : consistentB (signed (pruning ++ guard)) with
      | false =>
        simpa only [Rows.anchorDeep, Rows.pruneDeep, show consistentB (signed (pruning ++ anchorGuard chart face)) = false from test,
          Bool.false_eq_true, ite_false] using rest.anchorFixed_after_prune chart pruning
      | true =>
        simp only [Rows.anchorDeep, Rows.pruneDeep, show consistentB (signed (pruning ++ anchorGuard chart face)) = true from test,
          ite_true, anchorGuard_again, line.anchorFixed_after_prune, rest.anchorFixed_after_prune]
  termination_by structural rows
end

theorem liveScoped_after_anchor_prune (term : Expr d) (chart pruning : Profile d) :
    LiveScoped chart ((term.anchorDeep chart).pruneDeep pruning) :=
  match term with
  | .atom _ => by simp only [Expr.anchorDeep, Expr.pruneDeep, LiveScoped.eq_def]
  | .hcomp cap rows => by
    simp only [Expr.anchorDeep, Expr.pruneDeep]
    rw [LiveScoped.eq_def]
    refine ⟨liveScoped_after_anchor_prune cap chart pruning, ?_⟩
    intro row member
    obtain ⟨anchored, inAnchored, valid, rfl⟩ := (Rows.mem_pruneDeep_iff _ _ _).mp member
    obtain ⟨old, inOld, rfl⟩ := (Rows.mem_anchorDeep_iff _ _ _).mp inAnchored
    exact ⟨BoundSides.covers_append_left _ _, (BoundSides.covers_append_right pruning _).consistent valid,
      liveScoped_after_anchor_prune old.2 (liftProfile (anchorGuard chart old.1))
        (liftProfile (pruning ++ anchorGuard chart old.1))⟩
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box inOld

/-- An anchored target can match every allowed edit up to weak
    reduction and the extensional equality of the resulting systems.
    A target with deleted rows may first take its own prune step. -/
theorem ReanchoredStep.match_anchored {chart : Profile d} {first next other : Expr d}
    (move : ReanchoredStep chart first next) (same : SystemEq chart first other)
    (otherTyped : SystemTyped other) (anchored : other.anchorDeep chart = other) :
    ∃ result, ReanchoredPath chart other result ∧ SystemEq chart next result := by
  cases move with
  | edit edit =>
    cases edit with
    | prune firstTyped _ =>
      have pruned := firstTyped.pruneDeep_typed chart
      exact ⟨other, .refl other,
        (pruned.anchorDeep_equivalent chart).symm.trans ((firstTyped.pruneDeep_equivalent chart).symm.trans same)⟩
    | synchronous sourceMove =>
      let prepared := other.pruneDeep chart
      have preparedTyped := otherTyped.pruneDeep_typed chart
      have preparedAnchored : prepared.anchorDeep chart = prepared := by
        have eq := other.anchorFixed_after_prune chart chart
        rw [anchored] at eq
        exact eq
      have live : LiveScoped chart prepared := by
        have evidence := liveScoped_after_anchor_prune other chart chart
        rwa [anchored] at evidence
      have toPrepared : ReanchoredPath chart other prepared := by
        by_cases changed : other = prepared
        · exact changed ▸ .refl other
        · exact preparedAnchored ▸ .single (.edit (.prune otherTyped changed))
      obtain ⟨result, raw, resultTyped, eq⟩ :=
        sourceMove.1.1.match_live (same.trans (otherTyped.pruneDeep_equivalent chart)) sourceMove.2.2
          preparedTyped live
      have fromSource := (sourceMove.2.2.anchorDeep_equivalent chart).symm.trans eq
      by_cases changed : prepared = result
      · exact ⟨prepared, toPrepared, changed.symm ▸ fromSource⟩
      · exact ⟨result.anchorDeep chart, toPrepared.trans (.single (.edit (.synchronous
          ⟨⟨raw, changed⟩, preparedTyped, resultTyped⟩))),
          fromSource.trans (resultTyped.anchorDeep_equivalent chart)⟩

theorem reanchoredPath_match_anchored {chart : Profile d} {first next other : Expr d}
    (path : ReanchoredPath chart first next) (same : SystemEq chart first other)
    (otherTyped : SystemTyped other) (anchored : other.anchorDeep chart = other) :
    ∃ result, ReanchoredPath chart other result ∧ SystemEq chart next result := by
  induction path generalizing other with
  | refl => exact ⟨other, .refl other, same⟩
  | more step _ ih =>
    obtain ⟨middle, toMiddle, middleEq⟩ := step.match_anchored same otherTyped anchored
    obtain ⟨result, toResult, resultEq⟩ := ih middleEq
      (reanchoredPath_target_typed toMiddle otherTyped) (reanchoredPath_target_anchored toMiddle anchored)
    exact ⟨result, toMiddle.trans toResult, resultEq⟩

theorem reanchoredJoinAt_congr {chart : Profile d} {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right)
    (leftFixed : left.anchorDeep chart = left) (rightFixed : right.anchorDeep chart = right)
    (same : SystemEq chart left right) :
    ReanchoredJoinAt chart left ↔ ReanchoredJoinAt chart right := by
  have forward {a b : Expr d}
      (aTyped : SystemTyped a) (bTyped : SystemTyped b)
      (aFixed : a.anchorDeep chart = a) (bFixed : b.anchorDeep chart = b)
      (same : SystemEq chart a b) (joins : ReanchoredJoinAt chart a) :
      ReanchoredJoinAt chart b := by
    intro first next fromBFirst fromBNext
    obtain ⟨firstA, fromAFirst, firstEq⟩ := reanchoredPath_match_anchored fromBFirst same.symm aTyped aFixed
    obtain ⟨nextA, fromANext, nextEq⟩ := reanchoredPath_match_anchored fromBNext same.symm aTyped aFixed
    obtain ⟨joinedFirst, joinedNext, aFirst, aNext, equal⟩ := joins _ _ fromAFirst fromANext
    obtain ⟨commonFirst, bFirst, bFirstEq⟩ := reanchoredPath_match_anchored aFirst firstEq.symm
      (reanchoredPath_target_typed fromBFirst bTyped) (reanchoredPath_target_anchored fromBFirst bFixed)
    obtain ⟨commonNext, bNext, bNextEq⟩ := reanchoredPath_match_anchored aNext nextEq.symm
      (reanchoredPath_target_typed fromBNext bTyped) (reanchoredPath_target_anchored fromBNext bFixed)
    exact ⟨commonFirst, commonNext, bFirst, bNext, bFirstEq.symm.trans (equal.trans bNextEq)⟩
  exact ⟨forward leftTyped rightTyped leftFixed rightFixed same,
    forward rightTyped leftTyped rightFixed leftFixed same.symm⟩

theorem checkReanchoredJoin_congr {chart : Profile d} {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right)
    (same : SystemEq chart left right) :
    checkReanchoredJoin chart left = checkReanchoredJoin chart right := by
  apply Bool.eq_iff_iff.mpr
  rw [checkReanchoredJoin_iff, checkReanchoredJoin_iff]
  have preparedEq := (leftTyped.anchorDeep_equivalent chart).symm.trans
    (same.trans (rightTyped.anchorDeep_equivalent chart))
  have iffJoin := reanchoredJoinAt_congr (leftTyped.anchorDeep_typed chart) (rightTyped.anchorDeep_typed chart)
    (left.anchorDeep_idempotent chart) (right.anchorDeep_idempotent chart) preparedEq
  exact ⟨fun first => ⟨rightTyped, iffJoin.mp first.2⟩, fun second => ⟨leftTyped, iffJoin.mpr second.2⟩⟩

private theorem rawHeadToReanchored {chart : Profile d} {first next : Expr d}
    (raw : RawContextStep chart first next) (firstTyped : SystemTyped first) (nextTyped : SystemTyped next) :
    ReanchoredStep chart first (next.anchorDeep chart) :=
  .edit (.synchronous ⟨⟨.contract raw, fun equal =>
    Nat.ne_of_lt raw.decreases (congrArg Expr.contextWeight equal).symm⟩, firstTyped, nextTyped⟩)

private theorem rawMatched_after_anchor {chart : Profile d} {left right : Expr d}
    (move : RawSync chart left right) (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    ∃ result, ReanchoredPath chart (left.anchorDeep chart) result ∧ SystemEq chart (right.anchorDeep chart) result := by
  by_cases equal : left = right
  · subst right
    exact ⟨left.anchorDeep chart, .refl _, systemEq_refl _ _ (leftTyped.anchorDeep_typed chart)⟩
  · have step : ReanchoredStep chart left (right.anchorDeep chart) :=
      .edit (.synchronous ⟨⟨move, equal⟩, leftTyped, rightTyped⟩)
    exact step.match_anchored (leftTyped.anchorDeep_equivalent chart) (leftTyped.anchorDeep_typed chart)
      (left.anchorDeep_idempotent chart)

/-- A prune competing with any actual edit admits a join modulo SystemEq. -/
theorem reanchored_prune_peak {chart : Profile d} {source next : Expr d}
    (typed : SystemTyped source) (other : ReanchoredStep chart source next) :
    ∃ result, ReanchoredPath chart ((source.pruneDeep chart).anchorDeep chart) result ∧ SystemEq chart next result := by
  have pruned := typed.pruneDeep_typed chart
  exact other.match_anchored ((typed.pruneDeep_equivalent chart).trans (pruned.anchorDeep_equivalent chart))
    (pruned.anchorDeep_typed chart) (Expr.anchorDeep_idempotent _ chart)

/-- A full-side contraction competes with a synchronized interior edit
    by transporting the chosen line's edit to its upper endpoint. -/
theorem reanchored_full_peak {chart : Profile d} {cap : Expr d} {rows : Rows d}
    {wall : Profile d × Expr (d+1)} {next : Expr d}
    (typed : SystemTyped (.hcomp cap rows)) (member : wall ∈ rows.entries) (active : Covers chart wall.1)
    (other : ReanchoredStep chart (.hcomp cap rows) next) :
    ∃ firstResult nextResult, ReanchoredPath chart ((wall.2.endpoint true).anchorDeep chart) firstResult ∧
      ReanchoredPath chart next nextResult ∧ SystemEq chart firstResult nextResult := by
  have firstTyped := (((systemTyped_hcomp_iff cap rows).mp typed).1.2 wall member).1.2.2
  cases other with
  | edit step =>
    cases step with
    | prune _ _ =>
      have head : RawContextStep chart (.hcomp cap rows) (wall.2.endpoint true) := .full member active
      obtain ⟨result, reduces, comparison⟩ :=
        reanchored_prune_peak typed (rawHeadToReanchored head typed firstTyped)
      exact ⟨_, result, .refl _, reduces, comparison⟩
    | synchronous edited =>
      rcases boxRawCases edited.1.1 with root | interior
      · obtain ⟨target, targetIn, targetActive, equal⟩ := root
        have before := (systemEq_refl chart _ typed).cross_upper_of_active member targetIn active targetActive
        have nextTyped := edited.2.2
        rw [equal] at nextTyped ⊢
        exact ⟨_, _, .refl _, .refl _,
          (firstTyped.anchorDeep_equivalent chart).symm.trans
            (before.trans (nextTyped.anchorDeep_equivalent chart))⟩
      · obtain ⟨nextCap, nextRows, _, rowsMoved, equal⟩ := interior
        have boxTyped := edited.2.2
        rw [equal] at boxTyped ⊢
        obtain ⟨nextLine, nextMember, lineMove⟩ := rowsMoved.side_of_old wall member
        have upperTyped := (((systemTyped_hcomp_iff nextCap nextRows).mp boxTyped).1.2
          (wall.1, nextLine) nextMember).1.2.2
        have closed := lineMove.reindex (CubeSub.close true) (imageClose (coverBoth (coverSelf _) active) true)
        obtain ⟨firstResult, firstPath, firstEq⟩ := rawMatched_after_anchor closed firstTyped upperTyped
        have move : RawContextStep chart (.hcomp nextCap nextRows) (nextLine.endpoint true) := .full nextMember active
        have projected := rawHeadToReanchored move boxTyped upperTyped
        obtain ⟨nextResult, nextPath, nextEq⟩ := projected.match_anchored (boxTyped.anchorDeep_equivalent chart)
          (boxTyped.anchorDeep_typed chart) (Expr.anchorDeep_idempotent _ chart)
        exact ⟨firstResult, nextResult, firstPath, nextPath, firstEq.symm.trans nextEq⟩

/-- Both descendant paths may finish at different, extensionally equal
    guarded presentations. -/
def ReanchoredJoin (chart : Profile d) (left right : Expr d) : Prop :=
  ∃ leftResult rightResult, ReanchoredPath chart left leftResult ∧ ReanchoredPath chart right rightResult ∧
    SystemEq chart leftResult rightResult

theorem ReanchoredJoin.symm {chart : Profile d} {left right : Expr d}
    (join : ReanchoredJoin chart left right) : ReanchoredJoin chart right left := by
  obtain ⟨first, next, pathsFirst, pathsNext, equal⟩ := join
  exact ⟨next, first, pathsNext, pathsFirst, equal.symm⟩

def ReanchoredLocalAt (chart : Profile d) (term : Expr d) : Prop :=
  ∀ left right, ReanchoredStep chart term left → ReanchoredStep chart term right → ReanchoredJoin chart left right

private theorem pathWeight_le {chart : Profile d} {first next : Expr d}
    (path : ReanchoredPath chart first next) : next.contextWeight ≤ first.contextWeight := by
  induction path with
  | refl => exact Nat.le_refl _
  | more move _ ih => exact Nat.le_trans ih (Nat.le_of_lt move.decreases)

private theorem reanchoredPath_cases {chart : Profile d} {first next : Expr d}
    (path : ReanchoredPath chart first next) :
    first = next ∨ ∃ between, ReanchoredStep chart first between ∧ ReanchoredPath chart between next := by
  cases path with
  | refl => exact .inl rfl
  | more move rest => exact .inr ⟨_, move, rest⟩

/-- Newman induction for the actual syntax, using weak simulation to
    transport joins across extensional equality. It needs local joins
    only at terms reachable from the chosen anchored input. -/
theorem reanchoredJoinAt_of_local {chart : Profile d} {source : Expr d}
    (typed : SystemTyped source) (fixed : source.anchorDeep chart = source)
    (localPeaks : ∀ term, ReanchoredPath chart source term → ReanchoredLocalAt chart term) :
    ReanchoredJoinAt chart source := by
  have byWeight (size : Nat) :
      ∀ term : Expr d, term.contextWeight = size → SystemTyped term → term.anchorDeep chart = term →
        (∀ current, ReanchoredPath chart term current → ReanchoredLocalAt chart current) →
        ReanchoredJoinAt chart term := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro term counted termTyped termFixed peaks left right leftPath rightPath
      rcases reanchoredPath_cases leftPath with rfl | ⟨first, moveFirst, fromFirst⟩
      · exact ⟨right, right, rightPath, .refl right,
          systemEq_refl chart _ (reanchoredPath_target_typed rightPath termTyped)⟩
      rcases reanchoredPath_cases rightPath with rfl | ⟨next, moveNext, fromNext⟩
      · exact ⟨left, left, .refl left, leftPath, systemEq_refl chart _ (reanchoredPath_target_typed leftPath termTyped)⟩
      obtain ⟨joinFirst, joinNext, firstToJoin, nextToJoin, joinEq⟩ :=
        peaks term (.refl term) first next moveFirst moveNext
      have child (child : Expr d) (path : ReanchoredPath chart term child) (less : child.contextWeight < term.contextWeight) :=
        smaller child.contextWeight (counted ▸ less) child rfl
          (reanchoredPath_target_typed path termTyped) (reanchoredPath_target_anchored path termFixed)
          (fun current future => peaks current (path.trans future))
      have firstJoins := child first (.single moveFirst) moveFirst.decreases
      have nextJoins := child next (.single moveNext) moveNext.decreases
      obtain ⟨leftBranch, firstBranch, leftTail, firstTail, leftEq⟩ := firstJoins left joinFirst fromFirst firstToJoin
      obtain ⟨rightBranch, nextBranch, rightTail, nextTail, rightEq⟩ := nextJoins right joinNext fromNext nextToJoin
      have toJoinFirst : ReanchoredPath chart term joinFirst := (SimpleFunctions.ReductionPath.single moveFirst).trans firstToJoin
      have firstJoinTyped := reanchoredPath_target_typed toJoinFirst termTyped
      have firstJoinFixed := reanchoredPath_target_anchored toJoinFirst termFixed
      obtain ⟨carried, toCarried, carriedEq⟩ := reanchoredPath_match_anchored nextTail joinEq.symm
        firstJoinTyped firstJoinFixed
      have centreJoins := child joinFirst toJoinFirst (Nat.lt_of_le_of_lt (pathWeight_le firstToJoin) moveFirst.decreases)
      obtain ⟨centreFirst, centreNext, toCentreFirst, toCentreNext, centreEq⟩ :=
        centreJoins firstBranch carried firstTail toCarried
      obtain ⟨leftResult, finishLeft, leftResultEq⟩ := reanchoredPath_match_anchored toCentreFirst leftEq.symm
        (reanchoredPath_target_typed (leftPath.trans leftTail) termTyped)
        (reanchoredPath_target_anchored (leftPath.trans leftTail) termFixed)
      obtain ⟨rightResult, finishRight, rightResultEq⟩ := reanchoredPath_match_anchored toCentreNext
        (carriedEq.symm.trans rightEq.symm)
        (reanchoredPath_target_typed (rightPath.trans rightTail) termTyped)
        (reanchoredPath_target_anchored (rightPath.trans rightTail) termFixed)
      exact ⟨leftResult, rightResult, leftTail.trans finishLeft, rightTail.trans finishRight,
        leftResultEq.symm.trans (centreEq.trans rightResultEq)⟩
  exact byWeight source.contextWeight source rfl typed fixed localPeaks

/-- This is a nontrivial synchronized change below a composition root.
    The constructor records the actual global before/after typing. -/
inductive ReanchoredInteriorStep (chart : Profile d) : Expr d → Expr d → Prop
  | box {cap nextCap : Expr d} {rows nextRows : Rows d}
      (caps : RawSync chart cap nextCap) (sides : RawRowsSync chart rows nextRows)
      (changed : Expr.hcomp cap rows ≠ .hcomp nextCap nextRows)
      (typed : SystemTyped (.hcomp cap rows)) (nextTyped : SystemTyped (.hcomp nextCap nextRows)) :
      ReanchoredInteriorStep chart (.hcomp cap rows) ((nextCap.hcomp nextRows).anchorDeep chart)

private inductive StepForm (chart : Profile d) : Expr d → Expr d → Prop
  | prune {term : Expr d} (typed : SystemTyped term) :
      StepForm chart term ((term.pruneDeep chart).anchorDeep chart)
  | atom (value : CircleAtom d) : StepForm chart (.atom value) ((Expr.atom (value.observe chart)).anchorDeep chart)
  | full {cap : Expr d} {rows : Rows d} {wall : Profile d × Expr (d+1)}
      (typed : SystemTyped (.hcomp cap rows)) (member : wall ∈ rows.entries) (active : Covers chart wall.1) :
      StepForm chart (.hcomp cap rows) ((wall.2.endpoint true).anchorDeep chart)
  | interior : ReanchoredInteriorStep chart first next → StepForm chart first next

private theorem stepForm {chart : Profile d} {first next : Expr d} (move : ReanchoredStep chart first next) :
    StepForm chart first next := by
  cases move with
  | edit edit =>
    cases edit with
    | prune typed _ => exact .prune typed
    | synchronous edited =>
      rcases edited with ⟨⟨raw, changed⟩, typed, nextTyped⟩
      cases first with
      | atom value =>
        cases raw with
        | keep => exact (changed rfl).elim
        | contract step =>
          cases step with
          | atomic _ => exact .atom value
      | hcomp cap rows =>
        rcases boxRawCases raw with ⟨wall, member, active, rfl⟩ | ⟨nextCap, nextRows, caps, sides, rfl⟩
        · exact .full typed member active
        · exact .interior (.box caps sides changed typed nextTyped)

private theorem atomStep_result {chart : Profile d} {value : CircleAtom d} {next : Expr d}
    (move : ReanchoredStep chart (.atom value) next) :
    next = (Expr.atom (value.observe chart)).anchorDeep chart := by
  cases move with
  | edit step =>
    cases step with
    | prune _ changed => exact (changed rfl).elim
    | synchronous edited =>
      rcases edited with ⟨⟨raw, changed⟩, _, _⟩
      cases raw with
      | keep => exact (changed rfl).elim
      | contract step =>
        cases step with | atomic _ => rfl

/-- The remaining local hypothesis concerns only two genuine
    synchronized changes below the same composition root. -/
theorem reanchoredLocalAt_of_interior {chart : Profile d} {source : Expr d}
    (interior : ∀ left right, ReanchoredInteriorStep chart source left →
      ReanchoredInteriorStep chart source right → ReanchoredJoin chart left right) :
    ReanchoredLocalAt chart source := by
  intro left right first next
  cases stepForm first with
  | prune typed =>
    obtain ⟨result, path, equal⟩ := reanchored_prune_peak typed next
    exact ⟨result, right, path, .refl right, equal.symm⟩
  | atom value =>
    have eq := atomStep_result next
    have reflexive := systemEq_refl chart _ first.typed.2
    exact ⟨_, _, .refl _, .refl _, eq.symm ▸ reflexive⟩
  | full typed member active => exact reanchored_full_peak typed member active next
  | interior inFirst =>
    cases stepForm next with
    | prune typed =>
      obtain ⟨result, path, equal⟩ := reanchored_prune_peak typed first
      exact ⟨left, result, .refl left, path, equal⟩
    | atom value => cases inFirst
    | full typed member active => exact (show ReanchoredJoin chart _ _ from reanchored_full_peak typed member active first).symm
    | interior inNext => exact interior left right inFirst inNext

theorem reanchoredJoinAt_of_interior {chart : Profile d} {source : Expr d}
    (typed : SystemTyped source) (anchored : source.anchorDeep chart = source)
    (interior : ∀ term, ReanchoredPath chart source term → ∀ left right,
      ReanchoredInteriorStep chart term left → ReanchoredInteriorStep chart term right → ReanchoredJoin chart left right) :
    ReanchoredJoinAt chart source :=
  reanchoredJoinAt_of_local typed anchored (fun term path => reanchoredLocalAt_of_interior (interior term path))

end NatCubical.DependentVectors.RecursiveCircle
