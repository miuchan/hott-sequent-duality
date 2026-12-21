import NatBoundUniform

namespace NatCubical.BoundSides

open CCHMGeometry

private def uniformRows (side : System v d) : System v d :=
  (pruneInconsistentSide side).mapLines evaluateUniform

private theorem uniformRows_member {side : System v d} {row : Profile d × Expr v (d+1)}
    (member : row ∈ side.entries) (valid : Consistent (signed row.1)) :
    (row.1, prepareUniform row.2) ∈ (uniformRows side).entries := by
  rw [uniformRows, System.map_entries]
  exact List.mem_map.mpr ⟨_, pruneSide_member member valid, rfl⟩

private theorem uniformRows_origin {side : System v d} {row : Profile d × Expr v (d+1)}
    (member : row ∈ (uniformRows side).entries) :
    ∃ old ∈ side.entries, (old.1, prepareUniform old.2) = row := by
  rw [uniformRows, System.map_entries] at member
  obtain ⟨middle, middleMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨old, oldMember, rfl⟩ := pruneSide_member_origin middleMember
  exact ⟨old, oldMember, rfl⟩

private theorem UniformOverlaps.selfRows {scope : Profile d} {side : System v d}
    (stable : StableOverlaps side) : StableRows scope side side := by
  intro row member _
  refine ⟨⟨row.1, row.2, member, fun _ literal => List.mem_append_right _ literal⟩, ?_⟩
  have cover : Covers (scope ++ row.1) (row.1 ++ row.1) := by
    intro _ literal
    rcases List.mem_append.mp literal with first | second
    · exact List.mem_append_right _ first
    · exact List.mem_append_right _ second
  exact (stable row member row member).restrict cover.lift

private theorem StableComparison.applyPred_value {scope : Profile d} {left right : Expr v d}
    (same : StableComparison scope left right) :
    StableComparison scope (applyPred left) (applyPred right) := by
  refine .compare ?_
  intro chart refines valid a b av bv
  obtain ⟨_, seenLeft, rfl⟩ := av.beforePred
  obtain ⟨_, seenRight, rfl⟩ := bv.beforePred
  exact same.pred.views refines valid (.pred seenLeft) (.pred seenRight)

private def UniformWitness (term : Expr v d) : Prop :=
  StableComparison [] (prepareUniform term) (prepareUniform term) ∧
    match term with
    | .box _ side => StableOverlaps (uniformRows side)
    | _ => True

private theorem prepareUniform_box {scope : Profile d}
    {leftCap rightCap : Expr v d} {left right : System v d}
    (leftTyped : Typed (.box leftCap left)) (rightTyped : Typed (.box rightCap right))
    (caps : StableComparison scope (prepareUniform leftCap) (prepareUniform rightCap))
    (forward : StableRows scope (uniformRows left) (uniformRows right))
    (backward : StableRows scope (uniformRows right) (uniformRows left))
    (overlaps : StableOverlaps (uniformRows right)) :
    StableComparison scope (prepareUniform (.box leftCap left)) (prepareUniform (.box rightCap right)) :=
  StableComparison.uniform_box (pruneInconsistent_sound [] leftTyped).typed.right
    (pruneInconsistent_sound [] rightTyped).typed.right
    (live_prune (.box leftCap left)) (live_prune (.box rightCap right)) caps forward backward overlaps

private theorem stableRows_after_prune {scope : Profile d} {left right : System v d}
    (matchRows : ∀ row ∈ left.entries, Consistent (signed (scope ++ row.1)) →
      ∃ other : CoveredRow right (scope ++ row.1),
        StableComparison (liftProfile (scope ++ row.1))
          (prepareUniform row.2) (prepareUniform other.line)) :
    StableRows scope (uniformRows left) (uniformRows right) := by
  intro row member valid
  obtain ⟨old, inOld, rfl⟩ := uniformRows_origin member
  obtain ⟨other, same⟩ := matchRows old inOld valid
  exact ⟨⟨other.face, prepareUniform other.line,
    uniformRows_member other.member (other.covers.consistent valid), other.covers⟩, same⟩

private theorem pruneSide_mapSucc (side : System v d) :
    pruneInconsistentSide (side.mapLines Expr.succ) =
      (pruneInconsistentSide side).mapLines Expr.succ := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ side => pruneInconsistentSide (side.mapLines Expr.succ) =
      (pruneInconsistentSide side).mapLines Expr.succ)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) rfl ?_ side
  intro _ face line rest _ ih
  cases h : consistentB (signed face) <;>
    simp only [System.mapLines, pruneInconsistentSide, h, Bool.false_eq_true, ite_true, ite_false, pruneInconsistent, ih]

private theorem prepareUniform_zeroBox (side : System v d)
    (zeros : ∀ row ∈ side.entries, row.2 = .zero) :
    prepareUniform (.box .zero side) = .zero := by
  have allZero : (uniformRows side).allZero = true := by
    apply (System.allZero_iff _).mpr
    intro row member
    obtain ⟨old, oldMember, rfl⟩ := uniformRows_origin member
    change prepareUniform old.2 = .zero
    rw [zeros old oldMember]
    rfl
  change dispatch .zero (evaluateUniformSide (pruneInconsistentSide side)) = .zero
  rw [evaluateUniformSide_map]
  change dispatch .zero (uniformRows side) = .zero
  rw [dispatch.eq_def, allZero]
  rfl

/-- Every source equation compares after uniformly preparing both sides. -/
theorem Eqn.stable_prepareUniform {scope : Profile d} {left right : Expr v d}
    (eq : Eqn scope left right) :
    StableComparison scope (prepareUniform left) (prepareUniform right) := by
  refine Eqn.rec (motive_1 := fun {_} term _ => UniformWitness term)
    (motive_2 := fun {_} chart a b _ => StableComparison chart (prepareUniform a) (prepareUniform b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ eq
  · intro _
    exact ⟨.zero [], trivial⟩
  · intro _ name
    exact ⟨.var [] name, trivial⟩
  · intro _ _ _ child
    exact ⟨child.1.succ, trivial⟩
  · intro _ _ _ child
    exact ⟨child.1.applyPred_value, trivial⟩
  · intro _ cap side capTyped lines lowerTyped upperTyped lower overlap
      capIH linesIH lowerTypedIH upperTypedIH lowerIH overlapIH
    have overlaps : StableOverlaps (uniformRows side) := by
      intro l inL r inR
      obtain ⟨oldL, oldInL, rfl⟩ := uniformRows_origin inL
      obtain ⟨oldR, oldInR, rfl⟩ := uniformRows_origin inR
      exact overlapIH oldL oldInL oldR oldInR
    let typed : Typed (.box cap side) := .box capTyped lines lowerTyped upperTyped lower overlap
    exact ⟨prepareUniform_box typed typed capIH.1 (UniformOverlaps.selfRows overlaps) (UniformOverlaps.selfRows overlaps) overlaps, overlaps⟩
  · intro _ _ _ _ ih
    exact ih.1.restrict (covers_empty _)
  · intro _ _ _ _ _ ih
    exact ih.symm
  · intro _ _ _ _ _ _ _ first second
    exact first.trans second
  · intro _ _ _ _ _ covered _ ih
    exact ih.restrict covered
  · intro _ _ _ _ invalid _ _ _ _
    exact .inconsistent invalid
  · intro _ _ _ _ _ ih
    exact ih.succ
  · intro _ _ _ _ _ ih
    exact ih.applyPred_value
  · intro _ _
    exact .zero _
  · intro _ _ _ _ ih
    exact ih.1.restrict (covers_empty _)
  · intro _ _ _ _ _ leftTyped rightTyped _ _ rightIH caps
    have overlaps := rightIH.2
    exact prepareUniform_box leftTyped rightTyped caps (UniformOverlaps.selfRows overlaps) (UniformOverlaps.selfRows overlaps) overlaps
  · intro _ cap side branch chart typed member active ih
    by_cases valid : Consistent (signed chart)
    · have kept := pruneSide_member member (active.consistent valid)
      have result := StableComparison.uniform_full
        (pruneInconsistent_sound [] typed).typed.right (live_prune (.box cap side))
        (row := (branch.1, pruneInconsistent branch.2)) kept active ih.2
      change StableComparison chart (prepareUniform (.box cap side)) (evaluateUniform (BoundSides.closeAt true (pruneInconsistent branch.2))) at result
      simpa only [prepareUniform, pruneInconsistent_closeAt] using result
    · exact .inconsistent valid
  · intro _ side chart _ lines _
    rw [prepareUniform_zeroBox side lines]
    exact .zero chart
  · intro _ cap side chart _ _ _ ih
    have same := ih.1.succ.restrict (covers_empty chart)
    change StableComparison chart
      (evaluateUniform (.box (.succ (pruneInconsistent cap)) (pruneInconsistentSide (side.mapLines Expr.succ))))
      (.succ (evaluateUniform (.box (pruneInconsistent cap) (pruneInconsistentSide side))))
    rw [pruneSide_mapSucc, evaluateUniform_successorBox]
    exact same
  · intro _ _ profile a b restricted sub source hit _ _ ih _ _
    exact StableComparison.prepareUniform_substitution source.typed.1 source.typed.2 ih sub hit
  · intro _ _ _ _ _ _ leftTyped rightTyped _ forward backward _ _ _ rightIH caps leftEq rightEq
    refine prepareUniform_box leftTyped rightTyped caps (stableRows_after_prune ?_)
      (stableRows_after_prune ?_) rightIH.2
    · intro row member visible
      exact ⟨forward row member visible, leftEq row member visible⟩
    · intro row member visible
      exact ⟨backward row member visible, (rightEq row member visible).symm⟩

private theorem prepareUniform_fixed {term : Expr v d} (ready : ObservationReady term) (live : Live term) :
    prepareUniform term = term := by
  rw [prepareUniform, pruneInconsistent_eq_of_live live, ready.uniform_fixed]

/-- The existing Boolean checker accepts every source judgmental equation. -/
theorem checkEqn_complete {chart : Profile d} {left right : Expr v d}
    (eq : Eqn chart left right) : checkEqn chart left right = true := by
  have leftSource := chartPreparedValue_sound chart eq.typed.1
  have rightSource := chartPreparedValue_sound chart eq.typed.2
  have prepared := (leftSource.symm.trans (eq.trans rightSource)).stable_prepareUniform
  rw [prepareUniform_fixed (chartPreparedValue_ready chart eq.typed.1) (chartPreparedValue_live chart left),
    prepareUniform_fixed (chartPreparedValue_ready chart eq.typed.2) (chartPreparedValue_live chart right)] at prepared
  exact checkEqn_of_stableComparison chart prepared

/-- Conversion is decided in arbitrary finite term and dimension contexts. -/
theorem checkEqn_iff (chart : Profile d) {left right : Expr v d}
    (leftTyped : Typed left) (rightTyped : Typed right) :
    checkEqn chart left right = true ↔ Eqn chart left right :=
  ⟨checkEqn_sound chart leftTyped rightTyped, checkEqn_complete⟩

/-- The raw typing test is exact, including every lower edge and open overlap. -/
theorem checkTyped_iff (term : Expr v d) : checkTyped term = true ↔ Typed term :=
  ⟨checkTyped_sound, checkTyped_of_completeEqn checkEqn_complete⟩

/-- Checking both inputs and their conversion decides the raw equality judgment. -/
theorem checkEqn_raw_iff (chart : Profile d) (left right : Expr v d) :
    (checkTyped left && checkTyped right && checkEqn chart left right) = true ↔
      Eqn chart left right := by
  rw [Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨leftTyped, rightTyped⟩, compared⟩
    exact checkEqn_sound chart ((checkTyped_iff left).mp leftTyped)
      ((checkTyped_iff right).mp rightTyped) compared
  · intro eq
    exact ⟨⟨(checkTyped_iff left).mpr eq.typed.1, (checkTyped_iff right).mpr eq.typed.2⟩,
      checkEqn_complete eq⟩

end NatCubical.BoundSides
