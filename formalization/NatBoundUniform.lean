import NatBoundOpen

namespace NatCubical.BoundSides

open CCHMGeometry

mutual
  /-- Normalize the cap and every open line before the Nat dispatch.
      Full neutral faces are left for chart observation. -/
  def evaluateUniform : Expr v d → Expr v d
    | .zero => .zero
    | .var name => .var name
    | .succ child => .succ (evaluateUniform child)
    | .pred child => applyPred (evaluateUniform child)
    | .box cap side => dispatch (evaluateUniform cap) (evaluateUniformSide side)

  def evaluateUniformSide : System v d → System v d
    | .empty => .empty
    | .cons face line rest => .cons face (evaluateUniform line) (evaluateUniformSide rest)
end

theorem evaluateUniformSide_map (side : System v d) :
    evaluateUniformSide side = side.mapLines evaluateUniform := by
  exact System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ side => evaluateUniformSide side = side.mapLines evaluateUniform)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (by intro; rfl)
    (by
      intro _ face line tail _ ih
      simp only [evaluateUniformSide, System.mapLines, ih])
    side

/-- Uniform evaluation uses the same typed source equations as eager
    evaluation, leaving its full-face steps to the observer. -/
theorem evaluateUniform_sound (term : Expr v d) (typed : Typed term) (profile : Profile d) :
    Eqn profile term (evaluateUniform term) := by
  exact Expr.rec
    (motive_1 := fun d term => Typed term → ∀ profile : Profile d, Eqn profile term (evaluateUniform term))
    (motive_2 := fun d side => ∀ branch ∈ side.entries, Typed branch.2 →
      ∀ profile : Profile (d+1), Eqn profile branch.2 (evaluateUniform branch.2))
    (by intro _ typed _; exact .refl typed)
    (by intro _ _ typed _; exact .refl typed)
    (by
      intro _ _ ih typed profile
      exact .succ (ih typed.unSucc profile))
    (by
      intro _ term ih typed profile
      cases typed with
      | pred typed =>
        have computed := ih typed profile
        exact (Eqn.pred computed).trans (applyPred_sound profile computed.typed.right))
    (by
      intro _ cap side capIH sideIH typed profile
      have capEq := capIH typed.cap []
      have moved := typed.replaceCap capEq
      have sides (branch : Profile _ × Expr v (_+1)) (member : branch ∈ side.entries) :
          Eqn (liftProfile branch.1) branch.2 (evaluateUniform branch.2) := by
        have lineTyped : Typed branch.2 := by
          cases typed with
          | box _ lines _ _ _ _ => exact lines branch member
        exact sideIH branch member lineTyped (liftProfile branch.1)
      have ready := moved.replaceLines evaluateUniform sides
      change Eqn profile (.box cap side) (dispatch (evaluateUniform cap) (evaluateUniformSide side))
      rw [evaluateUniformSide_map]
      exact (Eqn.boxCap typed moved (capEq.restrict (covers_empty profile))).trans
        ((Eqn.mapLines evaluateUniform moved ready sides).trans (dispatch_sound _ _ ready profile)))
    (by intro _ _ member; cases member)
    (by
      intro _ face line rest lineIH restIH branch member typed chart
      rcases List.mem_cons.mp member with rfl | inRest
      · exact lineIH typed chart
      · exact restIH branch inRest typed chart)
    term typed profile

theorem readNat_evaluateUniform (term : Expr v d) (typed : Typed term) (env : Fin v → Nat) :
    readNat env (evaluateUniform term) = readNat env term :=
  ((evaluateUniform_sound term typed []).readNat (by simp [Consistent, signed]) env).symm

/-- A fixed active row is a valid alternative to the box itself if its
    open overlaps already carry stable comparisons. -/
theorem StableComparison.activeLine {scope : Profile d} {cap : Expr v d}
    {side : System v d} {row : Profile d × Expr v (d+1)}
    (member : row ∈ side.entries) (covered : Covers scope row.1)
    (overlaps : ∀ other ∈ side.entries, ∀ next ∈ side.entries,
      StableComparison (liftProfile (other.1 ++ next.1)) other.2 next.2) :
    StableComparison scope (.box cap side) (BoundSides.closeAt true row.2) := by
  refine .compare ?_
  intro chart stronger consistent _ _ fromBox fromRow
  have visible := stronger.trans covered
  cases fromBox with
  | dormant absent =>
    have active := (selectedLine_active_iff _ _).mpr ⟨row, member, visible⟩
    rw [absent] at active
    cases active
  | @active branch _ _ _ selected selectedCovered further =>
    have intersection : Covers chart (branch.1 ++ row.1) := by
      intro literal inOverlap
      rcases List.mem_append.mp inOverlap with inLeft | inRight
      · exact selectedCovered literal inLeft
      · exact visible literal inRight
    have agrees := (overlaps _ selected row member).restrict intersection.lift
    exact (agrees.closeAt true).views (fun _ h => h) consistent further fromRow

theorem StableComparison.succ_cancel {scope : Profile d} {left right : Expr v d}
    (same : StableComparison scope (.succ left) (.succ right)) :
    StableComparison scope left right := by
  refine .compare ?_
  intro chart stronger consistent _ _ av bv
  have heads := same.views stronger consistent (.succ av) (.succ bv)
  cases heads with
  | succ next => exact next.views (fun _ h => h) consistent av.self bv.self

/-- Uniform evaluation produces the same head and neutral grammar as
    eager preparation on well-typed inputs with consistent side rows. -/
theorem evaluateUniform_ready (term : Expr v d) (typed : Typed term) (live : Live term) :
    ObservationReady (evaluateUniform term) := by
  exact Expr.rec
    (motive_1 := fun _ term => Typed term → Live term → ObservationReady (evaluateUniform term))
    (motive_2 := fun d side => ∀ (row : Profile d × Expr v (d+1)), row ∈ side.entries →
      Typed row.2 → Live row.2 → ObservationReady (evaluateUniform row.2))
    (by intros; exact .zero)
    (by intro _ name _ _; exact .neutral (.var name))
    (by intro _ _ ih typed live; exact .succ (ih typed.unSucc live))
    (by
      intro _ child ih typed live
      cases typed with
      | pred childTyped => exact (ih childTyped live).applyPred)
    (by
      intro d cap side capIH sideIH typed live
      change ObservationReady (dispatch (evaluateUniform cap) (evaluateUniformSide side))
      rw [evaluateUniformSide_map]
      have lineTyped : ∀ row ∈ side.entries, Typed row.2 := by
        cases typed with
        | box _ lines _ _ _ _ => exact lines
      apply dispatch_ready _ _ (capIH typed.cap live.1)
      · intro row member
        rw [System.map_entries] at member
        obtain ⟨original, originIn, rfl⟩ := List.mem_map.mp member
        exact sideIH original originIn (lineTyped original originIn) (LiveRows.member live.2 originIn).2
      · intro row member env
        rw [System.map_entries] at member
        obtain ⟨original, originIn, rfl⟩ := List.mem_map.mp member
        have valid := (LiveRows.member live.2 originIn).1
        exact (readNat_evaluateUniform _ (lineTyped original originIn) env).trans
          ((typed.readNat_rows env original originIn valid).symm.trans (readNat_evaluateUniform _ typed.cap env).symm))
    (by intro _ _ member; cases member)
    (by
      intro _ face line rest lineIH restIH row member typed live
      rcases List.mem_cons.mp member with rfl | inRest
      · exact lineIH typed live
      · exact restIH row inRest typed live)
    term typed live

private theorem System.predecessors_map_succ (side : System v d) :
    (side.mapLines Expr.succ).predecessors = some side := by
  exact System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ side => (side.mapLines Expr.succ).predecessors = some side)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (by intro; rfl) (by
      intro _ face line tail _ ih
      simp only [System.mapLines, System.predecessors, ih, Option.map_some])
    side

private theorem dispatch_at_zero (side : System v d) (allZero : side.allZero = true) :
    dispatch .zero side = .zero := by
  rw [dispatch.eq_def]
  simp only [allZero, ite_true]

private theorem dispatch_at_succ (cap : Expr v d) {side earlier : System v d}
    (pulled : side.predecessors = some earlier) :
    dispatch (.succ cap) side = .succ (dispatch cap earlier) := by
  rw [dispatch.eq_def]
  change (match side.predecessors with
    | some previous => Expr.succ (dispatch cap previous)
    | none => Expr.box (.succ cap) side) = .succ (dispatch cap earlier)
  rw [pulled]

private theorem dispatch_at_neutral {cap : Expr v d} (neutral : Neutral cap) (side : System v d) :
    dispatch cap side = .box cap side := by
  cases neutral <;> rw [dispatch.eq_def]

private theorem dispatch_substituteCube (cap : Expr v d) (side : System v d)
    (ready : ObservationReady cap) (lines : ∀ row ∈ side.entries, ObservationReady row.2)
    (same : ∀ row ∈ side.entries, ∀ env, readNat env row.2 = readNat env cap)
    (sub : CubeSub d e) :
    substituteCube sub (dispatch cap side) =
      dispatch (substituteCube sub cap) (substituteCubeSide sub side) := by
  induction ready generalizing side with
  | zero =>
    have allZero : ∀ row ∈ side.entries, row.2 = .zero :=
      fun row member => (lines row member).zero_of_readNat_zero (same row member)
    have afterAllZero : (substituteCubeSide sub side).allZero = true := by
      apply (System.allZero_iff _).mpr
      intro row member
      obtain ⟨original, inSide, _, lineEq⟩ := substituteCubeSide_origin member
      rw [← lineEq, allZero original inSide]
      rfl
    rw [dispatch_at_zero side ((System.allZero_iff _).mpr allZero)]
    exact (dispatch_at_zero _ afterAllZero).symm
  | @succ cap capReady ih =>
    obtain ⟨earlier, found, rests⟩ := predecessors_satisfy side
      (fun child => ObservationReady child ∧ ∀ env, readNat env child = readNat env cap) (by
        intro row member
        have positive : 0 < readNat (fun _ => 0) row.2 := by
          rw [same row member]
          exact Nat.zero_lt_succ _
        obtain ⟨original, shape, ready⟩ := (lines row member).succ_of_positive positive
        refine ⟨original, shape, ready, ?_⟩
        intro env
        have before := same row member env
        rw [shape] at before
        exact Nat.succ.inj before)
    have pulled : (substituteCubeSide sub side).predecessors =
        some (substituteCubeSide sub earlier) := by
      rw [System.predecessors_sound found, substituteCubeSide_successors, System.predecessors_map_succ]
    rw [dispatch_at_succ cap found]
    change Expr.succ (substituteCube sub (dispatch cap earlier)) =
      dispatch (Expr.succ (substituteCube sub cap)) (substituteCubeSide sub side)
    rw [dispatch_at_succ _ pulled]
    exact congrArg Expr.succ (ih earlier (fun row member => (rests row member).1)
      (fun row member => (rests row member).2))
  | @neutral cap neutral =>
    rw [dispatch_at_neutral neutral, dispatch_at_neutral (neutral.substituteCube sub)]
    rfl

private theorem flatMap_eq_on (list : List α) (left right : α → List β)
    (same : ∀ x ∈ list, left x = right x) : list.flatMap left = list.flatMap right := by
  induction list with
  | nil => rfl
  | cons head tail ih =>
    rw [List.flatMap_cons, List.flatMap_cons, same head List.mem_cons_self,
      ih (fun item member => same item (List.mem_cons_of_mem _ member))]

private theorem uniformSide_substituteCube (side : System v d) (sub : CubeSub d e)
    (commutes : ∀ row ∈ side.entries,
      evaluateUniform (substituteCube sub.lift row.2) = substituteCube sub.lift (evaluateUniform row.2)) :
    (substituteCubeSide sub side).mapLines evaluateUniform =
      substituteCubeSide sub (side.mapLines evaluateUniform) := by
  apply System.entries_injective
  simp only [System.map_entries, substituteCubeSide_entries, List.map_flatMap,
    List.flatMap_map, List.map_map, Function.comp_def]
  apply flatMap_eq_on
  intro row member
  rw [commutes row member]

private theorem substituteCube_applyPred (term : Expr v d) (sub : CubeSub d e) :
    substituteCube sub (applyPred term) = applyPred (substituteCube sub term) := by
  cases term <;> rfl

/-- For well-typed input with no inconsistent rows, uniform evaluation
    commutes literally with any cube substitution. The substitution may
    duplicate rows or make them inconsistent. -/
theorem evaluateUniform_substituteCube (term : Expr v d) (typed : Typed term) (live : Live term)
    (sub : CubeSub d e) :
    evaluateUniform (substituteCube sub term) = substituteCube sub (evaluateUniform term) := by
  exact Expr.rec
    (motive_1 := fun d term => Typed term → Live term → ∀ {e} (sub : CubeSub d e),
      evaluateUniform (substituteCube sub term) = substituteCube sub (evaluateUniform term))
    (motive_2 := fun d side => ∀ row ∈ side.entries, Typed row.2 → Live row.2 →
      ∀ {e} (sub : CubeSub d e),
        evaluateUniform (substituteCube sub.lift row.2) = substituteCube sub.lift (evaluateUniform row.2))
    (by intros; rfl) (by intros; rfl)
    (by
      intro _ term ih typed live _ sub
      exact congrArg Expr.succ (ih typed.unSucc live sub))
    (by
      intro _ term ih typed live _ sub
      cases typed with
      | pred childTyped =>
        exact (congrArg applyPred (ih childTyped live sub)).trans (substituteCube_applyPred _ sub).symm)
    (by
      intro d cap side capIH sideIH typed live e sub
      change dispatch (evaluateUniform (substituteCube sub cap))
        (evaluateUniformSide (substituteCubeSide sub side)) =
          substituteCube sub (dispatch (evaluateUniform cap) (evaluateUniformSide side))
      have lineTyped : ∀ row ∈ side.entries, Typed row.2 := by
        cases typed with
        | box _ lines _ _ _ _ => exact lines
      rw [capIH typed.cap live.1 sub, evaluateUniformSide_map, evaluateUniformSide_map,
        uniformSide_substituteCube side sub (fun row member =>
          sideIH row member (lineTyped row member) (LiveRows.member live.2 member).2 sub)]
      apply (dispatch_substituteCube _ _ (evaluateUniform_ready cap typed.cap live.1) ?_ ?_ sub).symm
      · intro row member
        rw [System.map_entries] at member
        obtain ⟨original, originIn, rfl⟩ := List.mem_map.mp member
        exact evaluateUniform_ready original.2 (lineTyped original originIn) (LiveRows.member live.2 originIn).2
      · intro row member env
        rw [System.map_entries] at member
        obtain ⟨original, originIn, rfl⟩ := List.mem_map.mp member
        have valid := (LiveRows.member live.2 originIn).1
        exact (readNat_evaluateUniform _ (lineTyped original originIn) env).trans
          ((typed.readNat_rows env original originIn valid).symm.trans (readNat_evaluateUniform _ typed.cap env).symm))
    (by intro _ _ member; cases member)
    (by
      intro _ face line rest lineIH restIH row member typed live e sub
      rcases List.mem_cons.mp member with rfl | inRest
      · exact lineIH typed live sub.lift
      · exact restIH row inRest typed live sub)
    term typed live sub

theorem evaluateUniform_closeAt (endpoint : Bool) (line : Expr v (d+1)) (typed : Typed line)
    (live : Live line) : evaluateUniform (closeAt endpoint line) = closeAt endpoint (evaluateUniform line) := by
  simpa only [substituteCube_fromBasic, closeAt] using
    evaluateUniform_substituteCube line typed live (CubeSub.fromBasic (Sub.close endpoint))

theorem StableComparison.symm {scope : Profile d} {left right : Expr v d}
    (same : StableComparison scope left right) : StableComparison scope right left := by
  exact StableComparison.rec
    (motive_1 := fun {_} chart a b _ => StableComparison chart b a)
    (motive_2 := fun {_} chart a b _ => ComparedViews chart b a)
    (by
      intro _ _ _ _ _ ih
      exact .compare (fun q refines valid b a bv av => ih q refines valid a b av bv))
    (by intros; exact .zero) (by intro _ _ name; exact .var name)
    (by intro _ _ _ _ _ ih; exact .succ ih)
    (by intro _ _ _ _ _ ih; exact .pred ih)
    (by
      intro _ _ _ _ _ _ _ forward backward _ _ caps leftEq rightEq
      exact .box caps backward forward rightEq leftEq)
    same

theorem StableComparison.inconsistent {scope : Profile d} {left right : Expr v d}
    (empty : ¬Consistent (signed scope)) : StableComparison scope left right :=
  .compare (fun _ includes valid _ _ _ _ => (empty (includes.consistent valid)).elim)

/-- A dispatch-ready box whose open lines have the cap's numerical readback. -/
structure ReadyBox (cap : Expr v d) (side : System v d) : Prop where
  typed : Typed (.box cap side)
  capReady : ObservationReady cap
  lines : ∀ row ∈ side.entries, ObservationReady row.2
  readback : ∀ row ∈ side.entries, ∀ env, readNat env row.2 = readNat env cap

private theorem ReadyBox.allZero {side : System v d} (r : ReadyBox (.zero : Expr v d) side) :
    side.allZero = true :=
  (System.allZero_iff _).mpr (fun row member => (r.lines row member).zero_of_readNat_zero (r.readback row member))

private theorem ReadyBox.predecessors {cap : Expr v d} {side : System v d}
    (r : ReadyBox (.succ cap) side) (capReady : ObservationReady cap) :
    ∃ before, side.predecessors = some before ∧ ReadyBox cap before := by
  obtain ⟨before, found, states⟩ := predecessors_satisfy side
    (fun line => ObservationReady line ∧ ∀ env, readNat env line = readNat env cap) (by
      intro row member
      have positive : 0 < readNat (fun _ => 0) row.2 := by
        rw [r.readback row member]
        exact Nat.zero_lt_succ _
      obtain ⟨body, shape, ready⟩ := (r.lines row member).succ_of_positive positive
      refine ⟨body, shape, ready, ?_⟩
      intro env
      have heads := r.readback row member env
      rw [shape] at heads
      exact Nat.succ.inj heads)
  have exactShape := System.predecessors_sound found
  have priorTyped : Typed (.box (.succ cap) (before.mapLines Expr.succ)) := exactShape ▸ r.typed
  exact ⟨before, found, priorTyped.predecessorBox, capReady,
    fun row member => (states row member).1, fun row member => (states row member).2⟩

private theorem System.successor_member {side before : System v d}
    (found : side.predecessors = some before) {row : Profile d × Expr v (d+1)}
    (member : row ∈ before.entries) : (row.1, Expr.succ row.2) ∈ side.entries := by
  rw [System.predecessors_sound found, System.map_entries]
  exact List.mem_map.mpr ⟨row, member, rfl⟩

/-- A stable whole-line match for every visible row of the first system. -/
def StableRows (scope : Profile d) (left right : System v d) : Prop :=
  ∀ row ∈ left.entries, Consistent (signed (scope ++ row.1)) →
    ∃ other : CoveredRow right (scope ++ row.1),
      StableComparison (liftProfile (scope ++ row.1)) row.2 other.line

/-- Stable agreement of the entire open lines on the system's overlaps. -/
def StableOverlaps (side : System v d) : Prop :=
  ∀ first ∈ side.entries, ∀ second ∈ side.entries,
    StableComparison (liftProfile (first.1 ++ second.1)) first.2 second.2

private theorem StableRows.predecessors {scope : Profile d} {left right a b : System v d}
    (compared : StableRows scope left right)
    (leftFound : left.predecessors = some a) (rightFound : right.predecessors = some b) :
    StableRows scope a b := by
  intro row member visible
  obtain ⟨other, agreed⟩ := compared (row.1, .succ row.2) (System.successor_member leftFound member) visible
  have shape := System.predecessors_sound rightFound
  have member := (congrArg (fun system : System v d => (other.face, other.line) ∈ system.entries) shape).mp
    other.member
  rw [System.map_entries] at member
  obtain ⟨prior, priorMember, same⟩ := List.mem_map.mp member
  have face : prior.1 = other.face := congrArg Prod.fst same
  have line : Expr.succ prior.2 = other.line := congrArg Prod.snd same
  refine ⟨⟨prior.1, prior.2, priorMember, ?_⟩, ?_⟩
  · rw [face]
    exact other.covers
  · rw [← line] at agreed
    exact agreed.succ_cancel

private theorem StableOverlaps.predecessors {side before : System v d} (same : StableOverlaps side)
    (found : side.predecessors = some before) : StableOverlaps before := by
  intro first hf second hs
  exact (same (first.1, .succ first.2) (System.successor_member found hf)
    (second.1, .succ second.2) (System.successor_member found hs)).succ_cancel

private theorem StableComparison.box_of_rows {scope : Profile d} {leftCap rightCap : Expr v d}
    {left right : System v d} (caps : StableComparison scope leftCap rightCap)
    (forward : StableRows scope left right) (backward : StableRows scope right left)
    (overlaps : StableOverlaps right) :
    StableComparison scope (.box leftCap left) (.box rightCap right) :=
  StableComparison.box caps
    (fun row member valid => Classical.choose (forward row member valid))
    (fun row member valid => Classical.choose (backward row member valid))
    (fun row member valid => Classical.choose_spec (forward row member valid))
    (fun row member valid => (Classical.choose_spec (backward row member valid)).symm)
    overlaps

/-- Stable comparison of normalized caps and lines is preserved by Nat
    dispatch, including when one observation chooses a different active row. -/
theorem StableComparison.dispatch {scope : Profile d} {leftCap rightCap : Expr v d}
    {left right : System v d} (leftReady : ReadyBox leftCap left) (rightReady : ReadyBox rightCap right)
    (caps : StableComparison scope leftCap rightCap)
    (forward : StableRows scope left right) (backward : StableRows scope right left)
    (overlaps : StableOverlaps right) :
    StableComparison scope (BoundSides.dispatch leftCap left) (BoundSides.dispatch rightCap right) := by
  by_cases valid : Consistent (signed scope)
  · have bySize (size : Nat) : ∀ (leftCap rightCap : Expr v d) (left right : System v d),
        leftCap.nodes = size → ReadyBox leftCap left → ReadyBox rightCap right →
        StableComparison scope leftCap rightCap →
        StableRows scope left right → StableRows scope right left → StableOverlaps right →
        StableComparison scope (BoundSides.dispatch leftCap left) (BoundSides.dispatch rightCap right) := by
      induction size using Nat.strongRecOn with
      | ind size smaller =>
        intro lc rc left right counted leftReady rightReady caps forward backward overlaps
        have semantic (env : Fin v → Nat) := (checkObserved_sound scope leftReady.typed.cap
          rightReady.typed.cap caps.accepted).readNat valid env
        cases leftReady.capReady with
        | zero =>
          have rightZero := rightReady.capReady.zero_of_readNat_zero (fun env => (semantic env).symm)
          subst rc
          rw [dispatch_at_zero left leftReady.allZero, dispatch_at_zero right rightReady.allZero]
          exact .zero scope
        | @succ cap capReady =>
          have positive : 0 < readNat (fun _ => 0) rc := by
            rw [← semantic (fun _ => 0)]
            exact Nat.zero_lt_succ _
          obtain ⟨next, shape, nextReady⟩ := rightReady.capReady.succ_of_positive positive
          subst rc
          obtain ⟨earlierLeft, foundLeft, earlierLeftReady⟩ := leftReady.predecessors capReady
          obtain ⟨earlierRight, foundRight, earlierRightReady⟩ := rightReady.predecessors nextReady
          have less : cap.nodes < size := by rw [← counted]; simp [Expr.nodes]
          rw [dispatch_at_succ _ foundLeft, dispatch_at_succ _ foundRight]
          exact (smaller _ less _ _ _ _ rfl earlierLeftReady earlierRightReady caps.succ_cancel
            (forward.predecessors foundLeft foundRight) (backward.predecessors foundRight foundLeft)
            (overlaps.predecessors foundRight)).succ
        | neutral lcNeutral =>
          have rcNeutral := rightReady.capReady.neutral_of_same lcNeutral (fun env => (semantic env).symm)
          rw [dispatch_at_neutral lcNeutral, dispatch_at_neutral rcNeutral]
          exact .box_of_rows caps forward backward overlaps
    exact bySize leftCap.nodes leftCap rightCap left right rfl leftReady rightReady caps forward backward overlaps
  · exact .inconsistent valid

theorem ReadyBox.uniform {cap : Expr v d} {side : System v d}
    (typed : Typed (.box cap side)) (live : Live (.box cap side)) :
    ReadyBox (evaluateUniform cap) (side.mapLines evaluateUniform) := by
  have lineTyped : ∀ row ∈ side.entries, Typed row.2 := by
    cases typed with
    | box _ lines _ _ _ _ => exact lines
  have moved := typed.replaceCap (evaluateUniform_sound _ typed.cap [])
  refine ⟨moved.replaceLines evaluateUniform (fun row member =>
      evaluateUniform_sound _ (lineTyped row member) _),
    evaluateUniform_ready cap typed.cap live.1, ?_, ?_⟩
  · intro row member
    rw [System.map_entries] at member
    obtain ⟨original, inSide, rfl⟩ := List.mem_map.mp member
    exact evaluateUniform_ready original.2 (lineTyped original inSide) (LiveRows.member live.2 inSide).2
  · intro row member env
    rw [System.map_entries] at member
    obtain ⟨original, inSide, rfl⟩ := List.mem_map.mp member
    have valid := (LiveRows.member live.2 inSide).1
    exact (readNat_evaluateUniform _ (lineTyped original inSide) env).trans
      ((typed.readNat_rows env original inSide valid).symm.trans (readNat_evaluateUniform _ typed.cap env).symm)

/-- The full-face rule after uniform dispatch. Successor dispatch
    follows the same row in the predecessor system. -/
theorem StableComparison.dispatch_activeLine {scope : Profile d} {cap : Expr v d}
    {side : System v d} (ready : ReadyBox cap side) {row : Profile d × Expr v (d+1)}
    (member : row ∈ side.entries) (active : Covers scope row.1) (overlaps : StableOverlaps side) :
    StableComparison scope (BoundSides.dispatch cap side) (BoundSides.closeAt true row.2) := by
  have bySize (size : Nat) : ∀ (cap : Expr v d) (side : System v d), cap.nodes = size →
      ReadyBox cap side → ∀ (row : Profile d × Expr v (d+1)), row ∈ side.entries →
      Covers scope row.1 → StableOverlaps side →
      StableComparison scope (BoundSides.dispatch cap side) (BoundSides.closeAt true row.2) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro cap side counted ready row member active overlaps
      cases ready.capReady with
      | zero =>
        have zero := (System.allZero_iff _).mp ready.allZero row member
        rw [dispatch_at_zero side ready.allZero, zero]
        exact .zero scope
      | @succ cap capReady =>
        obtain ⟨earlier, found, earlierReady⟩ := ready.predecessors capReady
        have mapped := member
        rw [System.predecessors_sound found, System.map_entries] at mapped
        obtain ⟨prior, priorIn, shape⟩ := List.mem_map.mp mapped
        have less : cap.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [dispatch_at_succ cap found, ← shape]
        rw [← shape] at active
        change StableComparison scope (.succ (BoundSides.dispatch cap earlier))
          (.succ (BoundSides.closeAt true prior.2))
        exact (smaller _ less _ _ rfl earlierReady prior priorIn active (overlaps.predecessors found)).succ
      | neutral neutral =>
        rw [dispatch_at_neutral neutral]
        exact .activeLine member active overlaps
  exact bySize cap.nodes cap side rfl ready row member active overlaps

/-- The uniform images satisfy the full-face comparison when
    the normalized whole open overlaps satisfy stable comparison. -/
theorem StableComparison.uniform_full {scope : Profile d} {cap : Expr v d} {side : System v d}
    (typed : Typed (.box cap side)) (live : Live (.box cap side))
    {row : Profile d × Expr v (d+1)} (member : row ∈ side.entries) (active : Covers scope row.1)
    (overlaps : StableOverlaps (side.mapLines evaluateUniform)) :
    StableComparison scope (evaluateUniform (.box cap side)) (evaluateUniform (BoundSides.closeAt true row.2)) := by
  have lineTyped : Typed row.2 := by
    cases typed with
    | box _ lines _ _ _ _ => exact lines row member
  have closed := evaluateUniform_closeAt true row.2 lineTyped (LiveRows.member live.2 member).2
  change StableComparison scope (BoundSides.dispatch (evaluateUniform cap) (evaluateUniformSide side))
    (evaluateUniform (BoundSides.closeAt true row.2))
  rw [evaluateUniformSide_map, closed]
  have mapped : (row.1, evaluateUniform row.2) ∈ (side.mapLines evaluateUniform).entries := by
    rw [System.map_entries]
    exact List.mem_map.mpr ⟨row, member, rfl⟩
  exact (StableComparison.dispatch_activeLine (ReadyBox.uniform typed live) mapped active overlaps)

/-- Uniform images of scoped box congruence preserve stable comparison. -/
theorem StableComparison.uniform_box {scope : Profile d} {leftCap rightCap : Expr v d}
    {left right : System v d} (leftTyped : Typed (.box leftCap left)) (rightTyped : Typed (.box rightCap right))
    (leftLive : Live (.box leftCap left)) (rightLive : Live (.box rightCap right))
    (caps : StableComparison scope (evaluateUniform leftCap) (evaluateUniform rightCap))
    (forward : StableRows scope (left.mapLines evaluateUniform) (right.mapLines evaluateUniform))
    (backward : StableRows scope (right.mapLines evaluateUniform) (left.mapLines evaluateUniform))
    (overlaps : StableOverlaps (right.mapLines evaluateUniform)) :
    StableComparison scope (evaluateUniform (.box leftCap left)) (evaluateUniform (.box rightCap right)) := by
  change StableComparison scope (BoundSides.dispatch (evaluateUniform leftCap) (evaluateUniformSide left))
    (BoundSides.dispatch (evaluateUniform rightCap) (evaluateUniformSide right))
  rw [evaluateUniformSide_map, evaluateUniformSide_map]
  exact StableComparison.dispatch (ReadyBox.uniform leftTyped leftLive) (ReadyBox.uniform rightTyped rightLive)
    caps forward backward overlaps

theorem evaluateUniform_successorBox (cap : Expr v d) (side : System v d) :
    evaluateUniform (.box (.succ cap) (side.mapLines Expr.succ)) =
      .succ (evaluateUniform (.box cap side)) := by
  have mapSucc : (side.mapLines Expr.succ).mapLines evaluateUniform =
      (side.mapLines evaluateUniform).mapLines Expr.succ := by
    apply System.entries_injective
    simp only [System.map_entries, List.map_map, Function.comp_def, evaluateUniform]
  change dispatch (.succ (evaluateUniform cap)) (evaluateUniformSide (side.mapLines Expr.succ)) =
    .succ (dispatch (evaluateUniform cap) (evaluateUniformSide side))
  rw [evaluateUniformSide_map, evaluateUniformSide_map, mapSucc]
  exact dispatch_at_succ _ (System.predecessors_map_succ _)

private theorem pruneSide_entries (side : System v d) :
    (pruneInconsistentSide side).entries =
      (side.entries.filter (fun row => consistentB (signed row.1))).map
        (fun row => (row.1, pruneInconsistent row.2)) := by
  exact System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d side =>
      (pruneInconsistentSide side).entries =
        (side.entries.filter (fun row => consistentB (signed row.1))).map
          (fun row => (row.1, pruneInconsistent row.2)))
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (by intro; rfl)
    (by
      intro _ face line tail _ ih
      cases live : consistentB (signed face) <;>
        simp [pruneInconsistentSide, System.entries, live, ih])
    side

private theorem pruneCubeSide_entries (sub : CubeSub d e) (side : System v d) :
    (pruneInconsistentSide (substituteCubeSide sub side)).entries =
      side.entries.flatMap (fun row =>
        ((pullCube sub row.1).filter (fun face => consistentB (signed face))).map
          (fun face => (face, pruneInconsistent (substituteCube sub.lift row.2)))) := by
  simp only [pruneSide_entries, substituteCubeSide_entries, List.filter_flatMap,
    List.map_flatMap, List.filter_map, List.map_map, Function.comp_def]

private theorem filter_flatMap_eq_on (list : List α) (keep : α → Bool) (left right : α → List β)
    (kept : ∀ x ∈ list, keep x = true → left x = right x)
    (dropped : ∀ x ∈ list, keep x = false → right x = []) :
    (list.filter keep).flatMap left = list.flatMap right := by
  induction list with
  | nil => rfl
  | cons head tail ih =>
    have rest := ih (fun x member => kept x (List.mem_cons_of_mem _ member))
      (fun x member => dropped x (List.mem_cons_of_mem _ member))
    cases chosen : keep head
    · simp [chosen, List.flatMap_cons, dropped head List.mem_cons_self chosen, rest]
    · simp [chosen, List.flatMap_cons, kept head List.mem_cons_self chosen, rest]

private theorem pruneCubeSide_prune (sub : CubeSub d e) (side : System v d)
    (commutes : ∀ row ∈ side.entries,
      pruneInconsistent (substituteCube sub.lift (pruneInconsistent row.2)) =
        pruneInconsistent (substituteCube sub.lift row.2)) :
    pruneInconsistentSide (substituteCubeSide sub (pruneInconsistentSide side)) =
      pruneInconsistentSide (substituteCubeSide sub side) := by
  apply System.entries_injective
  rw [pruneCubeSide_entries, pruneCubeSide_entries, pruneSide_entries]
  simp only [List.flatMap_map]
  apply filter_flatMap_eq_on
  · intro row member _
    rw [commutes row member]
  · intro row member dead
    have noImage : (pullCube sub row.1).filter (fun face => consistentB (signed face)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro face hit valid
      have source := pullCube_consistent_origin sub hit ((consistentB_iff _).mp valid)
      have impossible := (consistentB_iff _).mpr source
      rw [dead] at impossible
      cases impossible
    rw [noImage]
    rfl

/-- Pruning can be done both before and after a cube substitution, or
    only after it. A contradictory source row cannot give a live image. -/
theorem pruneInconsistent_substituteCube_prune (term : Expr v d) (sub : CubeSub d e) :
    pruneInconsistent (substituteCube sub (pruneInconsistent term)) =
      pruneInconsistent (substituteCube sub term) := by
  exact Expr.rec
    (motive_1 := fun d term => ∀ {e} (sub : CubeSub d e),
      pruneInconsistent (substituteCube sub (pruneInconsistent term)) =
        pruneInconsistent (substituteCube sub term))
    (motive_2 := fun d side => ∀ row ∈ side.entries, ∀ {e} (sub : CubeSub d e),
      pruneInconsistent (substituteCube sub.lift (pruneInconsistent row.2)) =
        pruneInconsistent (substituteCube sub.lift row.2))
    (by intros; rfl) (by intros; rfl)
    (by
      intro _ term ih _ sub
      simpa only [pruneInconsistent, substituteCube] using congrArg Expr.succ (ih sub))
    (by
      intro _ term ih _ sub
      simpa only [pruneInconsistent, substituteCube] using congrArg Expr.pred (ih sub))
    (by
      intro _ cap side capIH sideIH _ sub
      simp only [pruneInconsistent, substituteCube, capIH sub,
        pruneCubeSide_prune sub side (fun row member => sideIH row member sub)])
    (by intro _ _ member; cases member)
    (by
      intro _ face line rest lineIH restIH row member e sub
      rcases List.mem_cons.mp member with rfl | inRest
      · exact lineIH sub.lift
      · exact restIH row inRest sub)
    term sub

theorem pruneInconsistent_eq_of_live {term : Expr v d} (live : Live term) :
    pruneInconsistent term = term := by
  exact Expr.rec
    (motive_1 := fun _ t => Live t → pruneInconsistent t = t)
    (motive_2 := fun _ side => (∀ row ∈ side.entries, Consistent (signed row.1) ∧ Live row.2) →
      pruneInconsistentSide side = side)
    (by intros; rfl) (by intros; rfl)
    (by intro _ _ ih valid; exact congrArg Expr.succ (ih valid))
    (by intro _ _ ih valid; exact congrArg Expr.pred (ih valid))
    (by
      intro _ cap side capIH sideIH valid
      simp only [pruneInconsistent, capIH valid.1, sideIH (fun _ member => LiveRows.member valid.2 member)])
    (by intros; rfl)
    (by
      intro _ face line tail lineIH tailIH valid
      have active := valid (face, line) List.mem_cons_self
      have rest := tailIH (fun row member => valid row (List.mem_cons_of_mem _ member))
      simp only [pruneInconsistentSide, (consistentB_iff _).mpr active.1, ite_true, lineIH active.2, rest])
    term live

theorem pruneInconsistent_closeAt (endpoint : Bool) (term : Expr v (d+1)) :
    pruneInconsistent (closeAt endpoint term) = closeAt endpoint (pruneInconsistent term) := by
  have sandwich := pruneInconsistent_substituteCube_prune term (CubeSub.fromBasic (Sub.close endpoint))
  rw [substituteCube_fromBasic, substituteCube_fromBasic] at sandwich
  exact sandwich.symm.trans (pruneInconsistent_eq_of_live ((live_prune term).closeAt endpoint))

theorem pruneSide_member_origin {side : System v d} {row : Profile d × Expr v (d+1)}
    (member : row ∈ (pruneInconsistentSide side).entries) :
    ∃ old ∈ side.entries, (old.1, pruneInconsistent old.2) = row := by
  rw [pruneSide_entries] at member
  obtain ⟨old, hit, shape⟩ := List.mem_map.mp member
  exact ⟨old, (List.mem_filter.mp hit).1, shape⟩

theorem pruneSide_member {side : System v d} {row : Profile d × Expr v (d+1)}
    (member : row ∈ side.entries) (valid : Consistent (signed row.1)) :
    (row.1, pruneInconsistent row.2) ∈ (pruneInconsistentSide side).entries := by
  rw [pruneSide_entries]
  exact List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨member, (consistentB_iff _).mpr valid⟩, rfl⟩

private theorem selectedLine_prune_active (chart : Profile d) (valid : Consistent (signed chart))
    (side : System v d) :
    (selectedLine chart (pruneInconsistentSide side)).isSome = true ↔
      (selectedLine chart side).isSome = true := by
  rw [selectedLine_active_iff, selectedLine_active_iff]
  constructor
  · rintro ⟨row, member, covered⟩
    obtain ⟨old, oldMember, rfl⟩ := pruneSide_member_origin member
    exact ⟨old, oldMember, covered⟩
  · rintro ⟨row, member, covered⟩
    exact ⟨(row.1, pruneInconsistent row.2), pruneSide_member member (covered.consistent valid), covered⟩

private theorem pruneInconsistent_applyPred (term : Expr v d) :
    pruneInconsistent (applyPred term) = applyPred (pruneInconsistent term) := by
  cases term <;> rfl

/-- On a consistent chart, every legal pruned observation arises from an
    unpruned observation, since deleted rows cannot be selected. -/
theorem ChartView.prune_preimage {chart : Profile d} (valid : Consistent (signed chart))
    {term result : Expr v d} (seen : ChartView chart (pruneInconsistent term) result) :
    ∃ origin, ChartView chart term origin ∧ pruneInconsistent origin = result := by
  have bySize (size : Nat) : ∀ (term : Expr v d), term.nodes = size → ∀ result : Expr v d,
      ChartView chart (pruneInconsistent term) result →
      ∃ origin, ChartView chart term origin ∧ pruneInconsistent origin = result := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro term counted result seen
      cases term with
      | zero =>
        change ChartView chart .zero result at seen
        cases seen
        exact ⟨.zero, .zero, rfl⟩
      | var name =>
        change ChartView chart (.var name) result at seen
        cases seen
        exact ⟨.var name, .var name, rfl⟩
      | succ child =>
        change ChartView chart (.succ (pruneInconsistent child)) result at seen
        cases seen with
        | succ childView =>
          have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
          obtain ⟨origin, originView, equality⟩ := smaller _ less child rfl _ childView
          exact ⟨.succ origin, .succ originView, congrArg Expr.succ equality⟩
      | pred child =>
        change ChartView chart (.pred (pruneInconsistent child)) result at seen
        cases seen with
        | pred childView =>
          have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
          obtain ⟨origin, originView, equality⟩ := smaller _ less child rfl _ childView
          exact ⟨applyPred origin, .pred originView,
            (pruneInconsistent_applyPred origin).trans (congrArg applyPred equality)⟩
      | box cap side =>
        change ChartView chart (.box (pruneInconsistent cap) (pruneInconsistentSide side)) result at seen
        cases seen with
        | dormant absent =>
          have never : selectedLine chart side = none := by
            cases found : selectedLine chart side
            · rfl
            · have active := (selectedLine_prune_active chart valid side).mpr (by rw [found]; rfl)
              rw [absent] at active
              cases active
          exact ⟨.box cap side, .dormant never, rfl⟩
        | active member covered next =>
          obtain ⟨original, oldMember, shape⟩ := pruneSide_member_origin member
          rw [← shape] at covered next
          change ChartView chart (closeAt true (pruneInconsistent original.2)) result at next
          rw [← pruneInconsistent_closeAt] at next
          have inSide := System.nodes_of_member oldMember
          have closed : (closeAt true original.2).nodes ≤ original.2.nodes :=
            substitute_nodes original.2 (Sub.close true)
          have less : (closeAt true original.2).nodes < size := by
            rw [← counted]; simp only [Expr.nodes]; omega
          obtain ⟨origin, originView, equality⟩ := smaller _ less _ rfl _ next
          exact ⟨origin, .active oldMember covered originView, equality⟩
  exact bySize term.nodes term rfl result seen

/-- Recursively deleting inconsistent rows respects the stable
    comparison. Compatibility of a matching row makes that row live. -/
theorem StableComparison.prune {scope : Profile d} {left right : Expr v d}
    (same : StableComparison scope left right) :
    StableComparison scope (pruneInconsistent left) (pruneInconsistent right) := by
  have bySize (size : Nat) : ∀ {d} (scope : Profile d) (left right : Expr v d),
      left.nodes = size → StableComparison scope left right →
      StableComparison scope (pruneInconsistent left) (pruneInconsistent right) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d scope left right counted same
      refine .compare ?_
      intro chart refines valid a b seenLeft seenRight
      obtain ⟨aOrigin, av, aEquation⟩ := seenLeft.prune_preimage valid
      obtain ⟨bOrigin, bv, bEquation⟩ := seenRight.prune_preimage valid
      have compared := same.views refines valid av bv
      have bound := av.nodes
      rw [counted] at bound
      rw [← aEquation, ← bEquation]
      cases compared with
      | zero => exact .zero
      | var name => exact .var name
      | succ children =>
        exact .succ (smaller _ (by simp only [Expr.nodes] at bound; omega) _ _ _ rfl children)
      | pred children =>
        exact .pred (smaller _ (by simp only [Expr.nodes] at bound; omega) _ _ _ rfl children)
      | box caps forward backward leftEq rightEq =>
        simp only [Expr.nodes] at bound
        refine ComparedViews.box_of_matches (smaller _ (by omega) _ _ _ rfl caps) ?_ ?_
        · intro row member visible
          obtain ⟨old, inOld, rfl⟩ := pruneSide_member_origin member
          let other := forward old inOld visible
          have inSide := pruneSide_member other.member (other.covers.consistent visible)
          refine ⟨⟨other.face, pruneInconsistent other.line, inSide, other.covers⟩, ?_⟩
          have inLeft := System.nodes_of_member inOld
          have less : old.2.nodes < size := by omega
          exact smaller _ less _ _ _ rfl (leftEq old inOld visible)
        · intro row member visible
          obtain ⟨old, inOld, rfl⟩ := pruneSide_member_origin member
          let other := backward old inOld visible
          have inSide := pruneSide_member other.member (other.covers.consistent visible)
          refine ⟨⟨other.face, pruneInconsistent other.line, inSide, other.covers⟩, ?_⟩
          have inLeft := System.nodes_of_member other.member
          have less : other.line.nodes < size := by omega
          exact smaller _ less _ _ _ rfl (rightEq old inOld visible)
  exact bySize left.nodes scope left right rfl same

/-- At every box, all written side lines have the same numerical
    readback as the cap, even if a row's face is contradictory. -/
inductive AllRowsAgree {v : Nat} : {d : Nat} → Expr v d → Prop
  | zero : AllRowsAgree (.zero : Expr v d)
  | var (name : Fin v) : AllRowsAgree (.var name : Expr v d)
  | succ : AllRowsAgree term → AllRowsAgree (.succ term)
  | pred : AllRowsAgree term → AllRowsAgree (.pred term)
  | box {cap : Expr v d} {side : System v d} :
      AllRowsAgree cap → (∀ row ∈ side.entries, AllRowsAgree row.2) →
      (∀ row ∈ side.entries, ∀ env, readNat env row.2 = readNat env cap) →
      AllRowsAgree (.box cap side)

theorem AllRowsAgree.of_typed_live {term : Expr v d} (typed : Typed term) (live : Live term) :
    AllRowsAgree term := by
  exact Expr.rec
    (motive_1 := fun _ term => Typed term → Live term → AllRowsAgree term)
    (motive_2 := fun _ side => ∀ row ∈ side.entries, Typed row.2 → Live row.2 → AllRowsAgree row.2)
    (by intros; exact .zero)
    (by intro _ name _ _; exact .var name)
    (by intro _ _ ih typed live; exact .succ (ih typed.unSucc live))
    (by
      intro _ _ ih typed live
      cases typed with
      | pred childTyped => exact .pred (ih childTyped live))
    (by
      intro _ cap side capIH sideIH typed live
      refine .box (capIH typed.cap live.1) ?_ ?_
      · intro row member
        have lineTyped : Typed row.2 := by
          cases typed with
          | box _ lines _ _ _ _ => exact lines row member
        exact sideIH row member lineTyped (LiveRows.member live.2 member).2
      · intro row member env
        exact (typed.readNat_rows env row member (LiveRows.member live.2 member).1).symm)
    (by intro _ _ member; cases member)
    (by
      intro _ face line tail lineIH tailIH row member typed live
      rcases List.mem_cons.mp member with rfl | inTail
      · exact lineIH typed live
      · exact tailIH row inTail typed live)
    term typed live

/-- The whole-row premise is unchanged by cube substitution, even if
    surviving rows are duplicated or become contradictory. -/
theorem AllRowsAgree.substituteCube {term : Expr v d} (agrees : AllRowsAgree term)
    (sub : CubeSub d e) : AllRowsAgree (BoundSides.substituteCube sub term) := by
  exact AllRowsAgree.rec (motive := fun {d} term _ => ∀ {e} (sub : CubeSub d e),
      AllRowsAgree (BoundSides.substituteCube sub term))
    (by intros; exact .zero)
    (by intro _ name _ _; exact .var name)
    (by intro _ _ _ ih _ next; exact .succ (ih next))
    (by intro _ _ _ ih _ next; exact .pred (ih next))
    (by
      intro _ cap side _ _ same capIH rowIH _ next
      refine .box (capIH next) ?_ ?_
      · intro row member
        obtain ⟨old, oldMember, _, lineEq⟩ := substituteCubeSide_origin member
        rw [← lineEq]
        exact rowIH old oldMember next.lift
      · intro row member env
        obtain ⟨old, oldMember, _, lineEq⟩ := substituteCubeSide_origin member
        rw [← lineEq, readNat_substituteCube, readNat_substituteCube]
        exact same old oldMember env)
    agrees sub

private theorem readNat_dispatch (cap : Expr v d) (side : System v d) (env : Fin v → Nat) :
    readNat env (dispatch cap side) = readNat env cap := by
  exact Expr.rec
    (motive_1 := fun d cap => ∀ side : System v d, readNat env (dispatch cap side) = readNat env cap)
    (motive_2 := fun _ _ => True)
    (by
      intro _ side
      rw [dispatch.eq_def]
      cases side.allZero <;> simp only [Bool.false_eq_true, ite_true, ite_false, readNat])
    (by intros; rw [dispatch.eq_def]; rfl)
    (by
      intro _ cap ih side
      cases found : side.predecessors with
      | none => rw [dispatch.eq_def]; simp only [found, readNat]
      | some earlier =>
        rw [dispatch_at_succ cap found]
        exact congrArg Nat.succ (ih earlier))
    (by intros; rw [dispatch.eq_def]; rfl)
    (by intros; rw [dispatch.eq_def]; rfl)
    trivial (by intros; trivial) cap side

theorem readNat_evaluateUniform_raw (env : Fin v → Nat) (term : Expr v d) :
    readNat env (evaluateUniform term) = readNat env term := by
  exact Expr.rec (motive_1 := fun _ t => readNat env (evaluateUniform t) = readNat env t)
    (motive_2 := fun _ _ => True)
    (by intros; rfl) (by intros; rfl)
    (by intro _ _ ih; exact congrArg Nat.succ ih)
    (by
      intro dimensions child ih
      have arithmetic (term : Expr v dimensions) : readNat env (applyPred term) = (readNat env term).pred := by
        cases term <;> rfl
      exact (arithmetic _).trans (congrArg Nat.pred ih))
    (by
      intro _ cap side ih _
      exact (readNat_dispatch (evaluateUniform cap) (evaluateUniformSide side) env).trans ih)
    trivial (by intros; trivial) term

theorem readNat_pruneInconsistent (env : Fin v → Nat) (term : Expr v d) :
    readNat env (pruneInconsistent term) = readNat env term := by
  exact Expr.rec (motive_1 := fun _ t => readNat env (pruneInconsistent t) = readNat env t)
    (motive_2 := fun _ _ => True)
    (by intros; rfl) (by intros; rfl)
    (by intro _ _ ih; exact congrArg Nat.succ ih)
    (by intro _ _ ih; exact congrArg Nat.pred ih)
    (by intro _ _ _ capIH _; exact capIH)
    trivial (by intros; trivial) term

theorem AllRowsAgree.uniform_ready {term : Expr v d} (agrees : AllRowsAgree term) :
    ObservationReady (evaluateUniform term) := by
  exact AllRowsAgree.rec (motive := fun {_} term _ => ObservationReady (evaluateUniform term))
    (by intros; exact .zero)
    (by intro _ name; exact .neutral (.var name))
    (by intro _ _ _ ih; exact .succ ih)
    (by intro _ _ _ ih; exact ih.applyPred)
    (by
      intro d cap side _ _ same capIH rowIH
      change ObservationReady (dispatch (evaluateUniform cap) (evaluateUniformSide side))
      rw [evaluateUniformSide_map]
      apply dispatch_ready _ _ capIH
      · intro row member
        rw [System.map_entries] at member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        exact rowIH old oldMember
      · intro row member env
        rw [System.map_entries] at member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        simpa only [readNat_evaluateUniform_raw] using same old oldMember env)
    agrees

private theorem pruneSide_mapLines (side : System v d) (operation : Expr v (d+1) → Expr v (d+1))
    (commutes : ∀ row ∈ side.entries,
      pruneInconsistent (operation row.2) = operation (pruneInconsistent row.2)) :
    pruneInconsistentSide (side.mapLines operation) =
      (pruneInconsistentSide side).mapLines operation := by
  apply System.entries_injective
  simp only [pruneSide_entries, System.map_entries, List.filter_map, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro row member
  rw [commutes row (List.mem_filter.mp member).1]

theorem Neutral.prune {term : Expr v d} (neutral : Neutral term) :
    Neutral (pruneInconsistent term) := by
  exact Neutral.rec (motive := fun {_} term _ => Neutral (pruneInconsistent term))
    (by intro _ name; exact .var name)
    (by intro _ _ _ ih; exact .pred ih)
    (by
      intro _ cap side _ _ capIH lineIH
      refine .box capIH ?_
      intro row member
      obtain ⟨old, inSide, rfl⟩ := pruneSide_member_origin member
      exact lineIH old inSide)
    neutral

private theorem dispatch_prune (cap : Expr v d) (side : System v d)
    (ready : ObservationReady cap) (lines : ∀ row ∈ side.entries, ObservationReady row.2)
    (same : ∀ row ∈ side.entries, ∀ env, readNat env row.2 = readNat env cap) :
    pruneInconsistent (dispatch cap side) =
      dispatch (pruneInconsistent cap) (pruneInconsistentSide side) := by
  induction ready generalizing side with
  | zero =>
    have allZero : ∀ row ∈ side.entries, row.2 = .zero :=
      fun row member => (lines row member).zero_of_readNat_zero (same row member)
    have prunedZero : (pruneInconsistentSide side).allZero = true := by
      apply (System.allZero_iff _).mpr
      intro row member
      obtain ⟨old, inSide, rfl⟩ := pruneSide_member_origin member
      rw [allZero old inSide]
      rfl
    rw [dispatch_at_zero side ((System.allZero_iff _).mpr allZero)]
    exact (dispatch_at_zero _ prunedZero).symm
  | @succ cap capReady ih =>
    obtain ⟨earlier, found, states⟩ := predecessors_satisfy side
      (fun body => ObservationReady body ∧ ∀ env, readNat env body = readNat env cap) (by
        intro row member
        have positive : 0 < readNat (fun _ => 0) row.2 := by
          rw [same row member]
          exact Nat.zero_lt_succ _
        obtain ⟨body, shape, ready⟩ := (lines row member).succ_of_positive positive
        refine ⟨body, shape, ready, ?_⟩
        intro env
        have both := same row member env
        rw [shape] at both
        exact Nat.succ.inj both)
    have afterPrune : (pruneInconsistentSide side).predecessors =
        some (pruneInconsistentSide earlier) := by
      rw [System.predecessors_sound found, pruneSide_mapLines earlier Expr.succ (fun _ _ => rfl),
        System.predecessors_map_succ]
    rw [dispatch_at_succ cap found]
    change Expr.succ (pruneInconsistent (dispatch cap earlier)) =
      dispatch (Expr.succ (pruneInconsistent cap)) (pruneInconsistentSide side)
    rw [dispatch_at_succ _ afterPrune]
    exact congrArg Expr.succ (ih earlier (fun row member => (states row member).1)
      (fun row member => (states row member).2))
  | @neutral cap neutral =>
    rw [dispatch_at_neutral neutral, dispatch_at_neutral neutral.prune]
    rfl

/-- Uniform dispatch commutes with deleting contradictory rows if every
    written line, including a deleted line, has the cap's readback. -/
theorem evaluateUniform_pruneInconsistent {term : Expr v d} (agrees : AllRowsAgree term) :
    evaluateUniform (pruneInconsistent term) = pruneInconsistent (evaluateUniform term) := by
  exact AllRowsAgree.rec (motive := fun {_} term _ =>
      evaluateUniform (pruneInconsistent term) = pruneInconsistent (evaluateUniform term))
    (by intros; rfl) (by intros; rfl)
    (by intro _ _ _ ih; exact congrArg Expr.succ ih)
    (by
      intro _ child _ ih
      change applyPred (evaluateUniform (pruneInconsistent child)) =
        pruneInconsistent (applyPred (evaluateUniform child))
      rw [ih, pruneInconsistent_applyPred])
    (by
      intro d cap side capAgrees rowAgrees same capIH rowIH
      change dispatch (evaluateUniform (pruneInconsistent cap))
          (evaluateUniformSide (pruneInconsistentSide side)) =
        pruneInconsistent (dispatch (evaluateUniform cap) (evaluateUniformSide side))
      rw [capIH, evaluateUniformSide_map, evaluateUniformSide_map,
        ← pruneSide_mapLines side evaluateUniform (fun row member => (rowIH row member).symm)]
      apply (dispatch_prune _ _ capAgrees.uniform_ready ?_ ?_).symm
      · intro row member
        rw [System.map_entries] at member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        exact (rowAgrees old oldMember).uniform_ready
      · intro row member env
        rw [System.map_entries] at member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        simpa only [readNat_evaluateUniform_raw] using same old oldMember env)
    agrees

/-- First discard globally contradictory rows, then use uniform
    evaluation with full neutral boxes left to chart observation. -/
def prepareUniform (term : Expr v d) : Expr v d :=
  evaluateUniform (pruneInconsistent term)

theorem prepareUniform_sound (term : Expr v d) (typed : Typed term) (scope : Profile d) :
    Eqn scope term (prepareUniform term) := by
  have pruned := pruneInconsistent_sound scope typed
  exact pruned.trans (evaluateUniform_sound _ pruned.typed.right scope)

theorem prepareUniform_ready (term : Expr v d) (typed : Typed term) :
    ObservationReady (prepareUniform term) := by
  have pruned := (pruneInconsistent_sound [] typed).typed.right
  exact (AllRowsAgree.of_typed_live pruned (live_prune term)).uniform_ready

/-- Reindexing a prepared well-typed term requires only pruning newly
    contradictory rows. No further numerical dispatch is needed. -/
theorem prepareUniform_substituteCube (term : Expr v d) (typed : Typed term) (sub : CubeSub d e) :
    prepareUniform (substituteCube sub term) =
      pruneInconsistent (substituteCube sub (prepareUniform term)) := by
  let pruned := pruneInconsistent term
  have prunedTyped : Typed pruned := (pruneInconsistent_sound [] typed).typed.right
  have live : Live pruned := live_prune term
  have imageAgrees := (AllRowsAgree.of_typed_live prunedTyped live).substituteCube sub
  calc
    prepareUniform (substituteCube sub term) =
        evaluateUniform (pruneInconsistent (substituteCube sub pruned)) :=
      congrArg evaluateUniform (pruneInconsistent_substituteCube_prune term sub).symm
    _ = pruneInconsistent (evaluateUniform (substituteCube sub pruned)) :=
      evaluateUniform_pruneInconsistent imageAgrees
    _ = pruneInconsistent (substituteCube sub (prepareUniform term)) :=
      congrArg pruneInconsistent (evaluateUniform_substituteCube pruned prunedTyped live sub)

theorem StableComparison.prepareUniform_substituteCube {scope : Profile d} {left right : Expr v d}
    (leftTyped : Typed left) (rightTyped : Typed right)
    (same : StableComparison scope (prepareUniform left) (prepareUniform right))
    (sub : CubeSub d e) (target : Profile e)
    (forced : ∃ p ∈ pullCube sub scope, Covers target p) :
    StableComparison target (prepareUniform (BoundSides.substituteCube sub left))
      (prepareUniform (BoundSides.substituteCube sub right)) := by
  rw [BoundSides.prepareUniform_substituteCube left leftTyped,
    BoundSides.prepareUniform_substituteCube right rightTyped]
  exact (same.substituteCube sub target forced).prune

/-- This is the substitution step for folding the source equation
    derivations into stable comparisons of prepared terms. -/
theorem StableComparison.prepareUniform_substitution {scope : Profile d} {left right : Expr v d}
    (leftTyped : Typed left) (rightTyped : Typed right)
    (same : StableComparison scope (prepareUniform left) (prepareUniform right))
    (sub : Sub d e) {target : Profile e} (hit : pull sub scope = some target) :
    StableComparison target (prepareUniform (substitute sub left)) (prepareUniform (substitute sub right)) := by
  have forced : ∃ p ∈ pullCube (CubeSub.fromBasic sub) scope, Covers target p := by
    rw [pullCube_basic, hit]
    exact ⟨target, List.mem_cons_self, fun _ member => member⟩
  simpa only [substituteCube_fromBasic] using
    StableComparison.prepareUniform_substituteCube leftTyped rightTyped same (CubeSub.fromBasic sub) target forced

-- Uniform evaluation keeps the full neutral side for the observer.
example : evaluateUniform (.box (.var 0) (.cons [] (.var 0) .empty) : Expr 1 1) =
    .box (.var 0) (.cons [] (.var 0) .empty) := rfl

section SubstitutionExample

private def beforeCollision : Expr 1 2 :=
  .box (.succ (.var 0)) (.cons [(0, false), (1, true)] (.succ (.var 0)) .empty)

private theorem beforeCollision_typed : Typed beforeCollision :=
  Typed.singletonBox [(0, false), (1, true)] (.succ (.var 0)) (.succ (.var 0))
    (.succ (.var 0)) (.succ (.var 0)) (.refl (.succ (.var 0)))

private def identifyByJoin : CubeSub 2 2 :=
  fun _ => .join (.literal 0 true) (.literal 1 true)

-- A formerly compatible face pulls back to contradictory clauses.
-- They disappear while the exposed successor remains unchanged.
example : prepareUniform (substituteCube identifyByJoin beforeCollision) =
    .succ (.box (.var 0) .empty) := by
  rw [prepareUniform_substituteCube _ beforeCollision_typed]
  rfl

end SubstitutionExample

end NatCubical.BoundSides

namespace NatCubical.BoundSides

open CCHMGeometry

theorem pruneInconsistent_weaken (term : Expr v d) :
    pruneInconsistent (weaken term) = weaken (pruneInconsistent term) := by
  have sandwich := pruneInconsistent_substituteCube_prune term (CubeSub.fromBasic weakenNames)
  rw [substituteCube_fromBasic, substituteCube_fromBasic] at sandwich
  exact sandwich.symm.trans (pruneInconsistent_eq_of_live ((live_prune term).weaken))

/-- Native substitution does not create or alter face literals.
    The inserted terms are pruned independently of their arguments. -/
theorem pruneInconsistent_replace (term : Expr source d) (env : Fin source → Expr target d) :
    pruneInconsistent (replace env term) =
      replace (fun i => pruneInconsistent (env i)) (pruneInconsistent term) := by
  exact Expr.rec
    (motive_1 := fun d term => ∀ {target} (env : Fin source → Expr target d),
      pruneInconsistent (replace env term) =
        replace (fun i => pruneInconsistent (env i)) (pruneInconsistent term))
    (motive_2 := fun d side => ∀ {target} (env : Fin source → Expr target d),
      pruneInconsistentSide (replaceSystem env side) =
        replaceSystem (fun i => pruneInconsistent (env i)) (pruneInconsistentSide side))
    (by intros; rfl) (by intros; rfl)
    (by intro _ _ ih _ env; exact congrArg Expr.succ (ih env))
    (by intro _ _ ih _ env; exact congrArg Expr.pred (ih env))
    (by
      intro _ cap side capIH sideIH _ env
      simp only [replace, pruneInconsistent, capIH env, sideIH env])
    (by intros; rfl)
    (by
      intro _ face line tail lineIH tailIH _ env
      have fresh : (fun i => pruneInconsistent (weaken (env i))) =
          (fun i => weaken (pruneInconsistent (env i))) := funext (fun i => pruneInconsistent_weaken (env i))
      cases kept : consistentB (signed face)
      · simp only [replaceSystem, pruneInconsistentSide, kept, Bool.false_eq_true, ite_false, tailIH env]
      · simp only [replaceSystem, pruneInconsistentSide, kept, ite_true,
          lineIH (fun i => weaken (env i)), fresh, tailIH env])
    term env

private theorem evaluateUniform_weaken (term : Expr v d) (typed : Typed term) (live : Live term) :
    evaluateUniform (weaken term) = weaken (evaluateUniform term) := by
  simpa only [weaken, substituteCube_fromBasic] using
    evaluateUniform_substituteCube term typed live (CubeSub.fromBasic weakenNames)

private theorem evaluateUniform_replace_applyPred (term : Expr source d) (env : Fin source → Expr target d) :
    evaluateUniform (replace env (applyPred term)) =
      applyPred (evaluateUniform (replace env term)) := by
  cases term <;> rfl

/-- Numeric dispatch may be postponed until after ordinary replacement.
    Any new exposed constructor is then handled by uniform evaluation. -/
private theorem evaluateUniform_replace_dispatch (cap : Expr source d) (side : System source d)
    (ready : ReadyBox cap side) (env : Fin source → Expr target d) :
    evaluateUniform (replace env (dispatch cap side)) =
      evaluateUniform (replace env (.box cap side)) := by
  have bySize (size : Nat) : ∀ (cap : Expr source d) (side : System source d), cap.nodes = size →
      ReadyBox cap side → evaluateUniform (replace env (dispatch cap side)) =
        evaluateUniform (replace env (.box cap side)) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro cap side counted ready
      cases ready.capReady with
      | zero =>
        have allZero := (System.allZero_iff _).mp ready.allZero
        have stillZero : ((replaceSystem env side).mapLines evaluateUniform).allZero = true := by
          apply (System.allZero_iff _).mpr
          intro row member
          rw [System.map_entries, replaceSystem_entries, List.map_map] at member
          obtain ⟨original, inSide, rfl⟩ := List.mem_map.mp member
          dsimp only [Function.comp_def]
          rw [allZero original inSide]
          rfl
        rw [dispatch_at_zero side ready.allZero]
        change .zero = dispatch .zero (evaluateUniformSide (replaceSystem env side))
        rw [evaluateUniformSide_map]
        exact (dispatch_at_zero _ stillZero).symm
      | @succ cap capReady =>
        obtain ⟨earlier, found, earlierReady⟩ := ready.predecessors capReady
        have less : cap.nodes < size := by rw [← counted]; simp [Expr.nodes]
        calc
          evaluateUniform (replace env (dispatch (.succ cap) side)) =
              .succ (evaluateUniform (replace env (dispatch cap earlier))) := by
            rw [dispatch_at_succ _ found]
            rfl
          _ = .succ (evaluateUniform (replace env (.box cap earlier))) :=
            congrArg Expr.succ (smaller _ less _ _ rfl earlierReady)
          _ = evaluateUniform (.box (.succ (replace env cap)) ((replaceSystem env earlier).mapLines Expr.succ)) :=
            (evaluateUniform_successorBox _ _).symm
          _ = evaluateUniform (replace env (.box (.succ cap) side)) := by
            rw [System.predecessors_sound found]
            change _ = evaluateUniform (.box (.succ (replace env cap))
              (replaceSystem env (earlier.mapLines Expr.succ)))
            rw [replaceSystem_successors]
      | neutral neutral =>
        rw [dispatch_at_neutral neutral]
  exact bySize cap.nodes cap side rfl ready

end NatCubical.BoundSides

namespace NatCubical.BoundSides

private theorem uniformSide_fixed (side : System v d)
    (fixed : ∀ row ∈ side.entries, evaluateUniform row.2 = row.2) :
    evaluateUniformSide side = side := by
  rw [evaluateUniformSide_map]
  apply System.entries_injective
  rw [System.map_entries]
  calc
    side.entries.map (fun row => (row.1, evaluateUniform row.2)) = side.entries.map id := by
      apply List.map_congr_left
      intro row member
      exact Prod.ext rfl (fixed row member)
    _ = side.entries := List.map_id _

private theorem Neutral.uniform_fixed {term : Expr v d} (neutral : Neutral term) :
    evaluateUniform term = term := by
  induction neutral with
  | var => rfl
  | pred child ih =>
    rw [evaluateUniform, ih]
    cases child <;> rfl
  | @box _ cap side capNeutral _ capIH sideIH =>
    rw [evaluateUniform, capIH, uniformSide_fixed side sideIH]
    cases capNeutral <;> rfl

/-- The auxiliary evaluator leaves every observation-ready value unchanged. -/
theorem ObservationReady.uniform_fixed {term : Expr v d} (ready : ObservationReady term) :
    evaluateUniform term = term := by
  induction ready with
  | zero => rfl
  | succ _ ih => exact congrArg Expr.succ ih
  | neutral neutral => exact neutral.uniform_fixed

private theorem evaluateUniformSide_replace_congr (side : System source d)
    (env next : Fin source → Expr target d)
    (lines : ∀ row ∈ side.entries,
      evaluateUniform (replace (liftEnv env) row.2) =
        evaluateUniform (replace (liftEnv next) (evaluateUniform row.2))) :
    evaluateUniformSide (replaceSystem env side) =
      evaluateUniformSide (replaceSystem next (evaluateUniformSide side)) := by
  apply System.entries_injective
  simp only [evaluateUniformSide_map, System.map_entries, replaceSystem_entries, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro row member
  exact Prod.ext rfl (lines row member)

/-- Normalizing the operation and its ordinary replacement values
    before replacement gives the same uniform result. -/
theorem evaluateUniform_replace (term : Expr source d) (typed : Typed term) (live : Live term)
    (env : Fin source → Expr target d) (envTyped : ∀ i, Typed (env i)) (envLive : ∀ i, Live (env i)) :
    evaluateUniform (replace env term) =
      evaluateUniform (replace (fun i => evaluateUniform (env i)) (evaluateUniform term)) := by
  exact Expr.rec
    (motive_1 := fun d term => Typed term → Live term → ∀ {target} (env : Fin source → Expr target d),
      (∀ i, Typed (env i)) → (∀ i, Live (env i)) →
      evaluateUniform (replace env term) =
        evaluateUniform (replace (fun i => evaluateUniform (env i)) (evaluateUniform term)))
    (motive_2 := fun d side => ∀ row ∈ side.entries, Typed row.2 → Live row.2 →
      ∀ {target} (env : Fin source → Expr target (d+1)),
        (∀ i, Typed (env i)) → (∀ i, Live (env i)) →
        evaluateUniform (replace env row.2) =
          evaluateUniform (replace (fun i => evaluateUniform (env i)) (evaluateUniform row.2)))
    (by intros; rfl)
    (by
      intro _ name _ _ _ env typed live
      exact (evaluateUniform_ready (env name) (typed name) (live name)).uniform_fixed.symm)
    (by
      intro _ term ih typed live _ env envTyped envLive
      exact congrArg Expr.succ (ih typed.unSucc live env envTyped envLive))
    (by
      intro _ term ih typed live _ env envTyped envLive
      cases typed with
      | pred innerTyped =>
        change applyPred (evaluateUniform (replace env term)) =
          evaluateUniform (replace (fun i => evaluateUniform (env i)) (applyPred (evaluateUniform term)))
        rw [evaluateUniform_replace_applyPred, ih innerTyped live env envTyped envLive])
    (by
      intro d cap side capIH sideIH typed live _ env envTyped envLive
      let next := fun i => evaluateUniform (env i)
      have capEq := capIH typed.cap live.1 env envTyped envLive
      have sides : evaluateUniformSide (replaceSystem env side) =
          evaluateUniformSide (replaceSystem next (evaluateUniformSide side)) := by
        apply evaluateUniformSide_replace_congr
        intro row member
        have lineTyped : Typed row.2 := by
          cases typed with
          | box _ lines _ _ _ _ => exact lines row member
        have result := sideIH row member lineTyped (LiveRows.member live.2 member).2 (liftEnv env)
          (fun i => (envTyped i).substitute weakenNames) (fun i => (envLive i).weaken)
        have shifted : (fun i => evaluateUniform (liftEnv env i)) = liftEnv next :=
          funext (fun i => evaluateUniform_weaken (env i) (envTyped i) (envLive i))
        rw [shifted] at result
        exact result
      have normalized : ReadyBox (evaluateUniform cap) (evaluateUniformSide side) := by
        rw [evaluateUniformSide_map]
        exact ReadyBox.uniform typed live
      change dispatch (evaluateUniform (replace env cap)) (evaluateUniformSide (replaceSystem env side)) =
        evaluateUniform (replace next (dispatch (evaluateUniform cap) (evaluateUniformSide side)))
      rw [capEq, sides,
        evaluateUniform_replace_dispatch _ _ normalized next]
      rfl)
    (by intro _ _ member; cases member)
    (by
      intro _ face line tail lineIH tailIH row member typed live target env envTyped envLive
      rcases List.mem_cons.mp member with rfl | inTail
      · exact lineIH typed live env envTyped envLive
      · exact tailIH row inTail typed live env envTyped envLive)
    term typed live env envTyped envLive

theorem pruneInconsistent_prepareUniform (term : Expr v d) (typed : Typed term) :
    pruneInconsistent (prepareUniform term) = prepareUniform term := by
  have live := live_prune term
  have prunedTyped := (pruneInconsistent_sound [] typed).typed.right
  have agrees := AllRowsAgree.of_typed_live prunedTyped live
  unfold prepareUniform
  rw [← evaluateUniform_pruneInconsistent agrees, pruneInconsistent_eq_of_live live]

/-- The hereditary replacement law for checked Nat codes. The equality
    is literal, with the same written side order and ordinary arity. -/
theorem prepareUniform_replace (term : Expr source d) (typed : Typed term)
    (env : Fin source → Expr target d) (envTyped : ∀ i, Typed (env i)) :
    prepareUniform (replace env term) =
      prepareUniform (replace (fun i => prepareUniform (env i)) (prepareUniform term)) := by
  let readyEnv := fun i => prepareUniform (env i)
  have payload :=
    evaluateUniform_replace (pruneInconsistent term) (pruneInconsistent_sound [] typed).typed.right
      (live_prune term) (fun i => pruneInconsistent (env i))
      (fun i => (pruneInconsistent_sound [] (envTyped i)).typed.right)
      (fun i => live_prune (env i))
  have environmentFixed : (fun i => pruneInconsistent (readyEnv i)) = readyEnv :=
    funext (fun i => pruneInconsistent_prepareUniform _ (envTyped i))
  calc
    prepareUniform (replace env term) =
        evaluateUniform (replace (fun i => pruneInconsistent (env i)) (pruneInconsistent term)) :=
      congrArg evaluateUniform (pruneInconsistent_replace term env)
    _ = evaluateUniform (replace readyEnv (prepareUniform term)) := payload
    _ = prepareUniform (replace readyEnv (prepareUniform term)) := by
      change evaluateUniform (replace readyEnv (prepareUniform term)) =
        evaluateUniform (pruneInconsistent (replace readyEnv (prepareUniform term)))
      rw [pruneInconsistent_replace, environmentFixed, pruneInconsistent_prepareUniform _ typed]

end NatCubical.BoundSides

namespace NatCubical.BoundSides

private theorem Neutral.renameOrdinary {term : Expr source d} (neutral : Neutral term)
    (names : Fin source → Fin target) : Neutral (replace (fun i => .var (names i)) term) := by
  exact Neutral.rec
    (motive := fun {_} term _ => ∀ {target} (names : Fin source → Fin target),
      Neutral (replace (fun i => .var (names i)) term))
    (by intro _ name _ names; exact .var (names name))
    (by intro _ _ _ ih _ names; exact .pred (ih names))
    (by
      intro _ cap side _ _ capIH lineIH _ names
      refine .box (capIH names) ?_
      intro row member
      rw [replaceSystem_entries] at member
      obtain ⟨original, inSide, rfl⟩ := List.mem_map.mp member
      exact lineIH original inSide names)
    neutral names

private theorem ObservationReady.renameOrdinary {term : Expr source d} (ready : ObservationReady term)
    (names : Fin source → Fin target) : ObservationReady (replace (fun i => .var (names i)) term) := by
  induction ready with
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | neutral neutral => exact .neutral (neutral.renameOrdinary names)

/-- Injectivity of an ordinary renaming is unnecessary. Replacing each
    variable by a variable preserves the prepared syntax literally. -/
theorem prepareUniform_renameOrdinary (term : Expr source d) (typed : Typed term)
    (names : Fin source → Fin target) :
    prepareUniform (replace (fun i => .var (names i)) term) =
      replace (fun i => .var (names i)) (prepareUniform term) := by
  have prepared := prepareUniform_replace term typed (fun i => .var (names i)) (fun _ => .var _)
  change prepareUniform (replace (fun i => .var (names i)) term) =
    prepareUniform (replace (fun i => .var (names i)) (prepareUniform term)) at prepared
  have pruned := pruneInconsistent_replace (prepareUniform term) (fun i => .var (names i))
  rw [pruneInconsistent_prepareUniform term typed] at pruned
  change pruneInconsistent (replace (fun i => .var (names i)) (prepareUniform term)) =
    replace (fun i => .var (names i)) (prepareUniform term) at pruned
  rw [prepared]
  change evaluateUniform (pruneInconsistent (replace (fun i => .var (names i)) (prepareUniform term))) =
    replace (fun i => .var (names i)) (prepareUniform term)
  rw [pruned]
  exact ((prepareUniform_ready term typed).renameOrdinary names).uniform_fixed

end NatCubical.BoundSides
