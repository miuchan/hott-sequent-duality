import NatBoundComplete

namespace NatCubical.BoundSides

open CCHMGeometry

/-- The arithmetic sublanguage has variables, zero, successor and predecessor. -/
def boxFree : Expr v d → Bool
  | .zero | .var _ => true
  | .succ term | .pred term => boxFree term
  | .box _ _ => false

private inductive Arithmetic (v : Nat) where
  | constant (number : Nat)
  | shifting (name : Fin v) (predecessors successors : Nat)

private def Arithmetic.run (env : Fin v → Nat) : Arithmetic v → Nat
  | .constant number => number
  | .shifting name predecessors successors => successors + (env name - predecessors)

private def repeatPred (term : Expr v d) : Nat → Expr v d
  | 0 => term
  | n+1 => .pred (repeatPred term n)

private def repeatSucc (term : Expr v d) : Nat → Expr v d
  | 0 => term
  | n+1 => .succ (repeatSucc term n)

private def Arithmetic.reify : Arithmetic v → Expr v d
  | .constant number => numeral number
  | .shifting name predecessors successors =>
    repeatSucc (repeatPred (.var name) predecessors) successors

private theorem readNat_repeatPred (env : Fin v → Nat) (term : Expr v d) (n : Nat) :
    readNat env (repeatPred term n) = readNat env term - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [repeatPred, readNat, ih, Nat.pred_eq_sub_one, Nat.sub_sub]

private theorem readNat_repeatSucc (env : Fin v → Nat) (term : Expr v d) (n : Nat) :
    readNat env (repeatSucc term n) = n + readNat env term := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih => simp only [repeatSucc, readNat, ih, Nat.succ_add]

private theorem readNat_arithmetic (env : Fin v → Nat) (code : Arithmetic v) :
    readNat env (code.reify : Expr v d) = code.run env := by
  cases code with
  | constant n =>
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  | shifting name predecessors successors =>
    simp only [Arithmetic.reify, Arithmetic.run, readNat_repeatSucc, readNat_repeatPred, readNat]

private theorem Arithmetic.run_injective {left right : Arithmetic v}
    (same : ∀ env, left.run env = right.run env) : left = right := by
  cases left <;> cases right
  case constant.constant first second =>
    exact congrArg Arithmetic.constant (same (fun _ => 0))
  case constant.shifting number name predecessors successors =>
    have atZero := same (fun _ => 0)
    have raised := same (fun _ => predecessors+1)
    simp only [Arithmetic.run, Nat.zero_sub, Nat.add_zero] at atZero raised
    omega
  case shifting.constant name predecessors successors number =>
    have atZero := same (fun _ => 0)
    have raised := same (fun _ => predecessors+1)
    simp only [Arithmetic.run, Nat.zero_sub, Nat.add_zero] at atZero raised
    omega
  case shifting.shifting x p a y q b =>
    have bases : a = b := by simpa [Arithmetic.run] using same (fun _ => 0)
    have variables : x = y := by
      by_cases equal : x = y
      · exact equal
      · have tested := same (fun i => if i = x then p+1 else 0)
        simp [Arithmetic.run, Ne.symm equal] at tested
        omega
    subst y
    subst b
    have tested := same (fun _ => max p q + 1)
    simp only [Arithmetic.run] at tested
    have lp := Nat.le_max_left p q
    have lq := Nat.le_max_right p q
    have cutoffs : p = q := by omega
    subst q
    rfl

private theorem Normal.boxFree_arithmetic {term : Expr v d} (normal : Normal term)
    (free : boxFree term = true) : ∃ code : Arithmetic v, code.reify = term := by
  induction normal with
  | zero => exact ⟨.constant 0, rfl⟩
  | var name => exact ⟨.shifting name 0 0, rfl⟩
  | succ childTyped ih =>
    obtain ⟨code, rfl⟩ := ih free
    cases code with
    | constant n => exact ⟨.constant (n+1), rfl⟩
    | shifting name predecessors successors => exact ⟨.shifting name predecessors (successors+1), rfl⟩
  | pred childTyped blocked ih =>
    obtain ⟨code, rfl⟩ := ih free
    cases code with
    | constant n =>
      cases n
      all_goals exact False.elim blocked
    | shifting name predecessors successors =>
      cases successors with
      | zero => exact ⟨.shifting name (predecessors+1) 0, rfl⟩
      | succ n => exact False.elim blocked
  | box => cases free

private theorem applyPred_blocked {term : Expr v d} (blocked : PredBlocked term) :
    applyPred term = .pred term := by
  cases term
  all_goals first | rfl | exact False.elim blocked

theorem Normal.observe_boxFree {term : Expr v d} (normal : Normal term)
    (free : boxFree term = true) (chart : Profile d) : observe chart term = term := by
  induction normal with
  | zero => rw [observe.eq_def]
  | var name => rw [observe.eq_def]
  | succ childNormal ih =>
    rw [observe.eq_def]
    exact congrArg Expr.succ (ih free chart)
  | @pred _ child childNormal blocked ih =>
    rw [observe.eq_def]
    change applyPred (observe chart child) = .pred child
    rw [ih free chart, applyPred_blocked blocked]
  | box => cases free

theorem Normal.checkObserved_boxFree_refl {term : Expr v d} (normal : Normal term)
    (free : boxFree term = true) (chart : Profile d) : checkObserved chart term term = true := by
  have bySize (size : Nat) : ∀ {d} (term : Expr v d), term.nodes = size →
      Normal term → boxFree term = true → ∀ chart : Profile d, checkObserved chart term term = true := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d term counted normal free p
      rw [checkObserved.eq_def, normal.observe_boxFree free]
      cases consistentB (signed p)
      · rfl
      · cases term with
        | zero => simp
        | var name => simp
        | succ child =>
          have childLess : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
          exact smaller _ childLess _ rfl normal.unSucc free p
        | pred child =>
          have childLess : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
          cases normal with
          | pred childNormal _ => exact smaller _ childLess _ rfl childNormal free p
        | box _ _ => cases free
  exact bySize term.nodes term rfl normal free chart

private theorem chartPreparedValue_readNat (chart : Profile d) {term : Expr v d} (typed : Typed term)
    (env : Fin v → Nat) : readNat env (chartPreparedValue chart term) = readNat env term := by
  have prepared := preparedValue_sound [] (typed.substitute (Sub.forChart chart))
  exact (prepared.readNat (by simp [Consistent, signed]) env).symm.trans (readNat_substitute env term _)

private theorem chartPreparedValue_normal (chart : Profile d) (term : Expr v d) :
    Normal (chartPreparedValue chart term) :=
  evaluate_normal _

/-- In this domain the checker accepts exactly the typed source equations.
    Raw inputs may include boxes, provided none remain after preparation
    on the specified chart. -/
theorem checkEqn_prepared_boxFree_iff (chart : Profile d) {left right : Expr v d}
    (leftTyped : Typed left) (rightTyped : Typed right)
    (leftFree : boxFree (chartPreparedValue chart left) = true)
    (rightFree : boxFree (chartPreparedValue chart right) = true) :
    checkEqn chart left right = true ↔ Eqn chart left right := by
  refine ⟨checkEqn_sound chart leftTyped rightTyped, ?_⟩
  intro eq
  apply (checkEqn_success _ _ _).mpr
  by_cases valid : Consistent (signed chart)
  · right
    have normalLeft := chartPreparedValue_normal chart left
    have normalRight := chartPreparedValue_normal chart right
    obtain ⟨a, leftEq⟩ := normalLeft.boxFree_arithmetic leftFree
    obtain ⟨b, rightEq⟩ := normalRight.boxFree_arithmetic rightFree
    have same (env : Fin v → Nat) : a.run env = b.run env := by
      rw [← readNat_arithmetic (d := d) env a, ← readNat_arithmetic (d := d) env b, leftEq, rightEq]
      exact (chartPreparedValue_readNat chart leftTyped env).trans
        ((eq.readNat valid env).trans (chartPreparedValue_readNat chart rightTyped env).symm)
    have equal := leftEq.symm.trans ((congrArg (Arithmetic.reify (d := d)) (Arithmetic.run_injective same)).trans rightEq)
    rw [← equal]
    exact normalLeft.checkObserved_boxFree_refl leftFree chart
  · exact Or.inl valid

/-- A residual open expression. Any composition it retains has a
    neutral cap and whole neutral side lines. Full faces are allowed
    here, since a cube substitution may activate a previously dormant row. -/
inductive Neutral {v : Nat} : {d : Nat} → Expr v d → Prop
  | var (name : Fin v) : Neutral (.var name : Expr v d)
  | pred : Neutral term → Neutral (.pred term)
  | box : Neutral (cap : Expr v d) → (∀ row ∈ side.entries, Neutral row.2) → Neutral (.box cap side)

theorem Neutral.readNat_zero {term : Expr v d} (neutral : Neutral term) :
    readNat (fun _ => 0) term = 0 := by
  induction neutral with
  | var _ => rfl
  | pred _ ih =>
    simp only [readNat, ih, Nat.pred_zero]
  | box _ _ capIH _ => exact capIH

theorem Neutral.dependent {term : Expr v d} (neutral : Neutral term) :
    readbackIndependent term = false := by
  induction neutral with
  | var _ => rfl
  | pred _ ih => exact ih
  | box _ _ capIH _ => exact capIH

private theorem Neutral.applyPred_eq {term : Expr v d} (neutral : Neutral term) :
    applyPred term = .pred term := by
  cases neutral <;> rfl

theorem Neutral.substituteCube {term : Expr v d} (neutral : Neutral term) (sub : CubeSub d e) :
    Neutral (BoundSides.substituteCube sub term) := by
  exact Neutral.rec (motive := fun {d} term _ => ∀ {e} (sub : CubeSub d e),
      Neutral (BoundSides.substituteCube sub term))
    (by intro _ name _ _; exact .var name)
    (by intro _ _ _ ih _ next; exact .pred (ih next))
    (by
      intro _ cap side _ _ capIH rowIH _ next
      refine .box (capIH next) ?_
      intro row member
      obtain ⟨original, inSide, _, lineEq⟩ := substituteCubeSide_origin member
      rw [← lineEq]
      exact rowIH original inSide next.lift)
    neutral sub

theorem Neutral.closeAt {term : Expr v (d+1)} (neutral : Neutral term) (endpoint : Bool) :
    Neutral (BoundSides.closeAt endpoint term) := by
  unfold BoundSides.closeAt
  rw [← substituteCube_fromBasic]
  exact neutral.substituteCube _

theorem Neutral.observe {term : Expr v d} (neutral : Neutral term) (chart : Profile d) :
    Neutral (BoundSides.observe chart term) := by
  have bySize (size : Nat) : ∀ (term : Expr v d), term.nodes = size →
      Neutral term → Neutral (BoundSides.observe chart term) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro term counted neutral
      cases neutral with
      | var name =>
        rw [BoundSides.observe.eq_def]
        exact .var name
      | @pred _ child childNeutral =>
        have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
        have ready := smaller _ less child rfl childNeutral
        rw [BoundSides.observe.eq_def]
        change Neutral (applyPred (BoundSides.observe chart child))
        rw [ready.applyPred_eq]
        exact .pred ready
      | @box _ cap side capReady rowReady =>
        cases selected : selectedLine chart side with
        | none =>
          rw [observe_dormant _ _ _ selected]
          exact .box capReady rowReady
        | some branch =>
          rw [observe_forced _ _ _ selected]
          have member := (selectedLine_sound selected).1
          have inSide := System.nodes_of_member member
          have closed : (BoundSides.closeAt true branch.2).nodes ≤ branch.2.nodes :=
            substitute_nodes branch.2 (Sub.close true)
          have less : (BoundSides.closeAt true branch.2).nodes < size := by
            rw [← counted]
            simp only [Expr.nodes]
            omega
          exact smaller _ less _ rfl ((rowReady branch member).closeAt true)
  exact bySize term.nodes term rfl neutral

/-- All successor constructors lie above a residual neutral expression
    or above zero. Substitutions and observations preserve this shape. -/
inductive ObservationReady {v : Nat} : {d : Nat} → Expr v d → Prop
  | zero : ObservationReady (.zero : Expr v d)
  | succ : ObservationReady term → ObservationReady (.succ term)
  | neutral : Neutral term → ObservationReady term

theorem ObservationReady.substituteCube {term : Expr v d} (ready : ObservationReady term)
    (sub : CubeSub d e) : ObservationReady (BoundSides.substituteCube sub term) := by
  induction ready with
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | neutral neutral => exact .neutral (neutral.substituteCube sub)

theorem ObservationReady.observe {term : Expr v d} (ready : ObservationReady term)
    (chart : Profile d) : ObservationReady (BoundSides.observe chart term) := by
  induction ready with
  | zero => rw [BoundSides.observe.eq_def]; exact .zero
  | succ _ ih => rw [BoundSides.observe.eq_def]; exact .succ ih
  | neutral neutral => exact .neutral (neutral.observe chart)

theorem ObservationReady.zero_of_readNat_zero {term : Expr v d}
    (ready : ObservationReady term) (zero : ∀ env, readNat env term = 0) : term = .zero := by
  cases ready with
  | zero => rfl
  | succ _ => cases zero (fun _ => 0)
  | neutral neutral =>
    have independent := (readbackIndependent_iff _).mpr (fun env => (zero env).trans (zero _).symm)
    rw [neutral.dependent] at independent
    cases independent

theorem ObservationReady.succ_of_positive {term : Expr v d}
    (ready : ObservationReady term) (positive : 0 < readNat (fun _ => 0) term) :
    ∃ previous, term = .succ previous ∧ ObservationReady previous := by
  cases ready with
  | zero => cases positive
  | succ ready => exact ⟨_, rfl, ready⟩
  | neutral neutral =>
    rw [neutral.readNat_zero] at positive
    cases positive

theorem ObservationReady.neutral_of_same {term : Expr v d} {cap : Expr v e}
    (ready : ObservationReady term) (neutralCap : Neutral cap)
    (same : ∀ env, readNat env term = readNat env cap) : Neutral term := by
  cases ready with
  | zero =>
    have constant (env : Fin v → Nat) : readNat env cap = readNat (fun _ => 0) cap := by
      have here := same env
      have baseline := same (fun _ => 0)
      change 0 = _ at here baseline
      exact here.symm.trans baseline
    have independent := (readbackIndependent_iff _).mpr constant
    rw [neutralCap.dependent] at independent
    cases independent
  | succ ready =>
    have impossible := (same (fun _ => 0)).trans neutralCap.readNat_zero
    cases impossible
  | neutral neutral => exact neutral

theorem ObservationReady.applyPred {term : Expr v d} (ready : ObservationReady term) :
    ObservationReady (BoundSides.applyPred term) := by
  cases ready with
  | zero => exact .zero
  | succ earlier => exact earlier
  | neutral neutral =>
    rw [neutral.applyPred_eq]
    exact .neutral (.pred neutral)

theorem dispatch_ready (cap : Expr v d) (side : System v d) (ready : ObservationReady cap)
    (lines : ∀ row ∈ side.entries, ObservationReady row.2)
    (same : ∀ row ∈ side.entries, ∀ env, readNat env row.2 = readNat env cap) :
    ObservationReady (dispatch cap side) := by
  induction ready generalizing side with
  | zero =>
    have allZero : side.allZero = true := (System.allZero_iff _).mpr
      (fun row member => (lines row member).zero_of_readNat_zero (same row member))
    rw [dispatch.eq_def]
    simpa only [allZero, ite_true] using (ObservationReady.zero : ObservationReady (.zero : Expr v d))
  | @succ cap capReady ih =>
    obtain ⟨earlier, found, rests⟩ := predecessors_satisfy side
      (fun child => ObservationReady child ∧ ∀ env, readNat env child = readNat env cap) (by
        intro row member
        have positive : 0 < readNat (fun _ => 0) row.2 := by
          rw [same row member]
          exact Nat.zero_lt_succ _
        obtain ⟨previous, shape, previousReady⟩ := (lines row member).succ_of_positive positive
        refine ⟨previous, shape, previousReady, ?_⟩
        intro env
        have both := same row member env
        rw [shape] at both
        exact Nat.succ.inj both)
    have previousReady := ih earlier (fun row member => (rests row member).1)
      (fun row member => (rests row member).2)
    rw [dispatch.eq_def]
    change ObservationReady (match side.predecessors with
      | some previous => Expr.succ (dispatch cap previous)
      | none => Expr.box (.succ cap) side)
    rw [found]
    exact .succ previousReady
  | @neutral cap neutralCap =>
    have allNeutral (row : Profile d × Expr v (d+1)) (member : row ∈ side.entries) :
        Neutral row.2 :=
      ObservationReady.neutral_of_same (cap := cap) (lines row member) neutralCap (same row member)
    have retains : dispatch cap side = .box cap side := by
      cases neutralCap <;> rw [dispatch.eq_def]
    rw [retains]
    exact .neutral (.box neutralCap allNeutral)

private theorem evaluate_readNat (term : Expr v d) (typed : Typed term) (env : Fin v → Nat) :
    readNat env (evaluate term) = readNat env term :=
  ((evaluate_sound term typed []).readNat (by simp [Consistent, signed]) env).symm

theorem evaluate_ready (term : Expr v d) (typed : Typed term) (live : Live term) :
    ObservationReady (evaluate term) := by
  have bySize (size : Nat) : ∀ {d} (term : Expr v d), term.nodes = size →
      Typed term → Live term → ObservationReady (evaluate term) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d term counted typed live
      cases term with
      | zero => rw [evaluate.eq_def]; exact .zero
      | var name => rw [evaluate.eq_def]; exact .neutral (.var name)
      | succ child =>
        have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [evaluate.eq_def]
        exact .succ (smaller _ less _ rfl typed.unSucc live)
      | pred child =>
        have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
        cases typed with
        | pred childTyped =>
          rw [evaluate.eq_def]
          exact (smaller _ less _ rfl childTyped live).applyPred
      | box cap side =>
        cases full : side.full with
        | some line =>
          rw [evaluate_full cap side full]
          have member := System.full_member full
          have inSide := System.nodes_of_member member
          have closed : (closeAt true line).nodes ≤ line.nodes := substitute_nodes line (Sub.close true)
          have less : (closeAt true line).nodes < size := by
            rw [← counted]
            simp only [Expr.nodes]
            omega
          exact smaller _ less _ rfl (typed.upper ([], line) member)
            ((LiveRows.member live.2 member).2.closeAt true)
        | none =>
          rw [evaluate_no_full cap side full]
          have less : cap.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
          have lineTyped : ∀ row ∈ side.entries, Typed row.2 := by
            cases typed with
            | box _ lines _ _ _ _ => exact lines
          apply dispatch_ready _ _ (smaller _ less _ rfl typed.cap live.1)
          · intro row member
            rw [System.map_entries] at member
            obtain ⟨original, originIn, rfl⟩ := List.mem_map.mp member
            have inSide := System.nodes_of_member originIn
            have less : original.2.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
            exact smaller _ less _ rfl (lineTyped original originIn) (LiveRows.member live.2 originIn).2
          · intro row member env
            rw [System.map_entries] at member
            obtain ⟨original, originIn, rfl⟩ := List.mem_map.mp member
            have valid := (LiveRows.member live.2 originIn).1
            exact (evaluate_readNat _ (lineTyped original originIn) env).trans
              ((typed.readNat_rows env original originIn valid).symm.trans (evaluate_readNat _ typed.cap env).symm)
  exact bySize term.nodes term rfl typed live

/-- Every prepared well-typed term satisfies the observation grammar.
    Its surviving boxes have neutral caps and neutral side lines. -/
theorem chartPreparedValue_ready (chart : Profile d) {term : Expr v d} (typed : Typed term) :
    ObservationReady (chartPreparedValue chart term) := by
  let restricted := specializeToChart chart term
  have restrictedTyped : Typed restricted := typed.substitute (Sub.forChart chart)
  have pruned := pruneInconsistent_sound [] restrictedTyped
  exact evaluate_ready _ pruned.typed.right (live_prune restricted)

private theorem Neutral.leadingSuccessors_zero {term : Expr v d} (neutral : Neutral term) :
    leadingSuccessors term = 0 := by
  cases neutral <;> rfl

theorem ObservationReady.observe_leadingSuccessors {term : Expr v d}
    (ready : ObservationReady term) (chart : Profile d) :
    leadingSuccessors (BoundSides.observe chart term) = leadingSuccessors term := by
  induction ready with
  | zero => rw [BoundSides.observe.eq_def]
  | succ _ ih =>
    rw [BoundSides.observe.eq_def]
    exact congrArg Nat.succ ih
  | neutral neutral =>
    exact (neutral.observe chart).leadingSuccessors_zero.trans neutral.leadingSuccessors_zero.symm

/-- Observation on an arbitrarily refined chart cannot expose an additional
    successor constructor once a typed term has been prepared. -/
theorem observe_prepared_leadingSuccessors (initial refined : Profile d) {term : Expr v d}
    (typed : Typed term) :
    leadingSuccessors (observe refined (chartPreparedValue initial term)) =
      readNat (fun _ => 0) term :=
  ((chartPreparedValue_ready initial typed).observe_leadingSuccessors refined).trans
    (chartPreparedValue_leadingSuccessors initial typed)

private theorem covers_append {chart left right : Profile d}
    (leftCovered : Covers chart left) (rightCovered : Covers chart right) :
    Covers chart (left ++ right) := by
  intro literal member
  rcases List.mem_append.mp member with onLeft | onRight
  · exact leftCovered literal onLeft
  · exact rightCovered literal onRight

theorem selectedLine_active_iff (chart : Profile d) (side : System v d) :
    (selectedLine chart side).isSome = true ↔
      ∃ row ∈ side.entries, Covers chart row.1 := by
  simp only [selectedLine, List.find?_isSome, coversB_iff]

/-- Compatible row matching preserves activity under every chart
    refinement, even if the order changes the selected row. -/
theorem selectedLine_scoped_activity {left right : System v d} {scope chart : Profile d}
    (refined : Covers chart scope) (valid : Consistent (signed chart))
    (forward : ∀ row ∈ left.entries, Consistent (signed (scope ++ row.1)) →
      CoveredRow right (scope ++ row.1))
    (backward : ∀ row ∈ right.entries, Consistent (signed (scope ++ row.1)) →
      CoveredRow left (scope ++ row.1)) :
    (selectedLine chart left).isSome = true ↔ (selectedLine chart right).isSome = true := by
  rw [selectedLine_active_iff, selectedLine_active_iff]
  have transfer {source target : System v d}
      (matchesRow : ∀ row ∈ source.entries, Consistent (signed (scope ++ row.1)) →
        CoveredRow target (scope ++ row.1))
      (active : ∃ row ∈ source.entries, Covers chart row.1) :
      ∃ row ∈ target.entries, Covers chart row.1 := by
    obtain ⟨row, member, onRow⟩ := active
    have visible := covers_append refined onRow
    let other := matchesRow row member (visible.consistent valid)
    exact ⟨(other.face, other.line), other.member, visible.trans other.covers⟩
  exact ⟨transfer forward, transfer backward⟩

/-- Any two rows active on the same chart have equal whole open lines
    there, so an endpoint comparison may use either selected row. -/
theorem Typed.active_lines_agree {cap : Expr v d} {side : System v d} {chart : Profile d}
    (typed : Typed (.box cap side)) {left right : Profile d × Expr v (d+1)}
    (leftMember : left ∈ side.entries) (rightMember : right ∈ side.entries)
    (leftActive : Covers chart left.1) (rightActive : Covers chart right.1) :
    Eqn (liftProfile chart) left.2 right.2 := by
  cases typed with
  | box _ _ _ _ _ overlap =>
    exact (overlap left leftMember right rightMember).restrict (covers_append leftActive rightActive).lift

/-- Observe on a chart while allowing any active row to be selected.
    An inactive box and its still-open side lines are retained. -/
inductive ChartView {v d : Nat} (chart : Profile d) : Expr v d → Expr v d → Prop
  | zero : ChartView chart .zero .zero
  | var (name : Fin v) : ChartView chart (.var name) (.var name)
  | succ : ChartView chart term result → ChartView chart (.succ term) (.succ result)
  | pred : ChartView chart term result → ChartView chart (.pred term) (applyPred result)
  | dormant : selectedLine chart side = none →
      ChartView chart (.box cap side) (.box cap side)
  | active : branch ∈ side.entries → Covers chart branch.1 →
      ChartView chart (closeAt true branch.2) result →
      ChartView chart (.box cap side) result

private theorem applyPred_nodes_bound (term : Expr v d) : (applyPred term).nodes ≤ term.nodes + 1 := by
  cases term <;> simp [applyPred, Expr.nodes] <;> omega

theorem ChartView.nodes {chart : Profile d} {term result : Expr v d} (view : ChartView chart term result) :
    result.nodes ≤ term.nodes := by
  induction view with
  | zero => exact Nat.le_refl _
  | var => exact Nat.le_refl _
  | succ _ ih => exact Nat.add_le_add_right ih 1
  | pred _ ih => exact Nat.le_trans (applyPred_nodes_bound _) (Nat.add_le_add_right ih 1)
  | dormant => exact Nat.le_refl _
  | @active branch side result cap member covered smaller ih =>
    have inSide := System.nodes_of_member member
    have closed : (closeAt true branch.2).nodes ≤ branch.2.nodes :=
      substitute_nodes branch.2 (Sub.close true)
    simp only [Expr.nodes]
    omega

theorem observe_is_chartView (chart : Profile d) (term : Expr v d) :
    ChartView chart term (observe chart term) := by
  have bySize (size : Nat) : ∀ term : Expr v d, term.nodes = size →
      ChartView chart term (observe chart term) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro term counted
      cases term with
      | zero => rw [observe.eq_def]; exact .zero
      | var name => rw [observe.eq_def]; exact .var name
      | succ child =>
        have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [observe.eq_def]
        exact .succ (smaller _ less _ rfl)
      | pred child =>
        have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [observe.eq_def]
        exact .pred (smaller _ less _ rfl)
      | box cap side =>
        cases picked : selectedLine chart side with
        | none =>
          rw [observe_dormant _ _ _ picked]
          exact .dormant picked
        | some branch =>
          rw [observe_forced _ _ _ picked]
          obtain ⟨member, covered⟩ := selectedLine_sound picked
          have inSide := System.nodes_of_member member
          have closed : (closeAt true branch.2).nodes ≤ branch.2.nodes :=
            substitute_nodes branch.2 (Sub.close true)
          have less : (closeAt true branch.2).nodes < size := by
            rw [← counted]; simp only [Expr.nodes]; omega
          exact .active member covered (smaller _ less _ rfl)
  exact bySize term.nodes term rfl

theorem ChartView.sound {chart : Profile d} {term result : Expr v d}
    (view : ChartView chart term result) (typed : Typed term) : Eqn chart term result := by
  induction view with
  | zero => exact .refl typed
  | var => exact .refl typed
  | succ _ ih => exact .succ (ih typed.unSucc)
  | pred _ ih =>
    cases typed with
    | pred childTyped =>
      have eq := ih childTyped
      exact (Eqn.pred eq).trans (applyPred_sound chart eq.typed.right)
  | dormant => exact .refl typed
  | active member covered _ ih => exact (Eqn.full typed member covered).trans (ih (typed.upper _ member))

mutual
  /-- Compare all legal observations on every consistent refinement of
      the current chart. This strengthens comparison of a single
      deterministically chosen observation. -/
  inductive StableComparison {v : Nat} : {d : Nat} → Profile d → Expr v d → Expr v d → Prop
    | compare {d} {scope : Profile d} {left right : Expr v d} :
        (∀ chart, Covers chart scope → Consistent (signed chart) →
          ∀ a b, ChartView chart left a → ChartView chart right b → ComparedViews chart a b) →
        StableComparison scope left right

  inductive ComparedViews {v : Nat} : {d : Nat} → Profile d → Expr v d → Expr v d → Prop
    | zero {chart : Profile d} : ComparedViews chart (.zero : Expr v d) .zero
    | var {chart : Profile d} (name : Fin v) : ComparedViews chart (.var name) (.var name)
    | succ {chart : Profile d} {left right : Expr v d} :
        StableComparison chart left right → ComparedViews chart (.succ left) (.succ right)
    | pred {chart : Profile d} {left right : Expr v d} :
        StableComparison chart left right → ComparedViews chart (.pred left) (.pred right)
    | box {d} {chart : Profile d} {leftCap rightCap : Expr v d} {leftSide rightSide : System v d} :
        StableComparison chart leftCap rightCap →
        (forward : ∀ row ∈ leftSide.entries, Consistent (signed (chart ++ row.1)) →
          CoveredRow rightSide (chart ++ row.1)) →
        (backward : ∀ row ∈ rightSide.entries, Consistent (signed (chart ++ row.1)) →
          CoveredRow leftSide (chart ++ row.1)) →
        (∀ row (member : row ∈ leftSide.entries) (valid : Consistent (signed (chart ++ row.1))),
          StableComparison (liftProfile (chart ++ row.1)) row.2 (forward row member valid).line) →
        (∀ row (member : row ∈ rightSide.entries) (valid : Consistent (signed (chart ++ row.1))),
          StableComparison (liftProfile (chart ++ row.1)) (backward row member valid).line row.2) →
        ComparedViews chart (.box leftCap leftSide) (.box rightCap rightSide)
end

theorem ComparedViews.box_of_matches {d} {chart : Profile d}
    {leftCap rightCap : Expr v d} {leftSide rightSide : System v d}
    (caps : StableComparison chart leftCap rightCap)
    (forward : ∀ row ∈ leftSide.entries, Consistent (signed (chart ++ row.1)) →
      ∃ other : CoveredRow rightSide (chart ++ row.1),
        StableComparison (liftProfile (chart ++ row.1)) row.2 other.line)
    (backward : ∀ row ∈ rightSide.entries, Consistent (signed (chart ++ row.1)) →
      ∃ other : CoveredRow leftSide (chart ++ row.1),
        StableComparison (liftProfile (chart ++ row.1)) other.line row.2) :
    ComparedViews chart (.box leftCap leftSide) (.box rightCap rightSide) :=
  .box caps
    (fun row member valid => Classical.choose (forward row member valid))
    (fun row member valid => Classical.choose (backward row member valid))
    (fun row member valid => Classical.choose_spec (forward row member valid))
    (fun row member valid => Classical.choose_spec (backward row member valid))

theorem StableComparison.views {scope chart : Profile d} {left right a b : Expr v d}
    (same : StableComparison scope left right) (stronger : Covers chart scope)
    (valid : Consistent (signed chart)) (av : ChartView chart left a) (bv : ChartView chart right b) :
    ComparedViews chart a b := by
  cases same with
  | compare test => exact test chart stronger valid a b av bv

theorem StableComparison.restrict {scope chart : Profile d} {left right : Expr v d}
    (same : StableComparison scope left right) (stronger : Covers chart scope) :
    StableComparison chart left right :=
  .compare (fun _ refines valid _ _ av bv =>
    same.views (refines.trans stronger) valid av bv)

theorem StableComparison.trans {scope : Profile d} {left middle right : Expr v d}
    (ab : StableComparison scope left middle) (bc : StableComparison scope middle right) :
    StableComparison scope left right := by
  have bySize (size : Nat) : ∀ {d} (scope : Profile d) (left middle right : Expr v d),
      left.nodes = size → StableComparison scope left middle → StableComparison scope middle right →
      StableComparison scope left right := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d scope left middle right counted ab bc
      refine .compare ?_
      intro chart stronger valid a c av cv
      have bv := observe_is_chartView chart middle
      have first := ab.views stronger valid av bv
      have second := bc.views stronger valid bv cv
      generalize viewMiddle : observe chart middle = b at first second
      have bound := av.nodes
      rw [counted] at bound
      cases first with
      | zero => cases second; exact .zero
      | var name => cases second; exact .var name
      | succ leftChild =>
        cases second with
        | succ rightChild =>
          exact .succ (smaller _ (by simp only [Expr.nodes] at bound; omega)
            chart _ _ _ rfl leftChild rightChild)
      | pred leftChild =>
        cases second with
        | pred rightChild =>
          exact .pred (smaller _ (by simp only [Expr.nodes] at bound; omega)
            chart _ _ _ rfl leftChild rightChild)
      | box leftCaps leftToMiddle middleToLeft leftEq middleLeftEq =>
        cases second with
        | box rightCaps middleToRight rightToMiddle middleRightEq rightEq =>
          simp only [Expr.nodes] at bound
          refine .box_of_matches (smaller _ (by omega) chart _ _ _ rfl leftCaps rightCaps) ?_ ?_
          · intro row member visible
            let bRow := leftToMiddle row member visible
            have firstLine := leftEq row member visible
            have fitsMiddle := covers_append (covers_append_left chart row.1) bRow.covers
            let visibleMiddle := fitsMiddle.consistent visible
            let cRow := middleToRight (bRow.face, bRow.line) bRow.member visibleMiddle
            have secondLine := middleRightEq (bRow.face, bRow.line) bRow.member visibleMiddle
            have inLeft := System.nodes_of_member member
            have less : row.2.nodes < size := by omega
            exact ⟨⟨cRow.face, cRow.line, cRow.member, fitsMiddle.trans cRow.covers⟩,
              smaller _ less _ _ _ _ rfl firstLine (secondLine.restrict fitsMiddle.lift)⟩
          · intro row member visible
            let bRow := rightToMiddle row member visible
            have secondLine := rightEq row member visible
            have fitsMiddle := covers_append (covers_append_left chart row.1) bRow.covers
            let visibleMiddle := fitsMiddle.consistent visible
            let aRow := middleToLeft (bRow.face, bRow.line) bRow.member visibleMiddle
            have firstLine := middleLeftEq (bRow.face, bRow.line) bRow.member visibleMiddle
            have inLeft := System.nodes_of_member aRow.member
            have less : aRow.line.nodes < size := by omega
            exact ⟨⟨aRow.face, aRow.line, aRow.member, fitsMiddle.trans aRow.covers⟩,
              smaller _ less _ _ _ _ rfl (firstLine.restrict fitsMiddle.lift) secondLine⟩
  exact bySize left.nodes scope left middle right rfl ab bc

/-- The stable relation certifies acceptance by the existing deterministic
    checker. It uses the chosen observation only at this final step. -/
theorem StableComparison.accepted {scope : Profile d} {left right : Expr v d}
    (same : StableComparison scope left right) : checkObserved scope left right = true := by
  have bySize (size : Nat) : ∀ {d} (scope : Profile d) (left right : Expr v d),
      left.nodes = size → StableComparison scope left right → checkObserved scope left right = true := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d chart left right counted same
      cases tested : consistentB (signed chart)
      · rw [checkObserved.eq_def, tested]
        rfl
      · have valid := (consistentB_iff _).mp tested
        have compared := same.views (fun _ h => h) valid
          (observe_is_chartView chart left) (observe_is_chartView chart right)
        have bound := observe_nodes chart left
        rw [counted] at bound
        generalize leftView : observe chart left = a at compared bound
        generalize rightView : observe chart right = b at compared
        cases compared with
        | zero =>
          rw [checkObserved.eq_def, tested, leftView, rightView]
          rfl
        | var name =>
          rw [checkObserved.eq_def, tested, leftView, rightView]
          simp
        | succ children =>
          rw [checkObserved.eq_def, tested, leftView, rightView]
          exact smaller _ (by simp only [Expr.nodes] at bound; omega) chart _ _ rfl children
        | pred children =>
          rw [checkObserved.eq_def, tested, leftView, rightView]
          exact smaller _ (by simp only [Expr.nodes] at bound; omega) chart _ _ rfl children
        | box caps forward backward linesForward linesBackward =>
          simp only [Expr.nodes] at bound
          apply checkObserved_boxes valid leftView rightView (smaller _ (by omega) chart _ _ rfl caps)
          · intro row member visible
            let other := forward row member visible
            have inSide := System.nodes_of_member member
            have less : row.2.nodes < size := by omega
            exact ⟨(other.face, other.line), other.member, other.covers,
              smaller _ less _ _ _ rfl (linesForward row member visible)⟩
          · intro row member visible
            let other := backward row member visible
            have inSide := System.nodes_of_member other.member
            have less : other.line.nodes < size := by omega
            exact ⟨(other.face, other.line), other.member, other.covers,
              smaller _ less _ _ _ rfl (linesBackward row member visible)⟩
  exact bySize left.nodes scope left right rfl same

/-- A stable certificate for the two prepared values suffices for the
    complete top-level Boolean test on these inputs. -/
theorem checkEqn_of_stableComparison (chart : Profile d) {left right : Expr v d}
    (same : StableComparison chart (chartPreparedValue chart left) (chartPreparedValue chart right)) :
    checkEqn chart left right = true :=
  (checkEqn_success _ _ _).mpr (.inr same.accepted)

/-- The source endpoint literals forced by a target chart under a cube map. -/
def CubeSub.forcedProfile (sub : CubeSub d e) (chart : Profile e) : Profile d :=
  ((List.finRange d).flatMap (fun name => [(name, false), (name, true)])).filter
    (fun literal => (dimensionImage sub.erase (literal.1.val, literal.2)).holds (signed chart))

private theorem CubeSub.mem_forcedProfile (sub : CubeSub d e) (chart : Profile e)
    (literal : Fin d × Bool) :
    literal ∈ sub.forcedProfile chart ↔
      (dimensionImage sub.erase (literal.1.val, literal.2)).holds (signed chart) = true := by
  rw [CubeSub.forcedProfile, List.mem_filter]
  refine ⟨fun member => member.2, fun held => ⟨?_, held⟩⟩
  refine List.mem_flatMap.mpr ⟨literal.1, List.mem_finRange _, ?_⟩
  rcases literal with ⟨name, endpoint⟩
  cases endpoint <;> simp

theorem CubeSub.forcedProfile_covers (sub : CubeSub d e) (chart : Profile e) (scope : Profile d) :
    Covers (sub.forcedProfile chart) scope ↔
      ∃ pulled ∈ pullCube sub scope, Covers chart pulled := by
  rw [← pullCube_coverage]
  simp only [Formula.holds, eval_subst, eval_clauseFormula]
  constructor
  · intro covered literal member
    obtain ⟨original, localMember, rfl⟩ := List.mem_map.mp member
    exact (sub.mem_forcedProfile chart original).mp (covered original localMember)
  · intro held literal member
    apply (sub.mem_forcedProfile chart literal).mpr
    exact held _ (List.mem_map.mpr ⟨literal, member, rfl⟩)

theorem CubeSub.forcedProfile_consistent (sub : CubeSub d e) {chart : Profile e}
    (valid : Consistent (signed chart)) : Consistent (signed (sub.forcedProfile chart)) :=
  pullCube_coverage_consistent_origin sub ((sub.forcedProfile_covers chart _).mp (fun _ h => h)) valid

/-- Full rows after substitution are exactly the images of rows active
    on the induced source chart. -/
theorem selectedLine_substituteCube_activity (sub : CubeSub d e) (chart : Profile e)
    (side : System v d) :
    (selectedLine chart (substituteCubeSide sub side)).isSome = true ↔
      (selectedLine (sub.forcedProfile chart) side).isSome = true := by
  rw [selectedLine_active_iff, selectedLine_active_iff]
  constructor
  · rintro ⟨target, member, covered⟩
    obtain ⟨origin, originalMember, hit, _⟩ := substituteCubeSide_origin member
    exact ⟨origin, originalMember, (sub.forcedProfile_covers chart _).mpr ⟨target.1, hit, covered⟩⟩
  · rintro ⟨origin, member, covered⟩
    obtain ⟨face, hit, visible⟩ := (sub.forcedProfile_covers chart _).mp covered
    exact ⟨(face, substituteCube sub.lift origin.2), substituteCubeSide_branch sub member hit, visible⟩

private theorem substituteCube_applyPred (sub : CubeSub d e) (term : Expr v d) :
    substituteCube sub (applyPred term) = applyPred (substituteCube sub term) := by
  cases term <;> rfl

/-- A legal observation after substitution is itself the substitution of
    a legal observation on the induced source chart. -/
theorem ChartView.preimage {sub : CubeSub d e} {chart : Profile e} {term : Expr v d}
    {result : Expr v e} (seen : ChartView chart (substituteCube sub term) result) :
    ∃ origin, ChartView (sub.forcedProfile chart) term origin ∧ substituteCube sub origin = result := by
  have bySize (size : Nat) : ∀ (term : Expr v d), term.nodes = size → ∀ result : Expr v e,
      ChartView chart (substituteCube sub term) result →
      ∃ origin, ChartView (sub.forcedProfile chart) term origin ∧ substituteCube sub origin = result := by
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
        change ChartView chart (.succ (substituteCube sub child)) result at seen
        cases seen with
        | succ childView =>
          have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
          obtain ⟨origin, originView, equality⟩ := smaller _ less child rfl _ childView
          exact ⟨.succ origin, .succ originView, congrArg Expr.succ equality⟩
      | pred child =>
        change ChartView chart (.pred (substituteCube sub child)) result at seen
        cases seen with
        | pred childView =>
          have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
          obtain ⟨origin, originView, equality⟩ := smaller _ less child rfl _ childView
          exact ⟨applyPred origin, .pred originView,
            (substituteCube_applyPred sub origin).trans (congrArg applyPred equality)⟩
      | box cap side =>
        change ChartView chart (.box (substituteCube sub cap) (substituteCubeSide sub side)) result at seen
        cases seen with
        | dormant absent =>
          have never : selectedLine (sub.forcedProfile chart) side = none := by
            cases found : selectedLine (sub.forcedProfile chart) side
            · rfl
            · have active := (selectedLine_substituteCube_activity sub chart side).mpr (by rw [found]; rfl)
              rw [absent] at active
              cases active
          exact ⟨.box cap side, .dormant never, rfl⟩
        | active member covered childView =>
          obtain ⟨original, originalMember, hit, lineEq⟩ := substituteCubeSide_origin member
          have sourceCover := (sub.forcedProfile_covers chart original.1).mpr ⟨_, hit, covered⟩
          rw [← lineEq, closeAt_cube] at childView
          have inSide := System.nodes_of_member originalMember
          have closed : (closeAt true original.2).nodes ≤ original.2.nodes :=
            substitute_nodes original.2 (Sub.close true)
          have less : (closeAt true original.2).nodes < size := by
            rw [← counted]; simp only [Expr.nodes]; omega
          obtain ⟨origin, originView, equality⟩ := smaller _ less _ rfl _ childView
          exact ⟨origin, .active originalMember sourceCover originView, equality⟩
  exact bySize term.nodes term rfl result seen

/-- The stable comparison respects arbitrary De Morgan reindexing to
    every chart covered by the pullback of the original scope. -/
theorem StableComparison.substituteCube {scope : Profile d} {left right : Expr v d}
    (same : StableComparison scope left right) (sub : CubeSub d e) (target : Profile e)
    (forced : ∃ p ∈ pullCube sub scope, Covers target p) :
    StableComparison target (BoundSides.substituteCube sub left) (BoundSides.substituteCube sub right) := by
  have bySize (size : Nat) : ∀ {d} (scope : Profile d) (left right : Expr v d),
      left.nodes = size → StableComparison scope left right →
      ∀ {e} (sub : CubeSub d e) (target : Profile e),
        (∃ p ∈ pullCube sub scope, Covers target p) →
        StableComparison target (BoundSides.substituteCube sub left) (BoundSides.substituteCube sub right) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d scope left right counted same e sub target forced
      refine .compare ?_
      intro chart refines valid a b seenLeft seenRight
      obtain ⟨pulled, inPull, covered⟩ := forced
      have sourceCover := (sub.forcedProfile_covers chart scope).mpr
        ⟨pulled, inPull, refines.trans covered⟩
      have originValid := sub.forcedProfile_consistent valid
      have inducedForces := (sub.forcedProfile_covers chart (sub.forcedProfile chart)).mp (fun _ h => h)
      obtain ⟨aOrigin, av, aEquation⟩ := seenLeft.preimage (sub := sub) (term := left)
      obtain ⟨bOrigin, bv, bEquation⟩ := seenRight.preimage (sub := sub) (term := right)
      have compared := same.views sourceCover originValid av bv
      have bound := av.nodes
      rw [counted] at bound
      rw [← aEquation, ← bEquation]
      cases compared with
      | zero => exact .zero
      | var name => exact .var name
      | succ children =>
        exact .succ (smaller _ (by simp only [Expr.nodes] at bound; omega)
          _ _ _ rfl children sub chart inducedForces)
      | pred children =>
        exact .pred (smaller _ (by simp only [Expr.nodes] at bound; omega)
          _ _ _ rfl children sub chart inducedForces)
      | box caps forward backward leftEq rightEq =>
        simp only [Expr.nodes] at bound
        refine ComparedViews.box_of_matches (smaller _ (by omega) _ _ _ rfl caps sub chart inducedForces) ?_ ?_
        · intro row member visible
          obtain ⟨old, inOld, hit, lineEq⟩ := substituteCubeSide_origin member
          have restricted := pullCube_append_coverage sub inducedForces hit
          have oldValid := pullCube_coverage_consistent_origin sub restricted visible
          let other := forward old inOld oldValid
          obtain ⟨face, occurrence, covered⟩ := pullCube_restrict sub other.covers restricted
          refine ⟨⟨face, BoundSides.substituteCube sub.lift other.line,
            substituteCubeSide_branch sub other.member occurrence, covered⟩, ?_⟩
          have inLeft := System.nodes_of_member inOld
          have less : old.2.nodes < size := by omega
          rw [← lineEq]
          exact smaller _ less _ _ _ rfl (leftEq old inOld oldValid) sub.lift _
            (pullCube_lift_coverage sub restricted)
        · intro row member visible
          obtain ⟨old, inOld, hit, lineEq⟩ := substituteCubeSide_origin member
          have restricted := pullCube_append_coverage sub inducedForces hit
          have oldValid := pullCube_coverage_consistent_origin sub restricted visible
          let other := backward old inOld oldValid
          obtain ⟨face, occurrence, covered⟩ := pullCube_restrict sub other.covers restricted
          refine ⟨⟨face, BoundSides.substituteCube sub.lift other.line,
            substituteCubeSide_branch sub other.member occurrence, covered⟩, ?_⟩
          have inLeft := System.nodes_of_member other.member
          have less : other.line.nodes < size := by omega
          rw [← lineEq]
          exact smaller _ less _ _ _ rfl (rightEq old inOld oldValid) sub.lift _
            (pullCube_lift_coverage sub restricted)
  exact bySize left.nodes scope left right rfl same sub target forced

theorem ChartView.beforePred {chart : Profile d} {term result : Expr v d}
    (seen : ChartView chart (applyPred term) result) :
    ∃ step, ChartView chart term step ∧ applyPred step = result := by
  cases term with
  | zero =>
    change ChartView chart .zero result at seen
    cases seen
    exact ⟨.zero, .zero, rfl⟩
  | succ child => exact ⟨.succ result, .succ seen, rfl⟩
  | var name =>
    change ChartView chart (.pred (.var name)) result at seen
    cases seen with
    | pred view => exact ⟨_, view, rfl⟩
  | pred child =>
    change ChartView chart (.pred (.pred child)) result at seen
    cases seen with
    | pred view => exact ⟨_, view, rfl⟩
  | box cap side =>
    change ChartView chart (.pred (.box cap side)) result at seen
    cases seen with
    | pred view => exact ⟨_, view, rfl⟩

private theorem ChartView.applyPred {chart : Profile d} {term result : Expr v d}
    (view : ChartView chart term result) : ChartView chart (BoundSides.applyPred term) (BoundSides.applyPred result) := by
  cases term with
  | zero => cases view; exact .zero
  | succ child =>
    cases view with
    | succ earlier => exact earlier
  | var name => exact .pred view
  | pred child => exact .pred view
  | box cap side => exact .pred view

theorem ChartView.self {chart : Profile d} {term result : Expr v d}
    (view : ChartView chart term result) : ChartView chart result result := by
  induction view with
  | zero => exact .zero
  | var name => exact .var name
  | succ _ ih => exact .succ ih
  | pred _ ih => exact ih.applyPred
  | dormant absent => exact .dormant absent
  | active _ _ _ ih => exact ih

/-- A legal choice on a weaker chart remains legal on a refinement.
    Its further observation can be appended to the original run. -/
theorem ChartView.on_refinement {scope chart : Profile d} {term middle result : Expr v d}
    (view : ChartView scope term middle) (stronger : Covers chart scope)
    (further : ChartView chart middle result) : ChartView chart term result := by
  induction view generalizing result with
  | zero => exact further
  | var => exact further
  | succ _ ih =>
    cases further with
    | succ child => exact .succ (ih child)
  | pred _ ih =>
    obtain ⟨later, seen, rfl⟩ := further.beforePred
    exact .pred (ih seen)
  | dormant => exact further
  | active member covered _ ih => exact .active member (stronger.trans covered) (ih further)

theorem StableComparison.of_views {scope chart : Profile d} {left right a b : Expr v d}
    (same : StableComparison scope left right) (stronger : Covers chart scope)
    (av : ChartView chart left a) (bv : ChartView chart right b) :
    StableComparison chart a b :=
  .compare (fun _ refines valid _ _ nextLeft nextRight =>
    same.views (refines.trans stronger) valid
      (av.on_refinement refines nextLeft) (bv.on_refinement refines nextRight))

theorem StableComparison.zero (chart : Profile d) :
    StableComparison chart (.zero : Expr v d) .zero :=
  .compare (by
    intro _ _ _ _ _ av bv
    cases av
    cases bv
    exact .zero)

theorem StableComparison.var (chart : Profile d) (name : Fin v) :
    StableComparison chart (.var name : Expr v d) (.var name) :=
  .compare (by
    intro _ _ _ _ _ av bv
    cases av
    cases bv
    exact .var name)

theorem StableComparison.succ {scope : Profile d} {a b : Expr v d} (same : StableComparison scope a b) :
    StableComparison scope (.succ a) (.succ b) :=
  .compare (by
    intro _ refines valid _ _ av bv
    cases av with
    | succ aView =>
      cases bv with
      | succ bView => exact .succ (same.of_views refines aView bView))

theorem StableComparison.pred {scope : Profile d} {a b : Expr v d} (same : StableComparison scope a b) :
    StableComparison scope (.pred a) (.pred b) :=
  .compare (by
    intro chart refines valid _ _ av bv
    cases av with
    | pred aView =>
      cases bv with
      | pred bView =>
        have heads := same.views refines valid aView bView
        cases heads with
        | zero => exact .zero
        | var name => exact .pred (same.of_views refines aView bView)
        | succ earlier =>
          exact earlier.views (fun _ h => h) valid aView.self.applyPred bView.self.applyPred
        | pred earlier => exact .pred (same.of_views refines aView bView)
        | box => exact .pred (same.of_views refines aView bView))

theorem StableComparison.closeAt {scope : Profile d} {left right : Expr v (d+1)}
    (same : StableComparison (liftProfile scope) left right) (endpoint : Bool) :
    StableComparison scope (BoundSides.closeAt endpoint left) (BoundSides.closeAt endpoint right) := by
  have forced : ∃ p ∈ pullCube (CubeSub.fromBasic (Sub.close endpoint)) (liftProfile scope), Covers scope p := by
    rw [pullCube_basic, pull_close_liftProfile]
    exact ⟨scope, List.mem_cons_self, fun _ h => h⟩
  simpa only [substituteCube_fromBasic, BoundSides.closeAt] using
    same.substituteCube (CubeSub.fromBasic (Sub.close endpoint)) scope forced

/-- Compare residual boxes on every refinement of their current chart.
    Stable within-system overlaps let the two observations choose
    different active rows. -/
theorem StableComparison.box {scope : Profile d} {leftCap rightCap : Expr v d}
    {leftSide rightSide : System v d}
    (caps : StableComparison scope leftCap rightCap)
    (forward : ∀ row ∈ leftSide.entries, Consistent (signed (scope ++ row.1)) →
      CoveredRow rightSide (scope ++ row.1))
    (backward : ∀ row ∈ rightSide.entries, Consistent (signed (scope ++ row.1)) →
      CoveredRow leftSide (scope ++ row.1))
    (leftEq : ∀ row (member : row ∈ leftSide.entries) (visible : Consistent (signed (scope ++ row.1))),
      StableComparison (liftProfile (scope ++ row.1)) row.2 (forward row member visible).line)
    (rightEq : ∀ row (member : row ∈ rightSide.entries) (visible : Consistent (signed (scope ++ row.1))),
      StableComparison (liftProfile (scope ++ row.1)) (backward row member visible).line row.2)
    (overlaps : ∀ first ∈ rightSide.entries, ∀ second ∈ rightSide.entries,
      StableComparison (liftProfile (first.1 ++ second.1)) first.2 second.2) :
    StableComparison scope (.box leftCap leftSide) (.box rightCap rightSide) := by
  refine .compare ?_
  intro chart refines valid a b av bv
  have simultaneous := selectedLine_scoped_activity refines valid forward backward
  cases av with
  | dormant leftAbsent =>
    cases bv with
    | dormant rightAbsent =>
      refine ComparedViews.box_of_matches (caps.restrict refines) ?_ ?_
      · intro row member visible
        have previous := refines.append (fun _ h => h : Covers row.1 row.1)
        let oldValid := previous.consistent visible
        let other := forward row member oldValid
        exact ⟨⟨other.face, other.line, other.member, previous.trans other.covers⟩,
          (leftEq row member oldValid).restrict previous.lift⟩
      · intro row member visible
        have previous := refines.append (fun _ h => h : Covers row.1 row.1)
        let oldValid := previous.consistent visible
        let other := backward row member oldValid
        exact ⟨⟨other.face, other.line, other.member, previous.trans other.covers⟩,
          (rightEq row member oldValid).restrict previous.lift⟩
    | active rightMember rightCovered _ =>
      have rightActive := (selectedLine_active_iff _ _).mpr ⟨_, rightMember, rightCovered⟩
      have leftActive := simultaneous.mpr rightActive
      rw [leftAbsent] at leftActive
      cases leftActive
  | active leftMember leftCovered leftNext =>
    cases bv with
    | dormant rightAbsent =>
      have leftActive := (selectedLine_active_iff _ _).mpr ⟨_, leftMember, leftCovered⟩
      have rightActive := simultaneous.mp leftActive
      rw [rightAbsent] at rightActive
      cases rightActive
    | active rightMember rightCovered rightNext =>
      have visible := covers_append refines leftCovered
      let rowValid := visible.consistent valid
      let other := forward _ leftMember rowValid
      have crossLine := (leftEq _ leftMember rowValid).restrict visible.lift
      have toOther := visible.trans other.covers
      have pairVisible := covers_append toOther rightCovered
      have withinRight := (overlaps (other.face, other.line) other.member _ rightMember).restrict pairVisible.lift
      exact ((crossLine.trans withinRight).closeAt true).views (fun _ h => h) valid leftNext rightNext

section Examples

private def variableBox (d : Nat) : Expr 1 d :=
  .box (.var 0) .empty

private theorem variableBox_typed (d : Nat) : Typed (variableBox d) := by
  refine .box (.var 0) ?_ ?_ ?_ ?_ ?_
  all_goals intro _ member; cases member

private def movingVariable : Expr 1 2 :=
  .box (.var 0) (.cons [(0, true)] (.var 0) .empty)

private theorem movingVariable_typed : Typed movingVariable :=
  Typed.singletonBox [(0, true)] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private def activatedBox : Expr 1 1 :=
  .box (variableBox 1) (.cons [(0, true)] movingVariable .empty)

private theorem activatedBox_typed : Typed activatedBox :=
  Typed.singletonBox [(0, true)] (variableBox_typed 1)
    movingVariable_typed (movingVariable_typed.substitute (Sub.close false))
    (movingVariable_typed.substitute (Sub.close true)) (.refl (variableBox_typed 1))

-- The side line moves in the private dimension. At the outer chart the
-- actual upper endpoint is selected and the remaining open value is x.
example : closeAt false movingVariable = variableBox 1 := rfl

private theorem activatedBox_value : chartPreparedValue [(0, true)] activatedBox = .var 0 := by
  cbv

private theorem predSucc_value :
    chartPreparedValue [(0, true)] (.pred (.succ (.var 0)) : Expr 1 1) = .var 0 := by
  cbv

example : checkEqn [(0, true)] activatedBox (.pred (.succ (.var 0))) = true := by
  have left := chartPreparedValue_sound [(0, true)] activatedBox_typed
  rw [activatedBox_value] at left
  have same := left.trans (Eqn.predSucc (.var 0)).symm
  exact (checkEqn_prepared_boxFree_iff _ activatedBox_typed (.pred (.succ (.var 0)))
    (by rw [activatedBox_value]; rfl) (by rw [predSucc_value]; rfl)).mpr same

end Examples

end NatCubical.BoundSides
