import NatBoundCheck

namespace NatCubical.BoundSides

open CCHMGeometry

/-- Read a natural-number term in an ordinary numerical environment. On
    a well-typed box the cap determines the number. -/
def readNat (env : Fin v → Nat) : Expr v d → Nat
  | .zero => 0
  | .var name => env name
  | .succ body => (readNat env body).succ
  | .pred body => (readNat env body).pred
  | .box cap _ => readNat env cap

theorem readNat_substituteCube (env : Fin v → Nat) (term : Expr v d) (sub : CubeSub d e) :
    readNat env (substituteCube sub term) = readNat env term := by
  refine Expr.rec
    (motive_1 := fun _ term => ∀ {e} (sub : CubeSub _ e), readNat env (substituteCube sub term) = readNat env term)
    (motive_2 := fun _ _ => True) ?_ ?_ ?_ ?_ ?_ trivial (by intros; trivial) term sub
  · intros; rfl
  · intros; rfl
  · intro _ _ ih _ next
    exact congrArg Nat.succ (ih next)
  · intro _ _ ih _ next
    exact congrArg Nat.pred (ih next)
  · intro _ _ _ ih _ _ next
    exact ih next

theorem readNat_replace (env : Fin target → Nat) (terms : Fin v → Expr target d) (term : Expr v d) :
    readNat env (replace terms term) = readNat (fun x => readNat env (terms x)) term := by
  refine Expr.rec
    (motive_1 := fun d term => ∀ terms : Fin v → Expr target d,
      readNat env (replace terms term) = readNat (fun x => readNat env (terms x)) term)
    (motive_2 := fun _ _ => True) ?_ ?_ ?_ ?_ ?_ trivial (by intros; trivial) term terms
  · intros; rfl
  · intros; rfl
  · intro _ _ ih env
    exact congrArg Nat.succ (ih env)
  · intro _ _ ih env
    exact congrArg Nat.pred (ih env)
  · intro _ _ _ ih _ env
    exact ih env

theorem readNat_mixed (env : Fin target → Nat) (terms : Fin v → Expr target e) (term : Expr v d)
    (sub : CubeSub d e) :
    readNat env (mixed sub terms term) = readNat (fun x => readNat env (terms x)) term := by
  unfold mixed
  rw [readNat_replace, readNat_substituteCube]

theorem readNat_substitute (env : Fin v → Nat) (term : Expr v d) (sub : Sub d e) :
    readNat env (substitute sub term) = readNat env term := by
  rw [← substituteCube_fromBasic term sub, readNat_substituteCube]

theorem readNat_closeAt (env : Fin v → Nat) (line : Expr v (d+1)) (endpoint : Bool) :
    readNat env (closeAt endpoint line) = readNat env line :=
  readNat_substitute env line (Sub.close endpoint)

private def SideNumbers (env : Fin v → Nat) : Expr v d → Prop
  | .box cap side => ∀ row ∈ side.entries, Consistent (signed row.1) → readNat env cap = readNat env row.2
  | _ => True

/-- Source equality on a consistent chart preserves numerical readback in
    every numerical environment, even for open terms. -/
theorem Eqn.readNat {a b : Expr v d} {chart : Profile d} (eq : Eqn chart a b)
    (valid : Consistent (signed chart)) (env : Fin v → Nat) :
    BoundSides.readNat env a = BoundSides.readNat env b := by
  refine Eqn.rec
    (motive_1 := fun {_} t _ => SideNumbers env t)
    (motive_2 := fun {_} chart a b _ => Consistent (signed chart) →
      BoundSides.readNat env a = BoundSides.readNat env b)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by
      intro _ cap side _ _ _ _ _ _ _ _ _ _ lowerIH _
      intro row member valid
      simpa only [readNat_closeAt] using lowerIH row member valid)
    (by intros; rfl)
    (by
      intro _ _ _ _ _ ih valid
      exact (ih valid).symm)
    (by
      intro _ _ _ _ _ _ _ left right valid
      exact (left valid).trans (right valid))
    (by
      intro _ _ _ _ _ covered _ ih valid
      exact ih (covered.consistent valid))
    (by
      intro _ _ _ _ invalid _ _ _ _ valid
      exact (invalid valid).elim)
    (by
      intro _ _ _ _ _ ih valid
      exact congrArg Nat.succ (ih valid))
    (by
      intro _ _ _ _ _ ih valid
      exact congrArg Nat.pred (ih valid))
    (by intros; rfl)
    (by intros; rfl)
    (by
      intro _ _ _ _ _ _ _ _ _ _ caps valid
      exact caps valid)
    (by
      intro _ cap side row chart _ member covered ih valid
      rw [readNat_closeAt]
      exact ih row member (covered.consistent valid))
    (by intros; rfl)
    (by intros; rfl)
    (by
      intro _ _ source _ _ restricted sub _ hit _ _ ih _ _ valid
      have survives : restricted ∈ pullCube (CubeSub.fromBasic sub) source := by
        rw [pullCube_basic, hit]
        exact List.mem_cons_self
      have original := pullCube_consistent_origin (CubeSub.fromBasic sub) survives valid
      simpa only [readNat_substitute] using ih original)
    (by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ leftIH rightIH caps forwardIH backwardIH valid
      exact caps valid)
    eq valid

theorem Typed.readNat_rows {cap : Expr v d} {side : System v d}
    (typed : Typed (.box cap side)) (env : Fin v → Nat)
    (row : Profile d × Expr v (d+1)) (member : row ∈ side.entries) (valid : Consistent (signed row.1)) :
    readNat env cap = readNat env row.2 := by
  cases typed with
  | box _ _ _ _ lower _ =>
    simpa only [readNat_closeAt] using (lower row member).readNat valid env

mutual
  def Live : Expr v d → Prop
    | .zero | .var _ => True
    | .succ body | .pred body => Live body
    | .box cap side => Live cap ∧ LiveRows side

  private def LiveRows : System v d → Prop
    | .empty => True
    | .cons face line tail => Consistent (signed face) ∧ Live line ∧ LiveRows tail
end

theorem live_prune (term : Expr v d) : Live (pruneInconsistent term) := by
  exact Expr.rec
    (motive_1 := fun _ term => Live (pruneInconsistent term))
    (motive_2 := fun _ side => LiveRows (pruneInconsistentSide side))
    (by intros; simp [pruneInconsistent, Live]) (by intros; simp [pruneInconsistent, Live])
    (by intro _ _ ih; simpa only [pruneInconsistent, Live] using ih)
    (by intro _ _ ih; simpa only [pruneInconsistent, Live] using ih)
    (by intro _ _ _ capIH sideIH; simpa only [pruneInconsistent, Live] using And.intro capIH sideIH)
    (by intros; simp [pruneInconsistentSide, LiveRows])
    (by
      intro _ face line tail lineIH tailIH
      cases keep : consistentB (signed face)
      · simpa only [pruneInconsistentSide, keep, ite_false, Bool.false_eq_true] using tailIH
      · simp only [pruneInconsistentSide, keep, ite_true, LiveRows]
        exact ⟨(consistentB_iff _).mp keep, lineIH, tailIH⟩)
    term

theorem LiveRows.member {side : System v d} (live : LiveRows side)
    {row : Profile d × Expr v (d+1)} (member : row ∈ side.entries) :
    Consistent (signed row.1) ∧ Live row.2 := by
  exact System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ side => LiveRows side → ∀ row ∈ side.entries, Consistent (signed row.1) ∧ Live row.2)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (by intro _ _ row member; cases member)
    (by
      intro _ face line tail _ ih live row member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact ⟨live.1, live.2.1⟩
      · exact ih live.2.2 row inTail)
    side live row member

private def InjectiveNames (sub : Sub d e) : Prop :=
  ∀ {a b name}, sub a = .name name → sub b = .name name → a = b

private theorem InjectiveNames.close (endpoint : Bool) : InjectiveNames (Sub.close endpoint : Sub (d+1) d) := by
  intro a b name
  refine Fin.cases ?_ (fun a => ?_) a
  · simp [Sub.close]
  · refine Fin.cases ?_ (fun b => ?_) b
    · simp [Sub.close]
    · intro left right
      simp only [Sub.close, Fin.cases_succ, Image.name.injEq] at left right
      exact congrArg Fin.succ (left.trans right.symm)

private theorem InjectiveNames.lift {sub : Sub d e} (injective : InjectiveNames sub) :
    InjectiveNames sub.lift := by
  intro a b name
  refine Fin.cases ?_ (fun a => ?_) a
  · refine Fin.cases ?_ (fun b => ?_) b
    · intros; rfl
    · cases hit : sub b <;> simp [Sub.lift, hit, Image.raise]
      intro fresh old
      exact (Fin.succ_ne_zero _ (old.trans fresh.symm)).elim
  · refine Fin.cases ?_ (fun b => ?_) b
    · cases hit : sub a <;> simp [Sub.lift, hit, Image.raise]
      intro old fresh
      exact (Fin.succ_ne_zero _ (old.trans fresh.symm)).elim
    · cases first : sub a <;> cases second : sub b <;> simp [Sub.lift, first, second, Image.raise]
      intro left right
      have names := Fin.succ_inj.mp (left.trans right.symm)
      cases names
      exact injective first second

private theorem pull_member_origin {sub : Sub d e} {profile : Profile d} {pulled : Profile e}
    (hit : pull sub profile = some pulled) {name : Fin e} {value : Bool}
    (member : (name, value) ∈ pulled) :
    ∃ old, sub old = .name name ∧ (old, value) ∈ profile := by
  induction profile generalizing pulled with
  | nil =>
    have none : [] = pulled := Option.some.inj hit
    subst pulled
    cases member
  | cons literal tail ih =>
    obtain ⟨old, endpoint⟩ := literal
    cases image : sub old with
    | endpoint actual =>
      by_cases accepted : actual = endpoint
      · have found : pull sub tail = some pulled := by simpa [pull, image, accepted] using hit
        obtain ⟨origin, named, inTail⟩ := ih found member
        exact ⟨origin, named, List.mem_cons_of_mem _ inTail⟩
      · simp [pull, image, accepted] at hit
    | name next =>
      cases found : pull sub tail with
      | none => simp [pull, image, found] at hit
      | some rest =>
        have equal : (next, endpoint) :: rest = pulled := by simpa [pull, image, found] using hit
        subst pulled
        rcases List.mem_cons.mp member with atHead | inTail
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj atHead
          exact ⟨old, image, List.mem_cons_self⟩
        · obtain ⟨origin, named, inTail⟩ := ih found inTail
          exact ⟨origin, named, List.mem_cons_of_mem _ inTail⟩

private theorem pull_live {sub : Sub d e} (injective : InjectiveNames sub)
    {profile : Profile d} {pulled : Profile e} (valid : Consistent (signed profile))
    (hit : pull sub profile = some pulled) : Consistent (signed pulled) := by
  intro literal here other
  obtain ⟨⟨name, value⟩, inPull, rfl⟩ := List.mem_map.mp here
  obtain ⟨⟨otherName, otherValue⟩, oppositeInPull, equal⟩ := List.mem_map.mp other
  have sameName : otherName = name := Fin.ext (congrArg Prod.fst equal)
  have sameValue : otherValue = !value := by
    have flags := congrArg Prod.snd equal
    exact flags
  subst otherName
  subst otherValue
  obtain ⟨a, ha, first⟩ := pull_member_origin hit inPull
  obtain ⟨b, hb, second⟩ := pull_member_origin hit oppositeInPull
  have same := injective ha hb
  subst b
  exact valid (a.val, value) (List.mem_map.mpr ⟨_, first, rfl⟩)
    (List.mem_map.mpr ⟨_, second, rfl⟩)

private theorem Live.substitute {term : Expr v d} (live : Live term)
    (sub : Sub d e) (injective : InjectiveNames sub) : Live (BoundSides.substitute sub term) := by
  exact Expr.rec
    (motive_1 := fun d term => ∀ {e} (sub : Sub d e), InjectiveNames sub →
      Live term → Live (BoundSides.substitute sub term))
    (motive_2 := fun d side => ∀ {e} (sub : Sub d e), InjectiveNames sub →
      LiveRows side → LiveRows (substituteSide sub side))
    (by intros; trivial) (by intros; trivial)
    (by intro _ _ ih _ next injective live; exact ih next injective live)
    (by intro _ _ ih _ next injective live; exact ih next injective live)
    (by
      intro _ cap side capIH sideIH _ next injective current
      exact ⟨capIH next injective current.1, sideIH next injective current.2⟩)
    (by intros; trivial)
    (by
      intro _ face line tail lineIH tailIH _ next injective current
      have rest := tailIH next injective current.2.2
      cases hit : pull next face with
      | none => simpa only [substituteSide, hit] using rest
      | some newFace =>
        simp only [substituteSide, hit, LiveRows]
        exact ⟨pull_live injective current.1 hit, lineIH next.lift injective.lift current.2.1, rest⟩)
    term sub injective live

theorem Live.closeAt {line : Expr v (d+1)} (live : Live line) (endpoint : Bool) :
    Live (BoundSides.closeAt endpoint line) :=
  live.substitute (Sub.close endpoint) (InjectiveNames.close endpoint)

private theorem LiveRows.of_members (side : System v d)
    (live : ∀ row ∈ side.entries, Consistent (signed row.1) ∧ Live row.2) : LiveRows side := by
  exact System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ side =>
      (∀ row ∈ side.entries, Consistent (signed row.1) ∧ Live row.2) → LiveRows side)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (by intros; simp [LiveRows])
    (by
      intro _ face line tail _ ih allRows
      have head := allRows (face, line) List.mem_cons_self
      exact ⟨head.1, head.2, ih (fun row member => allRows row (List.mem_cons_of_mem _ member))⟩)
    side live

private theorem LiveRows.predecessors {side before : System v d} (live : LiveRows side)
    (found : side.predecessors = some before) : LiveRows before := by
  apply LiveRows.of_members
  intro row member
  have present : (row.1, Expr.succ row.2) ∈ side.entries := by
    rw [System.predecessors_sound found, System.map_entries]
    exact List.mem_map.mpr ⟨row, member, rfl⟩
  have successorLive := live.member present
  exact ⟨successorLive.1, successorLive.2⟩

private theorem applyPred_live {term : Expr v d} (live : Live term) : Live (applyPred term) := by
  cases term
  all_goals first | exact trivial | exact live

private theorem dispatch_live (cap : Expr v d) (side : System v d)
    (capLive : Live cap) (sideLive : LiveRows side) : Live (dispatch cap side) := by
  exact Expr.rec (motive_1 := fun d t => ∀ side : System v d, Live t →
      LiveRows side → Live (dispatch t side))
    (motive_2 := fun _ _ => True)
    (by
      intro _ side capLive sideLive
      rw [dispatch.eq_def]
      cases side.allZero
      · exact ⟨capLive, sideLive⟩
      · exact trivial)
    (by
      intro _ name side capLive sideLive
      rw [dispatch.eq_def]
      exact ⟨capLive, sideLive⟩)
    (by
      intro _ cap ih side capLive sideLive
      rw [dispatch.eq_def]
      cases found : side.predecessors with
      | none => exact ⟨capLive, sideLive⟩
      | some before => exact ih before capLive (sideLive.predecessors found))
    (by
      intro _ term _ side capLive sideLive
      rw [dispatch.eq_def]
      exact ⟨capLive, sideLive⟩)
    (by
      intro _ cap lines _ _ side capLive sideLive
      rw [dispatch.eq_def]
      exact ⟨capLive, sideLive⟩)
    trivial (by intros; trivial) cap side capLive sideLive

/-- Eager evaluation retains only consistent side profiles, including
    when it closes a selected line or dispatches through successors. -/
theorem Live.evaluate {term : Expr v d} (live : Live term) : Live (BoundSides.evaluate term) := by
  have bySize (size : Nat) : ∀ {d} (term : Expr v d), term.nodes = size →
      Live term → Live (BoundSides.evaluate term) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d term counted live
      cases term with
      | zero => rw [BoundSides.evaluate.eq_def]; exact trivial
      | var name => rw [BoundSides.evaluate.eq_def]; exact trivial
      | succ child =>
        have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [BoundSides.evaluate.eq_def]
        exact smaller _ less child rfl live
      | pred child =>
        have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [BoundSides.evaluate.eq_def]
        exact applyPred_live (smaller _ less child rfl live)
      | box cap side =>
        cases full : side.full with
        | some line =>
          rw [evaluate_full cap side full]
          have member := System.full_member full
          have inSide := System.nodes_of_member member
          have closed : (BoundSides.closeAt true line).nodes ≤ line.nodes :=
            substitute_nodes line (Sub.close true)
          have less : (BoundSides.closeAt true line).nodes < size := by
            rw [← counted]
            simp only [Expr.nodes]
            omega
          exact smaller _ less _ rfl ((live.2.member member).2.closeAt true)
        | none =>
          rw [evaluate_no_full cap side full]
          have capLess : cap.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
          apply dispatch_live _ _ (smaller _ capLess cap rfl live.1)
          apply LiveRows.of_members
          intro row member
          rw [System.map_entries] at member
          obtain ⟨original, inSide, rfl⟩ := List.mem_map.mp member
          have bound := System.nodes_of_member inSide
          have less : original.2.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
          have originalLive := live.2.member inSide
          exact ⟨originalLive.1, smaller _ less _ rfl originalLive.2⟩
  exact bySize term.nodes term rfl live

/-- The existing checker prepares a term with consistent rows recursively. -/
theorem chartPreparedValue_live (chart : Profile d) (term : Expr v d) :
    Live (chartPreparedValue chart term) :=
  (live_prune (specializeToChart chart term)).evaluate

/-- Numerals are independent of the dimensions. -/
def numeral : Nat → Expr v d
  | 0 => .zero
  | n+1 => .succ (numeral n)

def readClosed (term : Expr 0 d) : Nat :=
  readNat Fin.elim0 term

/-- Unary numerical syntax is constant or cofinal on constant environments. -/
theorem readNat_constant_or_unbounded (term : Expr v d) :
    (∀ env, readNat env term = readNat (fun _ => 0) term) ∨
      ∀ n, ∃ k, n ≤ readNat (fun _ => k) term := by
  refine Expr.rec
    (motive_1 := fun _ term =>
      (∀ env, readNat env term = readNat (fun _ => 0) term) ∨
        ∀ n, ∃ k, n ≤ readNat (fun _ => k) term)
    (motive_2 := fun _ _ => True) ?_ ?_ ?_ ?_ ?_ trivial (by intros; trivial) term
  · exact .inl (fun _ => rfl)
  · intro _ name
    exact .inr (fun n => ⟨n, Nat.le_refl _⟩)
  · intro _ body ih
    rcases ih with constant | unbounded
    · exact .inl (fun env => congrArg Nat.succ (constant env))
    · right
      intro n
      obtain ⟨k, large⟩ := unbounded n
      exact ⟨k, Nat.le_trans large (Nat.le_succ _)⟩
  · intro _ body ih
    rcases ih with constant | unbounded
    · exact .inl (fun env => congrArg Nat.pred (constant env))
    · right
      intro n
      obtain ⟨k, large⟩ := unbounded (n+1)
      exact ⟨k, by
        change n ≤ (readNat (fun _ => k) body).pred
        rw [Nat.pred_eq_sub_one]
        omega⟩
  · intro _ cap side ih _
    exact ih

private theorem readNat_pred_constant {term : Expr v d}
    (constant : ∀ env, readNat env (.pred term) = readNat (fun _ => 0) (.pred term)) :
    ∀ env, readNat env term = readNat (fun _ => 0) term := by
  rcases readNat_constant_or_unbounded term with h | unbounded
  · exact h
  · let bound := readNat (fun _ => 0) (.pred term)
    obtain ⟨k, large⟩ := unbounded (bound + 2)
    have known : (readNat (fun _ => k) term).pred = bound := constant (fun _ => k)
    rw [Nat.pred_eq_sub_one] at known
    omega

/-- Numerical readback follows the cap of a box. Its unary operations
    preserve whether the result depends on a term variable. -/
def readbackIndependent : Expr v d → Bool
  | .zero => true
  | .var _ => false
  | .succ body | .pred body => readbackIndependent body
  | .box cap _ => readbackIndependent cap

theorem readbackIndependent_iff (term : Expr v d) :
    readbackIndependent term = true ↔ ∀ env, readNat env term = readNat (fun _ => 0) term := by
  refine Expr.rec (motive_1 := fun _ term =>
      readbackIndependent term = true ↔ ∀ env, readNat env term = readNat (fun _ => 0) term)
    (motive_2 := fun _ _ => True) ?_ ?_ ?_ ?_ ?_ trivial (by intros; trivial) term
  · simp [readbackIndependent, readNat]
  · intro _ name
    constructor
    · intro impossible
      cases impossible
    · intro constant
      have impossible := constant (fun _ => 1)
      change 1 = 0 at impossible
      cases impossible
  · intro _ body ih
    exact ⟨fun h env => congrArg Nat.succ (ih.mp h env),
      fun constant => ih.mpr (fun env => Nat.succ.inj (constant env))⟩
  · intro _ body ih
    exact ⟨fun h env => congrArg Nat.pred (ih.mp h env),
      fun constant => ih.mpr (readNat_pred_constant constant)⟩
  · intro _ cap _ ih _
    exact ih

theorem predecessors_satisfy {d v} (side : System v d) (test : Expr v (d+1) → Prop)
    (heads : ∀ row ∈ side.entries, ∃ child, row.2 = .succ child ∧ test child) :
    ∃ previous, side.predecessors = some previous ∧ ∀ row ∈ previous.entries, test row.2 := by
  exact System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d side => ∀ test : Expr v (d+1) → Prop,
      (∀ row ∈ side.entries, ∃ child, row.2 = .succ child ∧ test child) →
        ∃ previous, side.predecessors = some previous ∧ ∀ row ∈ previous.entries, test row.2)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (by
      intro _ _ _
      refine ⟨.empty, rfl, ?_⟩
      intro row member
      cases member)
    (by
      intro _ face line tail _ ih test heads
      obtain ⟨child, shape, fulfills⟩ := heads (face, line) List.mem_cons_self
      obtain ⟨previous, found, allPrevious⟩ := ih test
        (fun row member => heads row (List.mem_cons_of_mem _ member))
      change line = child.succ at shape
      refine ⟨.cons face child previous, ?_, ?_⟩
      · rw [shape, System.predecessors, found]
        rfl
      · intro row member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact fulfills
        · exact allPrevious row inTail)
    side test heads

private theorem dispatch_numeral (n : Nat) (side : System v d)
    (heads : ∀ row ∈ side.entries, row.2 = numeral n) :
    dispatch (numeral n) side = numeral n := by
  induction n generalizing side with
  | zero => simp only [numeral, dispatch.eq_def, (System.allZero_iff _).mpr heads, ite_true]
  | succ n ih =>
    obtain ⟨previous, found, allPrevious⟩ := predecessors_satisfy side (· = numeral n)
      (fun row member => ⟨numeral n, heads row member, rfl⟩)
    change dispatch (.succ (numeral n)) side = .succ (numeral n)
    rw [dispatch.eq_def]
    change (match side.predecessors with
      | some earlier => Expr.succ (dispatch (numeral n) earlier)
      | none => Expr.box (Expr.succ (numeral n)) side) = Expr.succ (numeral n)
    rw [found]
    exact congrArg Expr.succ (ih _ allPrevious)

/-- The number of exposed successor constructors at the root. -/
def leadingSuccessors : Expr v d → Nat
  | .succ previous => (leadingSuccessors previous).succ
  | _ => 0

private theorem dispatch_head (cap : Expr v d) (side : System v d)
    (heads : ∀ row ∈ side.entries, leadingSuccessors row.2 = leadingSuccessors cap) :
    leadingSuccessors (dispatch cap side) = leadingSuccessors cap := by
  exact Expr.rec
    (motive_1 := fun d cap => ∀ side : System v d,
      (∀ row ∈ side.entries, leadingSuccessors row.2 = leadingSuccessors cap) →
        leadingSuccessors (dispatch cap side) = leadingSuccessors cap)
    (motive_2 := fun _ _ => True)
    (by
      intro _ side _
      rw [dispatch.eq_def]
      change leadingSuccessors (if side.allZero then .zero else .box .zero side) = 0
      split <;> rfl)
    (by intros; rw [dispatch.eq_def]; rfl)
    (by
      intro _ body ih side heads
      obtain ⟨previous, found, allPrevious⟩ := predecessors_satisfy side
        (fun child => leadingSuccessors child = leadingSuccessors body) (by
          intro row member
          have head := heads row member
          cases shape : row.2 <;> simp [shape, leadingSuccessors] at head
          case succ child => exact ⟨child, rfl, head⟩)
      rw [dispatch.eq_def]
      change leadingSuccessors (match side.predecessors with
        | some earlier => .succ (dispatch body earlier)
        | none => .box (.succ body) side) = (leadingSuccessors body).succ
      rw [found]
      exact congrArg Nat.succ (ih _ allPrevious))
    (by intros; rw [dispatch.eq_def]; rfl)
    (by intros; rw [dispatch.eq_def]; rfl)
    trivial (by intros; trivial)
    cap side heads

private theorem applyPred_head (term : Expr v d) :
    leadingSuccessors (applyPred term) = (leadingSuccessors term).pred := by
  cases term <;> rfl

private def EvaluationHeads (term : Expr v d) : Prop :=
  leadingSuccessors (evaluate term) = readNat (fun _ => 0) term ∧
    ((∀ env, readNat env term = readNat (fun _ => 0) term) →
      evaluate term = numeral (readNat (fun _ => 0) term))

private theorem evaluate_heads_live (term : Expr v d) (typed : Typed term) (live : Live term) :
    EvaluationHeads term := by
  have bySize (size : Nat) : ∀ {d} (term : Expr v d), term.nodes = size →
      Typed term → Live term → EvaluationHeads term := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d term counted typed live
      cases term with
      | zero =>
        unfold EvaluationHeads
        rw [evaluate.eq_def]
        exact ⟨rfl, fun _ => rfl⟩
      | var name =>
        unfold EvaluationHeads
        rw [evaluate.eq_def]
        refine ⟨rfl, ?_⟩
        intro constant
        have impossible := constant (fun _ => 1)
        change 1 = 0 at impossible
        cases impossible
      | succ body =>
        have less : body.nodes < size := by rw [← counted]; simp [Expr.nodes]
        have normalized := smaller _ less body rfl typed.unSucc live
        unfold EvaluationHeads
        rw [evaluate.eq_def]
        refine ⟨congrArg Nat.succ normalized.1, ?_⟩
        intro constant
        exact congrArg Expr.succ (normalized.2 (fun env => Nat.succ.inj (constant env)))
      | pred body =>
        have less : body.nodes < size := by rw [← counted]; simp [Expr.nodes]
        cases typed with
        | pred bodyTyped =>
          have normalized := smaller _ less body rfl bodyTyped live
          unfold EvaluationHeads
          rw [evaluate.eq_def]
          change leadingSuccessors (applyPred (evaluate body)) = (readNat (fun _ => 0) body).pred ∧
            ((∀ env, (readNat env body).pred = (readNat (fun _ => 0) body).pred) →
              applyPred (evaluate body) = numeral (readNat (fun _ => 0) body).pred)
          refine ⟨(applyPred_head _).trans (congrArg Nat.pred normalized.1), ?_⟩
          intro constant
          rw [normalized.2 (readNat_pred_constant constant)]
          cases readNat (fun _ => 0) body <;> rfl
      | box cap side =>
        cases full : side.full with
        | some line =>
          have member := System.full_member full
          have inSide := System.nodes_of_member member
          have closed := substitute_nodes line (Sub.close true)
          have less : (closeAt true line).nodes < size := by
            rw [← counted]
            simp only [Expr.nodes]
            change (closeAt true line).nodes ≤ line.nodes at closed
            omega
          have row := LiveRows.member live.2 member
          have normalized := smaller _ less _ rfl (typed.upper ([], line) member) (row.2.closeAt true)
          have reader (env : Fin v → Nat) :
              readNat env (closeAt true line) = readNat env (.box cap side) :=
            (readNat_closeAt env line true).trans (typed.readNat_rows env ([], line) member row.1).symm
          unfold EvaluationHeads
          rw [evaluate_full cap side full]
          refine ⟨normalized.1.trans (reader _), ?_⟩
          intro constant
          have lineConstant (env : Fin v → Nat) :=
            (reader env).trans ((constant env).trans (reader _).symm)
          exact (normalized.2 lineConstant).trans (congrArg numeral (reader _))
        | none =>
          have capLess : cap.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
          have capResult := smaller _ capLess cap rfl typed.cap live.1
          have rowResult (row : Profile d × Expr v (d+1)) (member : row ∈ side.entries) :
              EvaluationHeads row.2 ∧ (∀ env, readNat env row.2 = readNat env cap) := by
            have inSide := System.nodes_of_member member
            have less : row.2.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
            have ready := LiveRows.member live.2 member
            have lineTyped : Typed row.2 := by
              cases typed with
              | box _ lines _ _ _ _ => exact lines row member
            exact ⟨smaller _ less _ rfl lineTyped ready.2,
              fun env => (typed.readNat_rows env row member ready.1).symm⟩
          unfold EvaluationHeads
          rw [evaluate_no_full cap side full]
          constructor
          · refine (dispatch_head _ _ ?_).trans capResult.1
            intro row member
            rw [System.map_entries] at member
            obtain ⟨original, input, rfl⟩ := List.mem_map.mp member
            have result := rowResult original input
            exact result.1.1.trans ((result.2 _).trans capResult.1.symm)
          · intro constant
            rw [capResult.2 constant]
            apply dispatch_numeral
            intro row member
            rw [System.map_entries] at member
            obtain ⟨original, input, rfl⟩ := List.mem_map.mp member
            have result := rowResult original input
            have lineConstant (env : Fin v → Nat) :=
              (result.2 env).trans ((constant env).trans (result.2 _).symm)
            exact (result.1.2 lineConstant).trans (congrArg numeral (result.2 _))
  exact bySize term.nodes term rfl typed live

private theorem chartPreparedValue_heads (chart : Profile d) {term : Expr v d} (typed : Typed term) :
    leadingSuccessors (chartPreparedValue chart term) = readNat (fun _ => 0) term ∧
      ((∀ env, readNat env term = readNat (fun _ => 0) term) →
        chartPreparedValue chart term = numeral (readNat (fun _ => 0) term)) := by
  let restricted := specializeToChart chart term
  have restrictedTyped : Typed restricted := typed.substitute (Sub.forChart chart)
  have pruned := pruneInconsistent_sound [] restrictedTyped
  have good : Consistent (signed ([] : Profile d)) := by simp [signed, Consistent]
  have values (env : Fin v → Nat) : readNat env (pruneInconsistent restricted) = readNat env term :=
    (pruned.readNat good env).symm.trans (readNat_substitute env term _)
  have result := evaluate_heads_live _ pruned.typed.right (live_prune restricted)
  refine ⟨result.1.trans (values _), ?_⟩
  intro constant
  have constantPruned (env : Fin v → Nat) : readNat env (pruneInconsistent restricted) =
      readNat (fun _ => 0) (pruneInconsistent restricted) :=
    (values env).trans ((constant env).trans (values _).symm)
  exact (result.2 constantPruned).trans (congrArg numeral (values _))

theorem chartPreparedValue_leadingSuccessors (chart : Profile d) {term : Expr v d} (typed : Typed term) :
    leadingSuccessors (chartPreparedValue chart term) = readNat (fun _ => 0) term :=
  (chartPreparedValue_heads chart typed).1

theorem chartPreparedValue_constant (chart : Profile d) {term : Expr v d} (typed : Typed term)
    (constant : ∀ env, readNat env term = readNat (fun _ => 0) term) :
    chartPreparedValue chart term = numeral (readNat (fun _ => 0) term) :=
  (chartPreparedValue_heads chart typed).2 constant

private theorem emptyEnvironment_unique (env : Fin 0 → Nat) : env = Fin.elim0 :=
  funext (fun x => Fin.elim0 x)

/-- Well-typed terms with no term variables have constant readback. -/
theorem chartPreparedValue_closed (chart : Profile d) {term : Expr 0 d} (typed : Typed term) :
    chartPreparedValue chart term = numeral (readClosed term) := by
  have constant (env : Fin 0 → Nat) : readNat env term = readNat (fun _ => 0) term := by
    rw [emptyEnvironment_unique env, emptyEnvironment_unique (fun _ => 0)]
  simpa only [emptyEnvironment_unique (fun _ => 0), readClosed] using
    chartPreparedValue_constant chart typed constant

theorem readNat_monotone (term : Expr v d) {first second : Fin v → Nat}
    (ordered : ∀ x, first x ≤ second x) : readNat first term ≤ readNat second term := by
  exact Expr.rec (motive_1 := fun _ t => readNat first t ≤ readNat second t)
    (motive_2 := fun _ _ => True)
    (by intro; exact Nat.le_refl _) (by intro _ x; exact ordered x)
    (by intro _ _ ih; exact Nat.succ_le_succ ih)
    (by intro _ _ ih; exact Nat.pred_le_pred ih)
    (by intro _ _ _ capIH _; exact capIH)
    trivial (by intros; trivial) term

theorem chartPreparedValue_zero_iff (chart : Profile d) {term : Expr v d} (typed : Typed term) :
    chartPreparedValue chart term = .zero ↔ ∀ env, readNat env term = 0 := by
  constructor
  · intro zero env
    let specialized := specializeToChart chart term
    have eq := preparedValue_sound [] (typed.substitute (Sub.forChart chart))
    have zeroRead := eq.readNat (by simp [signed, Consistent]) env
    change readNat env specialized = readNat env (chartPreparedValue chart term) at zeroRead
    rw [zero] at zeroRead
    exact (readNat_substitute env term (Sub.forChart chart)).symm.trans zeroRead
  · intro zero
    have constant (env : Fin v → Nat) : readNat env term = readNat (fun _ => 0) term :=
      (zero env).trans (zero _).symm
    rw [chartPreparedValue_constant chart typed constant, zero]
    rfl

theorem chartPreparedValue_cube_head (chart : Profile d) (target : Profile e) {term : Expr v d}
    (typed : Typed term) (sub : CubeSub d e) :
    leadingSuccessors (chartPreparedValue target (substituteCube sub term)) =
      leadingSuccessors (chartPreparedValue chart term) := by
  rw [chartPreparedValue_leadingSuccessors _ (typed.substituteCube sub),
    chartPreparedValue_leadingSuccessors _ typed, readNat_substituteCube]

private theorem observe_numeral (profile : Profile d) (n : Nat) :
    observe profile (numeral n : Expr v d) = numeral n := by
  induction n with
  | zero => rw [numeral, observe.eq_def]
  | succ n ih =>
    rw [numeral, observe.eq_def]
    exact congrArg Expr.succ ih

private theorem checkObserved_numeral (profile : Profile d) (n : Nat) :
    checkObserved profile (numeral n : Expr v d) (numeral n : Expr v d) = true := by
  induction n with
  | zero =>
    rw [checkObserved.eq_def, observe_numeral]
    cases consistentB (signed profile) <;> simp [numeral]
  | succ n ih =>
    rw [checkObserved.eq_def, observe_numeral]
    cases consistentB (signed profile) <;> simp [numeral, ih]

/-- The checker compares the numerals of any two typed terms with
    constant numerical readback, even if term variables are in scope. -/
theorem checkEqn_constant_readback (chart : Profile d) {a b : Expr v d}
    (left : Typed a) (right : Typed b)
    (leftConstant : ∀ env, readNat env a = readNat (fun _ => 0) a)
    (rightConstant : ∀ env, readNat env b = readNat (fun _ => 0) b) :
    checkEqn chart a b = true ↔
      ¬Consistent (signed chart) ∨ readNat (fun _ => 0) a = readNat (fun _ => 0) b := by
  constructor
  · intro accepted
    by_cases valid : Consistent (signed chart)
    · exact .inr ((checkEqn_sound chart left right accepted).readNat valid (fun _ => 0))
    · exact .inl valid
  · intro gives
    apply (checkEqn_success chart a b).mpr
    rcases gives with empty | same
    · exact .inl empty
    · apply Or.inr
      rw [chartPreparedValue_constant chart left leftConstant,
        chartPreparedValue_constant chart right rightConstant, same]
      exact checkObserved_numeral chart _

theorem checkEqn_constant_iff (chart : Profile d) {a b : Expr v d}
    (left : Typed a) (right : Typed b)
    (leftConstant : ∀ env, readNat env a = readNat (fun _ => 0) a)
    (rightConstant : ∀ env, readNat env b = readNat (fun _ => 0) b) :
    checkEqn chart a b = true ↔ Eqn chart a b := by
  refine ⟨checkEqn_sound chart left right, ?_⟩
  intro eq
  apply (checkEqn_constant_readback chart left right leftConstant rightConstant).mpr
  by_cases valid : Consistent (signed chart)
  · exact .inr (eq.readNat valid (fun _ => 0))
  · exact .inl valid

/-- On a nonempty chart, comparing closed terms amounts to comparing
    the two natural numbers computed by readback. -/
theorem checkEqn_closed_readback (chart : Profile d) {a b : Expr 0 d}
    (left : Typed a) (right : Typed b) :
    checkEqn chart a b = true ↔ ¬Consistent (signed chart) ∨ readClosed a = readClosed b := by
  have constant (term : Expr 0 d) (env : Fin 0 → Nat) :
      readNat env term = readNat (fun _ => 0) term := by
    rw [emptyEnvironment_unique env, emptyEnvironment_unique (fun _ => 0)]
  simpa only [emptyEnvironment_unique (fun _ => 0), readClosed] using
    checkEqn_constant_readback chart left right (constant a) (constant b)

/-- For well-typed terms without term variables the Boolean test has no
    false negatives, including in positive dimension. -/
theorem checkEqn_closed_iff (chart : Profile d) {a b : Expr 0 d}
    (left : Typed a) (right : Typed b) :
    checkEqn chart a b = true ↔ Eqn chart a b := by
  constructor
  · exact checkEqn_sound chart left right
  · intro eq
    apply (checkEqn_closed_readback chart left right).mpr
    by_cases valid : Consistent (signed chart)
    · exact .inr (eq.readNat valid Fin.elim0)
    · exact .inl valid

/-- The Boolean typing check is also complete for raw terms without term
    variables. Every lower equation and open overlap is checked in its chart. -/
theorem checkTyped_closed_iff (term : Expr 0 d) : checkTyped term = true ↔ Typed term := by
  refine ⟨checkTyped_sound, checkTyped_of_completeEqn ?_⟩
  intro _ chart _ _ eq
  exact (checkEqn_closed_iff chart eq.typed.1 eq.typed.2).mpr eq

section Examples

private def movingNumeral : Expr 0 2 :=
  .box (numeral 1) (.cons [(0, true)] (numeral 1) .empty)

private theorem movingNumeral_typed : Typed movingNumeral :=
  Typed.singletonBox [(0, true)] (.succ .zero) (.succ .zero)
    (.succ .zero) (.succ .zero) (.refl (.succ .zero))

-- The side line uses name 0: closing at false drops its row, while
-- closing at true leaves a full row.
example : closeAt false movingNumeral = .box (numeral 1) .empty := rfl
example : closeAt true movingNumeral =
    .box (numeral 1) (.cons [] (numeral 1) .empty) := rfl

private def recursiveClosed : Expr 0 1 :=
  .box (numeral 1) (.cons [(0, true)] movingNumeral .empty)

private theorem recursiveClosed_typed : Typed recursiveClosed := by
  have lower := movingNumeral_typed.substitute (Sub.close false)
  have upper := movingNumeral_typed.substitute (Sub.close true)
  have computes := chartPreparedValue_sound [(0, true)] lower
  rw [chartPreparedValue_closed _ lower] at computes
  exact Typed.singletonBox [(0, true)] (.succ .zero) movingNumeral_typed lower upper computes.symm

example : checkEqn [] recursiveClosed (numeral 1) = true :=
  (checkEqn_closed_readback [] recursiveClosed_typed (.succ .zero)).mpr (.inr rfl)

example : checkTyped recursiveClosed = true :=
  (checkTyped_closed_iff _).mpr recursiveClosed_typed

private def wrongLowerEdge : Expr 0 1 :=
  .box .zero (.cons [(0, true)] (numeral 1) .empty)

example : checkTyped wrongLowerEdge = false := by
  cases result : checkTyped wrongLowerEdge
  · rfl
  · have typed := (checkTyped_closed_iff _).mp result
    cases typed with
    | box _ _ _ _ lower _ =>
      have eq := lower ([(0, true)], numeral 1) List.mem_cons_self
      have valid : Consistent (signed ([(0, true)] : Profile 1)) :=
        (consistentB_iff _).mp rfl
      have numbers := eq.readNat valid Fin.elim0
      change 0 = 1 at numbers
      cases numbers

private def openConstant : Expr 1 1 :=
  .box .zero (.cons [(0, false), (0, true)] (.var 0) .empty)

private theorem openConstant_typed : Typed openConstant := by
  have empty : ¬Consistent (signed ([(0, false), (0, true)] : Profile 1)) := by
    intro valid
    have tested := (consistentB_iff _).mpr valid
    cases tested
  exact Typed.singletonBox [(0, false), (0, true)] .zero (.var 0)
    (.var 0) (.var 0) (.empty empty .zero (.var 0))

-- A variable occurring on an empty side has no effect on the prepared numeral.
example (chart : Profile 1) : chartPreparedValue chart openConstant = .zero :=
  (chartPreparedValue_zero_iff chart openConstant_typed).mpr (fun _ => rfl)

example : readbackIndependent openConstant = true := rfl

end Examples

end NatCubical.BoundSides

namespace NatCubical.BoundSides

/-- Adding an independent dimension preserves consistency of every
    retained row. -/
theorem Live.weaken {term : Expr v d} (live : Live term) : Live (BoundSides.weaken term) := by
  apply live.substitute weakenNames
  intro a b image first second
  have left : a.succ = image := Image.name.inj first
  have right : b.succ = image := Image.name.inj second
  exact Fin.succ_inj.mp (left.trans right.symm)

end NatCubical.BoundSides
