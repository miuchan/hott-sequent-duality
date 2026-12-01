import NatBoundMixed

namespace NatCubical.BoundSides

open CCHMGeometry

deriving instance DecidableEq for Expr, System

def coversB (profile face : Profile d) : Bool :=
  face.all (fun literal => profile.contains literal)

theorem coversB_iff (profile face : Profile d) :
    coversB profile face = true ↔ Covers profile face := by
  simp [coversB, Covers, List.all_eq_true]

def selectedLine (profile : Profile d) (side : System v d) :
    Option (Profile d × Expr v (d+1)) :=
  side.entries.find? (fun branch => coversB profile branch.1)

theorem selectedLine_sound {profile : Profile d} {side : System v d}
    {branch : Profile d × Expr v (d+1)} (selected : selectedLine profile side = some branch) :
    branch ∈ side.entries ∧ Covers profile branch.1 := by
  have selection : side.entries.find? (fun branch => coversB profile branch.1) = some branch :=
    selected
  have accepts := @List.find?_some (Profile d × Expr v (d+1))
    (fun branch => coversB profile branch.1) branch side.entries selection
  exact ⟨List.mem_of_find?_eq_some selection, (coversB_iff _ _).mp accepts⟩

/-- Observe a term on a chart using the exact full-face rule. Inactive
    boxes stay intact, so a computation valid only on the chart never
    replaces the globally typed cap of a residual box. -/
def observe (profile : Profile d) (term : Expr v d) : Expr v d :=
  match term with
  | .zero => .zero
  | .var x => .var x
  | .succ t => .succ (observe profile t)
  | .pred t => applyPred (observe profile t)
  | .box cap side =>
    match _found : selectedLine profile side with
    | some branch => observe profile (closeAt true branch.2)
    | none => .box cap side
termination_by term.nodes
decreasing_by
  · simp [Expr.nodes]
  · simp [Expr.nodes]
  · have inSide := System.nodes_of_member (selectedLine_sound _found).1
    have closed := substitute_nodes branch.2 (Sub.close true)
    change (substitute (Sub.close true) branch.2).nodes < cap.nodes + side.nodes + 1
    omega

theorem observe_forced (profile : Profile d) (cap : Expr v d) (side : System v d)
    {branch : Profile d × Expr v (d+1)} (selected : selectedLine profile side = some branch) :
    observe profile (.box cap side) = observe profile (closeAt true branch.2) := by
  rw [observe.eq_def]
  dsimp only
  split
  · rename_i found eq
    have same := Option.some.inj (eq.symm.trans selected)
    subst found
    rfl
  · rename_i absent
    rw [selected] at absent
    cases absent

theorem observe_dormant (profile : Profile d) (cap : Expr v d) (side : System v d)
    (absent : selectedLine profile side = none) :
    observe profile (.box cap side) = .box cap side := by
  rw [observe.eq_def]
  dsimp only
  split
  · rename_i _ found
    rw [absent] at found
    cases found
  · rfl

theorem observe_sound (profile : Profile d) {term : Expr v d} (typed : Typed term) :
    Eqn profile term (observe profile term) := by
  have bySize (size : Nat) : ∀ term : Expr v d, term.nodes = size → Typed term →
      Eqn profile term (observe profile term) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro term counted typed
      cases term with
      | zero =>
        rw [observe.eq_def]
        exact .refl .zero
      | var x =>
        rw [observe.eq_def]
        exact .refl (.var x)
      | succ previous =>
        have less : previous.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [observe.eq_def]
        exact .succ (smaller _ less previous rfl typed.unSucc)
      | pred argument =>
        have less : argument.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [observe.eq_def]
        cases typed with
        | pred argTyped =>
          have eq := smaller _ less argument rfl argTyped
          exact (Eqn.pred eq).trans (applyPred_sound _ eq.typed.right)
      | box cap side =>
        cases checked : selectedLine profile side with
        | none =>
          rw [observe_dormant _ _ _ checked]
          exact .refl typed
        | some branch =>
          rw [observe_forced _ _ _ checked]
          obtain ⟨member, covers⟩ := selectedLine_sound checked
          have inSide := System.nodes_of_member member
          have closed := substitute_nodes branch.2 (Sub.close true)
          have less : (closeAt true branch.2).nodes < size := by
            rw [← counted]
            change (substitute (Sub.close true) branch.2).nodes < cap.nodes + side.nodes + 1
            omega
          exact (Eqn.full typed member covers).trans
            (smaller _ less _ rfl (typed.upper branch member))
  exact bySize term.nodes term rfl typed

private theorem applyPred_nodes (term : Expr v d) : (applyPred term).nodes ≤ term.nodes + 1 := by
  cases term <;> simp [applyPred, Expr.nodes] <;> omega

theorem observe_nodes (profile : Profile d) (term : Expr v d) :
    (observe profile term).nodes ≤ term.nodes := by
  have bySize (size : Nat) : ∀ term : Expr v d, term.nodes = size →
      (observe profile term).nodes ≤ term.nodes := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro term counted
      cases term with
      | zero => rw [observe.eq_def]; exact Nat.le_refl _
      | var x => rw [observe.eq_def]; exact Nat.le_refl _
      | succ previous =>
        have less : previous.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [observe.eq_def]
        exact Nat.add_le_add_right (smaller _ less previous rfl) 1
      | pred argument =>
        have less : argument.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [observe.eq_def]
        exact Nat.le_trans (applyPred_nodes _) (Nat.add_le_add_right (smaller _ less argument rfl) 1)
      | box cap side =>
        cases picked : selectedLine profile side with
        | none =>
          rw [observe_dormant _ _ _ picked]
          exact Nat.le_refl _
        | some branch =>
          rw [observe_forced _ _ _ picked]
          have inSide := System.nodes_of_member (selectedLine_sound picked).1
          have closed : (closeAt true branch.2).nodes ≤ branch.2.nodes :=
            substitute_nodes branch.2 (Sub.close true)
          have less : (closeAt true branch.2).nodes < size := by
            rw [← counted]
            simp only [Expr.nodes]
            omega
          exact Nat.le_trans (smaller _ less _ rfl) (by rw [counted]; exact Nat.le_of_lt less)
  exact bySize term.nodes term rfl

private theorem line_typed {cap : Expr v d} {side : System v d}
    (typed : Typed (.box cap side)) {branch}
    (member : branch ∈ side.entries) : Typed branch.2 := by
  cases typed with
  | box _ lines _ _ _ _ => exact lines branch member

private def System.liveRows : System v d → System v d
  | .empty => .empty
  | .cons face line tail =>
    if consistentB (signed face) then .cons face line tail.liveRows else tail.liveRows

private theorem System.liveRows_entries (side : System v d) :
    side.liveRows.entries = side.entries.filter (fun row => consistentB (signed row.1)) := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ side =>
      side.liveRows.entries = side.entries.filter (fun row => consistentB (signed row.1)))
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) rfl ?_ side
  intro _ face line tail _ tailIH
  cases live : consistentB (signed face) <;>
    simp [System.liveRows, System.entries, live, tailIH]

private theorem System.mem_liveRows {side : System v d} {branch : Profile d × Expr v (d+1)} :
    branch ∈ side.liveRows.entries ↔ branch ∈ side.entries ∧ Consistent (signed branch.1) := by
  simp [System.liveRows_entries, consistentB_iff]

private theorem Typed.liveRows {cap : Expr v d} {side : System v d}
    (typed : Typed (.box cap side)) : Typed (.box cap side.liveRows) := by
  cases typed with
  | box capTyped lines lowerTyped upperTyped lower overlap =>
    refine .box capTyped ?_ ?_ ?_ ?_ ?_
    · exact fun row member => lines row (System.mem_liveRows.mp member).1
    · exact fun row member => lowerTyped row (System.mem_liveRows.mp member).1
    · exact fun row member => upperTyped row (System.mem_liveRows.mp member).1
    · exact fun row member => lower row (System.mem_liveRows.mp member).1
    · exact fun a ha b hb => overlap a (System.mem_liveRows.mp ha).1 b (System.mem_liveRows.mp hb).1

mutual
  /-- Remove inconsistent clauses from the entire recursive syntax.
      Their lines have no observation on a consistent chart. -/
  def pruneInconsistent : Expr v d → Expr v d
    | .zero => .zero
    | .var name => .var name
    | .succ child => .succ (pruneInconsistent child)
    | .pred child => .pred (pruneInconsistent child)
    | .box cap side => .box (pruneInconsistent cap) (pruneInconsistentSide side)

  def pruneInconsistentSide : System v d → System v d
    | .empty => .empty
    | .cons face line tail =>
      if consistentB (signed face) then
        .cons face (pruneInconsistent line) (pruneInconsistentSide tail)
      else pruneInconsistentSide tail
end

private theorem pruneInconsistentSide_eq (side : System v d) :
    pruneInconsistentSide side = side.liveRows.mapLines pruneInconsistent := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ side => pruneInconsistentSide side = side.liveRows.mapLines pruneInconsistent)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) rfl ?_ side
  intro _ face line tail _ tailIH
  cases live : consistentB (signed face) <;>
    simp [pruneInconsistentSide, System.liveRows, System.mapLines, live, tailIH]

theorem pruneInconsistent_sound (profile : Profile d) {term : Expr v d}
    (typed : Typed term) : Eqn profile term (pruneInconsistent term) := by
  have bySize (size : Nat) : ∀ {d} (t : Expr v d), t.nodes = size → Typed t →
      ∀ p : Profile d, Eqn p t (pruneInconsistent t) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d t counted evidence p
      cases t with
      | zero => exact .refl .zero
      | var name => exact .refl (.var name)
      | succ child =>
        have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
        exact .succ (smaller _ less _ rfl evidence.unSucc p)
      | pred child =>
        have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
        cases evidence with
        | pred childTyped => exact .pred (smaller _ less _ rfl childTyped p)
      | box cap side =>
        rw [pruneInconsistent, pruneInconsistentSide_eq]
        have capSmall : cap.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
        have capEq := smaller _ capSmall _ rfl evidence.cap []
        have capChanged := evidence.replaceCap capEq
        have liveTyped := capChanged.liveRows
        have dropRows : Eqn p (.box (pruneInconsistent cap) side)
            (.box (pruneInconsistent cap) side.liveRows) := by
          refine Eqn.boxLiveRows_of_matches capChanged liveTyped ?_ ?_
          · intro branch member valid
            exact ⟨branch.2, System.mem_liveRows.mpr ⟨member, valid⟩,
              .refl (line_typed capChanged member)⟩
          · intro branch member _
            have original := (System.mem_liveRows.mp member).1
            exact ⟨branch.2, original, .refl (line_typed capChanged original)⟩
        have lineEq : ∀ branch ∈ side.liveRows.entries,
            Eqn (liftProfile branch.1) branch.2 (pruneInconsistent branch.2) := by
          intro branch member
          have original := (System.mem_liveRows.mp member).1
          have inside := System.nodes_of_member original
          have less : branch.2.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
          exact smaller _ less _ rfl (line_typed evidence original) _
        have linesChanged := liveTyped.replaceLines pruneInconsistent lineEq
        exact (Eqn.boxCap evidence capChanged (capEq.restrict (covers_empty p))).trans
          (dropRows.trans (Eqn.mapLines pruneInconsistent liveTyped linesChanged lineEq))
  exact bySize term.nodes term rfl typed profile

/-- A mixed substitution may turn a retained profile into an empty one.
    Pruning before or after substitution still gives equal typed terms. -/
theorem pruneInconsistent_mixed {term : Expr source d} (typed : Typed term)
    (sub : CubeSub d e) (env : Fin source → Expr target e)
    (envTyped : ∀ x, Typed (env x)) (chart : Profile e) :
    Eqn chart (mixed sub env (pruneInconsistent term))
      (pruneInconsistent (mixed sub env term)) := by
  have kept := (pruneInconsistent_sound [] typed).mixedSubstitution sub env envTyped
    (chart := chart) ⟨[], List.mem_cons_self, covers_empty chart⟩
  exact kept.symm.trans (pruneInconsistent_sound chart kept.typed.left)

/-- Assigning an endpoint preserves the input name on any chart that
    contains the chosen endpoint. All other names are left untouched. -/
def Sub.FixesOn (sub : Sub d d) (profile : Profile d) : Prop :=
  ∀ name, sub name = .name name ∨
    ∃ value, sub name = .endpoint value ∧ (name, value) ∈ profile

private theorem Sub.FixesOn.restrict {sub : Sub d d} {inner outer : Profile d}
    (fixed : sub.FixesOn inner) (included : Covers outer inner) : sub.FixesOn outer := by
  intro name
  rcases fixed name with unchanged | ⟨value, chosen, member⟩
  · exact .inl unchanged
  · exact .inr ⟨value, chosen, included _ member⟩

private theorem Sub.FixesOn.lift {sub : Sub d d} {profile : Profile d}
    (fixed : sub.FixesOn profile) : sub.lift.FixesOn (liftProfile profile) := by
  intro name
  refine Fin.cases (.inl rfl) (fun old => ?_) name
  rcases fixed old with unchanged | ⟨value, chosen, member⟩
  · exact .inl (by simp [Sub.lift, unchanged, Image.raise])
  · exact .inr ⟨value, by simp [Sub.lift, chosen, Image.raise],
      List.mem_map.mpr ⟨(old, value), member, rfl⟩⟩

private theorem endpoints_agree {profile : Profile d} {name : Fin d} {a b : Bool}
    (valid : Consistent (signed profile)) (here : (name, a) ∈ profile)
    (there : (name, b) ∈ profile) : a = b := by
  by_cases same : a = b
  · exact same
  · have flip : (!a) = b := by cases a <;> cases b <;> simp_all
    have first : (name.val, a) ∈ signed profile := List.mem_map.mpr ⟨_, here, rfl⟩
    have second : (name.val, b) ∈ signed profile := List.mem_map.mpr ⟨_, there, rfl⟩
    exact (valid _ first (by
      change (name.val, !a) ∈ signed profile
      rw [flip]
      exact second)).elim

private theorem Sub.FixesOn.pull_of_covered {sub : Sub d d} {profile row : Profile d}
    (fixed : sub.FixesOn profile) (valid : Consistent (signed profile)) (included : Covers profile row) :
    ∃ target, pull sub row = some target ∧ Covers profile target := by
  induction row with
  | nil => exact ⟨[], rfl, covers_empty _⟩
  | cons literal tail ih =>
    obtain ⟨target, hit, tailCovered⟩ := ih (fun literal member => included literal (List.mem_cons_of_mem _ member))
    obtain ⟨name, expected⟩ := literal
    have present := included (name, expected) List.mem_cons_self
    rcases fixed name with unchanged | ⟨value, chosen, member⟩
    · refine ⟨(name, expected) :: target, by simp [pull, unchanged, hit], ?_⟩
      intro l inside
      rcases List.mem_cons.mp inside with rfl | inTail
      · exact present
      · exact tailCovered l inTail
    · have same := endpoints_agree valid member present
      exact ⟨target, by simp [pull, chosen, same, hit], tailCovered⟩

private theorem Sub.FixesOn.pull_covers_original {sub : Sub d d} {chart profile row target : Profile d}
    (fixed : sub.FixesOn chart) (hasChart : Covers profile chart)
    (hit : pull sub row = some target) (hasTarget : Covers profile target) : Covers profile row := by
  induction row generalizing target with
  | nil => exact covers_empty _
  | cons literal tail ih =>
    obtain ⟨name, expected⟩ := literal
    rcases fixed name with unchanged | ⟨value, chosen, member⟩
    · cases tailHit : pull sub tail with
      | none => simp [pull, unchanged, tailHit] at hit
      | some remaining =>
        have targetEq : (name, expected) :: remaining = target := by
          simpa only [pull, unchanged, tailHit, Option.map_some, Option.some.injEq] using hit
        subst target
        have rest := ih tailHit (fun l member => hasTarget l (List.mem_cons_of_mem _ member))
        intro l included
        rcases List.mem_cons.mp included with rfl | inTail
        · exact hasTarget _ List.mem_cons_self
        · exact rest _ inTail
    · by_cases same : value = expected
      · have tailHit : pull sub tail = some target := by simpa [pull, chosen, same] using hit
        intro l included
        rcases List.mem_cons.mp included with rfl | inTail
        · exact hasChart _ (same ▸ member)
        · exact ih tailHit hasTarget _ inTail
      · simp [pull, chosen, same] at hit

private theorem substituteSide_has_row {sub : Sub d e} {side : System v d}
    {old : Profile d × Expr v (d+1)} {face : Profile e}
    (member : old ∈ side.entries) (hit : pull sub old.1 = some face) :
    (face, substitute sub.lift old.2) ∈ (substituteSide sub side).entries := by
  rw [substituteSide_entries]
  refine List.mem_filterMap.mpr ⟨old, member, ?_⟩
  change (pull sub old.1).map (fun p => (p, substitute sub.lift old.2)) = _
  rw [hit]
  rfl

/-- Endpoints prescribed by the current chart may be substituted in a
    recursive term while retaining a typed source equation on that chart. -/
theorem Sub.FixesOn.specialize_sound {sub : Sub d d} {chart : Profile d} {term : Expr v d}
    (fixed : sub.FixesOn chart) (typed : Typed term) : Eqn chart term (substitute sub term) := by
  have bySize (size : Nat) : ∀ {d} (term : Expr v d), term.nodes = size → Typed term →
      ∀ (sub : Sub d d) (chart : Profile d), sub.FixesOn chart →
        Eqn chart term (substitute sub term) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d t counted evidence next scope held
      cases t with
      | zero => exact .refl .zero
      | var name => exact .refl (.var name)
      | succ child =>
        have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
        exact .succ (smaller _ less _ rfl evidence.unSucc next scope held)
      | pred child =>
        have less : child.nodes < size := by rw [← counted]; simp [Expr.nodes]
        cases evidence with
        | pred childTyped => exact .pred (smaller _ less _ rfl childTyped next scope held)
      | box cap side =>
        have capSmall : cap.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
        have capEq := smaller _ capSmall _ rfl evidence.cap next scope held
        refine Eqn.boxScopedRows_of_matches evidence (evidence.substitute next) capEq ?_ ?_
        · intro row member visible
          have left := covers_append_left scope row.1
          have right := covers_append_right scope row.1
          have rowFixed := held.restrict left
          obtain ⟨face, hit, covered⟩ := rowFixed.pull_of_covered visible right
          refine ⟨⟨face, substitute next.lift row.2, substituteSide_has_row member hit, covered⟩, ?_⟩
          have inside := System.nodes_of_member member
          have less : row.2.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
          exact smaller _ less _ rfl (line_typed evidence member) _ _ rowFixed.lift
        · intro row member _
          obtain ⟨original, inSide, hit, lineEq⟩ := substituteSide_origin member
          have left := covers_append_left scope row.1
          have right := covers_append_right scope row.1
          have covered := held.pull_covers_original left hit right
          refine ⟨⟨original.1, original.2, inSide, covered⟩, ?_⟩
          have inside := System.nodes_of_member inSide
          have less : original.2.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
          rw [← lineEq]
          exact smaller _ less _ rfl (line_typed evidence inSide) _ _ (held.restrict left).lift
  exact bySize term.nodes term rfl typed sub chart fixed

def Sub.forChart (chart : Profile d) : Sub d d := fun name =>
  match chart.find? (fun row => decide (row.1 = name)) with
  | none => .name name
  | some row => .endpoint row.2

theorem Sub.forChart_fixes (chart : Profile d) : (Sub.forChart chart).FixesOn chart := by
  intro name
  unfold Sub.forChart
  split
  · exact .inl rfl
  · rename_i selected found
    have accepted := @List.find?_some (Fin d × Bool)
      (fun row => decide (row.1 = name)) selected chart found
    have same : selected.1 = name := of_decide_eq_true accepted
    refine .inr ⟨selected.2, rfl, ?_⟩
    rw [← same]
    exact List.mem_of_find?_eq_some found

def specializeToChart (chart : Profile d) (term : Expr v d) : Expr v d :=
  substitute (Sub.forChart chart) term

theorem specializeToChart_sound (chart : Profile d) {term : Expr v d} (typed : Typed term) :
    Eqn chart term (specializeToChart chart term) :=
  (Sub.forChart_fixes chart).specialize_sound typed

/-- Remove empty rows before the constructor-head tests of global evaluation. -/
def preparedValue (term : Expr v d) : Expr v d :=
  evaluate (pruneInconsistent term)

theorem preparedValue_sound (profile : Profile d) {term : Expr v d} (typed : Typed term) :
    Eqn profile term (preparedValue term) := by
  have pruned := pruneInconsistent_sound profile typed
  exact pruned.trans (evaluate_sound _ pruned.typed.right profile)

def chartPreparedValue (profile : Profile d) (term : Expr v d) : Expr v d :=
  preparedValue (specializeToChart profile term)

theorem chartPreparedValue_sound (profile : Profile d) {term : Expr v d} (typed : Typed term) :
    Eqn profile term (chartPreparedValue profile term) := by
  have specialized := specializeToChart_sound profile typed
  exact specialized.trans (preparedValue_sound profile specialized.typed.right)

def chartValue (profile : Profile d) (term : Expr v d) : Expr v d :=
  observe profile (chartPreparedValue profile term)

theorem chartValue_sound (profile : Profile d) {term : Expr v d} (typed : Typed term) :
    Eqn profile term (chartValue profile term) := by
  have evaluated := chartPreparedValue_sound profile typed
  exact evaluated.trans (observe_sound profile evaluated.typed.right)

private def System.allWithMem (side : System v d)
    (test : ∀ branch ∈ side.entries, Bool) : Bool :=
  match side with
  | .empty => true
  | .cons face line tail =>
    test (face, line) List.mem_cons_self &&
      tail.allWithMem (fun branch inTail => test branch (List.mem_cons_of_mem _ inTail))

private theorem System.allWithMem_iff (side : System v d)
    (test : ∀ branch ∈ side.entries, Bool) :
    side.allWithMem test = true ↔ ∀ branch member, test branch member = true := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d side => ∀ (test : ∀ branch ∈ side.entries, Bool),
      side.allWithMem test = true ↔ ∀ branch member, test branch member = true)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) ?_ ?_ side test
  · intro _ test
    simp [System.allWithMem, System.entries]
  · intro _ face line tail _ ih test
    rw [System.allWithMem, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨head, rest⟩ branch member
      rcases List.mem_cons.mp member with atHead | atTail
      · subst branch
        exact head
      · exact rest branch atTail
    · intro tests
      exact ⟨tests _ List.mem_cons_self,
        fun branch inTail => tests branch (List.mem_cons_of_mem _ inTail)⟩

private def System.anyWithMem (side : System v d)
    (test : ∀ branch ∈ side.entries, Bool) : Bool :=
  match side with
  | .empty => false
  | .cons face line tail =>
    test (face, line) List.mem_cons_self ||
      tail.anyWithMem (fun branch inTail => test branch (List.mem_cons_of_mem _ inTail))

private theorem System.anyWithMem_iff (side : System v d)
    (test : ∀ branch ∈ side.entries, Bool) :
    side.anyWithMem test = true ↔ ∃ branch, ∃ member, test branch member = true := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d side => ∀ (test : ∀ branch ∈ side.entries, Bool),
      side.anyWithMem test = true ↔ ∃ branch, ∃ member, test branch member = true)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) ?_ ?_ side test
  · intro _ test
    simp [System.anyWithMem, System.entries]
  · intro _ face line tail _ ih test
    rw [System.anyWithMem, Bool.or_eq_true, ih]
    constructor
    · rintro (head | ⟨branch, inTail, checked⟩)
      · exact ⟨_, List.mem_cons_self, head⟩
      · exact ⟨branch, List.mem_cons_of_mem _ inTail, checked⟩
    · rintro ⟨branch, member, checked⟩
      rcases List.mem_cons.mp member with onHead | onTail
      · subst branch
        exact .inl checked
      · exact .inr ⟨branch, onTail, checked⟩

/-- Compare observations recursively. Only rows visible on the current
    chart need covering rows, where their entire open lines must agree. -/
def checkObserved (profile : Profile d) (left right : Expr v d) : Bool :=
  if consistentB (signed profile) then
    match _leftShape : observe profile left, observe profile right with
    | .succ a, .succ b => checkObserved profile a b
    | .pred a, .pred b => checkObserved profile a b
    | .box leftCap leftSide, .box rightCap rightSide =>
      checkObserved profile leftCap rightCap &&
      (leftSide.allWithMem (fun l _inLeft =>
        !consistentB (signed (profile ++ l.1)) ||
          rightSide.anyWithMem (fun r _ =>
            coversB (profile ++ l.1) r.1 && checkObserved (liftProfile (profile ++ l.1)) l.2 r.2))) &&
      (rightSide.allWithMem (fun r _ =>
        !consistentB (signed (profile ++ r.1)) ||
          leftSide.anyWithMem (fun l _inLeft =>
            coversB (profile ++ r.1) l.1 && checkObserved (liftProfile (profile ++ r.1)) l.2 r.2)))
    | a, b => decide (a = b)
  else true
termination_by left.nodes
decreasing_by
  all_goals
    have bounded := observe_nodes profile left
    rw [_leftShape] at bounded
    simp only [Expr.nodes] at bounded
    first
    | omega
    | have less := System.nodes_of_member _inLeft
      omega

-- This equation erases the match equality before kernel-backed evaluation.
private theorem checkObserved_unfold (profile : Profile d) (left right : Expr v d) :
    checkObserved profile left right = (
  if consistentB (signed profile) then
    match observe profile left, observe profile right with
    | .succ a, .succ b => checkObserved profile a b
    | .pred a, .pred b => checkObserved profile a b
    | .box leftCap leftSide, .box rightCap rightSide =>
      checkObserved profile leftCap rightCap &&
      (leftSide.allWithMem (fun l _inLeft =>
        !consistentB (signed (profile ++ l.1)) ||
          rightSide.anyWithMem (fun r _ =>
            coversB (profile ++ l.1) r.1 && checkObserved (liftProfile (profile ++ l.1)) l.2 r.2))) &&
      (rightSide.allWithMem (fun r _ =>
        !consistentB (signed (profile ++ r.1)) ||
          leftSide.anyWithMem (fun l _inLeft =>
            coversB (profile ++ r.1) l.1 && checkObserved (liftProfile (profile ++ r.1)) l.2 r.2)))
    | a, b => decide (a = b)
  else true) := by
  rw [checkObserved.eq_def]
  split
  · generalize observe profile left = l
    generalize observe profile right = r
    cases l <;> cases r <;> rfl
  · rfl

/-- Sound Boolean introduction for two observed boxes. The row premises
    expose coverage and recursive success without the list implementation. -/
theorem checkObserved_boxes {profile : Profile d} {left right leftCap rightCap : Expr v d}
    {leftSide rightSide : System v d}
    (valid : Consistent (signed profile))
    (leftView : observe profile left = .box leftCap leftSide)
    (rightView : observe profile right = .box rightCap rightSide)
    (caps : checkObserved profile leftCap rightCap = true)
    (forward : ∀ row ∈ leftSide.entries, Consistent (signed (profile ++ row.1)) →
      ∃ other ∈ rightSide.entries, Covers (profile ++ row.1) other.1 ∧
        checkObserved (liftProfile (profile ++ row.1)) row.2 other.2 = true)
    (backward : ∀ row ∈ rightSide.entries, Consistent (signed (profile ++ row.1)) →
      ∃ other ∈ leftSide.entries, Covers (profile ++ row.1) other.1 ∧
        checkObserved (liftProfile (profile ++ row.1)) other.2 row.2 = true) :
    checkObserved profile left right = true := by
  have compareRows (source target : System v d)
      (test : (Profile d × Expr v (d+1)) → (Profile d × Expr v (d+1)) → Bool)
      (findRow : ∀ row ∈ source.entries, Consistent (signed (profile ++ row.1)) →
        ∃ other ∈ target.entries, Covers (profile ++ row.1) other.1 ∧ test row other = true) :
      source.allWithMem (fun row _ => !consistentB (signed (profile ++ row.1)) ||
        target.anyWithMem (fun other _ => coversB (profile ++ row.1) other.1 && test row other)) = true := by
    apply (System.allWithMem_iff _ _).mpr
    intro row member
    by_cases visible : Consistent (signed (profile ++ row.1))
    · simp only [(consistentB_iff _).mpr visible, Bool.not_true, Bool.false_or]
      obtain ⟨other, inTarget, covered, passed⟩ := findRow row member visible
      apply (System.anyWithMem_iff _ _).mpr
      refine ⟨other, inTarget, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨(coversB_iff _ _).mpr covered, passed⟩
    · have blocked : consistentB (signed (profile ++ row.1)) = false := by
        cases checked : consistentB (signed (profile ++ row.1))
        · rfl
        · exact (visible ((consistentB_iff _).mp checked)).elim
      simp only [blocked, Bool.not_false, Bool.true_or]
  rw [checkObserved_unfold, leftView, rightView]
  simp only [(consistentB_iff _).mpr valid, ite_true, Bool.and_eq_true]
  exact ⟨⟨caps, compareRows _ _ _ forward⟩, compareRows _ _ _ backward⟩

theorem checkObserved_sound (profile : Profile d) {left right : Expr v d}
    (leftTyped : Typed left) (rightTyped : Typed right)
    (accepted : checkObserved profile left right = true) : Eqn profile left right := by
  have bySize (size : Nat) : ∀ {d} (a b : Expr v d), a.nodes = size →
      ∀ p : Profile d, Typed a → Typed b → checkObserved p a b = true → Eqn p a b := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d a b counted p typedA typedB yes
      rw [checkObserved.eq_def] at yes
      cases possible : consistentB (signed p) with
      | false =>
        exact .empty (fun consistent => by
          rw [(consistentB_iff _).mpr consistent] at possible
          cases possible) typedA typedB
      | true =>
        simp only [possible, ite_true] at yes
        have ae := observe_sound p typedA
        have be := observe_sound p typedB
        have ta := ae.typed.right
        have tb := be.typed.right
        have bound := observe_nodes p a
        rw [counted] at bound
        refine ae.trans (Eqn.trans ?_ be.symm)
        split at yes
        case h_1 _ previous next lShape rShape =>
          simp only [lShape, rShape] at ta tb bound ⊢
          have less : previous.nodes < size := by
            simp only [Expr.nodes] at bound
            omega
          exact .succ (smaller _ less _ _ rfl p ta.unSucc tb.unSucc yes)
        case h_2 _ argument other lShape rShape =>
          simp only [lShape, rShape] at ta tb bound ⊢
          have less : argument.nodes < size := by
            simp only [Expr.nodes] at bound
            omega
          cases ta with
          | pred arg =>
            cases tb with
            | pred otherTyped => exact .pred (smaller _ less _ _ rfl p arg otherTyped yes)
        case h_3 _ leftCap leftSide rightCap rightSide lShape rShape =>
          simp only [lShape, rShape] at ta tb bound ⊢
          simp only [Expr.nodes] at bound
          rw [Bool.and_eq_true, Bool.and_eq_true] at yes
          obtain ⟨⟨caps, forward⟩, backward⟩ := yes
          have capLess : leftCap.nodes < size := by omega
          have capEq := smaller _ capLess _ _ rfl p ta.cap tb.cap caps
          refine Eqn.boxScopedRows_of_matches ta tb capEq ?_ ?_
          · intro l inLeft visible
            have available := (System.allWithMem_iff _ _).mp forward l inLeft
            simp only [(consistentB_iff _).mpr visible, Bool.not_true, Bool.false_or] at available
            obtain ⟨r, inRight, rowCheck⟩ := (System.anyWithMem_iff _ _).mp available
            rw [Bool.and_eq_true] at rowCheck
            have inSide := System.nodes_of_member inLeft
            have less : l.2.nodes < size := by omega
            exact ⟨⟨r.1, r.2, inRight, (coversB_iff _ _).mp rowCheck.left⟩,
              smaller _ less _ _ rfl (liftProfile (p ++ l.1))
                (line_typed ta inLeft) (line_typed tb inRight) rowCheck.right⟩
          · intro r inRight visible
            have available := (System.allWithMem_iff _ _).mp backward r inRight
            simp only [(consistentB_iff _).mpr visible, Bool.not_true, Bool.false_or] at available
            obtain ⟨l, inLeft, rowCheck⟩ := (System.anyWithMem_iff _ _).mp available
            rw [Bool.and_eq_true] at rowCheck
            have inSide := System.nodes_of_member inLeft
            have less : l.2.nodes < size := by omega
            exact ⟨⟨l.1, l.2, inLeft, (coversB_iff _ _).mp rowCheck.left⟩,
              smaller _ less _ _ rfl (liftProfile (p ++ r.1))
                (line_typed ta inLeft) (line_typed tb inRight) rowCheck.right⟩
        case h_4 =>
          rw [show observe p a = observe p b from of_decide_eq_true yes]
          exact .refl tb
  exact bySize left.nodes left right rfl profile leftTyped rightTyped accepted

/-- Compare typed inputs by specializing the chart, removing empty rows,
    and evaluating and comparing the prepared terms. Empty charts are
    accepted immediately. Completeness is proved in NatBoundConversion. -/
def checkEqn (profile : Profile d) (left right : Expr v d) : Bool :=
  !consistentB (signed profile) || checkObserved profile (chartPreparedValue profile left) (chartPreparedValue profile right)

theorem checkEqn_success (profile : Profile d) (left right : Expr v d) :
    checkEqn profile left right = true ↔
      ¬Consistent (signed profile) ∨ checkObserved profile (chartPreparedValue profile left) (chartPreparedValue profile right) = true := by
  cases h : consistentB (signed profile) <;> simp_all [checkEqn, ← consistentB_iff]

theorem checkEqn_sound (profile : Profile d) {left right : Expr v d}
    (leftTyped : Typed left) (rightTyped : Typed right)
    (accepted : checkEqn profile left right = true) :
    Eqn profile left right := by
  rcases (checkEqn_success _ _ _).mp accepted with impossible | same
  · exact .empty impossible leftTyped rightTyped
  · have l := chartPreparedValue_sound profile leftTyped
    have r := chartPreparedValue_sound profile rightTyped
    exact l.trans ((checkObserved_sound profile l.typed.right r.typed.right same).trans r.symm)

def checkOverlaps (side : System v d) : Bool :=
  side.entries.all fun left => side.entries.all fun right =>
    checkEqn (liftProfile (left.1 ++ right.1)) left.2 right.2

private theorem checkOverlaps_sound (side : System v d)
    (lines : ∀ branch ∈ side.entries, Typed branch.2) (checked : checkOverlaps side = true) :
    ∀ left ∈ side.entries, ∀ right ∈ side.entries,
      Eqn (liftProfile (left.1 ++ right.1)) left.2 right.2 := by
  simp only [checkOverlaps, List.all_eq_true] at checked
  intro left hl right hr
  exact checkEqn_sound _ (lines left hl) (lines right hr) (checked left hl right hr)

/-- Check every raw cap and whole recursive line before using the equation
    test. Typing of the actual endpoint expressions follows by substitution.
    Completeness is proved in NatBoundConversion. -/
def checkTyped (term : Expr v d) : Bool :=
  match term with
  | .zero | .var _ => true
  | .succ t | .pred t => checkTyped t
  | .box cap side =>
    checkTyped cap &&
    (side.allWithMem (fun branch _member =>
      checkTyped branch.2 &&
      checkEqn branch.1 cap (closeAt false branch.2))) &&
    checkOverlaps side
termination_by term.nodes
decreasing_by
  · simp [Expr.nodes]
  · simp [Expr.nodes]
  · simp only [Expr.nodes]
    omega
  · have small := System.nodes_of_member _member
    change branch.2.nodes < cap.nodes + side.nodes + 1
    omega

theorem checkTyped_box (cap : Expr v d) (side : System v d) :
    checkTyped (.box cap side) =
      (checkTyped cap &&
        (side.allWithMem (fun branch _ =>
          checkTyped branch.2 && checkEqn branch.1 cap (closeAt false branch.2))) &&
        checkOverlaps side) := by
  rw [checkTyped.eq_def]

theorem checkTyped_box_iff (cap : Expr v d) (side : System v d) :
    checkTyped (.box cap side) = true ↔ checkTyped cap = true ∧
      (∀ branch ∈ side.entries, checkTyped branch.2 = true ∧
        checkEqn branch.1 cap (closeAt false branch.2) = true) ∧
      checkOverlaps side = true := by
  simp only [checkTyped_box, Bool.and_eq_true, System.allWithMem_iff, and_assoc]

/-- An accepted recursive certificate gives a source typing derivation.
    This is a sound checker, without a rejection-as-incorrectness claim. -/
theorem checkTyped_sound {term : Expr v d} (accepted : checkTyped term = true) : Typed term := by
  have bySize (size : Nat) : ∀ {d} (t : Expr v d), t.nodes = size →
      checkTyped t = true → Typed t := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d t counted accepted
      cases t with
      | zero => exact .zero
      | var index => exact .var index
      | succ previous =>
        have less : previous.nodes < size := by rw [← counted]; simp [Expr.nodes]
        have checked : checkTyped previous = true := by
          rw [checkTyped.eq_def] at accepted
          exact accepted
        exact .succ (smaller _ less previous rfl checked)
      | pred argument =>
        have less : argument.nodes < size := by rw [← counted]; simp [Expr.nodes]
        have checked : checkTyped argument = true := by
          rw [checkTyped.eq_def] at accepted
          exact accepted
        exact .pred (smaller _ less argument rfl checked)
      | box cap side =>
        rw [checkTyped_box, Bool.and_eq_true, Bool.and_eq_true, System.allWithMem_iff] at accepted
        obtain ⟨⟨capPassed, branches⟩, overlapPassed⟩ := accepted
        have capSmall : cap.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
        have capTyped := smaller _ capSmall cap rfl capPassed
        have lines (branch : Profile d × Expr v (d+1)) (member : branch ∈ side.entries) :
            Typed branch.2 := by
          have inside := System.nodes_of_member member
          have less : branch.2.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
          have checked := branches branch member
          rw [Bool.and_eq_true] at checked
          exact smaller _ less branch.2 rfl checked.left
        refine .box capTyped lines (fun branch member => (lines branch member).substitute _)
          (fun branch member => (lines branch member).substitute _) ?_
          (checkOverlaps_sound side lines overlapPassed)
        intro branch member
        have checked := branches branch member
        rw [Bool.and_eq_true] at checked
        exact checkEqn_sound branch.1 capTyped ((lines branch member).substitute _)
          checked.right
  exact bySize term.nodes term rfl accepted

/-- Completeness for equations supplies completeness for the structural typing test. -/
theorem checkTyped_of_completeEqn
    (complete : ∀ {e : Nat} {chart : Profile e} {left right : Expr v e},
      Eqn chart left right → checkEqn chart left right = true)
    {term : Expr v d} (typed : Typed term) : checkTyped term = true := by
  have bySize (size : Nat) : ∀ {d} (term : Expr v d), term.nodes = size →
      Typed term → checkTyped term = true := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d term counted typed
      cases typed with
      | zero => rw [checkTyped.eq_def]
      | var _ => rw [checkTyped.eq_def]
      | @succ _ previous previousTyped =>
        rw [checkTyped.eq_def]
        have less : previous.nodes < size := by rw [← counted]; simp [Expr.nodes]
        exact smaller _ less _ rfl previousTyped
      | @pred _ argument argumentTyped =>
        rw [checkTyped.eq_def]
        have less : argument.nodes < size := by rw [← counted]; simp [Expr.nodes]
        exact smaller _ less _ rfl argumentTyped
      | @box _ cap side capTyped lines _ _ lower overlap =>
        have capLess : cap.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
        refine (checkTyped_box_iff cap side).mpr ⟨smaller _ capLess _ rfl capTyped, ?_, ?_⟩
        · intro row member
          have inside := System.nodes_of_member member
          have less : row.2.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
          exact ⟨smaller _ less _ rfl (lines row member),
            complete (lower row member)⟩
        · simp only [checkOverlaps, List.all_eq_true]
          intro a ha b hb
          exact complete (overlap a ha b hb)
  exact bySize term.nodes term rfl typed

section Examples

attribute [local cbv_eval] checkObserved_unfold

private def sampleVar (d : Nat) : Expr 1 d := .var 0

private def guarded (name : Fin d) : Expr 1 d :=
  .box (sampleVar d) (.cons [(name, true)] (sampleVar (d+1)) .empty)

private def overlapping : System 1 2 :=
  .cons [(0, true)] (guarded (1 : Fin 3))
    (.cons [(1, true)] (guarded (2 : Fin 3)) .empty)

-- The two recursively boxed lines are both active on the ordinary overlap
-- r=1, s=1, with the freshly bound composition dimension still open.
example : checkTyped (.box (sampleVar 2) overlapping) = true := by cbv

example : Typed (.box (sampleVar 2) overlapping) :=
  checkTyped_sound (by cbv)

private def openBoundary : Expr 1 3 :=
  .box (sampleVar 3) (.cons [(0, false)] (sampleVar 4)
    (.cons [(0, true)] (sampleVar 4) .empty))

-- Both closed endpoints of this line compute to x.
example : checkEqn [(1, true)] (sampleVar 2) (closeAt false openBoundary) = true := by
  cbv

example : checkEqn [(1, true)] (sampleVar 2) (closeAt true openBoundary) = true := by
  cbv

-- Its whole line stays blocked on the open overlap, so the checker
-- rejects a system pretending this line and the constant x agree there.
example : checkTyped (.box (sampleVar 2)
    (.cons [(0, true)] (sampleVar 3) (.cons [(1, true)] openBoundary .empty))) = false := by
  cbv

private def orderedSide : System 1 2 :=
  .cons [(0, true)] (sampleVar 3) (.cons [(1, true)] (sampleVar 3) .empty)

private def swappedSide : System 1 2 :=
  .cons [(1, true)] (sampleVar 3) (.cons [(0, true)] (sampleVar 3) .empty)

private theorem match_rows (branch : Profile 2 × Expr 1 3) :
    branch ∈ orderedSide.entries ↔ branch ∈ swappedSide.entries := by
  simp [orderedSide, swappedSide, System.entries, or_comm]

-- This source equality is recognized for two root boxes.
private theorem reordered : Eqn [] (.box (sampleVar 2) orderedSide) (.box (sampleVar 2) swappedSide) := by
  have left : Typed (.box (sampleVar 2) orderedSide) := checkTyped_sound (by cbv)
  have right : Typed (.box (sampleVar 2) swappedSide) := checkTyped_sound (by cbv)
  refine Eqn.boxRows_of_matches left right ?_ ?_
  · intro branch h
    have other := (match_rows branch).mp h
    exact ⟨branch.2, other, .refl (line_typed right other)⟩
  · intro branch h
    have other := (match_rows branch).mpr h
    exact ⟨branch.2, other, .refl (line_typed left other)⟩

example : checkEqn [] (.box (sampleVar 2) orderedSide) (.box (sampleVar 2) swappedSide) = true := by
  cbv

-- Recursive comparison retains the same rule below successor and
-- predecessor, rather than requiring literal equality of their argument.
example : Eqn [] (.succ (.box (sampleVar 2) orderedSide))
    (.succ (.box (sampleVar 2) swappedSide)) := reordered.succ

example : checkEqn [] (.succ (.box (sampleVar 2) orderedSide))
    (.succ (.box (sampleVar 2) swappedSide)) = true := by
  cbv

example : checkEqn [] (.pred (.box (sampleVar 2) orderedSide))
    (.pred (.box (sampleVar 2) swappedSide)) = true := by
  cbv

-- An equation of reordered caps gives equality of the enclosing boxes.
example : checkEqn [] (.box (.box (sampleVar 2) orderedSide) .empty)
    (.box (.box (sampleVar 2) swappedSide) .empty) = true := by
  cbv

private def orderedLine : Expr 1 4 :=
  .box (sampleVar 4) (.cons [(2, true)] (sampleVar 5) (.cons [(3, true)] (sampleVar 5) .empty))

private def swappedLine : Expr 1 4 :=
  .box (sampleVar 4) (.cons [(3, true)] (sampleVar 5) (.cons [(2, true)] (sampleVar 5) .empty))

-- The outer box is inactive. Its open lines are themselves dormant on
-- the lifted outer row, and are compared by recursively matching rows.
example : checkEqn [] (.box (closeAt false orderedLine) (.cons [(0, true)] orderedLine .empty))
    (.box (closeAt false orderedLine) (.cons [(0, true)] swappedLine .empty)) = true := by
  cbv

-- The observed cap changes at r=1. The enclosing boxes have empty sides.
example : Eqn [(0, true)] (.box (guarded (0 : Fin 2)) .empty) (.box (sampleVar 2) .empty) := by
  have capTyped : Typed (guarded (0 : Fin 2)) := checkTyped_sound (by cbv)
  have left : Typed (.box (guarded (0 : Fin 2)) .empty) := checkTyped_sound (by cbv)
  have right : Typed (.box (sampleVar 2) .empty) := checkTyped_sound (by cbv)
  exact Eqn.boxCap left right (Eqn.full (branch := ([(0, true)], sampleVar 3)) capTyped
    List.mem_cons_self (fun _ h => h))

example : checkEqn [(0, true)] (.box (guarded (0 : Fin 2)) .empty)
    (.box (sampleVar 2) .empty) = true := by
  cbv

private def localCapLeft : Expr 1 2 :=
  .box (guarded (0 : Fin 2)) (.cons [(0, true), (1, true)] (guarded (1 : Fin 3)) .empty)

private def localCapRight : Expr 1 2 :=
  .box (sampleVar 2) (.cons [(0, true), (1, true)] (sampleVar 3) .empty)

-- The boxes remain dormant at r=1. Their caps agree there, and the
-- nonliteral whole-line match supplies the lower equation on r=s=1.
example : Eqn [(0, true)] localCapLeft localCapRight :=
  checkEqn_sound _ (checkTyped_sound (by cbv)) (checkTyped_sound (by cbv)) (by cbv)

example : checkEqn [] localCapLeft localCapRight = false := by
  cbv

private def contradictory : Profile 1 := [(0, false), (0, true)]

private def hiddenRow (line : Expr 1 2) : System 1 1 :=
  .cons contradictory line .empty

-- A contradictory side gives a local equation between the two lines.
-- Pruning first lets both boxes dispatch to zero.
example : Eqn [] (.box .zero (hiddenRow .zero))
    (.box .zero (hiddenRow (sampleVar 2))) := by
  have left : Typed (.box .zero (hiddenRow .zero)) := checkTyped_sound (by cbv)
  have right : Typed (.box .zero (hiddenRow (sampleVar 2))) := checkTyped_sound (by cbv)
  have impossible : ¬Consistent (signed (liftProfile contradictory)) := by
    intro consistent
    have accepted := (consistentB_iff _).mpr consistent
    cbv at accepted
  refine Eqn.boxRows_of_matches left right ?_ ?_
  · intro branch member
    simp only [hiddenRow, System.entries, List.mem_singleton] at member
    subst branch
    exact ⟨sampleVar 2, List.mem_cons_self, .empty impossible .zero (.var 0)⟩
  · intro branch member
    simp only [hiddenRow, System.entries, List.mem_singleton] at member
    subst branch
    exact ⟨.zero, List.mem_cons_self, .empty impossible .zero (.var 0)⟩

example : checkEqn [] (.box .zero (hiddenRow .zero))
    (.box .zero (hiddenRow (sampleVar 2))) = true := by
  cbv

-- The comparison also removes rows from an otherwise dormant box.
example : checkEqn [] (.box (sampleVar 1) (hiddenRow .zero))
    (.box (sampleVar 1) .empty) = true := by
  cbv

private def splitProfileBox : Expr 1 2 :=
  .box (sampleVar 2) (.cons [(0, true), (1, false)] (sampleVar 3) .empty)

private def identifyNames : Sub 2 1 := fun _ => .name 0

-- The original row is live. Identifying the names empties it.
example : pruneInconsistent splitProfileBox = splitProfileBox := by cbv

example : pruneInconsistent (substitute identifyNames splitProfileBox) =
    .box (sampleVar 1) .empty := by cbv

private def oneRow (face : Profile d) : Expr 1 d :=
  .box (sampleVar d) (.cons face (sampleVar (d+1)) .empty)

-- The written literal lists differ in both order and multiplicity.
example : checkEqn [] (oneRow (d := 2) [(0, true), (1, true), (0, true)])
    (oneRow [(1, true), (0, true)]) = true := by
  cbv

private def redundantRow : Expr 1 2 :=
  .box (sampleVar 2) (.cons [(0, true)] (sampleVar 3)
    (.cons [(0, true), (1, true)] (guarded (2 : Fin 3)) .empty))

-- The additional, narrower row is covered by the broader row. The test
-- checks equality of the written line with x only on the narrower face.
example : Eqn [] redundantRow (oneRow [(0, true)]) :=
  checkEqn_sound _ (checkTyped_sound (by cbv)) (checkTyped_sound (by cbv)) (by cbv)

private def splitName : CubeSub 1 2 :=
  fun _ => .join (.literal 0 true) (.literal 1 true)

private theorem repeatedRow_eq : Eqn [] (oneRow (d := 1) [(0, true), (0, true)])
    (oneRow [(0, true)]) :=
  checkEqn_sound _ (checkTyped_sound (by cbv)) (checkTyped_sound (by cbv)) (by cbv)

-- Pulling back the duplicate creates an extra intersection row. A literal
-- match, or even an equally strong profile match, cannot find it on the right.
example : [(0, true), (1, true)] ∈ pullCube splitName [(0, true), (0, true)] ∧
    [(0, true), (1, true)] ∉ pullCube splitName [(0, true)] := by
  decide

example : Eqn [] (substituteCube splitName (oneRow [(0, true), (0, true)]))
    (substituteCube splitName (oneRow [(0, true)])) :=
  repeatedRow_eq.substituteCube splitName ⟨[], List.mem_cons_self, covers_empty []⟩

example : checkEqn [] (substituteCube splitName (oneRow [(0, true), (0, true)]))
    (substituteCube splitName (oneRow [(0, true)])) = true := by
  cbv

private def incompatibleRow : Expr 1 2 :=
  oneRow [(0, false), (1, true)]

-- This globally nonempty row disappears on r=1. The two neutral boxes
-- agree there, and comparison on the empty chart still separates them.
example : specializeToChart [(0, true)] incompatibleRow = .box (sampleVar 2) .empty := by cbv

example : Eqn [(0, true)] incompatibleRow (.box (sampleVar 2) .empty) :=
  checkEqn_sound _ (checkTyped_sound (by cbv)) (checkTyped_sound (by cbv)) (by cbv)

example : checkEqn [] incompatibleRow (.box (sampleVar 2) .empty) = false := by cbv

-- Assigning r=1 in a mixed clause leaves its s=1 condition.
example : specializeToChart (d := 2) [(0, true)] (oneRow [(0, true), (1, true)]) =
    oneRow [(1, true)] := by cbv

example : Eqn (d := 2) [(0, true)] (oneRow [(0, true), (1, true)]) (oneRow [(1, true)]) :=
  checkEqn_sound _ (checkTyped_sound (by cbv)) (checkTyped_sound (by cbv)) (by cbv)

-- Raw observation need not be monotone under chart strengthening.
-- Preparation removes the constructor-head discrepancy in this example.
private def unpreparedSucc : Expr 1 3 := .box (.succ (.var 0)) .empty
private def preparedSucc : Expr 1 3 := .succ (.box (.var 0) .empty)
private def unpreparedOrder (swap : Bool) : Expr 1 2 :=
  .box (.succ (.box (.var 0) .empty))
    (if swap then
      .cons [(1, true)] preparedSucc (.cons [(0, true)] unpreparedSucc .empty)
    else
      .cons [(0, true)] unpreparedSucc (.cons [(1, true)] preparedSucc .empty))

example : Typed (unpreparedOrder false) ∧ Typed (unpreparedOrder true) :=
  ⟨checkTyped_sound (by cbv), checkTyped_sound (by cbv)⟩

example : checkObserved [] (unpreparedOrder false) (unpreparedOrder true) = true := by cbv

example : checkObserved [(0, true), (1, true)] (unpreparedOrder false) (unpreparedOrder true) = false := by cbv

example : checkEqn [(0, true), (1, true)] (unpreparedOrder false) (unpreparedOrder true) = true := by cbv

end Examples

end NatCubical.BoundSides
