import NatCubicalDispatch

namespace NatCubical
namespace RecursiveCaps

open CCHMGeometry Sides

/-- An open Nat expression can have a recursively formed cap. A chart line
    belongs to the multi-dimensional NatCubical core with one reserved fresh
    dimension, as in Sides. -/
inductive Expr (variables : Nat) where
  | core (term : Term variables)
  | succ (previous : Expr variables)
  | pred (argument : Expr variables)
  | box (cap : Expr variables) (side : Side variables)

def Covers (outer chart : Clause) : Prop := ∀ l ∈ chart, l ∈ outer

theorem Covers.full (outer : Clause) : Covers outer [] := by
  simp [Covers]

structure Charts (side : Side variables) : Prop where
  consistent : ∀ branch ∈ side, Consistent branch.profile
  overlap : Overlaps side

theorem Charts.empty : Charts ([] : Side variables) := by
  exact ⟨by simp, by simp [Overlaps]⟩

private theorem restrict_open_overlap_left (left right : Branch variables) :
    faceImplies (openMask (intersection left right)) (openMask left.mask) = true := by
  apply (faceImplies_iff _ _).mpr
  intro profile _ h
  change ((openMask left.mask).holds profile && (openMask right.mask).holds profile) = true at h
  rw [Bool.and_eq_true] at h
  exact h.left

private theorem restrict_open_overlap_right (left right : Branch variables) :
    faceImplies (openMask (intersection left right)) (openMask right.mask) = true := by
  apply (faceImplies_iff _ _).mpr
  intro profile _ h
  change ((openMask left.mask).holds profile && (openMask right.mask).holds profile) = true at h
  rw [Bool.and_eq_true] at h
  exact h.right

theorem Charts.prepare {side : Side variables} (charts : Charts side) : Charts (prepare side) := by
  constructor
  · intro branch membership
    obtain ⟨origin, member, rfl⟩ := List.mem_map.mp membership
    exact charts.consistent origin member
  · intro left leftMember right rightMember
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp leftMember
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp rightMember
    have leftEq := local_restrict (restrict_open_overlap_left l r) l.prepare_agrees
    have rightEq := local_restrict (restrict_open_overlap_right l r) r.prepare_agrees
    exact localConversion_trans (localConversion_symm leftEq)
      (localConversion_trans (charts.overlap l hl r hr) rightEq)

theorem Charts.predecessors {side : Side variables}
    (charts : Charts (mapLines Term.succ side)) : Charts side := by
  constructor
  · intro branch hb
    exact charts.consistent ⟨branch.profile, .succ branch.line⟩
      (List.mem_map.mpr ⟨branch, hb, rfl⟩)
  · intro left hl right hr
    exact local_succ_injective (charts.overlap
      ⟨left.profile, .succ left.line⟩ (List.mem_map.mpr ⟨left, hl, rfl⟩)
      ⟨right.profile, .succ right.line⟩ (List.mem_map.mpr ⟨right, hr, rfl⟩))

/- A lower-edge proof refers to the actual recursive cap at the declared
   chart; it cannot be created by merely taking a vertex sample. The
   predecessor symbol is the Nat eliminator with a constant motive. -/
mutual
  inductive Typed {variables : Nat} : Expr variables → Prop
    | core (term : Term variables) : Typed (.core term)
    | succ : Typed t → Typed (.succ t)
    | pred : Typed t → Typed (.pred t)
    | box : Typed cap → Charts side →
        (∀ branch ∈ side, Eqn branch.profile cap (.core (closeAt false branch.line))) →
        Typed (.box cap side)

  inductive Eqn {variables : Nat} : Clause → Expr variables → Expr variables → Prop
    | refl : Typed t → Eqn profile t t
    | symm : Eqn profile a b → Eqn profile b a
    | trans : Eqn profile a b → Eqn profile b c → Eqn profile a c
    | restrict : Covers outer profile → Eqn profile a b → Eqn outer a b
    | core : Conversion (onChart profile a) (onChart profile b) →
        Eqn profile (.core a) (.core b)
    | succ : Eqn profile a b → Eqn profile (.succ a) (.succ b)
    | pred : Eqn profile a b → Eqn profile (.pred a) (.pred b)
    | coreSucc (term : Term variables) : Eqn profile (.core (.succ term)) (.succ (.core term))
    | predZero : Eqn profile (.pred (.core .zero)) (.core .zero)
    | predSucc : Typed t → Eqn profile (.pred (.succ t)) t
    | boxCongr :
        Typed (.box a left) → Typed (.box b right) → Eqn profile a b →
        Dispatch.SameSide left right → Eqn profile (.box a left) (.box b right)
    | full :
        Typed (.box cap side) → branch ∈ side → Covers profile branch.profile →
        Eqn profile (.box cap side) (.core (closeAt true branch.line))
    | zero :
        Typed (.box (.core .zero) side) → Dispatch.ZeroSide side →
        Eqn profile (.box (.core .zero) side) (.core .zero)
    | successor :
        Typed (.box (.succ cap) (mapLines Term.succ side)) → Typed (.box cap side) →
        Eqn profile (.box (.succ cap) (mapLines Term.succ side)) (.succ (.box cap side))
    | coverCongr :
        Typed (.box a left) → Typed (.box b right) → Eqn profile a b →
        CoverEq left right → Eqn profile (.box a left) (.box b right)
    | coreEmptyBox (term : Term variables) :
        Eqn profile (.box (.core term) []) (.core (.box (Face.ofFormula .bottom) term))
end

theorem Typed.unSucc {t : Expr variables} (typed : Typed (.succ t)) : Typed t := by
  cases typed
  assumption

theorem Typed.cap {cap : Expr variables} {side : Side variables}
    (typed : Typed (.box cap side)) : Typed cap := by
  cases typed
  assumption

theorem Typed.charts {cap : Expr variables} {side : Side variables}
    (typed : Typed (.box cap side)) : Charts side := by
  cases typed
  assumption

theorem Typed.lower {cap : Expr variables} {side : Side variables}
    (typed : Typed (.box cap side)) (branch : Branch variables) (member : branch ∈ side) :
    Eqn branch.profile cap (.core (closeAt false branch.line)) := by
  cases typed with
  | box _ _ edge => exact edge branch member

theorem Eqn.typed {a b : Expr variables} {profile : Clause} (eq : Eqn profile a b) :
    Typed a ∧ Typed b := by
  refine Eqn.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ a b _ => Typed a ∧ Typed b)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ eq
  · exact fun t _ => ⟨t, t⟩
  · exact fun _ ih => ⟨ih.right, ih.left⟩
  · exact fun _ _ left right => ⟨left.left, right.right⟩
  · exact fun _ _ ih => ih
  · exact fun _ => ⟨.core _, .core _⟩
  · exact fun _ ih => ⟨.succ ih.left, .succ ih.right⟩
  · exact fun _ ih => ⟨.pred ih.left, .pred ih.right⟩
  · exact fun _ => ⟨.core _, .succ (.core _)⟩
  · exact ⟨.pred (.core _), .core _⟩
  · exact fun t _ => ⟨.pred (.succ t), t⟩
  · exact fun x y _ _ _ _ _ => ⟨x, y⟩
  · exact fun t _ _ _ => ⟨t, .core _⟩
  · exact fun t _ _ => ⟨t, .core _⟩
  · exact fun x y _ _ => ⟨x, .succ y⟩
  · exact fun x y _ _ _ _ _ => ⟨x, y⟩
  · exact fun _ => ⟨.box (.core _) Charts.empty (by simp), .core _⟩

theorem Eqn.succ_injective {a b : Expr variables} {profile : Clause}
    (eq : Eqn profile (.succ a) (.succ b)) : Eqn profile a b :=
  (Eqn.predSucc eq.typed.left.unSucc).symm.trans
    ((Eqn.pred eq).trans (.predSucc eq.typed.right.unSucc))

/-- Predecessor boxes reuse the exact open overlap proofs and cancel the
    successor in the cap equation at each chart separately. -/
theorem Typed.predecessorBox {cap : Expr variables} {side : Side variables}
    (input : Typed (.box (.succ cap) (mapLines Term.succ side))) :
    Typed (.box cap side) := by
  refine .box input.cap.unSucc input.charts.predecessors ?_
  intro branch member
  have old := input.lower ⟨branch.profile, .succ branch.line⟩
    (List.mem_map.mpr ⟨branch, member, rfl⟩)
  change Eqn branch.profile (.succ cap) (.core (.succ (closeAt false branch.line))) at old
  exact (old.trans (.coreSucc _)).succ_injective

theorem Eqn.fromCore (profile : Clause) {a b : Term variables} (eq : Conversion a b) :
    Eqn profile (.core a) (.core b) :=
  .core (substitute_preserves_conversion (chart variables profile) eq)

private def repeatSucc (base : Expr variables) : Nat → Expr variables
  | 0 => base
  | n+1 => .succ (repeatSucc base n)

private theorem exposeSuccessors (profile : Clause) (base : Term variables) (n : Nat) :
    Eqn profile (.core (iterateSucc base n)) (repeatSucc (.core base) n) := by
  induction n with
  | zero => exact .refl (.core base)
  | succ _ ih => exact (Eqn.coreSucc _).trans (.succ ih)

def expose : Normal variables → Expr variables
  | .numeral n => repeatSucc (.core .zero) n
  | .neutral n x guards => repeatSucc (.core (readSpine x guards)) n

def prepareCore (term : Term variables) : Expr variables := expose (normalize term)

theorem prepareCore_sound (profile : Clause) (term : Term variables) :
    Eqn profile (.core term) (prepareCore term) := by
  have prepared := Eqn.fromCore profile (normalize_sound term)
  apply prepared.trans
  unfold prepareCore
  cases h : normalize term
  · exact exposeSuccessors profile .zero _
  · exact exposeSuccessors profile (readSpine _ _) _

/-- Full selection is followed by normalization of the line's actual upper
    value. Otherwise the only recursive branch removes the displayed
    successor of the cap and of every whole prepared side line. -/
def compose (cap : Expr variables) (side : Side variables) : Expr variables :=
  match fullBranch side with
  | some branch => prepareCore (closeAt true branch.line)
  | none =>
    match cap with
    | .core .zero => if zeroOnly side then .core .zero else .box cap side
    | .succ previous =>
      match predecessors side with
      | some before => .succ (compose previous before)
      | none => .box cap side
    | _ => .box cap side
termination_by structural cap

theorem compose_sound (profile : Clause) (cap : Expr variables) (side : Side variables)
    (input : Typed (.box cap side)) : Eqn profile (.box cap side) (compose cap side) := by
  induction cap generalizing side with
  | core term =>
    rw [compose.eq_def]
    cases full : fullBranch side with
    | some chosen =>
      obtain ⟨member, empty⟩ := fullBranch_sound full
      exact (Eqn.full input member (empty.symm ▸ Covers.full profile)).trans
        (prepareCore_sound _ _)
    | none =>
      cases term
      case zero =>
        by_cases allZero : zeroOnly side = true
        · simpa only [allZero, ite_true] using Eqn.zero (profile := profile) input
            ((zeroOnly_iff side).mp allZero)
        · simpa only [allZero, ite_false, Bool.false_eq_true] using
            Eqn.refl (profile := profile) input
      all_goals exact .refl input
  | pred argument ih =>
    rw [compose.eq_def]
    cases full : fullBranch side with
    | none => exact .refl input
    | some chosen =>
      obtain ⟨member, empty⟩ := fullBranch_sound full
      exact (Eqn.full input member (empty.symm ▸ Covers.full profile)).trans
        (prepareCore_sound _ _)
  | box inner innerSide ih =>
    rw [compose.eq_def]
    cases full : fullBranch side with
    | none => exact .refl input
    | some chosen =>
      obtain ⟨member, empty⟩ := fullBranch_sound full
      exact (Eqn.full input member (empty.symm ▸ Covers.full profile)).trans
        (prepareCore_sound _ _)
  | succ cap ih =>
    rw [compose.eq_def]
    cases full : fullBranch side with
    | some chosen =>
      obtain ⟨member, empty⟩ := fullBranch_sound full
      exact (Eqn.full input member (empty.symm ▸ Covers.full profile)).trans
        (prepareCore_sound _ _)
    | none =>
      cases stripped : predecessors side with
      | none => exact .refl input
      | some before =>
        have eq := predecessors_sound stripped
        have typedInput : Typed (.box (.succ cap) (mapLines Term.succ before)) :=
          eq ▸ input
        have previous := typedInput.predecessorBox
        have step := (Eqn.successor (profile := profile) typedInput previous).trans
          (.succ (ih before previous))
        exact eq.symm ▸ step

def applyPred : Expr variables → Expr variables
  | .core .zero => .core .zero
  | .succ previous => previous
  | argument => .pred argument

theorem applyPred_sound (profile : Clause) {arg : Expr variables} (typed : Typed arg) :
    Eqn profile (.pred arg) (applyPred arg) := by
  cases arg with
  | core term => cases term <;> first | exact .predZero | exact .refl (.pred typed)
  | succ child => exact .predSucc typed.unSucc
  | pred arg => exact .refl (.pred typed)
  | box cap side => exact .refl (.pred typed)

def evaluate : Expr variables → Expr variables
  | .core term => prepareCore term
  | .succ a => .succ (evaluate a)
  | .pred a => applyPred (evaluate a)
  | .box cap side => compose (evaluate cap) (prepare side)

theorem Typed.prepareBox {cap next : Expr variables} {side : Side variables}
    (typed : Typed (.box cap side)) (caps : ∀ profile, Eqn profile cap next) :
    Typed (.box next (prepare side)) := by
  refine .box (caps []).typed.right typed.charts.prepare ?_
  intro branch member
  obtain ⟨raw, inRaw, rfl⟩ := List.mem_map.mp member
  have lower := (raw.prepare_end false) raw.profile (by simp [Branch.mask, clauseFormula_clauses])
    (typed.charts.consistent raw inRaw)
  exact (caps raw.profile).symm.trans ((typed.lower raw inRaw).trans (.core lower))

theorem evaluate_sound {t : Expr variables} (typed : Typed t) (profile : Clause) :
    Eqn profile t (evaluate t) := by
  induction t generalizing profile with
  | core t => exact prepareCore_sound _ _
  | succ t ih => exact .succ (ih typed.unSucc _)
  | pred a ih =>
    cases typed with
    | pred h =>
      have argProof := ih h profile
      exact (Eqn.pred argProof).trans (applyPred_sound _ argProof.typed.right)
  | box cap side ih =>
    have preparedTyped := typed.prepareBox (ih typed.cap)
    exact (Eqn.boxCongr typed preparedTyped (ih typed.cap profile) (Dispatch.prepare_agrees side)).trans
      (compose_sound _ _ _ preparedTyped)

private def predCode : Normal variables → Option (Normal variables)
  | .numeral value => some (.numeral value.pred)
  | .neutral 0 _ _ => none
  | .neutral (count+1) var guards => some (.neutral count var guards)

private theorem predCode_sound (profile : Clause) {inCode outCode : Normal variables}
    (computed : predCode inCode = some outCode) :
    Eqn profile (.pred (.core (readback inCode))) (.core (readback outCode)) := by
  cases inCode with
  | numeral val =>
    cases val with
    | zero =>
      simp [predCode] at computed
      subst outCode
      exact .predZero
    | succ val =>
      simp [predCode] at computed
      subst outCode
      exact (Eqn.pred (.coreSucc _)).trans (.predSucc (.core _))
  | neutral amount x guards =>
    cases amount with
    | zero => simp [predCode] at computed
    | succ n =>
      simp [predCode] at computed
      subst outCode
      exact (Eqn.pred (.coreSucc _)).trans (.predSucc (.core _))

private def branchFor (profile : Clause) (side : Side variables) : Option (Branch variables) :=
  side.find? (fun branch => containsClause profile branch.profile)

/-- A neutral box can be observed on its exterior face. An empty side
    can also be observed when its cap has a core reading. -/
def observe (profile : Clause) : Expr variables → Option (Normal variables)
  | .core term => some (normalize (onChart profile term))
  | .succ t => (observe profile t).map Normal.succ
  | .pred t => (observe profile t).bind predCode
  | .box cap [] =>
    (observe profile cap).map (fun code =>
      normalize (onChart profile (.box (Face.ofFormula .bottom) (readback code))))
  | .box _ (branch :: rest) =>
    (branchFor profile (branch :: rest)).map
      (fun selected => normalize (onChart profile (closeAt true selected.line)))

private theorem observe_nonempty (profile : Clause) (cap : Expr variables) {side : Side variables}
    (present : side ≠ []) :
    observe profile (.box cap side) =
      (branchFor profile side).map (fun b => normalize (onChart profile (closeAt true b.line))) := by
  cases side with
  | nil => exact (present rfl).elim
  | cons _ _ => rfl

private theorem coreChart (profile : Clause) (t : Term variables) :
    Eqn profile (.core t) (.core (readback (normalize (onChart profile t)))) := by
  have eq := substitute_preserves_conversion (chart variables profile) (normalize_sound (onChart profile t))
  change Conversion (onChart profile (onChart profile t))
    (onChart profile (readback (normalize (onChart profile t)))) at eq
  rw [onChart_idempotent] at eq
  exact .core eq

/-- A successful observation comes with a source equality to the
    returned core value in that chart, rather than only a numerical result. -/
theorem observe_sound (profile : Clause) {t : Expr variables} (typed : Typed t)
    {value : Normal variables} (seen : observe profile t = some value) :
    Eqn profile t (.core (readback value)) := by
  induction t generalizing value with
  | core t =>
    have eq : normalize (onChart profile t) = value := Option.some.inj seen
    rw [← eq]
    exact coreChart profile t
  | succ t ih =>
    cases candidate : observe profile t with
    | none => simp [observe, candidate] at seen
    | some code =>
      simp only [observe, candidate, Option.map_some, Option.some.injEq] at seen
      subst value
      rw [readback_succ]
      exact (Eqn.succ (ih typed.unSucc candidate)).trans (Eqn.coreSucc _).symm
  | pred t ih =>
    cases typed with
    | pred arg =>
      cases candidate : observe profile t with
      | none => simp [observe, candidate] at seen
      | some code =>
        exact (Eqn.pred (ih arg candidate)).trans
          (predCode_sound profile (by simpa [observe, candidate] using seen))
  | box cap side ih =>
    cases side with
    | nil =>
      cases child : observe profile cap with
      | none => simp [observe, child] at seen
      | some code =>
        simp only [observe, child, Option.map_some, Option.some.injEq] at seen
        subst value
        have bridge : Eqn profile (.box cap []) (.box (.core (readback code)) []) :=
          .boxCongr typed (.box (.core _) Charts.empty (by simp)) (ih typed.cap child) .nil
        exact bridge.trans ((Eqn.coreEmptyBox _).trans (coreChart profile _))
    | cons first rest =>
      cases selected : branchFor profile (first :: rest) with
      | none => simp [observe, selected] at seen
      | some branch =>
        have selected' : (first :: rest).find? (fun b => containsClause profile b.profile) = some branch :=
          selected
        have member := List.mem_of_find?_eq_some selected'
        have included : Covers profile branch.profile := by
          have tested := List.find?_some selected'
          simpa only [containsClause, List.all_eq_true, List.contains_iff_mem, Covers] using tested
        simp only [observe, selected, Option.map_some, Option.some.injEq] at seen
        subst value
        exact (Eqn.full typed member included).trans (coreChart profile _)

private theorem observe_repeated (profile : Clause) (base : Term variables) (n : Nat) :
    observe profile (repeatSucc (.core base) n) =
      some (normalize (onChart profile (iterateSucc base n))) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [repeatSucc, observe, ih, Option.map_some, iterateSucc,
      onChart, substitute, normalize]

private theorem observe_core_prepared (profile : Clause) (term : Term variables) :
    observe profile (prepareCore term) = some (normalize (onChart profile term)) := by
  have observed : observe profile (prepareCore term) =
      some (normalize (onChart profile (readback (normalize term)))) := by
    unfold prepareCore
    generalize normalize term = normal
    cases normal <;> exact observe_repeated profile _ _
  exact observed.trans (congrArg some (hereditary_normalize (chart variables profile) term))

private theorem covers_branch {profile : Clause} {branch : Branch variables}
    (covered : Covers profile branch.profile) : branch.mask.holds profile = true :=
  (eval_clauseFormula profile.contains branch.profile).mpr
    (fun l member => List.contains_iff_mem.mpr (covered l member))

private theorem Charts.upper_agrees {side : Side variables} (charts : Charts side)
    {profile : Clause} (consistent : Consistent profile) {left right : Branch variables}
    (hl : left ∈ side) (hr : right ∈ side)
    (cl : Covers profile left.profile) (cr : Covers profile right.profile) :
    normalize (onChart profile (closeAt true left.line)) =
      normalize (onChart profile (closeAt true right.line)) := by
  have live : (intersection left right).holds profile = true := by
    change (left.mask.holds profile && right.mask.holds profile) = true
    rw [Bool.and_eq_true]
    exact ⟨covers_branch cl, covers_branch cr⟩
  exact normalize_equal
    (local_at_profile (close_local (charts.overlap left hl right hr) true) consistent live)

private theorem observe_box_on_face {cap : Expr variables} {side : Side variables}
    (charts : Charts side) {profile : Clause} (consistent : Consistent profile)
    (branch : Branch variables) (member : branch ∈ side)
    (covered : Covers profile branch.profile) :
    observe profile (.box cap side) =
      some (normalize (onChart profile (closeAt true branch.line))) := by
  rw [observe_nonempty profile cap (by
    intro empty
    simp [empty] at member)]
  cases selected : branchFor profile side with
  | none =>
    have accepted : containsClause profile branch.profile = true := by
      simpa only [containsClause, List.all_eq_true, List.contains_iff_mem, Covers] using covered
    exact (List.find?_eq_none.mp selected branch member accepted).elim
  | some chosen =>
    have selected' : side.find? (fun b => containsClause profile b.profile) = some chosen := selected
    have chosenMember := List.mem_of_find?_eq_some selected'
    have chosenCovered : Covers profile chosen.profile := by
      have tested := List.find?_some selected'
      simpa only [containsClause, List.all_eq_true, List.contains_iff_mem, Covers] using tested
    exact congrArg some (charts.upper_agrees consistent chosenMember member chosenCovered covered)

private theorem observe_full_on_face {cap : Expr variables} {side : Side variables}
    (typed : Typed (.box cap side)) {profile : Clause} (consistent : Consistent profile)
    {chosen branch : Branch variables} (selected : fullBranch side = some chosen)
    (member : branch ∈ side) (covered : Covers profile branch.profile) :
    observe profile (prepareCore (closeAt true chosen.line)) =
      some (normalize (onChart profile (closeAt true branch.line))) := by
  obtain ⟨chosenMember, empty⟩ := fullBranch_sound selected
  have chosenCovered : Covers profile chosen.profile := empty.symm ▸ Covers.full profile
  exact (observe_core_prepared _ _).trans (congrArg some
    (typed.charts.upper_agrees consistent chosenMember member chosenCovered covered))

/-- Wherever a compatible exterior chart is forced, observing the result
    of composition returns that chart's upper end even for a recursive cap. -/
theorem compose_observes_upper (cap : Expr variables) (side : Side variables)
    (input : Typed (.box cap side)) (profile : Clause) (consistent : Consistent profile)
    (branch : Branch variables) (member : branch ∈ side)
    (covered : Covers profile branch.profile) :
    observe profile (compose cap side) =
      some (normalize (onChart profile (closeAt true branch.line))) := by
  induction cap generalizing side branch <;> rw [compose.eq_def] <;> cases full : fullBranch side
  all_goals try exact observe_full_on_face input consistent full member covered
  case core.none term =>
    cases term
    case zero =>
      by_cases allZero : zeroOnly side = true
      · have line := (zeroOnly_iff side).mp allZero branch member
        simp [allZero, observe, line, closeAt, onChart, substitute, normalize]
      · simpa [allZero] using observe_box_on_face (cap := .core .zero)
          input.charts consistent branch member covered
    all_goals exact observe_box_on_face input.charts consistent branch member covered
  case pred.none => exact observe_box_on_face input.charts consistent branch member covered
  case box.none => exact observe_box_on_face input.charts consistent branch member covered
  case succ.none cap ih =>
    cases stripped : predecessors side with
    | none => exact observe_box_on_face input.charts consistent branch member covered
    | some earlier =>
      have allSucc := predecessors_sound stripped
      have previous : Typed (.box cap earlier) := Typed.predecessorBox (allSucc ▸ input)
      rw [allSucc] at member
      obtain ⟨earlierBranch, inEarlier, rfl⟩ := List.mem_map.mp member
      change (observe profile (compose cap earlier)).map Normal.succ = _
      rw [ih earlier previous earlierBranch inEarlier covered]
      rfl

theorem evaluate_observes_upper {cap : Expr variables} {side : Side variables}
    (input : Typed (.box cap side)) (profile : Clause) (consistent : Consistent profile)
    (branch : Branch variables) (member : branch ∈ side)
    (covered : Covers profile branch.profile) :
    observe profile (evaluate (.box cap side)) =
      some (normalize (onChart profile (closeAt true branch.line))) := by
  have prepared := input.prepareBox (evaluate_sound input.cap)
  have inPrepared : branch.prepare ∈ prepare side := List.mem_map.mpr ⟨branch, member, rfl⟩
  have endpointEq := local_at_profile (branch.prepare_end true) consistent (covers_branch covered)
  exact (compose_observes_upper _ _ prepared profile consistent branch.prepare inPrepared
    covered).trans (congrArg some (normalize_equal endpointEq).symm)

def checkCharts (side : Side variables) : Bool :=
  (side.all (fun branch => consistentB branch.profile)) &&
  (side.all fun left => side.all fun right =>
    checkLocal (openMask (intersection left right)) left.line right.line)

theorem checkCharts_iff (side : Side variables) : checkCharts side = true ↔ Charts side := by
  simp only [checkCharts, Bool.and_eq_true, List.all_eq_true, consistentB_iff, checkLocal_iff]
  exact ⟨fun h => ⟨h.left, h.right⟩, fun h => ⟨h.consistent, h.overlap⟩⟩

/-- Look at the evaluated recursive cap on each exterior chart. A dormant
    noncore cap with no observable value can still be accepted with an
    explicit Scoped Eqn proof via Typed.box. -/
def checkTyped : Expr variables → Bool
  | .core _ => true
  | .succ t | .pred t => checkTyped t
  | .box cap side =>
    let value := evaluate cap
    checkTyped cap && checkCharts side && side.all fun branch =>
      match observe branch.profile value with
      | none => false
      | some actual =>
        decide (Conversion (onChart branch.profile (readback actual))
          (onChart branch.profile (closeAt false branch.line)))

theorem checkTyped_sound {t : Expr variables} (checked : checkTyped t = true) :
    Typed t := by
  induction t with
  | core t => exact .core t
  | succ t ih => exact .succ (ih checked)
  | pred t ih => exact .pred (ih checked)
  | box cap side ih =>
    simp only [checkTyped, Bool.and_eq_true, List.all_eq_true] at checked
    obtain ⟨⟨capPassed, chartsPassed⟩, edges⟩ := checked
    have capTyped := ih capPassed
    refine .box capTyped ((checkCharts_iff _).mp chartsPassed) ?_
    intro branch member
    have tested := edges branch member
    cases seen : observe branch.profile (evaluate cap) with
    | none => simp [seen] at tested
    | some value =>
      have lower : Conversion (onChart branch.profile (readback value))
          (onChart branch.profile (closeAt false branch.line)) := by
        simpa [seen] using tested
      have capEq := evaluate_sound capTyped branch.profile
      exact capEq.trans ((observe_sound _ capEq.typed.right seen).trans (.core lower))

private def tape : Expr variables → Expr variables × List (Expr variables → Expr variables)
  | .core term => (.core term, [evaluate])
  | .succ previous =>
    let (start, steps) := tape previous
    (start, steps ++ [Expr.succ])
  | .pred argument =>
    let (start, steps) := tape argument
    (start, steps ++ [applyPred])
  | .box cap side =>
    let (start, steps) := tape cap
    (start, steps ++ [fun t => compose t (prepare side)])

private theorem tape_evaluates (t : Expr variables) :
    (tape t).2.foldl (fun value handler => handler value) (tape t).1 = evaluate t := by
  induction t with
  | core _ => rfl
  | succ t ih | pred t ih =>
    cases shape : tape t
    simp [tape, evaluate, shape, ← ih]
  | box cap side ih =>
    cases shape : tape cap
    simp [tape, evaluate, shape, ← ih]

def compile (t : Expr variables) : ReadyCuts.Program :=
  ReadyCuts.Tape.program (tape t).1 (tape t).2

def root (t : Expr variables) : Fin (compile t).count :=
  ⟨(tape t).2.length, by simp [compile, ReadyCuts.Tape.program]⟩

theorem compiled_evaluates (t : Expr variables) :
    ReadyCuts.canonical (compile t) (root t) = evaluate t := by
  have value := ReadyCuts.Tape.value_at (tape t).1 (tape t).2 (root t)
  change ReadyCuts.canonical (compile t) (root t) =
    ((tape t).2.take (tape t).2.length).foldl (fun value handler => handler value) (tape t).1 at value
  rw [List.take_length] at value
  exact value.trans (tape_evaluates t)

theorem terminal_root_value (t : Expr variables) (result : ReadyCuts.State (compile t))
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (compile t)) result)
    (terminal : ReadyCuts.Terminal result) :
    result.values (root t) = some (evaluate t) :=
  (ReadyCuts.final_values reached terminal (root t)).trans
    (congrArg some (compiled_evaluates t))

/-- The root of every finished schedule at a certified input has a
    judgmental readback proof at every outer chart. -/
theorem terminal_root_sound (t : Expr variables) (typed : Typed t) (profile : Clause)
    (result : ReadyCuts.State (compile t))
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (compile t)) result)
    (terminal : ReadyCuts.Terminal result) {value : Expr variables}
    (atRoot : result.values (root t) = some value) : Eqn profile t value := by
  have same : value = evaluate t := Option.some.inj
    (atRoot.symm.trans (terminal_root_value t result reached terminal))
  rw [same]
  exact evaluate_sound typed profile

section Examples

private def x : Term 1 := .var 0
private def rightChart : Clause := [(0, true)]

-- The inner box's line runs from an empty box to x. The outer box
-- has that residual inner box as cap and a line running the other way.
private def inward : Term 1 :=
  .box (Face.ofFormula (.atom (0, true))) x

private def outward : Term 1 :=
  .box (Face.ofFormula (.atom (0, false))) x

private def outwardSide : Side 1 := [⟨rightChart, outward⟩]

private def recursiveCap : Expr 1 :=
  .box (.core (closeAt false inward)) [⟨rightChart, inward⟩]

private def nested : Expr 1 :=
  .box (.succ recursiveCap) (mapLines Term.succ outwardSide)

example : checkTyped nested = true := by decide

example : observe rightChart (evaluate recursiveCap) = some (.neutral 0 0 []) := by decide

example : observe rightChart (evaluate nested) =
    some ((normalize (onChart rightChart (closeAt true outward))).succ) := by
  decide

-- Using the literal lower core of the inner box in place of the actual
-- recursively evaluated cap fails the outer lower-edge check.
example : checkTyped (.box (.succ (.core (closeAt false inward)))
    (mapLines Term.succ outwardSide)) = false := by
  decide

-- The empty-side inner box is a core residual, rather than its cap.
private def emptyCap : Expr 1 := .box (.core x) []
private def emptyCapLine : Term 1 := openOuter (.box (Face.ofFormula .bottom) x)

example : checkTyped (.box emptyCap [⟨rightChart, emptyCapLine⟩]) = true := by
  decide

example : observe rightChart (evaluate emptyCap) ≠ some (.neutral 0 0 []) := by
  decide

end Examples

end RecursiveCaps
end NatCubical
