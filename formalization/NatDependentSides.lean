import NatComposition

namespace CCHMNat
namespace DependentSides

/-- A chart supplies a whole term in the fresh composition dimension.
    With one free outer dimension, its two proper endpoint charts are
    disjoint. The full case uses a line independent of the outer dimension. -/
inductive Side (variables : Nat) where
  | empty
  | lower (line : Term variables)
  | upper (line : Term variables)
  | boundary (leftLine rightLine : Term variables)
  | full (line : Term variables)
  deriving DecidableEq

def Side.map (transform : Term variables → Term variables) : Side variables → Side variables
  | .empty => .empty
  | .lower line => .lower (transform line)
  | .upper line => .upper (transform line)
  | .boundary l r => .boundary (transform l) (transform r)
  | .full line => .full (transform line)

def Side.normal (side : Side variables) : Side variables := side.map CCHMNat.normalize

def Side.zeroOnly (side : Side variables) : Prop := side.map (fun _ => .zero) = side

instance (side : Side variables) : Decidable side.zeroOnly :=
  inferInstanceAs (Decidable (side.map (fun _ => .zero) = side))

def Side.specialize (r : Bool) : Side variables → Side variables
  | .empty => .empty
  | .lower line => if r then .empty else .full line
  | .upper line => if r then .full line else .empty
  | .boundary l s => .full (if r then s else l)
  | .full line => .full line

theorem Side.specialize_map (side : Side variables) (r : Bool)
    (transform : Term variables → Term variables) :
    (side.map transform).specialize r = (side.specialize r).map transform := by
  cases side <;> cases r <;> rfl

theorem Side.specialize_zeroOnly (side : Side variables) (r : Bool)
    (allZero : side.zeroOnly) : (side.specialize r).zeroOnly := by
  unfold Side.zeroOnly at *
  rw [← side.specialize_map, allZero]

theorem Side.normal_zeroOnly (side : Side variables) (allZero : side.zeroOnly) :
    side.normal.zeroOnly := by
  have eq : side.normal = side := by
    calc
      side.normal = (side.map (fun _ => .zero)).normal :=
        congrArg Side.normal allZero.symm
      _ = side.map (fun _ => .zero) := by cases side <;> rfl
      _ = side := allZero
  rwa [eq]

theorem Side.normal_succ (side : Side variables) :
    (side.map Term.succ).normal = side.normal.map Term.succ := by
  cases side <;> rfl

private def stripSuccessor : Term variables → Option (Term variables)
  | .succ t => some t
  | _ => none

def Side.predecessors : Side variables → Option (Side variables)
  | .empty => some .empty
  | .lower line => (stripSuccessor line).map Side.lower
  | .upper line => (stripSuccessor line).map Side.upper
  | .boundary l r => do
    let l' ← stripSuccessor l
    let r' ← stripSuccessor r
    pure (.boundary l' r')
  | .full line => (stripSuccessor line).map Side.full

theorem Side.predecessors_succ (side : Side variables) :
    (side.map Term.succ).predecessors = some side := by
  cases side <;> rfl

private theorem strip_successor_sound (source target : Term variables)
    (observed : stripSuccessor source = some target) : source = .succ target := by
  cases source <;> simp [stripSuccessor] at observed
  subst target
  rfl

theorem Side.predecessors_sound {side earlier : Side variables}
    (observed : side.predecessors = some earlier) : side = earlier.map Term.succ := by
  cases side with
  | empty => simp [Side.predecessors] at observed; subst earlier; rfl
  | lower line =>
    cases h : stripSuccessor line <;> simp [Side.predecessors, h] at observed
    rename_i term
    subst earlier
    simp [Side.map, strip_successor_sound line term h]
  | upper line =>
    cases h : stripSuccessor line <;> simp [Side.predecessors, h] at observed
    rename_i term
    subst earlier
    simp [Side.map, strip_successor_sound line term h]
  | full line =>
    cases h : stripSuccessor line <;> simp [Side.predecessors, h] at observed
    rename_i term
    subst earlier
    simp [Side.map, strip_successor_sound line term h]
  | boundary l r =>
    cases hl : stripSuccessor l <;> cases hr : stripSuccessor r <;>
      simp [Side.predecessors, hl, hr] at observed
    rename_i l' r'
    subst earlier
    simp [Side.map, strip_successor_sound l l' hl, strip_successor_sound r r' hr]

/-- Congruence compares chart lines in the open composition dimension. -/
inductive Side.Agreement : Side variables → Side variables → Prop
  | empty : Agreement .empty .empty
  | lower : CCHMNat.Conversion l l' → Agreement (.lower l) (.lower l')
  | upper : CCHMNat.Conversion r r' → Agreement (.upper r) (.upper r')
  | boundary :
    CCHMNat.Conversion l l' → CCHMNat.Conversion r r' → Agreement (.boundary l r) (.boundary l' r')
  | full : CCHMNat.Conversion line line' → Agreement (.full line) (.full line')

theorem Side.Agreement.specialize {s t : Side variables} (agreement : s.Agreement t) (r : Bool) :
    (s.specialize r).Agreement (t.specialize r) := by
  cases agreement <;> cases r <;> first
    | exact .empty
    | exact .full ‹_›

theorem Side.Agreement.normal_equal {s t : Side variables} (agreement : s.Agreement t) :
    s.normal = t.normal := by
  cases agreement with
  | empty => rfl
  | lower h => exact congrArg Side.lower (CCHMNat.normalize_equal h)
  | upper h => exact congrArg Side.upper (CCHMNat.normalize_equal h)
  | boundary h₀ h₁ =>
    simp only [Side.normal, Side.map, CCHMNat.normalize_equal h₀, CCHMNat.normalize_equal h₁]
  | full h => exact congrArg Side.full (CCHMNat.normalize_equal h)

theorem Side.agrees_normal (side : Side variables) : side.Agreement side.normal := by
  cases side with
  | empty => exact .empty
  | lower line => exact .lower (CCHMNat.normalize_sound line)
  | upper line => exact .upper (CCHMNat.normalize_sound line)
  | boundary l r => exact .boundary (CCHMNat.normalize_sound l) (CCHMNat.normalize_sound r)
  | full line => exact .full (CCHMNat.normalize_sound line)

inductive Expr (variables : Nat) where
  | zero
  | var (index : Fin variables)
  | succ (previous : Expr variables)
  | pred (argument : Expr variables)
  | box (side : Side variables) (cap : Expr variables)
  deriving DecidableEq

def restrictOuter (r : Bool) : Expr variables → Expr variables
  | .zero => .zero
  | .var index => .var index
  | .succ previous => .succ (restrictOuter r previous)
  | .pred argument => .pred (restrictOuter r argument)
  | .box side cap => .box (side.specialize r) (restrictOuter r cap)

/-- A specialized line has only zero and full extents. Full boxes are
    evaluated during embedding; every remaining box has empty side. -/
private def embedEndpoint : Term variables → Expr variables
  | .zero => .zero
  | .var index => .var index
  | .succ previous => .succ (embedEndpoint previous)
  | .box extent cap =>
    if extent = .full then embedEndpoint cap else .box .empty (embedEndpoint cap)

def endpoint (i : Bool) (line : Term variables) : Expr variables :=
  embedEndpoint (CCHMNat.normalize (CCHMNat.restrict i line))

theorem endpoint_restriction (r i : Bool) (line : Term variables) :
    restrictOuter r (endpoint i line) = endpoint i line := by
  unfold endpoint
  generalize CCHMNat.normalize (CCHMNat.restrict i line) = t
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ _ ih => simp [embedEndpoint, restrictOuter, ih]
  | box extent cap ih =>
    by_cases h : extent = .full <;> simp [embedEndpoint, restrictOuter, Side.specialize, h, ih]

theorem endpoint_normal (i : Bool) (line : Term variables) :
    endpoint i (CCHMNat.normalize line) = endpoint i line := by
  unfold endpoint
  rw [CCHMNat.restriction_commutes_with_normalization]

theorem endpoint_congruent (i : Bool) {l r : Term variables} (eq : CCHMNat.Conversion l r) :
    endpoint i l = endpoint i r := by
  unfold endpoint
  rw [CCHMNat.normalize_equal (CCHMNat.restriction_preserves_conversion i eq)]

/- All terms in an accepted box are typed at Nat and its lower boundary
    holds at each chart. The predecessor term denotes Nat elimination at the
    constant motive Nat with methods zero and the previous argument. -/
mutual
  inductive Typed {variables : Nat} : Expr variables → Prop
    | zero : Typed .zero
    | var (i) : Typed (.var i)
    | succ : Typed t → Typed (.succ t)
    | pred : Typed t → Typed (.pred t)
    | empty : Typed cap → Typed (.box .empty cap)
    | lower : Typed cap → Eqn (restrictOuter false cap) (endpoint false line) →
        Typed (.box (.lower line) cap)
    | upper : Typed cap → Eqn (restrictOuter true cap) (endpoint false line) →
        Typed (.box (.upper line) cap)
    | boundary : Typed cap →
        Eqn (restrictOuter false cap) (endpoint false leftLine) →
        Eqn (restrictOuter true cap) (endpoint false rightLine) →
        Typed (.box (.boundary leftLine rightLine) cap)
    | full : Typed cap → Eqn cap (endpoint false line) → Typed (.box (.full line) cap)

  inductive Eqn {variables : Nat} : Expr variables → Expr variables → Prop
    | refl : Typed t → Eqn t t
    | symm : Eqn a b → Eqn b a
    | trans : Eqn a b → Eqn b c → Eqn a c
    | succ : Eqn a b → Eqn (.succ a) (.succ b)
    | pred : Eqn a b → Eqn (.pred a) (.pred b)
    | predZero : Eqn (.pred .zero) .zero
    | predSucc : Typed t → Eqn (.pred (.succ t)) t
    | boxCongr :
        source.Agreement target → Eqn a b →
        Typed (.box source a) → Typed (.box target b) →
        Eqn (.box source a) (.box target b)
    | full : Typed (.box (.full line) cap) → Eqn (.box (.full line) cap) (endpoint true line)
    | zero : side.zeroOnly → Typed (.box side .zero) → Eqn (.box side .zero) .zero
    | successor :
        Typed (.box (side.map Term.succ) (.succ cap)) → Typed (.box side cap) →
        Eqn (.box (side.map Term.succ) (.succ cap)) (.succ (.box side cap))
end

theorem endpoint_typed (i : Bool) (line : Term variables) : Typed (endpoint i line) := by
  unfold endpoint
  generalize CCHMNat.normalize (CCHMNat.restrict i line) = t
  induction t with
  | zero => exact .zero
  | var index => exact .var index
  | succ _ ih => exact .succ ih
  | box extent _ ih =>
    by_cases h : extent = .full
    · simpa [embedEndpoint, h] using ih
    · simpa [embedEndpoint, h] using Typed.empty ih

theorem Typed.cap {side : Side variables} {cap : Expr variables}
    (t : Typed (.box side cap)) : Typed cap := by
  cases t <;> assumption

theorem Typed.unSucc {body : Expr variables} (t : Typed (.succ body)) : Typed body := by
  cases t
  assumption

theorem Eqn.typed {a b : Expr variables} (eq : Eqn a b) : Typed a ∧ Typed b := by
  refine Eqn.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun a b _ => Typed a ∧ Typed b)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ eq
  · exact fun t _ => ⟨t, t⟩
  · exact fun _ ih => ⟨ih.right, ih.left⟩
  · exact fun _ _ left right => ⟨left.left, right.right⟩
  · exact fun _ ih => ⟨.succ ih.left, .succ ih.right⟩
  · exact fun _ ih => ⟨.pred ih.left, .pred ih.right⟩
  · exact ⟨.pred .zero, .zero⟩
  · exact fun t _ => ⟨.pred (.succ t), t⟩
  · exact fun _ _ a b _ _ _ => ⟨a, b⟩
  · exact fun t _ => ⟨t, endpoint_typed _ _⟩
  · exact fun _ t _ => ⟨t, .zero⟩
  · exact fun input previous _ _ => ⟨input, .succ previous⟩

theorem Eqn.succ_injective {a b : Expr variables} (eq : Eqn (.succ a) (.succ b)) : Eqn a b :=
  (Eqn.predSucc eq.typed.left.unSucc).symm.trans
    ((Eqn.pred eq).trans (.predSucc eq.typed.right.unSucc))

theorem Eqn.restrictOuter (r : Bool) {a b : Expr variables} (eq : Eqn a b) :
    Eqn (DependentSides.restrictOuter r a) (DependentSides.restrictOuter r b) := by
  refine Eqn.rec
    (motive_1 := fun x _ => Typed (DependentSides.restrictOuter r x))
    (motive_2 := fun a b _ => Eqn (DependentSides.restrictOuter r a)
      (DependentSides.restrictOuter r b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ eq
  · exact .zero
  · exact fun i => .var i
  · exact fun _ ih => .succ ih
  · exact fun _ ih => .pred ih
  · exact fun _ ih => .empty ih
  · intro cap line _ edge capTyped _
    cases r
    · exact .full capTyped edge
    · exact .empty capTyped
  · intro cap line _ edge capTyped _
    cases r
    · exact .empty capTyped
    · exact .full capTyped edge
  · intro cap l s _ e₀ e₁ capTyped _ _
    cases r
    · exact .full capTyped e₀
    · exact .full capTyped e₁
  · intro cap line _ _ capTyped edge
    rw [endpoint_restriction] at edge
    exact .full capTyped edge
  · exact fun _ t => .refl t
  · exact fun _ ih => .symm ih
  · exact fun _ _ p q => .trans p q
  · exact fun _ ih => .succ ih
  · exact fun _ ih => .pred ih
  · exact .predZero
  · exact fun _ ih => .predSucc ih
  · exact fun agreement _ _ _ eq a b => .boxCongr (agreement.specialize r) eq a b
  · intro line cap _ typed
    rw [endpoint_restriction]
    exact .full typed
  · exact fun allZero _ t => .zero (Side.specialize_zeroOnly _ _ allZero) t
  · intro cap side _ _ first second
    simp only [DependentSides.restrictOuter, Side.specialize_map] at first ⊢
    exact .successor first second

theorem Typed.restrictOuter (r : Bool) {expr : Expr variables} (typed : Typed expr) :
    Typed (DependentSides.restrictOuter r expr) :=
  ((Eqn.refl typed).restrictOuter r).typed.left

def LowerEdge (cap : Expr variables) : Side variables → Prop
  | .empty => True
  | .lower line => Eqn (restrictOuter false cap) (endpoint false line)
  | .upper line => Eqn (restrictOuter true cap) (endpoint false line)
  | .boundary l r => Eqn (restrictOuter false cap) (endpoint false l) ∧
      Eqn (restrictOuter true cap) (endpoint false r)
  | .full line => Eqn cap (endpoint false line)

theorem Typed.lowerEdge {cap : Expr variables} {side : Side variables}
    (t : Typed (.box side cap)) : LowerEdge cap side := by
  cases t with
  | empty _ => exact True.intro
  | lower _ h | upper _ h | full _ h => exact h
  | boundary _ h₀ h₁ => exact ⟨h₀, h₁⟩

theorem Typed.box {cap : Expr variables} {side : Side variables}
    (t : Typed cap) (edge : LowerEdge cap side) : Typed (.box side cap) := by
  cases side with
  | empty => exact .empty t
  | lower _ => exact .lower t edge
  | upper _ => exact .upper t edge
  | boundary _ _ => exact .boundary t edge.left edge.right
  | full _ => exact .full t edge

theorem LowerEdge.transport {a b : Expr variables} {s t : Side variables}
    (old : LowerEdge a s) (caps : Eqn a b) (sides : s.Agreement t) :
    LowerEdge b t := by
  cases sides with
  | empty => exact True.intro
  | lower agreed =>
    simp only [LowerEdge] at old ⊢
    rw [← endpoint_congruent false agreed]
    exact (caps.restrictOuter false).symm.trans old
  | upper agreed =>
    simp only [LowerEdge] at old ⊢
    rw [← endpoint_congruent false agreed]
    exact (caps.restrictOuter true).symm.trans old
  | boundary left right =>
    simp only [LowerEdge] at old ⊢
    rw [← endpoint_congruent false left, ← endpoint_congruent false right]
    exact ⟨(caps.restrictOuter false).symm.trans old.left,
      (caps.restrictOuter true).symm.trans old.right⟩
  | full agreed =>
    simp only [LowerEdge] at old ⊢
    rw [← endpoint_congruent false agreed]
    exact caps.symm.trans old

/-- The lower boundary descends to the predecessor box. Cancellation is
    derived by applying the Nat predecessor eliminator, not assumed. -/
theorem Typed.predecessorBox {cap : Expr variables} {side : Side variables}
    (t : Typed (.box (side.map Term.succ) (.succ cap))) : Typed (.box side cap) := by
  have edge := t.lowerEdge
  apply Typed.box t.cap.unSucc
  cases side with
  | empty => exact True.intro
  | lower _ | upper _ | full _ => exact Eqn.succ_injective edge
  | boundary _ _ => exact ⟨Eqn.succ_injective edge.left, Eqn.succ_injective edge.right⟩

private def Side.fullLine : Side variables → Option (Term variables)
  | .full line => some line
  | _ => none

/-- Whole-line tests in the generic composition dimension. The full case
    selects the upper endpoint, even when it differs from the cap. -/
def compose (side : Side variables) (cap : Expr variables) : Expr variables :=
  match side.fullLine with
  | some line => endpoint true line
  | none =>
    match cap with
    | .zero => if side.zeroOnly then .zero else .box side cap
    | .succ previous =>
      match side.predecessors with
      | some earlier => .succ (compose earlier previous)
      | none => .box side cap
    | .var _ | .pred _ | .box _ _ => .box side cap
termination_by structural cap

theorem compose_full (line : Term variables) (cap : Expr variables) :
    compose (.full line) cap = endpoint true line := by
  rw [compose.eq_def]
  rfl

theorem compose_zero (side : Side variables) (allZero : side.zeroOnly) :
    compose side .zero = .zero := by
  cases side <;> simp [compose.eq_def, Side.fullLine, allZero]
  case full line =>
    unfold Side.zeroOnly at allZero
    simp [Side.map] at allZero
    subst line
    rfl

theorem compose_succ (side : Side variables) (cap : Expr variables) :
    compose (side.map Term.succ) (.succ cap) = .succ (compose side cap) := by
  cases side
  case full line =>
    simp only [Side.map, compose_full]
    rfl
  all_goals
    conv =>
      lhs
      rw [compose.eq_def]
    simp [Side.fullLine, Side.map, Side.predecessors, stripSuccessor]

theorem compose_sound (side : Side variables) {cap : Expr variables}
    (t : Typed (.box side cap)) : Eqn (.box side cap) (compose side cap) := by
  induction cap generalizing side with
  | zero =>
    cases full : side.fullLine with
    | some line =>
      have eq : side = .full line := by cases side <;> simp_all [Side.fullLine]
      subst side
      simpa [compose_full] using Eqn.full t
    | none =>
      rw [compose.eq_def, full]
      by_cases allZero : side.zeroOnly
      · simp [allZero]
        exact .zero allZero t
      · simp [allZero]
        exact .refl t
  | var index =>
    cases side <;> simp only [compose.eq_def, Side.fullLine]
    all_goals first | exact .refl t | exact .full t
  | pred argument ih =>
    cases side <;> simp only [compose.eq_def, Side.fullLine]
    all_goals first | exact .refl t | exact .full t
  | box nested cap ih =>
    cases side <;> simp only [compose.eq_def, Side.fullLine]
    all_goals first | exact .refl t | exact .full t
  | succ previous ih =>
    cases full : side.fullLine with
    | some line =>
      have eq : side = .full line := by cases side <;> simp_all [Side.fullLine]
      subst side
      simpa [compose_full] using Eqn.full t
    | none =>
      rw [compose.eq_def, full]
      cases observed : side.predecessors with
      | none => exact .refl t
      | some earlier =>
        have rewritten : side = earlier.map Term.succ := Side.predecessors_sound observed
        have typedMapped : Typed (.box (earlier.map Term.succ) (.succ previous)) := rewritten ▸ t
        have lowerTyped := typedMapped.predecessorBox
        have step : Eqn (.box (earlier.map Term.succ) (.succ previous))
            (.succ (compose earlier previous)) :=
          (Eqn.successor typedMapped lowerTyped).trans (.succ (ih earlier lowerTyped))
        exact rewritten.symm ▸ step

private def reducePred : Expr variables → Expr variables
  | .zero => .zero
  | .succ t => t
  | t => .pred t

private theorem reduce_pred_sound {t : Expr variables} (typed : Typed t) :
    Eqn (.pred t) (reducePred t) := by
  cases t
  · exact .predZero
  · exact .refl (.pred typed)
  · exact .predSucc typed.unSucc
  · exact .refl (.pred typed)
  · exact .refl (.pred typed)

def normalize : Expr variables → Expr variables
  | .zero => .zero
  | .var index => .var index
  | .succ t => .succ (normalize t)
  | .pred t => reducePred (normalize t)
  | .box side cap => compose side.normal (normalize cap)

theorem normalize_sound {t : Expr variables} (typed : Typed t) : Eqn t (normalize t) := by
  induction t with
  | zero => exact .refl typed
  | var index => exact .refl typed
  | succ previous ih => exact .succ (ih typed.unSucc)
  | pred argument ih =>
    cases typed with
    | pred argTyped =>
      have eq := ih argTyped
      exact (Eqn.pred eq).trans (reduce_pred_sound eq.typed.right)
  | box side cap ih =>
    have caps := ih typed.cap
    have sides := side.agrees_normal
    have typedNormalized := Typed.box caps.typed.right (typed.lowerEdge.transport caps sides)
    exact (Eqn.boxCongr sides caps typed typedNormalized).trans (compose_sound _ typedNormalized)

private theorem normalize_embed_normal {t : Term variables} (normal : CCHMNat.Normal t) :
    normalize (embedEndpoint t) = embedEndpoint t := by
  induction normal with
  | zero => rfl
  | var _ => rfl
  | succ _ ih => exact congrArg Expr.succ ih
  | box nonfull capNeutral capNormal ih =>
    simp only [embedEndpoint, ite_eq_right nonfull, normalize, Side.normal, Side.map, ih]
    cases capNeutral with
    | var _ => rfl
    | box extent cap =>
      cases capNormal with
      | box innerNonfull _ _ => simp only [embedEndpoint, ite_eq_right innerNonfull]; rfl

theorem normalize_endpoint (i : Bool) (line : Term variables) :
    normalize (endpoint i line) = endpoint i line :=
  normalize_embed_normal (CCHMNat.normalize_is_normal (CCHMNat.restrict i line))

theorem normalize_equal {a b : Expr variables} (equality : Eqn a b) :
    normalize a = normalize b := by
  refine Eqn.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun a b _ => normalize a = normalize b)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ equality
  · exact fun _ _ => rfl
  · exact fun _ ih => ih.symm
  · exact fun _ _ left right => left.trans right
  · exact fun _ ih => congrArg Expr.succ ih
  · exact fun _ ih => congrArg reducePred ih
  · rfl
  · exact fun _ _ => rfl
  · intro a b source target sides caps _ _ capEq _ _
    simp only [normalize, sides.normal_equal, capEq]
  · intro line cap _ _
    simp [normalize, Side.normal, Side.map, compose_full, endpoint_normal, normalize_endpoint]
  · intro side allZero _ _
    exact compose_zero side.normal (side.normal_zeroOnly allZero)
  · intro cap side _ _ _ _
    simp only [normalize, Side.normal_succ, compose_succ]

theorem equality_iff_same_normal {a b : Expr variables} (source : Typed a) (target : Typed b) :
    Eqn a b ↔ normalize a = normalize b := by
  refine ⟨normalize_equal, ?_⟩
  intro h
  have step := normalize_sound source
  rw [h] at step
  exact step.trans (normalize_sound target).symm

theorem normalize_replay {a : Expr variables} (typed : Typed a) :
    normalize (normalize a) = normalize a :=
  (normalize_equal (normalize_sound typed)).symm

theorem normalize_restrict_outer (r : Bool) {a : Expr variables} (typed : Typed a) :
    normalize (restrictOuter r (normalize a)) = normalize (restrictOuter r a) :=
  (normalize_equal ((normalize_sound typed).restrictOuter r)).symm

private def checkTypedEq {a b : Expr variables} (source : Typed a) (target : Typed b) :
    Decidable (Eqn a b) :=
  decidable_of_iff (normalize a = normalize b) (equality_iff_same_normal source target).symm

private def checkLowerEdge {cap : Expr variables} (typed : Typed cap)
    (side : Side variables) : Decidable (LowerEdge cap side) :=
  match side with
  | .empty => isTrue trivial
  | .lower line => checkTypedEq (typed.restrictOuter false) (endpoint_typed false line)
  | .upper line => checkTypedEq (typed.restrictOuter true) (endpoint_typed false line)
  | .full line => checkTypedEq typed (endpoint_typed false line)
  | .boundary l r =>
    haveI := checkTypedEq (typed.restrictOuter false) (endpoint_typed false l)
    haveI := checkTypedEq (typed.restrictOuter true) (endpoint_typed false r)
    inferInstanceAs (Decidable (Eqn (restrictOuter false cap) (endpoint false l) ∧
      Eqn (restrictOuter true cap) (endpoint false r)))

/-- Validation recurses first on the cap. Then lower edges are comparisons
    between two already typed terms, using the exact conversion theorem. -/
def checkTyped (t : Expr variables) : Decidable (Typed t) :=
  match t with
  | .zero => isTrue .zero
  | .var index => isTrue (.var index)
  | .succ next =>
    match checkTyped next with
    | isTrue h => isTrue (.succ h)
    | isFalse h => isFalse (fun typed => h typed.unSucc)
  | .pred next =>
    match checkTyped next with
    | isTrue h => isTrue (.pred h)
    | isFalse h => isFalse (fun typed => by cases typed; exact h (by assumption))
  | .box side cap =>
    match checkTyped cap with
    | isFalse h => isFalse (fun typed => h typed.cap)
    | isTrue capTyped =>
      match checkLowerEdge capTyped side with
      | isFalse h => isFalse (fun typed => h typed.lowerEdge)
      | isTrue h => isTrue (Typed.box capTyped h)

instance (term : Expr variables) : Decidable (Typed term) := checkTyped term

instance (a b : Expr variables) : Decidable (Eqn a b) :=
  match checkTyped a, checkTyped b with
  | isTrue t, isTrue u => checkTypedEq t u
  | isFalse h, _ => isFalse (fun eq => h eq.typed.left)
  | _, isFalse h => isFalse (fun eq => h eq.typed.right)

private def tape : Expr variables → Expr variables × List (Expr variables → Expr variables)
  | .zero => (.zero, [])
  | .var index => (.var index, [])
  | .succ previous =>
    let (start, steps) := tape previous
    (start, steps ++ [Expr.succ])
  | .pred argument =>
    let (start, steps) := tape argument
    (start, steps ++ [reducePred])
  | .box side cap =>
    let (start, steps) := tape cap
    (start, steps ++ [compose side.normal])

private theorem tape_normalizes (t : Expr variables) :
    (tape t).2.foldl (fun value handler => handler value) (tape t).1 = normalize t := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ t ih | pred t ih =>
    cases shape : tape t
    simp [tape, normalize, shape, ← ih]
  | box side cap ih =>
    cases shape : tape cap
    simp [tape, normalize, shape, ← ih]

def compile (t : Expr variables) : ReadyCuts.Program :=
  ReadyCuts.Tape.program (tape t).1 (tape t).2

def root (t : Expr variables) : Fin (compile t).count :=
  ⟨(tape t).2.length, by simp [compile, ReadyCuts.Tape.program]⟩

theorem compiled_normalizes (t : Expr variables) :
    ReadyCuts.canonical (compile t) (root t) = normalize t := by
  have value := ReadyCuts.Tape.value_at (tape t).1 (tape t).2 (root t)
  change ReadyCuts.canonical (compile t) (root t) =
    ((tape t).2.take (tape t).2.length).foldl (fun value handler => handler value) (tape t).1 at value
  rw [List.take_length] at value
  exact value.trans (tape_normalizes t)

theorem terminal_root_value (t : Expr variables) (result : ReadyCuts.State (compile t))
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (compile t)) result)
    (terminal : ReadyCuts.Terminal result) :
    result.values (root t) = some (normalize t) :=
  (ReadyCuts.final_values reached terminal (root t)).trans
    (congrArg some (compiled_normalizes t))

/-- A line that is a blocked empty box at the lower end and the variable
    itself at the upper end. In its open dimension the box is guarded. -/
def movingLine (x : Fin variables) : Term variables := .box .upper (.var x)

theorem movingLine_is_not_constant (x : Fin variables) :
    ¬Eqn (endpoint false (movingLine x)) (endpoint true (movingLine x)) := by
  intro h
  have equality := normalize_equal h
  change (Expr.box .empty (.var x)) = .var x at equality
  cases equality

theorem movingLine_full_box (x : Fin variables) :
    Typed (.box (.full (movingLine x)) (endpoint false (movingLine x))) ∧
      normalize (.box (.full (movingLine x)) (endpoint false (movingLine x))) = .var x := by
  exact ⟨.full (endpoint_typed _ _) (.refl (endpoint_typed _ _)), rfl⟩

/-- The successor rule strips every chart line, retaining its genuine
    dependence. Only restricting to the exterior face selects the upper end. -/
theorem movingLine_successor_guard (x : Fin variables) :
    let cap := endpoint false (movingLine x)
    let term := Expr.box (.lower (Term.succ (movingLine x))) (.succ cap)
    Typed term ∧
      normalize term = .succ (.box (.lower (movingLine x)) cap) ∧
      normalize (restrictOuter false term) = .succ (.var x) := by
  intro cap term
  have capType : Typed cap := endpoint_typed _ _
  have edge : Eqn (restrictOuter false (.succ cap)) (endpoint false (.succ (movingLine x))) := by
    change Eqn (.succ (restrictOuter false cap)) (.succ cap)
    rw [show restrictOuter false cap = cap from endpoint_restriction false false (movingLine x)]
    exact .refl (.succ capType)
  exact ⟨.lower (.succ capType) edge, rfl, rfl⟩

end DependentSides
end CCHMNat
