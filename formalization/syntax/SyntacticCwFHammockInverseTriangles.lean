import SyntacticCwFHammockWeakInverses
import CubicalSignatureBisimplicialSkeletalAttachment

namespace SyntacticCwF.Hammock.InverseTriangles

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)
open NatCubical.SimpleFunctions (ReductionPath)

universe u
noncomputable section

private abbrev zero (n : Nat) : Nerve.OrdinalMap n 1 := ⟨fun _ => 0, fun _ => Nat.le_refl 0⟩
private abbrev one (n : Nat) : Nerve.OrdinalMap n 1 := ⟨fun _ => 1, fun _ => Nat.le_refl 1⟩

private def threshold (cut : Nat) {n : Nat} (time : Nerve.OrdinalMap n 2) : Nerve.OrdinalMap n 1 where
  value i := if cut ≤ (time.value i).val then 1 else 0
  mono {a b} le := by
    have ordered := time.mono le
    by_cases first : cut ≤ (time.value a).val
    · simp [first, Nat.le_trans first ordered]
    · by_cases next : cut ≤ (time.value b).val <;> simp [first, next, Fin.le_def]

private theorem thresholds {n : Nat} (time : Nerve.OrdinalMap n 2) (k : Fin (n+1)) :
    (threshold 2 time).value k ≤ (threshold 1 time).value k := by
  by_cases yes : 2 ≤ (time.value k).val
  · simp [threshold, yes, (Nat.le_trans (by decide : 1 ≤ 2) yes)]
  · by_cases first : 1 ≤ (time.value k).val <;> simp [threshold, yes, first, Fin.le_def]

variable {C : SortCategory.{u,u}} (M : Marking C) {X Y : C.Obj}
  (f : C.Hom X Y) (marked : M.weak f)

private abbrev source := markedArrowColumn M f marked
private abbrev column {n : Nat} (time : Nerve.OrdinalMap n 1) := (source M f marked).restrict time

private def between {n : Nat} (first next : Nerve.OrdinalMap n 1)
    (ordered : ∀ i, first.value i ≤ next.value i) :
    Column.Hom (column M f marked first) (column M f marked next) where
  component i := (source M f marked).diagram.map ⟨ordered i⟩
  natural _ := (((source M f marked).diagram.map_comp _ _).symm.trans
    (congrArg (source M f marked).diagram.map (Subsingleton.elim _ _))).trans
      ((source M f marked).diagram.map_comp _ _)

private theorem between_marked {n : Nat} (first next : Nerve.OrdinalMap n 1)
    (ordered : ∀ i, first.value i ≤ next.value i) :
    (Column.marking M n).weak (between M f marked first next ordered) :=
  fun i => (source M f marked).marked ⟨ordered i⟩

private abbrev lower {n : Nat} (time : Nerve.OrdinalMap n 1) :=
  between M f marked (zero n) time (fun i => Nat.zero_le (time.value i).val)

private abbrev upper {n : Nat} (time : Nerve.OrdinalMap n 1) :=
  between M f marked time (one n) (fun i => Nat.le_of_lt_succ (time.value i).isLt)

private abbrev markedLower {n : Nat} (time : Nerve.OrdinalMap n 1) :=
  between_marked M f marked (zero n) time (fun i => Nat.zero_le (time.value i).val)

private abbrev markedUpper {n : Nat} (time : Nerve.OrdinalMap n 1) :=
  between_marked M f marked time (one n) (fun i => Nat.le_of_lt_succ (time.value i).isLt)

private abbrev clock1 {n : Nat} (time : Nerve.OrdinalMap n 2) := threshold 1 time
private abbrev clock2 {n : Nat} (time : Nerve.OrdinalMap n 2) := threshold 2 time

private def forwardAt {n : Nat} (first next : Nerve.OrdinalMap n 1)
    (ordered : ∀ i, next.value i ≤ first.value i) :
    Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) :=
  .cons .forward (lower M f marked first)
    (.cons .backward ⟨between M f marked next first ordered, between_marked M f marked next first ordered⟩
      (.cons .forward (upper M f marked next) (.nil _)))

private def backwardAt {n : Nat} (first next : Nerve.OrdinalMap n 1)
    (ordered : ∀ i, next.value i ≤ first.value i) :
    Word (Column.marking M n) (Column.constant M n Y) (Column.constant M n X) :=
  .cons .backward ⟨upper M f marked next, markedUpper M f marked next⟩
    (.cons .forward (between M f marked next first ordered)
      (.cons .backward ⟨lower M f marked first, markedLower M f marked first⟩ (.nil _)))

/-- Sweep the two cancellations in order across the actual three
    horizontal columns, using only the original marked ladder. -/
def forwardWord₂ {n : Nat} (time : Nerve.OrdinalMap n 2) :
    Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) :=
  forwardAt M f marked (clock1 time) (clock2 time) (thresholds time)

/-- The dual sweep uses the same two clocks and the same original
    marked arrow, with the reversed horizontal direction pattern. -/
def backwardWord₂ {n : Nat} (time : Nerve.OrdinalMap n 2) :
    Word (Column.marking M n) (Column.constant M n Y) (Column.constant M n X) :=
  backwardAt M f marked (clock1 time) (clock2 time) (thresholds time)

private theorem forward_natural {m n : Nat} (shape : Nerve.OrdinalMap m n) (time : Nerve.OrdinalMap n 2) :
    (forwardWord₂ M f marked time).map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ weak => Column.restrict_marked shape weak) =
    forwardWord₂ M f marked (shape.comp time) := rfl

private theorem backward_natural {m n : Nat} (shape : Nerve.OrdinalMap m n) (time : Nerve.OrdinalMap n 2) :
    (backwardWord₂ M f marked time).map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ weak => Column.restrict_marked shape weak) =
    backwardWord₂ M f marked (shape.comp time) := rfl

/-- The original forward–backward–forward word has a coherent
    inverse triangle in the original reduced hammock. -/
def forwardTriangle : Simplicial.Map (representable 2) (mappingSpace M X Y) where
  apply time := Word.reduce (forwardWord₂ M f marked time.down)
  natural shape x := (congrArg Word.reduce (forward_natural M f marked shape x.down)).symm.trans
    (restrict_word M shape (forwardWord₂ M f marked x.down)).symm

/-- The same triangle for a backward–forward–backward word. -/
def backwardTriangle : Simplicial.Map (representable 2) (mappingSpace M Y X) where
  apply time := Word.reduce (backwardWord₂ M f marked time.down)
  natural shape x := (congrArg Word.reduce (backward_natural M f marked shape x.down)).symm.trans
    (restrict_word M shape (backwardWord₂ M f marked x.down)).symm

/-- The three original faces of the coherent inverse triangle. -/
def edge01 : Nerve.OrdinalMap 1 2 :=
  ⟨fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩, fun h => h⟩
def edge12 : Nerve.OrdinalMap 1 2 :=
  ⟨fun i => ⟨i.val + 1, by have hi := i.isLt; omega⟩, fun h => Nat.add_le_add_right h 1⟩
def edge02 : Nerve.OrdinalMap 1 2 :=
  ⟨fun i => ⟨2 * i.val, by have hi := i.isLt; omega⟩, fun h => Nat.mul_le_mul_left 2 h⟩

private theorem ordExt {m n : Nat} {a b : Nerve.OrdinalMap m n}
    (pointwise : ∀ i, a.value i = b.value i) : a = b := by
  cases a with
  | mk av am =>
    cases b with
    | mk bv bm =>
      have values : av = bv := funext pointwise
      cases values
      rfl

private theorem finOne (v : Fin 2) : v = 0 ∨ v = 1 := by
  have hi := v.isLt
  have val : v.val = 0 ∨ v.val = 1 := by omega
  exact val.imp Fin.ext Fin.ext

private theorem clock1_first {n : Nat} (time : Nerve.OrdinalMap n 1) :
    clock1 (time.comp edge01) = time := by
  apply ordExt
  intro i
  rcases finOne (time.value i) with z | o
  · simp [clock1, threshold, Nerve.OrdinalMap.comp, edge01, z]
  · simp [clock1, threshold, Nerve.OrdinalMap.comp, edge01, o]

private theorem clock2_first {n : Nat} (time : Nerve.OrdinalMap n 1) :
    clock2 (time.comp edge01) = zero n := by
  apply ordExt
  intro i
  rcases finOne (time.value i) with z | o
  · simp [clock2, threshold, Nerve.OrdinalMap.comp, edge01, z]
  · simp [clock2, threshold, Nerve.OrdinalMap.comp, edge01, o]

private theorem clock1_last {n : Nat} (time : Nerve.OrdinalMap n 1) :
    clock1 (time.comp edge12) = one n := by
  apply ordExt
  intro i
  simp [clock1, threshold, Nerve.OrdinalMap.comp, edge12]

private theorem clock2_last {n : Nat} (time : Nerve.OrdinalMap n 1) :
    clock2 (time.comp edge12) = time := by
  apply ordExt
  intro i
  rcases finOne (time.value i) with z | o
  · simp [clock2, threshold, Nerve.OrdinalMap.comp, edge12, z]
  · simp [clock2, threshold, Nerve.OrdinalMap.comp, edge12, o]

private theorem clock1_skip {n : Nat} (time : Nerve.OrdinalMap n 1) :
    clock1 (time.comp edge02) = time := by
  apply ordExt
  intro i
  rcases finOne (time.value i) with z | o
  · simp [clock1, threshold, Nerve.OrdinalMap.comp, edge02, z]
  · simp [clock1, threshold, Nerve.OrdinalMap.comp, edge02, o]

private theorem clock2_skip {n : Nat} (time : Nerve.OrdinalMap n 1) :
    clock2 (time.comp edge02) = time := by
  apply ordExt
  intro i
  rcases finOne (time.value i) with z | o
  · simp [clock2, threshold, Nerve.OrdinalMap.comp, edge02, z]
  · simp [clock2, threshold, Nerve.OrdinalMap.comp, edge02, o]

private theorem forwardAt_congr {n : Nat} {a b c d : Nerve.OrdinalMap n 1}
    (sameFirst : a = c) (sameNext : b = d)
    (before : ∀ i, b.value i ≤ a.value i) (after : ∀ i, d.value i ≤ c.value i) :
    forwardAt M f marked a b before = forwardAt M f marked c d after := by
  cases sameFirst
  cases sameNext
  rfl

private theorem backwardAt_congr {n : Nat} {a b c d : Nerve.OrdinalMap n 1}
    (sameFirst : a = c) (sameNext : b = d)
    (before : ∀ i, b.value i ≤ a.value i) (after : ∀ i, d.value i ≤ c.value i) :
    backwardAt M f marked a b before = backwardAt M f marked c d after := by
  cases sameFirst
  cases sameNext
  rfl

private abbrev mapWord {n : Nat} (time : Nerve.OrdinalMap n 1) {A B : Column M 1}
    (word : Word (Column.marking M 1) A B) :=
  word.map (Column.marking M n) (Column.restrictFunctor M time) (fun _ h => Column.restrict_marked time h)

private theorem readLower {n : Nat} (time : Nerve.OrdinalMap n 1) :
    lower M f marked time = Column.restrictHom (enterMarkedColumn M f marked) time := by
  apply Column.hom_ext
  intro i
  rcases finOne (time.value i) with z | o
  · change (source M f marked).diagram.map (⟨Nat.zero_le (time.value i).val⟩ : (Nerve.ordinal 1).Hom 0 (time.value i)) =
      (enterMarkedColumn M f marked).component (time.value i)
    rw [z]
    rfl
  · change (source M f marked).diagram.map (⟨Nat.zero_le (time.value i).val⟩ : (Nerve.ordinal 1).Hom 0 (time.value i)) =
      (enterMarkedColumn M f marked).component (time.value i)
    rw [o]
    rfl

private theorem readUpper {n : Nat} (time : Nerve.OrdinalMap n 1) :
    upper M f marked time = Column.restrictHom (leaveMarkedColumn M f marked) time := by
  apply Column.hom_ext
  intro i
  change (source M f marked).diagram.map (⟨Nat.le_of_lt_succ (time.value i).isLt⟩ :
    (Nerve.ordinal 1).Hom (time.value i) 1) = (leaveMarkedColumn M f marked).component (time.value i)
  rcases finOne (time.value i) with z | o
  · rw [z]
    rfl
  · rw [o]
    rfl

private theorem lower_one {n : Nat} :
    lower M f marked (one n) = Column.constantHom M n f :=
  Column.hom_ext fun _ => rfl

private theorem upper_zero {n : Nat} :
    upper M f marked (zero n) = Column.constantHom M n f :=
  Column.hom_ext fun _ => rfl

private theorem middleIdentity {n : Nat} (time : Nerve.OrdinalMap n 1) :
    between M f marked time time (fun _ => Nat.le_refl _) = Column.identity (column M f marked time) :=
  Column.hom_ext fun i => (source M f marked).diagram.map_id (time.value i)

private theorem fuseOuter {n : Nat} (time : Nerve.OrdinalMap n 1) :
    Column.thenDo (lower M f marked time) (upper M f marked time) = Column.constantHom M n f := by
  apply Column.hom_ext
  intro i
  change C.thenDo ((source M f marked).diagram.map (⟨Nat.zero_le (time.value i).val⟩ :
      (Nerve.ordinal 1).Hom 0 (time.value i)))
    ((source M f marked).diagram.map (⟨Nat.le_of_lt_succ (time.value i).isLt⟩ :
      (Nerve.ordinal 1).Hom (time.value i) 1)) = f
  rcases finOne (time.value i) with z | o
  · rw [z]
    exact C.id_then f
  · rw [o]
    exact C.then_id f


private theorem congrThree {A B D E : Sort u} (func : A → B → D → E)
    {a a' : A} {b b' : B} {d d' : D} (one : a = a') (two : b = b') (three : d = d') :
    func a b d = func a' b' d' := by
  cases one
  cases two
  cases three
  rfl

private theorem forward_first_word {n : Nat} (time : Nerve.OrdinalMap n 1) :
    forwardWord₂ M f marked (time.comp edge01) =
      (mapWord M time (forwardBackwardWord M f marked)).append (forwardWord M n f) :=
  (forwardAt_congr M f marked (clock1_first time) (clock2_first time) _
    (fun _ => Nat.zero_le _)).trans
    (congrThree (fun enter back leave =>
      Word.cons .forward enter (.cons .backward back (.cons .forward leave (.nil _))))
      (readLower M f marked time) (Subtype.ext (readLower M f marked time)) (upper_zero M f marked))

private theorem forward_last_word {n : Nat} (time : Nerve.OrdinalMap n 1) :
    forwardWord₂ M f marked (time.comp edge12) =
      (forwardWord M n f).append (mapWord M time (backwardForwardWord M f marked)) :=
  (forwardAt_congr M f marked (clock1_last time) (clock2_last time) _
    (fun i => Nat.le_of_lt_succ (time.value i).isLt)).trans
    (congrThree (fun enter back leave =>
      Word.cons .forward enter (.cons .backward back (.cons .forward leave (.nil _))))
      (lower_one M f marked) (Subtype.ext (readUpper M f marked time)) (readUpper M f marked time))

private theorem backward_first_word {n : Nat} (time : Nerve.OrdinalMap n 1) :
    backwardWord₂ M f marked (time.comp edge01) =
      (backwardWord M n f marked).append (mapWord M time (forwardBackwardWord M f marked)) :=
  (backwardAt_congr M f marked (clock1_first time) (clock2_first time) _
    (fun _ => Nat.zero_le _)).trans
    (congrThree (fun enter across leave =>
      Word.cons .backward enter (.cons .forward across (.cons .backward leave (.nil _))))
      (Subtype.ext (upper_zero M f marked)) (readLower M f marked time) (Subtype.ext (readLower M f marked time)))

private theorem backward_last_word {n : Nat} (time : Nerve.OrdinalMap n 1) :
    backwardWord₂ M f marked (time.comp edge12) =
      (mapWord M time (backwardForwardWord M f marked)).append (backwardWord M n f marked) :=
  (backwardAt_congr M f marked (clock1_last time) (clock2_last time) _
    (fun i => Nat.le_of_lt_succ (time.value i).isLt)).trans
    (congrThree (fun enter across leave =>
      Word.cons .backward enter (.cons .forward across (.cons .backward leave (.nil _))))
      (Subtype.ext (readUpper M f marked time)) (readUpper M f marked time) (Subtype.ext (lower_one M f marked)))

/-- The first face of the forward triangle is the original
    forward–backward homotopy postcomposed with the marked forward
    map. This equality holds at every simplex and time. -/
theorem forward_first {n : Nat} (time : Nerve.OrdinalMap n 1) :
    (forwardTriangle M f marked).apply ⟨time.comp edge01⟩ =
      (composition M X X Y).apply ((forwardBackward M f marked).value PUnit.unit time,
        (forward M f).apply PUnit.unit) := by
  change Word.reduce (forwardWord₂ M f marked (time.comp edge01)) = _
  rw [forward_first_word M f marked time]
  exact (Word.reduce_append _ _).symm.trans
    (congrArg (fun value => (composition M X X Y).apply (value, (forward M f).apply PUnit.unit))
      (restrict_word M time (forwardBackwardWord M f marked)).symm)

/-- The last face of the forward triangle is the original
    backward–forward homotopy precomposed with the marked forward
    map. -/
theorem forward_last {n : Nat} (time : Nerve.OrdinalMap n 1) :
    (forwardTriangle M f marked).apply ⟨time.comp edge12⟩ =
      (composition M X Y Y).apply ((forward M f).apply PUnit.unit,
        (backwardForward M f marked).value PUnit.unit time) := by
  change Word.reduce (forwardWord₂ M f marked (time.comp edge12)) = _
  rw [forward_last_word M f marked time]
  exact (Word.reduce_append _ _).symm.trans
    (congrArg (fun value => (composition M X Y Y).apply ((forward M f).apply PUnit.unit, value))
      (restrict_word M time (backwardForwardWord M f marked)).symm)

/-- On the skipped face the middle backward arrow becomes a
    literal identity, and the two remaining columns fuse to the
    original forward arrow. -/
theorem forward_skip {n : Nat} (time : Nerve.OrdinalMap n 1) :
    (forwardTriangle M f marked).apply ⟨time.comp edge02⟩ = (forward M f).apply PUnit.unit := by
  change Word.reduce (forwardWord₂ M f marked (time.comp edge02)) = Word.reduce (forwardWord M n f)
  rw [show forwardWord₂ M f marked (time.comp edge02) =
    forwardAt M f marked time time (fun _ => Nat.le_refl _) from
      forwardAt_congr M f marked (clock1_skip time) (clock2_skip time) _ _]
  let W := Column.marking M n
  let d := column M f marked time
  let a : Edge W .forward (Column.constant M n X) d := lower M f marked time
  let b : Edge W .forward d (Column.constant M n Y) := upper M f marked time
  have middle : (⟨between M f marked time time (fun _ => Nat.le_refl _),
      between_marked M f marked time time (fun _ => Nat.le_refl _)⟩ : Edge W .backward d d) =
      Edge.identity W .backward d :=
    Subtype.ext (middleIdentity M f marked time)
  exact (congrArg (fun h => Word.reduce (Word.cons (M := W) .forward a (.cons .backward h (.cons .forward b (.nil _)))))
      middle).trans
    ((Word.reduce_eq_of_steps (.more (.inside (M := W) (direction := .forward) a (.drop .backward _))
      (.single (.fuse (M := W) (direction := .forward) a b _)))).trans
      (congrArg (fun h => Word.reduce (Word.cons (M := W) .forward h (.nil _))) (fuseOuter M f marked time)))

/-- The first face of the backward triangle uses the original
    forward–backward homotopy precomposed with the marked backward
    arrow. -/
theorem backward_first {n : Nat} (time : Nerve.OrdinalMap n 1) :
    (backwardTriangle M f marked).apply ⟨time.comp edge01⟩ =
      (composition M Y X X).apply ((backward M f marked).apply PUnit.unit,
        (forwardBackward M f marked).value PUnit.unit time) := by
  change Word.reduce (backwardWord₂ M f marked (time.comp edge01)) = _
  rw [backward_first_word M f marked time]
  exact (Word.reduce_append _ _).symm.trans
    (congrArg (fun value => (composition M Y X X).apply ((backward M f marked).apply PUnit.unit, value))
      (restrict_word M time (forwardBackwardWord M f marked)).symm)

/-- The last face is the original backward–forward homotopy
    postcomposed with the marked backward arrow. -/
theorem backward_last {n : Nat} (time : Nerve.OrdinalMap n 1) :
    (backwardTriangle M f marked).apply ⟨time.comp edge12⟩ =
      (composition M Y Y X).apply ((backwardForward M f marked).value PUnit.unit time,
        (backward M f marked).apply PUnit.unit) := by
  change Word.reduce (backwardWord₂ M f marked (time.comp edge12)) = _
  rw [backward_last_word M f marked time]
  exact (Word.reduce_append _ _).symm.trans
    (congrArg (fun value => (composition M Y Y X).apply (value, (backward M f marked).apply PUnit.unit))
      (restrict_word M time (backwardForwardWord M f marked)).symm)

/-- The skipped face reduces to the original backward arrow by the
    literal identity insertion relation. -/
theorem backward_skip {n : Nat} (time : Nerve.OrdinalMap n 1) :
    (backwardTriangle M f marked).apply ⟨time.comp edge02⟩ = (backward M f marked).apply PUnit.unit := by
  change Word.reduce (backwardWord₂ M f marked (time.comp edge02)) = Word.reduce (backwardWord M n f marked)
  rw [show backwardWord₂ M f marked (time.comp edge02) =
    backwardAt M f marked time time (fun _ => Nat.le_refl _) from
      backwardAt_congr M f marked (clock1_skip time) (clock2_skip time) _ _]
  let W := Column.marking M n
  let a : Edge W .backward (Column.constant M n Y) (column M f marked time) :=
    ⟨upper M f marked time, markedUpper M f marked time⟩
  let b : Edge W .backward (column M f marked time) (Column.constant M n X) :=
    ⟨lower M f marked time, markedLower M f marked time⟩
  have middle : between M f marked time time (fun _ => Nat.le_refl _) =
      Edge.identity W .forward (column M f marked time) :=
    middleIdentity M f marked time
  have fused : Edge.join W a b = (⟨Column.constantHom M n f, Column.constant_marked M n marked⟩ :
    Edge W .backward (Column.constant M n Y) (Column.constant M n X)) :=
    Subtype.ext (fuseOuter M f marked time)
  exact (congrArg (fun h => Word.reduce (.cons .backward a (.cons .forward h (.cons .backward b (.nil _)))))
      middle).trans
    ((Word.reduce_eq_of_steps (.more (.inside a (.drop .forward _)) (.single (.fuse a b _)))).trans
      (congrArg (fun h => Word.reduce (.cons .backward h (.nil _))) fused))

end
end SyntacticCwF.Hammock.InverseTriangles
