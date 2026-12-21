import CubicalSignatureQuillenDoubleRealization

namespace NatCubical.Glue.Sections.SignatureQuillenDoubleNerve

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)

universe u

section OrderedJoin

private abbrev Slots (p q : Nat) := Sum (Fin (p+1)) (Fin (q+1))

private def Ordered {p q : Nat} : Slots p q → Slots p q → Prop
  | .inl i, .inl j => i ≤ j
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr i, .inr j => i ≤ j

private theorem ordered_refl {p q : Nat} (a : Slots p q) : Ordered a a := by
  cases a <;> exact Nat.le_refl _

private theorem ordered_trans {p q : Nat} {a b c : Slots p q} (first : Ordered a b) (next : Ordered b c) : Ordered a c := by
  cases a <;> cases b <;> cases c
  · exact Nat.le_trans first next
  · exact True.intro
  · exact next.elim
  · exact True.intro
  · exact first.elim
  · exact first.elim
  · exact next.elim
  · exact Nat.le_trans first next

private def joinedOrdinal (p q : Nat) : SortCategory.{0,0} where
  Obj := Slots p q
  Hom a b := PLift (Ordered a b)
  id a := ⟨ordered_refl a⟩
  thenDo f g := ⟨ordered_trans f.down g.down⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private theorem arrow_equal {p q : Nat} {first next : Slots p q} (f g : (joinedOrdinal p q).Hom first next) : f = g :=
  Subsingleton.elim (α := PLift (Ordered first next)) f g

private def slotMap {p q p' q' : Nat} (base : Nerve.OrdinalMap p' p) (source : Nerve.OrdinalMap q' q) : Slots p' q' → Slots p q
  | .inl i => .inl (base.value i)
  | .inr i => .inr (source.value i)

private theorem slotOrder {p q p' q' : Nat} (base : Nerve.OrdinalMap p' p) (source : Nerve.OrdinalMap q' q)
    {a b : Slots p' q'} (order : Ordered a b) : Ordered (slotMap base source a) (slotMap base source b) := by
  cases a <;> cases b
  · exact base.mono order
  · exact order
  · exact order
  · exact source.mono order

private def slotFunctor {p q p' q' : Nat} (base : Nerve.OrdinalMap p' p) (source : Nerve.OrdinalMap q' q) :
    Functor (joinedOrdinal p' q') (joinedOrdinal p q) where
  obj := slotMap base source
  map f := ⟨slotOrder base source f.down⟩
  map_id _ := arrow_equal (p := p) (q := q) _ _
  map_comp _ _ := arrow_equal (p := p) (q := q) _ _

private theorem slotArrow_heq {p q : Nat} {first next first' next' : (joinedOrdinal p q).Obj}
    (one : first = first') (two : next = next') {f : (joinedOrdinal p q).Hom first next} {g : (joinedOrdinal p q).Hom first' next'} : HEq f g := by
  cases one
  cases two
  exact heq_of_eq (arrow_equal f g)

end OrderedJoin

section JoinedChain

variable {A B : SortCategory.{u,u}} {F : Functor A B} {p q : Nat} (simplex : Resolution F p q)

private def joinedObject : (joinedOrdinal p q).Obj → B.Obj
  | .inl i => simplex.base.obj i
  | .inr i => F.obj (simplex.source.obj i)

private def cross (i : Fin (p+1)) (j : Fin (q+1)) : B.Hom (simplex.base.obj i) (F.obj (simplex.source.obj j)) :=
  B.thenDo (edge simplex.base (Nat.le_of_lt_succ i.isLt))
    (B.thenDo simplex.route (F.map (edge simplex.source (Nat.zero_le j.val))))

private def joinedArrow : ∀ {i j}, (joinedOrdinal p q).Hom i j → B.Hom (joinedObject simplex i) (joinedObject simplex j)
  | .inl _, .inl _, arrow => edge simplex.base arrow.down
  | .inl i, .inr j, _ => cross simplex i j
  | .inr _, .inl _, arrow => arrow.down.elim
  | .inr _, .inr _, arrow => F.map (edge simplex.source arrow.down)

private theorem cross_left {i j : Fin (p+1)} (order : i ≤ j) (k : Fin (q+1)) :
    B.thenDo (edge simplex.base order) (cross simplex j k) = cross simplex i k :=
  (B.assoc _ _ _).symm.trans
    (congrArg (B.thenDo · (B.thenDo simplex.route (F.map (edge simplex.source (Nat.zero_le k.val)))))
      (edge_comp simplex.base order (Nat.le_of_lt_succ j.isLt)))

private theorem cross_right (i : Fin (p+1)) {j k : Fin (q+1)} (order : j ≤ k) :
    B.thenDo (cross simplex i j) (F.map (edge simplex.source order)) = cross simplex i k :=
  (B.assoc _ _ _).trans (congrArg (B.thenDo (edge simplex.base (Nat.le_of_lt_succ i.isLt)))
    ((B.assoc _ _ _).trans (congrArg (B.thenDo simplex.route)
      ((F.map_comp _ _).symm.trans (congrArg F.map (edge_comp simplex.source (Nat.zero_le j.val) order))))))

/-- Join the two original chains using the retained intermediate map.
    Every arrow across the join uses the original last and first vertices. -/
def joined : Functor (joinedOrdinal p q) B where
  obj := joinedObject simplex
  map := joinedArrow simplex
  map_id i := by
    cases i with
    | inl i => exact edge_id simplex.base i
    | inr i => exact (congrArg F.map (edge_id simplex.source i)).trans (F.map_id _)
  map_comp {i j k} first next := by
    cases i <;> cases j <;> cases k
    · exact (edge_comp simplex.base first.down next.down).symm
    · exact (cross_left simplex first.down _).symm
    · exact next.down.elim
    · exact (cross_right simplex _ next.down).symm
    · exact first.down.elim
    · exact first.down.elim
    · exact next.down.elim
    · exact (congrArg F.map (edge_comp simplex.source first.down next.down).symm).trans (F.map_comp _ _)

private theorem cross_restrict {p' q' : Nat} (base : Nerve.OrdinalMap p' p) (source : Nerve.OrdinalMap q' q)
    (i : Fin (p'+1)) (j : Fin (q'+1)) :
    cross (restrictSource (restrictBase simplex base) source) i j = cross simplex (base.value i) (source.value j) := by
  have lastI : i ≤ Fin.last p' := Nat.le_of_lt_succ i.isLt
  have firstJ : 0 ≤ j := Nat.zero_le j.val
  let b₁ := edge simplex.base (base.mono lastI)
  let b₂ := lastEdge simplex.base base
  let a₁ := F.map (firstEdge simplex.source source)
  let a₂ := F.map (edge simplex.source (source.mono firstJ))
  have before : B.thenDo b₁ b₂ = edge simplex.base (Nat.le_of_lt_succ (base.value i).isLt) :=
    edge_comp simplex.base (base.mono lastI) (Nat.le_of_lt_succ (base.value (Fin.last p')).isLt)
  have after : B.thenDo a₁ a₂ = F.map (edge simplex.source (Nat.zero_le (source.value j).val)) :=
    (F.map_comp _ _).symm.trans (congrArg F.map
      (edge_comp simplex.source (Nat.zero_le (source.value 0).val) (source.mono firstJ)))
  change B.thenDo b₁ (B.thenDo (B.thenDo (B.thenDo b₂ simplex.route) a₁) a₂) = _
  exact (congrArg (B.thenDo b₁) ((B.assoc _ _ _).trans
      ((B.assoc _ _ _).trans (congrArg (fun arrow => B.thenDo b₂ (B.thenDo simplex.route arrow)) after)))).trans
    ((B.assoc _ _ _).symm.trans (congrArg (B.thenDo · _) before))

private theorem joined_restrict {p' q' : Nat} (base : Nerve.OrdinalMap p' p) (source : Nerve.OrdinalMap q' q) :
    joined (restrictSource (restrictBase simplex base) source) = (slotFunctor base source).comp (joined simplex) := by
  have objects (i : (joinedOrdinal p' q').Obj) :
      (joined (restrictSource (restrictBase simplex base) source)).obj i = ((slotFunctor base source).comp (joined simplex)).obj i := by
    cases i <;> rfl
  apply Functor.ext_pointwise objects
  intro i j arrow
  cases i <;> cases j
  · rfl
  · exact heq_of_eq (cross_restrict simplex base source _ _)
  · exact arrow.down.elim
  · rfl

end JoinedChain

section Splicing

private def spliceSlot {p : Nat} (time : Nerve.OrdinalMap p 1) (i : Fin (p+1)) : Slots p p :=
  if (time.value i).val = 0 then .inl i else .inr i

private theorem splice_order {p : Nat} (time : Nerve.OrdinalMap p 1) {i j : Fin (p+1)} (order : i ≤ j) :
    Ordered (spliceSlot time i) (spliceSlot time j) := by
  unfold spliceSlot
  by_cases left : (time.value i).val = 0 <;> by_cases right : (time.value j).val = 0
  · rw [ite_eq_left left, ite_eq_left right]
    exact order
  · rw [ite_eq_left left, ite_eq_right right]
    exact True.intro
  · exact (left (Nat.eq_zero_of_le_zero (right ▸ time.mono order))).elim
  · rw [ite_eq_right left, ite_eq_right right]
    exact order

private def splice {p : Nat} (time : Nerve.OrdinalMap p 1) : Functor (Nerve.ordinal p) (joinedOrdinal p p) where
  obj := spliceSlot time
  map f := ⟨splice_order time f.down⟩
  map_id _ := arrow_equal (p := p) (q := p) _ _
  map_comp _ _ := arrow_equal (p := p) (q := p) _ _

private theorem splice_restrict {p q : Nat} (time : Nerve.OrdinalMap p 1) (shape : Nerve.OrdinalMap q p) :
    (splice (shape.comp time)).comp (slotFunctor shape shape) = shape.functor.comp (splice time) := by
  have objects (i : Fin (q+1)) : (slotFunctor shape shape).obj ((splice (shape.comp time)).obj i) =
      (splice time).obj (shape.value i) := by
    change slotMap shape shape (if (time.value (shape.value i)).val = 0 then .inl i else .inr i) =
      if (time.value (shape.value i)).val = 0 then .inl (shape.value i) else .inr (shape.value i)
    split <;> rfl
  exact Functor.ext_pointwise objects (fun {i j} _ => slotArrow_heq (objects i) (objects j))

end Splicing

variable {A B : SortCategory.{u,u}} (F : Functor A B)

/-- On the diagonal, splice the retained intermediate map at the cut
    specified by the arbitrary monotone time coordinate. The result is
    an actual simplicial homotopy between the two augmentations. -/
def augmentationHomotopy : Simplicial.Homotopy (baseAugmentation F).diagonal
    ((sourceAugmentation F).diagonal.thenMap (Simplicial.nerveMap F)) where
  value simplex time := (splice time).comp (joined simplex)
  zero _simplex := Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)
  one _simplex := Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)
  natural shape simplex time :=
    (congrArg ((splice (shape.comp time)).comp) (joined_restrict simplex shape shape)).trans
      (congrArg (fun map => map.comp (joined simplex)) (splice_restrict time shape))

end NatCubical.Glue.Sections.SignatureQuillenDoubleNerve
