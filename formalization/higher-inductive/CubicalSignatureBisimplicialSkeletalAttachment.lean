import CubicalSignatureSimplicialRealization
import CubicalSignatureSimplicialOrdinalFactorization
import CubicalSignatureSimplicialNondegenerate

namespace NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves.Nerve (OrdinalMap)
open SignatureSimplicialRealization (Simplicial Bisimplicial)
open SignatureSimplicialOrdinals (factor length_le index_le strict_of_injective chooseSection chooseSection_comp)

universe u

noncomputable section

theorem injective_end_identity {n : Nat} (f : OrdinalMap n n) (injective : Function.Injective f.value) :
    f = OrdinalMap.identity n := by
  induction n with
  | zero =>
    apply SignatureSimplicialOrdinals.ext
    intro i
    apply Fin.ext
    have left := (f.value i).isLt
    have right := i.isLt
    change (f.value i).val = i.val
    omega
  | succ n ih =>
    have last : f.value (Fin.last (n+1)) = Fin.last (n+1) := by
      apply Fin.ext
      have lower := index_le f injective (Fin.last (n+1))
      have upper := (f.value (Fin.last (n+1))).isLt
      change n+1 ≤ (f.value (Fin.last (n+1))).val at lower
      change (f.value (Fin.last (n+1))).val = n+1
      omega
    have smaller (i : Fin (n+1)) : (f.value i.castSucc).val < n + 1 := by
      have bound : i.castSucc < Fin.last (n+1) := i.isLt
      have lt := strict_of_injective f injective bound
      rw [last] at lt
      exact lt
    let truncated : OrdinalMap n n := ⟨fun i => ⟨(f.value i.castSucc).val, smaller i⟩, fun h => f.mono h⟩
    have truncated_injective : Function.Injective truncated.value := by
      intro i j same
      have values : (f.value i.castSucc).val = (f.value j.castSucc).val := congrArg (fun k : Fin (n+1) => k.val) same
      exact Fin.ext (congrArg (fun k : Fin (n+2) => k.val) (injective (Fin.ext values)))
    have truncated_identity := ih truncated truncated_injective
    apply SignatureSimplicialOrdinals.ext
    refine Fin.lastCases last fun i => ?_
    exact Fin.ext (congrArg (fun a : OrdinalMap n n => (a.value i).val) truncated_identity)

theorem surjective_end_identity {n : Nat} (f : OrdinalMap n n) (onto : Function.Surjective f.value) :
    f = OrdinalMap.identity n := by
  let selected := chooseSection f onto
  have split := chooseSection_comp f onto
  have injective : Function.Injective selected.value := by
    intro i j same
    exact (congrArg (fun a : OrdinalMap n n => a.value i) split).symm.trans
      ((congrArg f.value same).trans (congrArg (fun a : OrdinalMap n n => a.value j) split))
  exact (congrArg (OrdinalMap.comp · f) (injective_end_identity selected injective)).symm.trans split

private theorem surjective_of_same_length {m n : Nat} (f : OrdinalMap m n) (injective : Function.Injective f.value)
    (same : m = n) : Function.Surjective f.value := by
  cases same
  rw [injective_end_identity f injective]
  exact fun i => ⟨i, rfl⟩

theorem factors_smaller {p n : Nat} (shape : OrdinalMap p n) (boundary : ¬ Function.Surjective shape.value) :
    ∃ m, m < n ∧ ∃ first : OrdinalMap p m, ∃ next : OrdinalMap m n, first.comp next = shape := by
  let factored := factor shape
  have proper : factored.length < n := by
    have le := length_le factored.inclusion factored.inclusion_injective
    apply Nat.lt_of_le_of_ne le
    intro equal
    have onto := surjective_of_same_length factored.inclusion factored.inclusion_injective equal
    apply boundary
    exact factored.factors ▸ onto.comp factored.image_onto
  exact ⟨factored.length, proper, factored.image, factored.inclusion, factored.factors⟩

/-- The actual representable simplex, with the full ordinal maps. -/
def representable (n : Nat) : Simplicial.{u} where
  grade p := ULift.{u} (OrdinalMap p n)
  restrict a x := ⟨a.comp x.down⟩
  ident _ := rfl
  comp _ _ _ := rfl

private theorem boundary_precompose {p q n : Nat} (a : OrdinalMap q p) (b : OrdinalMap p n)
    (old : ¬ Function.Surjective b.value) : ¬ Function.Surjective (a.comp b).value := by
  intro onto
  apply old
  intro i
  obtain ⟨j, reads⟩ := onto i
  exact ⟨a.value j, reads⟩

/-- The boundary subobject consists exactly of proper-image ordinal maps. -/
def boundary (n : Nat) : Simplicial.{u} where
  grade p := {x : (representable.{u} n).grade p // ¬ Function.Surjective x.down.value}
  restrict a x := ⟨(representable n).restrict a x.val, boundary_precompose a x.val.down x.property⟩
  ident _ := rfl
  comp _ _ _ := rfl

def boundaryInclusion (n : Nat) : Simplicial.Map (boundary.{u} n) (representable n) where
  apply x := x.val
  natural _ _ := rfl

/-- The external product retains independent outer and inner ordinal
    restrictions. Both are actual strict simplicial substitutions. -/
def external (outer inner : Simplicial.{u}) : Bisimplicial.{u} where
  row p := {
    grade q := outer.grade p × inner.grade q
    restrict a value := (value.1, inner.restrict a value.2)
    ident value := Prod.ext rfl (inner.ident value.2)
    comp a b value := Prod.ext rfl (inner.comp a b value.2) }
  restrict a := ⟨fun value => (outer.restrict a value.1, value.2), fun _ _ => rfl⟩
  ident _ := Simplicial.Map.ext fun value => Prod.ext (outer.ident value.1) rfl
  comp a b := Simplicial.Map.ext fun value => Prod.ext (outer.comp a b value.1) rfl

def externalMap {A B C D : Simplicial.{u}} (outer : Simplicial.Map A B) (inner : Simplicial.Map C D) :
    Bisimplicial.Map (external A C) (external B D) where
  row _ := ⟨fun value => (outer.apply value.1, inner.apply value.2), fun a value => Prod.ext rfl (inner.natural a value.2)⟩
  natural a := Simplicial.Map.ext fun value => Prod.ext (outer.natural a value.1) rfl

variable (X : Bisimplicial.{u}) (n : Nat)

/-- A cell lies in the outer skeleton below n when it is generated by
    an outer simplex of smaller dimension, with its entire inner degree kept. -/
def earlier {p q : Nat} (value : (X.row p).grade q) : Prop :=
  ∃ m, m < n ∧ ∃ a : OrdinalMap p m, ∃ original : (X.row m).grade q, (X.restrict a).apply original = value

theorem earlier_inner {p q q' : Nat} (shape : OrdinalMap q' q) (value : (X.row p).grade q)
    (old : earlier X n value) : earlier X n ((X.row p).restrict shape value) := by
  obtain ⟨m, bound, route, before, same⟩ := old
  exact ⟨m, bound, route, (X.row m).restrict shape before, ((X.restrict route).natural shape before).trans
    (congrArg ((X.row p).restrict shape) same)⟩

theorem earlier_outer {p p' q : Nat} (shape : OrdinalMap p' p) (value : (X.row p).grade q)
    (old : earlier X n value) : earlier X n ((X.restrict shape).apply value) := by
  obtain ⟨m, bound, route, before, same⟩ := old
  exact ⟨m, bound, shape.comp route, before,
    (congrArg (fun map : Simplicial.Map (X.row m) (X.row p') => map.apply before) (X.comp shape route)).symm.trans
      (congrArg (X.restrict shape).apply same)⟩

def skeleton : Bisimplicial.{u} where
  row p := {
    grade q := {value : (X.row p).grade q // earlier X n value}
    restrict a value := ⟨(X.row p).restrict a value.val, earlier_inner X n a value.val value.property⟩
    ident value := Subtype.ext ((X.row p).ident value.val)
    comp a b value := Subtype.ext ((X.row p).comp a b value.val) }
  restrict a := ⟨fun value => ⟨(X.restrict a).apply value.val, earlier_outer X n a value.val value.property⟩,
    fun shape value => Subtype.ext ((X.restrict a).natural shape value.val)⟩
  ident p := Simplicial.Map.ext fun value => Subtype.ext (congrArg (fun map : Simplicial.Map (X.row p) (X.row p) => map.apply value.val) (X.ident p))
  comp {l _m k} a b := Simplicial.Map.ext fun value => Subtype.ext
    (congrArg (fun map : Simplicial.Map (X.row k) (X.row l) => map.apply value.val) (X.comp a b))

def skeletonInclusion : Bisimplicial.Map (skeleton X n) X where
  row _ := ⟨Subtype.val, fun _ _ => rfl⟩
  natural _ := Simplicial.Map.ext fun _ => rfl

theorem earlier_mono {m : Nat} (less : m ≤ n) {p q : Nat} {value : (X.row p).grade q} :
    earlier X m value → earlier X n value := by
  rintro ⟨rank, bound, tail, cell, same⟩
  exact ⟨rank, Nat.lt_of_lt_of_le bound less, tail, cell, same⟩

def skeletonStep : Bisimplicial.Map (skeleton X n) (skeleton X (n+1)) where
  row _ := ⟨fun value => ⟨value.val, earlier_mono X (n+1) (Nat.le_succ n) value.property⟩, fun _ _ => rfl⟩
  natural _ := Simplicial.Map.ext fun _ => rfl

abbrev cells := external (representable.{u} n) (X.row n)

/-- Read a proposed n-dimensional cell along an actual outer simplex. -/
def readCell {p q : Nat} (point : ((cells X n).row p).grade q) : (X.row p).grade q :=
  (X.restrict point.1.down).apply point.2

theorem read_inside {p q : Nat} (point : ((cells X n).row p).grade q) : earlier X (n+1) (readCell X n point) :=
  ⟨n, Nat.lt_succ_self n, point.1.down, point.2, rfl⟩

/-- The n-simplex evaluation is an actual map into the next skeleton. -/
def cellValue : Bisimplicial.Map (cells X n) (skeleton X (n+1)) where
  row _ := ⟨fun point => ⟨readCell X n point, read_inside X n point⟩,
    fun shape value => Subtype.ext ((X.restrict value.1.down).natural shape value.2)⟩
  natural {p _m} shape := Simplicial.Map.ext fun value => Subtype.ext
    (congrArg (fun map : Simplicial.Map (X.row n) (X.row p) => map.apply value.2) (X.comp shape value.1.down)).symm

theorem read_boundary {p q : Nat} (point : ((cells X n).row p).grade q)
    (boundary : ¬ Function.Surjective point.1.down.value) : earlier X n (readCell X n point) := by
  obtain ⟨m, proper, left, right, same⟩ := factors_smaller point.1.down boundary
  exact ⟨m, proper, left, (X.restrict right).apply point.2,
    (congrArg (fun map : Simplicial.Map (X.row n) (X.row p) => map.apply point.2) (X.comp left right)).trans
      (congrArg (fun shape => (X.restrict shape).apply point.2) same)⟩

/-- The attaching domain is the union of the external boundary and the
    outer latching subsimplicial set in the cell's inner coordinates. -/
def attaches {p q : Nat} (point : ((cells X n).row p).grade q) : Prop :=
  ¬ Function.Surjective point.1.down.value ∨ earlier X n point.2

/-- Exact pullback of the old skeleton along the cell map. A
    surjective parameter map has a monotone section, so cannot hide
    an old cell's latching condition. -/
theorem preimage_earlier {p q : Nat} (point : ((cells X n).row p).grade q) :
    earlier X n (readCell X n point) ↔ attaches X n point := by
  constructor
  · intro old
    by_cases onto : Function.Surjective point.1.down.value
    · let sectionValue := chooseSection point.1.down onto
      have reads : (X.restrict sectionValue).apply (readCell X n point) = point.2 := by
        have composed := (X.comp sectionValue point.1.down).trans
          ((congrArg (fun shape => X.restrict shape) (chooseSection_comp point.1.down onto)).trans (X.ident n))
        exact congrArg (fun map : Simplicial.Map (X.row n) (X.row n) => map.apply point.2) composed
      exact .inr (reads ▸ earlier_outer X n sectionValue (readCell X n point) old)
    · exact .inl onto
  · rintro (boundary | latching)
    · exact read_boundary X n point boundary
    · exact earlier_outer X n point.1.down point.2 latching

def attachingDomain : Bisimplicial.{u} where
  row p := {
    grade q := {value : ((cells X n).row p).grade q // attaches X n value}
    restrict shape value := ⟨((cells X n).row p).restrict shape value.val, value.property.imp id (earlier_inner X n shape _)⟩
    ident value := Subtype.ext (((cells X n).row p).ident value.val)
    comp a b value := Subtype.ext (((cells X n).row p).comp a b value.val) }
  restrict a := ⟨fun value => ⟨((cells X n).restrict a).apply value.val,
    value.property.imp (boundary_precompose a value.val.1.down) id⟩,
    fun shape value => Subtype.ext (((cells X n).restrict a).natural shape value.val)⟩
  ident _ := Simplicial.Map.ext fun _ => rfl
  comp _ _ := Simplicial.Map.ext fun _ => rfl

def attachingInclusion : Bisimplicial.Map (attachingDomain X n) (cells X n) where
  row _ := ⟨Subtype.val, fun _ _ => rfl⟩
  natural _ := Simplicial.Map.ext fun _ => rfl

def attachToEarlier : Bisimplicial.Map (attachingDomain X n) (skeleton X n) where
  row _ := ⟨fun point => ⟨readCell X n point.val, (preimage_earlier X n point.val).mpr point.property⟩,
    fun shape value => Subtype.ext ((X.restrict value.val.1.down).natural shape value.val.2)⟩
  natural {p _m} shape := Simplicial.Map.ext fun value => Subtype.ext
    (congrArg (fun map : Simplicial.Map (X.row n) (X.row p) => map.apply value.val.2) (X.comp shape value.val.1.down)).symm

theorem attaching_square {p q : Nat} (point : ((attachingDomain X n).row p).grade q) :
    ((skeletonStep X n).row p).apply (((attachToEarlier X n).row p).apply point) =
      ((cellValue X n).row p).apply (((attachingInclusion X n).row p).apply point) := rfl

private theorem becomes_nondegenerate {q : Nat} (value : (X.row n).grade q) (newValue : ¬ earlier X n value) :
    SignatureSimplicialNondegenerate.Nondegenerate (X.col q) value := by
  rintro ⟨m, smaller, route, _onto, earlierValue, reads⟩
  exact newValue ⟨m, smaller, route, earlierValue, reads⟩

private theorem forms_route_heq {Z : Simplicial.{u}} {p : Nat} {value : Z.grade p}
    {one two : SignatureSimplicialNondegenerate.Form Z value} (same : one = two) : HEq one.projection two.projection :=
  same ▸ HEq.rfl

private theorem forms_value_heq {Z : Simplicial.{u}} {p : Nat} {value : Z.grade p}
    {one two : SignatureSimplicialNondegenerate.Form Z value} (same : one = two) : HEq one.simplex two.simplex :=
  same ▸ HEq.rfl

/-- The only identifications among top-dimensional proposed cells
    away from the attaching domain are the literal equalities. -/
theorem read_new_injective {p q : Nat} (first next : ((cells X n).row p).grade q)
    (outside : ¬ earlier X n (readCell X n first)) (same : readCell X n first = readCell X n next) :
    first = next := by
  have firstIsNew := fun included => outside ((preimage_earlier X n first).mpr included)
  have nextIsNew := fun included => outside (same.symm ▸ (preimage_earlier X n next).mpr included)
  let a : SignatureSimplicialNondegenerate.Form (X.col q) (readCell X n first) :=
    ⟨n, first.2, becomes_nondegenerate X n first.2 (fun old => firstIsNew (.inr old)), first.1.down,
      Classical.byContradiction (fun notOnto => firstIsNew (.inl notOnto)), rfl⟩
  let b : SignatureSimplicialNondegenerate.Form (X.col q) (readCell X n first) :=
    ⟨n, next.2, becomes_nondegenerate X n next.2 (fun old => nextIsNew (.inr old)), next.1.down,
      Classical.byContradiction (fun notOnto => nextIsNew (.inl notOnto)), same.symm⟩
  have equals := SignatureSimplicialNondegenerate.Form.unique a b
  exact Prod.ext (congrArg (fun shape : OrdinalMap p n => ULift.up shape) (eq_of_heq (forms_route_heq equals)))
    (eq_of_heq (forms_value_heq equals))

private theorem top_cell {p q : Nat} (point : ((skeleton X (n+1)).row p).grade q)
    (outside : ¬ earlier X n point.val) : ∃ cell : ((cells X n).row p).grade q, readCell X n cell = point.val := by
  obtain ⟨m, smaller, route, value, reads⟩ := point.property
  have bound : m ≤ n := Nat.le_of_lt_succ smaller
  have top : m = n := Nat.le_antisymm bound (Nat.le_of_not_gt fun ne => outside ⟨m, ne, route, value, reads⟩)
  subst m
  exact ⟨(⟨route⟩, value), reads⟩

/-- A higher skeleton point is read from the old skeleton or an
    actual dimension-n generating cell. -/
theorem covered_by_cells {p q : Nat} (point : ((skeleton X (n+1)).row p).grade q) :
    (∃ old, ((skeletonStep X n).row p).apply (n := q) old = point) ∨
      ∃ cell, ((cellValue X n).row p).apply (n := q) cell = point := by
  by_cases old : earlier X n point.val
  · exact .inl ⟨⟨point.val, old⟩, Subtype.ext rfl⟩
  · obtain ⟨cell, reads⟩ := top_cell X n point old
    exact .inr ⟨cell, Subtype.ext reads⟩

section Glue

variable {Y : Bisimplicial.{u}} (old : Bisimplicial.Map (skeleton X n) Y)
  (new : Bisimplicial.Map (cells X n) Y)

/-- Agreement on both the boundary and the latching portion, in every
    pair of simplex degrees. -/
def Compatible : Prop := ∀ {p q : Nat} (point : ((attachingDomain X n).row p).grade q),
    (old.row p).apply (((attachToEarlier X n).row p).apply point) =
      (new.row p).apply (((attachingInclusion X n).row p).apply point)

private def glueValue {p q : Nat} (point : ((skeleton X (n+1)).row p).grade q) : (Y.row p).grade q := by
  classical
  exact if inside : earlier X n point.val then (old.row p).apply ⟨point.val, inside⟩
    else (new.row p).apply (Classical.choose (top_cell X n point inside))

private theorem glue_old {p q : Nat} (point : ((skeleton X n).row p).grade q) :
    glueValue X n old new (((skeletonStep X n).row p).apply point) = (old.row p).apply point := by
  unfold glueValue
  split
  · rfl
  · rename_i outside
    exact (outside point.property).elim

variable (agrees : Compatible X n old new)

include agrees in
private theorem glue_cell {p q : Nat} (point : ((cells X n).row p).grade q) :
    glueValue X n old new (((cellValue X n).row p).apply point) = (new.row p).apply point := by
  unfold glueValue
  split
  · rename_i inside
    exact agrees ⟨point, (preimage_earlier X n point).mp inside⟩
  · rename_i outside
    let named := Classical.choose (top_cell X n (((cellValue X n).row p).apply point) outside)
    have reads : readCell X n named = readCell X n point := Classical.choose_spec (top_cell X n _ outside)
    exact congrArg (new.row p).apply (read_new_injective X n named point (reads.symm ▸ outside) reads)

/-- This is the strict, bisimplicially natural map induced by the exact
    outer skeletal attachment. No weak equivalence principle is used. -/
def glue : Bisimplicial.Map (skeleton X (n+1)) Y where
  row p := ⟨glueValue X n old new, by
    intro q q' shape point
    rcases covered_by_cells X n point with ⟨oldPoint, same⟩ | ⟨newPoint, same⟩
    · subst point
      exact (congrArg (glueValue X n old new) (((skeletonStep X n).row p).natural shape oldPoint).symm).trans
        ((glue_old X n old new ((skeleton X n).row p |>.restrict shape oldPoint)).trans
          (((old.row p).natural shape oldPoint).trans
            (congrArg ((Y.row p).restrict shape) (glue_old X n old new oldPoint).symm)))
    · subst point
      exact (congrArg (glueValue X n old new) (((cellValue X n).row p).natural shape newPoint).symm).trans
        ((glue_cell X n old new agrees ((cells X n).row p |>.restrict shape newPoint)).trans
          (((new.row p).natural shape newPoint).trans
            (congrArg ((Y.row p).restrict shape) (glue_cell X n old new agrees newPoint).symm)))⟩
  natural {p p'} shape := Simplicial.Map.ext fun {q} point => by
    rcases covered_by_cells X n point with ⟨oldPoint, same⟩ | ⟨newPoint, same⟩
    · subst point
      have inclusions := congrArg (fun map : Simplicial.Map ((skeleton X n).row p') ((skeleton X (n+1)).row p) =>
        map.apply oldPoint) ((skeletonStep X n).natural shape)
      have observed := congrArg (fun map : Simplicial.Map ((skeleton X n).row p') (Y.row p) =>
        map.apply oldPoint) (old.natural shape)
      exact (congrArg (glueValue X n old new) inclusions.symm).trans
        ((glue_old X n old new (((skeleton X n).restrict shape).apply oldPoint)).trans
          (observed.trans (congrArg (Y.restrict shape).apply (glue_old X n old new oldPoint).symm)))
    · subst point
      have inclusions := congrArg (fun map : Simplicial.Map ((cells X n).row p') ((skeleton X (n+1)).row p) =>
        map.apply newPoint) ((cellValue X n).natural shape)
      have observed := congrArg (fun map : Simplicial.Map ((cells X n).row p') (Y.row p) =>
        map.apply newPoint) (new.natural shape)
      exact (congrArg (glueValue X n old new) inclusions.symm).trans
        ((glue_cell X n old new agrees (((cells X n).restrict shape).apply newPoint)).trans
          (observed.trans (congrArg (Y.restrict shape).apply (glue_cell X n old new agrees newPoint).symm)))

theorem glue_reads_old {p q : Nat} (point : ((skeleton X n).row p).grade q) :
    ((glue X n old new agrees).row p).apply (((skeletonStep X n).row p).apply point) = (old.row p).apply point :=
  glue_old X n old new point

theorem glue_reads_cell {p q : Nat} (point : ((cells X n).row p).grade q) :
    ((glue X n old new agrees).row p).apply (((cellValue X n).row p).apply point) = (new.row p).apply point :=
  glue_cell X n old new agrees point

/-- Uniqueness on every generalized cube proves the strict bisimplicial
    pushout universal property. -/
theorem glue_unique (other : Bisimplicial.Map (skeleton X (n+1)) Y)
    (earlier : ∀ {p q : Nat} (point : ((skeleton X n).row p).grade q),
      (other.row p).apply (((skeletonStep X n).row p).apply point) = (old.row p).apply point)
    (cell : ∀ {p q : Nat} (point : ((cells X n).row p).grade q),
      (other.row p).apply (((cellValue X n).row p).apply point) = (new.row p).apply point) :
    other = glue X n old new agrees := by
  cases other with
  | mk rows _ =>
    have same : rows = (glue X n old new agrees).row := by
      funext p
      apply Simplicial.Map.ext
      intro q point
      rcases covered_by_cells X n point with ⟨oldPoint, reads⟩ | ⟨newPoint, reads⟩
      · subst point
        exact (earlier oldPoint).trans (glue_reads_old X n old new agrees oldPoint).symm
      · subst point
        exact (cell newPoint).trans (glue_reads_cell X n old new agrees newPoint).symm
    cases same
    rfl

end Glue

end
end NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment
