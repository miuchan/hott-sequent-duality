import CubicalSignatureSimplicialWeightSkeleta

namespace NatCubical.Glue.Sections.SignatureSimplicialWeightCellGluing

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (product)
open SignatureSimplicialDiagramMapping (Diagram tensor)
open SignatureSimplicialRepresentableWeight (Weight Simplex restrict space tail)
open SignatureSimplicialNondegenerate (Nondegenerate dimension dimension_restrict_le)
open SignatureSimplicialWeightSkeleta

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (W : Weight C) (H : Diagram.{u,u} C) (K : Simplicial.{u}) (n : Nat)

private abbrev delta := SignatureBisimplicialSkeletalAttachment.representable.{u}

/-- On the old skeleton the map is already given. On each new
    nondegenerate indexing cell it is specified at the represented
    source, with the entire parameter and boundary retained. -/
structure Data where
  old : Transformation (tensor (stage W n) K) H
  fresh : ∀ (q : W.shapes.grade n), Nondegenerate W.shapes q →
    Simplicial.Map (product (delta n) K) (H.obj (lastSource W q))
  boundary : ∀ q active {m} (shape : Nerve.OrdinalMap m n)
    (wall : ¬ Function.Surjective shape.value) (x : K.grade m),
    (fresh q active).apply (ULift.up shape, x) =
      (old.component (lastSource W q)).apply
        (⟨cellValue W q (C.id (lastSource W q)) shape, boundary_below W shape q wall⟩, x)

variable (data : Data W H K n) (Y : C.Obj)

private def freshValue {m : Nat} {x : Simplex W Y m} (p : Presentation W x n) (k : K.grade m) : (H.obj Y).grade m :=
  (H.map p.name).apply ((data.fresh p.chain p.nondegenerate).apply (ULift.up p.index, k))

private def glueValue {m : Nat} (x : ((stage W (n+1)).obj Y).grade m) (k : K.grade m) : (H.obj Y).grade m :=
  if before : dimension W.shapes x.val.1 < n then (data.old.component Y).apply (⟨x.val, before⟩, k)
  else freshValue W H K n data Y (present W x.val (Nat.le_antisymm (Nat.le_of_lt_succ x.property) (Nat.le_of_not_gt before))) k

private theorem onOld {m : Nat} (x : ((stage W (n+1)).obj Y).grade m) (k : K.grade m)
    (before : dimension W.shapes x.val.1 < n) :
    glueValue W H K n data Y x k = (data.old.component Y).apply (⟨x.val, before⟩, k) := by
  unfold glueValue
  rw [dite_eq_left before]

private theorem onPresentation {m : Nat} (x : ((stage W (n+1)).obj Y).grade m) (k : K.grade m)
    (p : Presentation W x.val n) : glueValue W H K n data Y x k = freshValue W H K n data Y p k := by
  have rank := presentation_dimension W x.val p
  have new : ¬ dimension W.shapes x.val.1 < n := by rw [rank]; exact Nat.lt_irrefl _
  unfold glueValue
  rw [dite_eq_right new]
  exact congrArg (fun b => freshValue W H K n data Y b k) (presentation_unique W x.val _ p)

private theorem oldCell {m : Nat} (q : W.shapes.grade n) (active : Nondegenerate W.shapes q)
    (f : C.Hom (lastSource W q) Y) (a : Nerve.OrdinalMap m n) (proper : ¬ Function.Surjective a.value) (k : K.grade m) :
    (data.old.component Y).apply (⟨cellValue W q f a, boundary_below W a q proper⟩, k) =
      (H.map f).apply ((data.fresh q active).apply (ULift.up a, k)) := by
  let seed : ((stage W n).obj (lastSource W q)).grade m :=
    ⟨cellValue W q (C.id (lastSource W q)) a, boundary_below W a q proper⟩
  have name : ((stage W n).map f).apply seed = ⟨cellValue W q f a, boundary_below W a q proper⟩ := by
    apply Subtype.ext
    change (⟨W.shapes.restrict a q, C.thenDo (C.thenDo (tail W a q) (C.id _)) f⟩ : Simplex W Y m) = _
    exact Sigma.ext rfl (heq_of_eq (congrArg (fun h => C.thenDo h f) (C.then_id _)))
  exact (congrArg (fun z => (data.old.component Y).apply (z, k)) name).symm.trans
    ((congrArg (fun e => e.apply (seed, k)) (data.old.natural f)).trans
      (congrArg (H.map f).apply (data.boundary q active a proper k).symm))

/-- The assembled value agrees with each entire actual attached cell,
    including its arbitrary represented right arrow. -/
theorem onCell {m : Nat} (q : W.shapes.grade n) (active : Nondegenerate W.shapes q)
    (f : C.Hom (lastSource W q) Y) (a : Nerve.OrdinalMap m n) (k : K.grade m) :
    glueValue W H K n data Y ((cell W q).component Y |>.apply (f, ULift.up a)) k =
      (H.map f).apply ((data.fresh q active).apply (ULift.up a, k)) := by
  by_cases onto : Function.Surjective a.value
  · exact onPresentation W H K n data Y _ k ⟨q, active, a, onto, f, rfl⟩
  · exact (onOld W H K n data Y _ k (boundary_below W a q onto)).trans (oldCell W H K n data Y q active f a onto k)

private theorem restricts {l m : Nat} (a : Nerve.OrdinalMap l m) (x : ((stage W (n+1)).obj Y).grade m) (k : K.grade m) :
    glueValue W H K n data Y (((stage W (n+1)).obj Y).restrict a x) (K.restrict a k) =
      (H.obj Y).restrict a (glueValue W H K n data Y x k) := by
  by_cases before : dimension W.shapes x.val.1 < n
  · have below := Nat.lt_of_le_of_lt (dimension_restrict_le (X := W.shapes) a x.val.1) before
    exact (onOld W H K n data Y _ _ below).trans
      (((data.old.component Y).natural a (⟨x.val, before⟩, k)).trans
        (congrArg ((H.obj Y).restrict a) (onOld W H K n data Y x k before).symm))
  · let p := present W x.val (Nat.le_antisymm (Nat.le_of_lt_succ x.property) (Nat.le_of_not_gt before))
    have presentCell : x = ((cell W p.chain).component Y).apply (p.name, ULift.up p.index) := Subtype.ext p.reads.symm
    have later := ((cell W p.chain).component Y).natural a (p.name, ULift.up p.index)
    rw [presentCell, ← later]
    exact (onCell W H K n data Y p.chain p.nondegenerate p.name (a.comp p.index) (K.restrict a k)).trans
      ((congrArg (H.map p.name).apply ((data.fresh p.chain p.nondegenerate).natural a (ULift.up p.index, k))).trans
        (((H.map p.name).natural a ((data.fresh p.chain p.nondegenerate).apply (ULift.up p.index, k))).trans
          (congrArg ((H.obj Y).restrict a) (onCell W H K n data Y p.chain p.nondegenerate p.name p.index k).symm)))

/-- Natural maps from the old skeleton and the free represented
    cells glue along their original boundaries. -/
def glue : Transformation (tensor (stage W (n+1)) K) H where
  component Y := ⟨fun x => glueValue W H K n data Y x.1 x.2, fun a x => restricts W H K n data Y a x.1 x.2⟩
  natural {Y Z} f := by
    apply Simplicial.Map.ext
    intro m ⟨x, k⟩
    change glueValue W H K n data Z (((stage W (n+1)).map f).apply x) k =
      (H.map f).apply (glueValue W H K n data Y x k)
    by_cases before : dimension W.shapes x.val.1 < n
    · exact (onOld W H K n data Z _ k before).trans
        ((congrArg (fun g => g.apply (⟨x.val, before⟩, k)) (data.old.natural f)).trans
          (congrArg (H.map f).apply (onOld W H K n data Y x k before).symm))
    · let p := present W x.val (Nat.le_antisymm (Nat.le_of_lt_succ x.property) (Nat.le_of_not_gt before))
      have reads : x = ((cell W p.chain).component Y).apply (p.name, ULift.up p.index) := Subtype.ext p.reads.symm
      have across := congrArg (fun map => map.apply (p.name, ULift.up p.index)) ((cell W p.chain).natural f)
      change ((cell W p.chain).component Z).apply (C.thenDo p.name f, ULift.up p.index) =
        ((stage W (n+1)).map f).apply (((cell W p.chain).component Y).apply (p.name, ULift.up p.index)) at across
      rw [reads, ← across]
      exact (onCell W H K n data Z p.chain p.nondegenerate (C.thenDo p.name f) p.index k).trans
        ((congrArg (fun g => g.apply ((data.fresh p.chain p.nondegenerate).apply (ULift.up p.index, k)))
          (H.map_comp p.name f)).trans
          (congrArg (H.map f).apply (onCell W H K n data Y p.chain p.nondegenerate p.name p.index k).symm))

theorem glue_reads_old {m : Nat} (x : ((stage W n).obj Y).grade m) (k : K.grade m) :
    ((glue W H K n data).component Y).apply (⟨x.val, Nat.lt_succ_of_lt x.property⟩, k) =
      (data.old.component Y).apply (x, k) :=
  onOld W H K n data Y ⟨x.val, Nat.lt_succ_of_lt x.property⟩ k x.property

end
end NatCubical.Glue.Sections.SignatureSimplicialWeightCellGluing
