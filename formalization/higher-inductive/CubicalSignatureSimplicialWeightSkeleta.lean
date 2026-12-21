import CubicalSignatureSimplicialRepresentableWeight
import CubicalSignatureSimplicialBarSkeleta

namespace NatCubical.Glue.Sections.SignatureSimplicialWeightSkeleta

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialDiagramMapping (Diagram tensor)
open SignatureSimplicialRepresentableWeight (Weight source Simplex diagram space restrict tail tailInverse)
open SignatureSimplicialNondegenerate (Nondegenerate dimension)
open SignatureSimplicialBarSkeleta (proper_dimension skeletonPredicate)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (W : Weight C)

/-- Restrict the indexing simplices while retaining their full
    represented arrows. -/
def restrictTo (A : Subobject W.shapes) : Diagram.{u,u} C where
  obj Y := (⟨fun x => A.holds x.1, fun a x old => A.restrict a x.1 old⟩ : Subobject (space W Y)).domain
  map f := ⟨fun x => ⟨((diagram W).map f).apply x.val, x.property⟩,
    fun a x => Subtype.ext (((diagram W).map f).natural a x.val)⟩
  map_id Y := Simplicial.Map.ext fun x => Subtype.ext
    (congrArg (fun m : Simplicial.Map (space W Y) (space W Y) => m.apply x.val) ((diagram W).map_id Y))
  map_comp f g := Simplicial.Map.ext fun x => Subtype.ext
    (congrArg (fun m => m.apply x.val) ((diagram W).map_comp f g))

def skeleton (n : Nat) : Subobject W.shapes where
  holds x := dimension W.shapes x < n
  restrict a x fits := Nat.lt_of_le_of_lt (SignatureSimplicialNondegenerate.dimension_restrict_le a x) fits

abbrev stage (n : Nat) := restrictTo W (skeleton W n)

/-- Include a shape subobject with every original represented arrow. -/
def intoSubobject (A : Subobject W.shapes) : Transformation (restrictTo W A) (diagram W) :=
  ⟨fun _ => ⟨Subtype.val, fun _ _ => rfl⟩, fun _ => rfl⟩

def intoWeight (n : Nat) : Transformation (stage W n) (diagram W) := intoSubobject W (skeleton W n)

def subobjectInclusion {A B : Subobject W.shapes} (le : ∀ {n} (x : W.shapes.grade n), A.holds x → B.holds x) :
    Transformation (restrictTo W A) (restrictTo W B) :=
  ⟨fun _ => ⟨fun x => ⟨x.val, le x.val.1 x.property⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

def stageInclusion {m n : Nat} (le : m ≤ n) : Transformation (stage W m) (stage W n) :=
  ⟨fun _ => ⟨fun x => ⟨x.val, Nat.lt_of_lt_of_le x.property le⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

theorem boundary_below {m n : Nat} (a : Nerve.OrdinalMap m n) (x : W.shapes.grade n)
    (proper : ¬ Function.Surjective a.value) : dimension W.shapes (W.shapes.restrict a x) < n :=
  proper_dimension a x proper

private abbrev delta := SignatureBisimplicialSkeletalAttachment.representable.{u}
private abbrev boundary := SignatureBisimplicialSkeletalAttachment.boundary.{u}
private abbrev homDiagram := SignatureSimplicialRepresentableBar.representable (C := C)

section Cell

variable {n : Nat} (chain : W.shapes.grade n)

abbrev lastSource := source W chain

/-- A simplex in a weighted cell retains its actual represented
    source change to the generating shape. -/
def cellValue {Y : C.Obj} {q : Nat} (f : C.Hom (lastSource W chain) Y) (a : Nerve.OrdinalMap q n) :
    Simplex W Y q := restrict W a ⟨chain, f⟩

def cell : Transformation (tensor (homDiagram (lastSource W chain)) (delta n)) (stage W (n+1)) where
  component Y := ⟨fun x => ⟨cellValue W chain x.1 x.2.down, by
    change dimension W.shapes (W.shapes.restrict x.2.down chain) < n + 1
    exact Nat.lt_succ_of_le (SignatureSimplicialNondegenerate.dimension_le_of_restrict x.2.down chain)⟩,
    fun a x => Subtype.ext (((space W Y).comp a x.2.down ⟨chain, x.1⟩).symm)⟩
  natural f := Simplicial.Map.ext fun x => Subtype.ext (((SignatureSimplicialRepresentableWeight.post W f).natural
    x.2.down ⟨chain, x.1⟩).symm)

def attach : Transformation (tensor (homDiagram (lastSource W chain)) (boundary n)) (stage W n) where
  component Y := ⟨fun x => ⟨cellValue W chain x.1 x.2.val.down, boundary_below W x.2.val.down chain x.2.property⟩,
    fun a x => Subtype.ext (((space W Y).comp a x.2.val.down ⟨chain, x.1⟩).symm)⟩
  natural f := Simplicial.Map.ext fun x => Subtype.ext (((SignatureSimplicialRepresentableWeight.post W f).natural
    x.2.val.down ⟨chain, x.1⟩).symm)

end Cell

section Presentations

variable {Y : C.Obj} {m n : Nat} (x : Simplex W Y m)

/-- An exact presentation of a weighted simplex records its
    nondegenerate generator and its represented right arrow. -/
structure Presentation (n : Nat) where
  chain : W.shapes.grade n
  nondegenerate : Nondegenerate W.shapes chain
  index : Nerve.OrdinalMap m n
  onto : Function.Surjective index.value
  name : C.Hom (lastSource W chain) Y
  reads : cellValue W chain name index = x

private def form (r : Presentation W x n) : SignatureSimplicialNondegenerate.Form W.shapes x.1 :=
  ⟨n, r.chain, r.nondegenerate, r.index, r.onto, congrArg Sigma.fst r.reads⟩

theorem presentation_dimension (r : Presentation W x n) : dimension W.shapes x.1 = n :=
  congrArg (fun f => f.degree) (SignatureSimplicialNondegenerate.Form.unique _ (form W x r))

private def castRight {left right : W.shapes.grade m} (same : left = right) (a : C.Hom (lastSource W right) Y) :
    C.Hom (lastSource W left) Y := same.symm ▸ a

private theorem sigmaReads {left right : W.shapes.grade m} (same : left = right)
    {a : C.Hom (lastSource W left) Y} {b : C.Hom (lastSource W right) Y}
    (reads : a = castRight W same b) : ((⟨left, a⟩ : Simplex W Y m) = ⟨right, b⟩) := by
  cases same
  exact congrArg (Sigma.mk left) reads

/-- Lift the normal form of the indexing simplex through its actual
    invertible represented degeneracy. -/
def present (rank : dimension W.shapes x.1 = n) : Presentation W x n := by
  subst n
  let f := SignatureSimplicialNondegenerate.Form.normalize (X := W.shapes) x.1
  let base : W.shapes.restrict f.projection f.simplex = x.1 := f.reads
  let inverse := tailInverse W f.projection f.simplex f.onto
  let right := C.thenDo inverse.inv (castRight W base x.2)
  refine ⟨f.simplex, f.nondegenerate, f.projection, f.onto, right, sigmaReads W base ?_⟩
  exact (C.assoc _ _ _).symm.trans
    ((congrArg (fun a => C.thenDo a (castRight W base x.2)) inverse.forward_inv).trans (C.id_then _))

theorem presentation_unique (a b : Presentation W x n) : a = b := by
  have equal := SignatureSimplicialNondegenerate.Form.unique (form W x a) (form W x b)
  have chain : a.chain = b.chain :=
    eq_of_heq (Sigma.mk.inj (congrArg (fun f => (⟨f.degree, f.simplex⟩ : Σ k, W.shapes.grade k)) equal)).2
  have index : a.index = b.index :=
    eq_of_heq (Sigma.mk.inj (congrArg (fun f => (⟨f.degree, f.projection⟩ : Σ k, Nerve.OrdinalMap m k)) equal)).2
  cases a with
  | mk a goodA shapeA ontoA left leftReads =>
    cases b with
    | mk b goodB shapeB ontoB right rightReads =>
      change a = b at chain
      change shapeA = shapeB at index
      subst b shapeB
      have names : C.thenDo (tail W shapeA a) left = C.thenDo (tail W shapeA a) right :=
        eq_of_heq (Sigma.mk.inj (leftReads.trans rightReads.symm)).2
      cases Inverse.cancel_left (tailInverse W shapeA a ontoA) names
      rfl

end Presentations
end
end NatCubical.Glue.Sections.SignatureSimplicialWeightSkeleta
