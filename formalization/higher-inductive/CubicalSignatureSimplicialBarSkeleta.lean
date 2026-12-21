import CubicalSignatureSimplicialRepresentableBar
import CubicalSignatureSimplicialNondegenerate
import CubicalSignatureSimplicialBoundaryProduct

namespace NatCubical.Glue.Sections.SignatureSimplicialBarSkeleta

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialDiagramMapping (Diagram tensor transformation_ext)
open SignatureSimplicialRepresentableBar (Simplex diagram space restrict toLast)
open SignatureSimplicialNondegenerate (Nondegenerate dimension)
open SignatureSimplicialOrdinals

universe u
noncomputable section

variable {D C : SortCategory.{u,u}} (P : Functor D C)

private abbrev delta := SignatureBisimplicialSkeletalAttachment.representable.{u}
private abbrev boundary := SignatureBisimplicialSkeletalAttachment.boundary.{u}
private abbrev homDiagram := SignatureSimplicialRepresentableBar.representable (C := C)

/-- The strict subdiagram with its indexing chains belonging to the
    specified simplicial subobject. -/
def restrictTo (A : Subobject (Simplicial.nerve D)) : Diagram.{u,u} C where
  obj Y := (⟨fun x => A.holds x.1, fun a x old => A.restrict a x.1 old⟩ : Subobject (space P Y)).domain
  map f := ⟨fun x => ⟨((diagram P).map f).apply x.val, x.property⟩,
    fun a x => Subtype.ext (((diagram P).map f).natural a x.val)⟩
  map_id Y := Simplicial.Map.ext fun x => Subtype.ext
    (congrArg (fun m : Simplicial.Map (space P Y) (space P Y) => m.apply x.val) ((diagram P).map_id Y))
  map_comp f g := Simplicial.Map.ext fun x => Subtype.ext
    (congrArg (fun m => m.apply x.val) ((diagram P).map_comp f g))

def skeletonPredicate (D : SortCategory.{u,u}) (n : Nat) : Subobject (Simplicial.nerve D) where
  holds x := dimension (Simplicial.nerve D) x < n
  restrict a x fits := Nat.lt_of_le_of_lt (SignatureSimplicialNondegenerate.dimension_restrict_le a x) fits

abbrev stage (n : Nat) := restrictTo P (skeletonPredicate D n)

def intoBar (n : Nat) : Transformation (stage P n) (diagram P) := ⟨fun _ => ⟨Subtype.val, fun _ _ => rfl⟩, fun _ => rfl⟩

def stageInclusion {m n : Nat} (le : m ≤ n) : Transformation (stage P m) (stage P n) :=
  ⟨fun _ => ⟨fun x => ⟨x.val, Nat.lt_of_lt_of_le x.property le⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private theorem injective_self_surjective {n : Nat} (a : Nerve.OrdinalMap n n)
    (monic : Function.Injective a.value) : Function.Surjective a.value := by
  have reads (i : Fin (n+1)) : a.value i = i := by
    have lower := SignatureSimplicialOrdinals.index_le a monic i
    have bound : ∀ k : Nat, ∀ i : Fin (n+1), a.value i ≥ i → n - i.val = k → (a.value i).val ≤ i.val := by
      intro k
      induction k with
      | zero =>
        intro i _ h
        have h1 := (a.value i).isLt
        have h2 := i.isLt
        omega
      | succ k ih =>
        intro i hi steps
        let j : Fin (n+1) := ⟨i.val+1, by have le := i.isLt; omega⟩
        have h : (a.value i).val < (a.value j).val :=
          SignatureSimplicialOrdinals.strict_of_injective a monic (i := i) (j := j) (by change i.val < i.val+1; omega)
        have read := ih j (SignatureSimplicialOrdinals.index_le a monic j) (by change n - (i.val + 1) = k; omega)
        change (a.value j).val ≤ i.val + 1 at read
        omega
    exact Fin.ext (Nat.le_antisymm (bound _ i lower rfl) lower)
  exact fun i => ⟨i, reads i⟩

private theorem inclusion_shorter {m n : Nat} (a : Nerve.OrdinalMap m n)
    (inj : Function.Injective a.value) (notOnto : ¬ Function.Surjective a.value) : m < n := by
  have le := SignatureSimplicialOrdinals.length_le a inj
  apply Nat.lt_of_le_of_ne le
  intro same
  subst m
  exact notOnto (injective_self_surjective a inj)

theorem proper_dimension {S : Simplicial.{u}} {m n : Nat} (a : Nerve.OrdinalMap m n) (x : S.grade n)
    (proper : ¬ Function.Surjective a.value) : dimension S (S.restrict a x) < n := by
  let shape := SignatureSimplicialOrdinals.factor a
  have miss : ¬ Function.Surjective shape.inclusion.value := fun onto =>
    proper (congrArg Nerve.OrdinalMap.value shape.factors ▸ (onto.comp shape.image_onto))
  have small : dimension S (S.restrict a x) ≤ shape.length := by
    have value : S.restrict shape.image (S.restrict shape.inclusion x) = S.restrict a x :=
      (S.comp shape.image shape.inclusion x).trans (congrArg (fun t => S.restrict t x) shape.factors)
    exact value ▸ SignatureSimplicialNondegenerate.dimension_le_of_restrict shape.image _
  exact Nat.lt_of_le_of_lt small (inclusion_shorter shape.inclusion shape.inclusion_injective miss)

theorem boundary_below {m n : Nat} (a : Nerve.OrdinalMap m n) (x : Nerve.Simplex D n)
    (proper : ¬ Function.Surjective a.value) : dimension (Simplicial.nerve D) (Nerve.restrict x a) < n :=
  proper_dimension (S := Simplicial.nerve D) a x proper

section Cell

variable {n : Nat} (chain : Nerve.Simplex D n)

abbrev lastSource := P.obj (chain.obj (Fin.last n))

/-- Draw the actual cell of a chosen indexing chain with its
    represented arrow, on either an interior or a boundary simplex. -/
def cellValue {Y : C.Obj} {q : Nat} (f : C.Hom (lastSource P chain) Y) (a : Nerve.OrdinalMap q n) :
    Simplex P Y q := restrict P a ⟨chain, f⟩

/-- A generator of the next skeleton is a copy of its last
    representable tensored with its actual indexing simplex. -/
def cell : Transformation (tensor (homDiagram (lastSource P chain)) (delta n)) (stage P (n+1)) where
  component Y := ⟨fun x => ⟨cellValue P chain x.1 x.2.down, by
    change dimension (Simplicial.nerve D) (Nerve.restrict chain x.2.down) < n + 1
    exact Nat.lt_succ_of_le (SignatureSimplicialNondegenerate.dimension_le_of_restrict
      (X := Simplicial.nerve D) x.2.down chain)⟩,
    fun a x => Subtype.ext (((space P Y).comp a x.2.down ⟨chain, x.1⟩).symm)⟩
  natural f := Simplicial.Map.ext fun x => Subtype.ext (((SignatureSimplicialRepresentableBar.post P f).natural
    x.2.down ⟨chain, x.1⟩).symm)

/-- The literal boundary piece lands in the previous skeleton. -/
def attach : Transformation (tensor (homDiagram (lastSource P chain)) (boundary n)) (stage P n) where
  component Y := ⟨fun x => ⟨cellValue P chain x.1 x.2.val.down, boundary_below x.2.val.down chain x.2.property⟩,
    fun a x => Subtype.ext (((space P Y).comp a x.2.val.down ⟨chain, x.1⟩).symm)⟩
  natural f := Simplicial.Map.ext fun x => Subtype.ext (((SignatureSimplicialRepresentableBar.post P f).natural
    x.2.val.down ⟨chain, x.1⟩).symm)

end Cell

section Presentations

variable {Y : C.Obj} {m n : Nat} (x : Simplex P Y m)

/-- An exact presentation by a nondegenerate indexing cell includes
    the original parameter map and the represented right arrow. -/
structure Presentation (n : Nat) where
  chain : Nerve.Simplex D n
  nondegenerate : Nondegenerate (Simplicial.nerve D) chain
  index : Nerve.OrdinalMap m n
  onto : Function.Surjective index.value
  name : C.Hom (lastSource P chain) Y
  reads : cellValue P chain name index = x

private def form (r : Presentation P x n) : SignatureSimplicialNondegenerate.Form (Simplicial.nerve D) x.1 :=
  ⟨n, r.chain, r.nondegenerate, r.index, r.onto, congrArg Sigma.fst r.reads⟩

theorem presentation_dimension (r : Presentation P x n) : dimension (Simplicial.nerve D) x.1 = n :=
  congrArg (fun f => f.degree) (SignatureSimplicialNondegenerate.Form.unique _ (form P x r))

private theorem last_eq {m n : Nat} (a : Nerve.OrdinalMap m n) (onto : Function.Surjective a.value) :
    a.value (Fin.last m) = Fin.last n := by
  obtain ⟨j, reads⟩ := onto (Fin.last n)
  exact Fin.le_antisymm (Fin.le_last _) (reads ▸ a.mono (Fin.le_last j))

private def ordinalInverse {n : Nat} {i j : Fin (n+1)} (same : i = j) (a : (Nerve.ordinal n).Hom i j) :
    Inverse (E := Nerve.ordinal n) a := by
  cases same
  exact ⟨(Nerve.ordinal n).id i, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private def tailInverse (chain : Nerve.Simplex D n) (a : Nerve.OrdinalMap m n) (onto : Function.Surjective a.value) :
    Inverse (P.map (chain.map (toLast a))) :=
  GuardedCarrierReflection.mapInverse (chain.comp P) (ordinalInverse (last_eq a onto) (toLast a))

private def castRight {left right : Nerve.Simplex D m} (same : left = right) (a : C.Hom (lastSource P right) Y) :
    C.Hom (lastSource P left) Y := same.symm ▸ a

private theorem sigmaReads {left right : Nerve.Simplex D m} (same : left = right)
    {a : C.Hom (lastSource P left) Y} {b : C.Hom (lastSource P right) Y}
    (reads : a = castRight P same b) : ((⟨left, a⟩ : Simplex P Y m) = ⟨right, b⟩) := by
  cases same
  exact congrArg (Sigma.mk left) reads

/-- The unique nondegenerate presentation of the indexing simplex
    promotes to a presentation of the complete cell. Its represented
    arrow is recovered using the last-vertex inverse of the degeneracy. -/
def present (rank : dimension (Simplicial.nerve D) x.1 = n) : Presentation P x n := by
  subst n
  let f := SignatureSimplicialNondegenerate.Form.normalize (X := Simplicial.nerve D) x.1
  let base : Nerve.restrict f.simplex f.projection = x.1 := f.reads
  let tail := tailInverse P f.simplex f.projection f.onto
  let right := C.thenDo tail.inv (castRight P base x.2)
  refine ⟨f.simplex, f.nondegenerate, f.projection, f.onto, right, sigmaReads P base ?_⟩
  exact (C.assoc _ _ _).symm.trans
    ((congrArg (fun a => C.thenDo a (castRight P base x.2)) tail.forward_inv).trans (C.id_then _))

theorem presentation_unique (a b : Presentation P x n) : a = b := by
  have equal := SignatureSimplicialNondegenerate.Form.unique (form P x a) (form P x b)
  have chain : a.chain = b.chain :=
    eq_of_heq (Sigma.mk.inj (congrArg (fun f => (⟨f.degree, f.simplex⟩ : Σ k, Nerve.Simplex D k)) equal)).2
  have index : a.index = b.index :=
    eq_of_heq (Sigma.mk.inj (congrArg (fun f => (⟨f.degree, f.projection⟩ : Σ k, Nerve.OrdinalMap m k)) equal)).2
  cases a with
  | mk a goodA shapeA ontoA left leftReads =>
    cases b with
    | mk b goodB shapeB ontoB right rightReads =>
      change a = b at chain
      change shapeA = shapeB at index
      subst b shapeB
      have names : C.thenDo (P.map (a.map (toLast shapeA))) left = C.thenDo (P.map (a.map (toLast shapeA))) right :=
        eq_of_heq (Sigma.mk.inj (leftReads.trans rightReads.symm)).2
      have same := Inverse.cancel_left (tailInverse P a shapeA ontoA) names
      cases same
      rfl

end Presentations
end
end NatCubical.Glue.Sections.SignatureSimplicialBarSkeleta
