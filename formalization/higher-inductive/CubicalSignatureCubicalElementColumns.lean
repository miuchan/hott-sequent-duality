import CubicalSignatureCubicalElements
import CubicalSignatureMixedRealization

namespace NatCubical.Glue.Sections.SignatureCubicalElementColumns

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial Bisimplicial Realization)
open SignatureMixedRealization (Mixed)
open SignatureCubicalElements (Substitution)

universe u

/-- The original cube substitutions, oriented as restrictions. -/
def cubes : SortCategory.{0,0} where
  Obj := Nat
  Hom := Substitution
  id := Substitution.id
  thenDo := Substitution.thenDo
  id_then := Substitution.id_then
  then_id := Substitution.then_id
  assoc := Substitution.assoc

def firstVertex (length : Nat) : (Nerve.ordinal length).Obj :=
  ⟨0, Nat.zero_lt_succ length⟩

private def root {length : Nat} (vertex : (Nerve.ordinal length).Obj) :
    (Nerve.ordinal length).Hom (firstVertex length) vertex :=
  ⟨Nat.zero_le vertex.val⟩

variable (P : Presheaf.{u})

/-- Forget values and keep the complete chain of cube substitutions. -/
def cubeRead : Functor (SignatureCubicalElements.category P) cubes where
  obj := Sigma.fst
  map arrow := arrow.sub
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Chain (length : Nat) := Nerve.Simplex cubes length
abbrev ChainIndex (length : Nat) := ULift.{u} (Chain length)
abbrev ChainValue (length : Nat) := Σ chain : ChainIndex.{u} length, P.At (chain.down.obj (firstVertex length))

variable {P} {length : Nat}

/-- From an actual simplex read its cube substitutions and its value
    at the first vertex. Later values are determined by restriction. -/
def pack (simplex : Nerve.Simplex (SignatureCubicalElements.category P) length) : ChainValue P length :=
  ⟨⟨Nerve.map (cubeRead P) simplex⟩, (simplex.obj (firstVertex length)).2⟩

/-- Reconstruct all values and all original arrows of the simplex by
    restricting the chosen value along its cube-chain arrows. -/
def unpack (value : ChainValue P length) : Nerve.Simplex (SignatureCubicalElements.category P) length where
  obj vertex := ⟨value.1.down.obj vertex, SignatureCubicalElements.restrict P value.2 (value.1.down.map (root vertex))⟩
  map {first _next} arrow := ⟨value.1.down.map arrow,
    (SignatureCubicalElements.restrict_comp P value.2 (value.1.down.map (root first)) (value.1.down.map arrow)).trans
      (congrArg (SignatureCubicalElements.restrict P value.2) (value.1.down.map_comp (root first) arrow).symm)⟩
  map_id vertex := SignatureCubicalElements.Arrow.ext (value.1.down.map_id vertex)
  map_comp f g := SignatureCubicalElements.Arrow.ext (value.1.down.map_comp f g)

private theorem unpack_cube (value : ChainValue P length) :
    (pack (unpack value)).1 = value.1 :=
  congrArg ULift.up (Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl))

theorem pack_unpack (value : ChainValue P length) : pack (unpack value) = value := by
  refine Sigma.ext (unpack_cube value) (heq_of_eq ?_)
  change SignatureCubicalElements.restrict P value.2 (value.1.down.map (root (firstVertex length))) = value.2
  have identical : root (firstVertex length) = (Nerve.ordinal length).id (firstVertex length) := rfl
  exact (congrArg (SignatureCubicalElements.restrict P value.2)
    ((congrArg value.1.down.map identical).trans (value.1.down.map_id (firstVertex length)))).trans
    (SignatureCubicalElements.restrict_id P value.2)

theorem unpack_pack (simplex : Nerve.Simplex (SignatureCubicalElements.category P) length) :
    unpack (pack simplex) = simplex := by
  have agrees (vertex : Fin (length+1)) : (unpack (pack simplex)).obj vertex = simplex.obj vertex :=
    Sigma.ext rfl (heq_of_eq (simplex.map (root vertex)).reads)
  exact Functor.ext_pointwise agrees (fun {i j} _ => SignatureCubicalElements.Arrow.heq_of_sub (agrees i) (agrees j) HEq.rfl)

variable {Q : Presheaf.{u}} (f : Map P Q)

theorem pack_cube_natural (simplex : Nerve.Simplex (SignatureCubicalElements.category P) length) :
    (pack (Nerve.map (SignatureCubicalElements.map f) simplex)).1 = (pack simplex).1 :=
  congrArg ULift.up (Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl))

theorem pack_natural (simplex : Nerve.Simplex (SignatureCubicalElements.category P) length) :
    pack (Nerve.map (SignatureCubicalElements.map f) simplex) = ⟨(pack simplex).1, f.apply (pack simplex).2⟩ :=
  Sigma.ext (pack_cube_natural f simplex) HEq.rfl

section Mixed

variable (X : Mixed.{u})

/-- Its row at an ordinal is the genuine nerve of the cube elements
    of the mixed object's corresponding presheaf. -/
def bisimplicial : Bisimplicial.{u} where
  row n := Simplicial.nerve (SignatureCubicalElements.category (X.grade n))
  restrict a := Simplicial.nerveMap (SignatureCubicalElements.map (X.restrict a))
  ident n := (congrArg (fun arrow => Simplicial.nerveMap (SignatureCubicalElements.map arrow)) (X.ident n)).trans
    (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id (X.grade n)))
  comp a b :=
    (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_comp (X.restrict b) (X.restrict a)).symm).trans
      (congrArg (fun arrow => Simplicial.nerveMap (SignatureCubicalElements.map arrow)) (X.comp a b))

variable {X} {Y : Mixed.{u}} (change : Mixed.Map X Y)

/-- Apply the mixed comparison on the values of every cube-chain,
    retaining all its original substitutions. -/
def map : Bisimplicial.Map (bisimplicial X) (bisimplicial Y) where
  row n := Simplicial.nerveMap (SignatureCubicalElements.map (change.grade n))
  natural a :=
    (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_comp _ _).symm).trans
      ((congrArg (fun arrow => Simplicial.nerveMap (SignatureCubicalElements.map arrow)) (change.natural a)).trans
        (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_comp _ _)))

variable (X) (degree : Nat)

/-- Each fixed column is a disjoint sum of the original simplicial
    degrees at the first vertices of the cube chains in that column. -/
def column : Simplicial.{u} :=
  Simplicial.sum (fun chain : ChainIndex.{u} degree => X.simplicial (chain.down.obj (firstVertex degree)))

def forward : Simplicial.Map ((bisimplicial X).col degree) (column X degree) where
  apply := pack
  natural a simplex := pack_natural (X.restrict a) simplex

def backward : Simplicial.Map (column X degree) ((bisimplicial X).col degree) where
  apply := unpack
  natural a value := by
    have reads := pack_natural (X.restrict a) (unpack value)
    exact (congrArg unpack (reads.trans
      (congrArg ((column X degree).restrict a) (pack_unpack value))).symm).trans (unpack_pack _)

theorem backward_forward : (forward X degree).thenMap (backward X degree) =
    Simplicial.Map.identity ((bisimplicial X).col degree) :=
  Simplicial.Map.ext unpack_pack

theorem forward_backward : (backward X degree).thenMap (forward X degree) =
    Simplicial.Map.identity (column X degree) :=
  Simplicial.Map.ext pack_unpack

variable {X}

/-- This decomposition intertwines a mixed map with the componentwise
    simplicial map, strictly on every column and every ordinal. -/
theorem forward_natural :
    ((map change).col degree).thenMap (forward Y degree) =
      (forward X degree).thenMap
        (Simplicial.sumMap (fun chain : ChainIndex.{u} degree => change.simplicial (chain.down.obj (firstVertex degree)))) :=
  Simplicial.Map.ext fun simplex => pack_natural (change.grade _) simplex

section Realize

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

def forwardInverse (X : Mixed.{u}) : Inverse (eval.functor.map (forward X degree)) :=
  eval.strictInverse (forward X degree) (backward X degree) (backward_forward X degree) (forward_backward X degree)

/-- A map that is a realized equivalence at every actual exterior
    cube rank is one on each element column by the strict sum chart. -/
def columnInverse (levels : ∀ rank, Inverse (eval.functor.map (change.simplicial rank))) :
    Inverse (eval.functor.map ((map change).col degree)) := by
  let top := (map change).col degree
  let bottom := Simplicial.sumMap (fun chain : ChainIndex.{u} degree => change.simplicial (chain.down.obj (firstVertex degree)))
  have comparison :
      T.thenDo (eval.functor.map top) (eval.functor.map (forward Y degree)) =
      T.thenDo (eval.functor.map (forward X degree)) (eval.functor.map bottom) :=
    (eval.functor.map_comp top (forward Y degree)).symm.trans
      ((congrArg eval.functor.map (forward_natural change degree)).trans
        (eval.functor.map_comp (forward X degree) bottom))
  exact GuardedCarrierReflection.InvertibleSquare.top comparison
    (forwardInverse degree eval X) (forwardInverse degree eval Y)
    (eval.sums (fun chain : ChainIndex.{u} degree => change.simplicial (chain.down.obj (firstVertex degree)))
      (fun chain => levels (chain.down.obj (firstVertex degree))))

/-- The levelwise column rule applies to the diagonal made from the
    original cubical elements. -/
def diagonalInverse (levels : ∀ rank, Inverse (eval.functor.map (change.simplicial rank))) :
    Inverse (eval.functor.map (map change).diagonal) :=
  eval.columns (map change) (fun degree => columnInverse change degree eval levels)

end Realize

/-- The diagonal is strictly functorial on the original mixed maps. -/
def diagonalFunctor : Functor Mixed.category.{u} Simplicial.category.{u} where
  obj X := (bisimplicial X).diagonal
  map f := (map f).diagonal
  map_id X := Simplicial.Map.ext fun {_} value =>
    congrArg (fun f => Nerve.map f value) (SignatureCubicalElements.map_id (X.grade _))
  map_comp _ _ := rfl

end Mixed

end NatCubical.Glue.Sections.SignatureCubicalElementColumns
