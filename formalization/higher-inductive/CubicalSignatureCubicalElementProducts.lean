import CubicalSignatureCubeSubstitutionSums
import CubicalSignatureCubicalElementPushout
import CubicalSignatureSimplicialProductRealization

namespace NatCubical.Glue.Sections.SignatureCubicalElementProducts

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (product productMap)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureCubicalElementPushout (elements elementMap Weak)
open SignatureCubicalElements (Substitution Arrow)
open SignatureCubeSubstitutionSums

universe u

noncomputable section

private def paired (C D : SortCategory.{u,u}) : SortCategory.{u,u} where
  Obj := C.Obj × D.Obj
  Hom x y := C.Hom x.1 y.1 × D.Hom x.2 y.2
  id X := (C.id X.1, D.id X.2)
  thenDo f g := (C.thenDo f.1 g.1, D.thenDo f.2 g.2)
  id_then f := Prod.ext (C.id_then f.1) (D.id_then f.2)
  then_id f := Prod.ext (C.then_id f.1) (D.then_id f.2)
  assoc f g h := Prod.ext (C.assoc f.1 g.1 h.1) (D.assoc f.2 g.2 h.2)

private def nervePair (C D : SortCategory.{u,u}) :
    Simplicial.Map (Simplicial.nerve (paired C D)) (product (Simplicial.nerve C) (Simplicial.nerve D)) where
  apply chain := (⟨fun i => (chain.obj i).1, fun f => (chain.map f).1,
      fun i => congrArg Prod.fst (chain.map_id i), fun f g => congrArg Prod.fst (chain.map_comp f g)⟩,
    ⟨fun i => (chain.obj i).2, fun f => (chain.map f).2,
      fun i => congrArg Prod.snd (chain.map_id i), fun f g => congrArg Prod.snd (chain.map_comp f g)⟩)
  natural _ _ := rfl

private def nerveUnpair (C D : SortCategory.{u,u}) :
    Simplicial.Map (product (Simplicial.nerve C) (Simplicial.nerve D)) (Simplicial.nerve (paired C D)) where
  apply chains := ⟨fun i => (chains.1.obj i, chains.2.obj i), fun f => (chains.1.map f, chains.2.map f),
    fun i => Prod.ext (chains.1.map_id i) (chains.2.map_id i),
    fun f g => Prod.ext (chains.1.map_comp f g) (chains.2.map_comp f g)⟩
  natural _ _ := rfl

variable (P Q : Context.{u})

private abbrev E (P : Context.{u}) := SignatureCubicalElements.category P
private abbrev Pair := paired (E P) (E Q)
private abbrev Both := E (Product P Q)

private theorem restrictBoth {d e : Nat} (x : (Product P Q).At d) (f : Substitution d e) :
    SignatureCubicalElements.restrict (Product P Q) x f =
      (SignatureCubicalElements.restrict P x.1 f, SignatureCubicalElements.restrict Q x.2 f) :=
  Quot.inductionOn f (fun _ => rfl)

def project : Functor (Both P Q) (Pair P Q) where
  obj x := (⟨x.1, x.2.1⟩, ⟨x.1, x.2.2⟩)
  map {x _} f :=
    (⟨f.sub, congrArg Prod.fst ((restrictBoth P Q x.2 f.sub).symm.trans f.reads)⟩,
      ⟨f.sub, congrArg Prod.snd ((restrictBoth P Q x.2 f.sub).symm.trans f.reads)⟩)
  map_id _ := Prod.ext (Arrow.ext rfl) (Arrow.ext rfl)
  map_comp _ _ := Prod.ext (Arrow.ext rfl) (Arrow.ext rfl)

/-- Put the two elements in one cube using their disjoint coordinate
    ranges. This assignment retains the separate original substitutions. -/
def combine : Functor (Pair P Q) (Both P Q) where
  obj x := ⟨x.1.1 + x.2.1,
    SignatureCubicalElements.restrict P x.1.2 (first x.1.1 x.2.1),
    SignatureCubicalElements.restrict Q x.2.2 (second x.1.1 x.2.1)⟩
  map {x y} f := ⟨merge f.1.sub f.2.sub, by
    rw [restrictBoth]
    exact Prod.ext
      ((SignatureCubicalElements.restrict_comp P x.1.2 _ _).trans
        ((congrArg (SignatureCubicalElements.restrict P x.1.2) (merge_first f.1.sub f.2.sub)).trans
          ((SignatureCubicalElements.restrict_comp P x.1.2 _ _).symm.trans
            (congrArg (SignatureCubicalElements.restrict P · (first y.1.1 y.2.1)) f.1.reads))))
      ((SignatureCubicalElements.restrict_comp Q x.2.2 _ _).trans
        ((congrArg (SignatureCubicalElements.restrict Q x.2.2) (merge_second f.1.sub f.2.sub)).trans
          ((SignatureCubicalElements.restrict_comp Q x.2.2 _ _).symm.trans
            (congrArg (SignatureCubicalElements.restrict Q · (second y.1.1 y.2.1)) f.2.reads))))⟩
  map_id x := Arrow.ext (merge_id x.1.1 x.2.1)
  map_comp f g := Arrow.ext (merge_comp f.1.sub f.2.sub g.1.sub g.2.sub).symm

def twoInclusions :
    Transformation (Nerve.identity (Pair P Q)) ((combine P Q).comp (project P Q)) where
  component x := (⟨first x.1.1 x.2.1, rfl⟩, ⟨second x.1.1 x.2.1, rfl⟩)
  natural f := Prod.ext (Arrow.ext (merge_first f.1.sub f.2.sub).symm)
    (Arrow.ext (merge_second f.1.sub f.2.sub).symm)

def collapse :
    Transformation ((project P Q).comp (combine P Q)) (Nerve.identity (Both P Q)) where
  component x := ⟨fold x.1, by
    change SignatureCubicalElements.restrict (Product P Q)
      (SignatureCubicalElements.restrict P x.2.1 (first x.1 x.1),
       SignatureCubicalElements.restrict Q x.2.2 (second x.1 x.1)) (fold x.1) = x.2
    exact (restrictBoth P Q _ _).trans (Prod.ext
      ((SignatureCubicalElements.restrict_comp P x.2.1 _ _).trans
        ((congrArg (SignatureCubicalElements.restrict P x.2.1) (fold_first x.1)).trans
          (SignatureCubicalElements.restrict_id P x.2.1)))
      ((SignatureCubicalElements.restrict_comp Q x.2.2 _ _).trans
        ((congrArg (SignatureCubicalElements.restrict Q x.2.2) (fold_second x.1)).trans
          (SignatureCubicalElements.restrict_id Q x.2.2))))⟩
  natural f := Arrow.ext (fold_comp f.sub)

def compare : Simplicial.Map (elements (Product P Q)) (product (elements P) (elements Q)) :=
  (Simplicial.nerveMap (project P Q)).thenMap (nervePair (E P) (E Q))

private abbrev eval := nativeRealization.functor

/-- The two projections of an actual cubical product realize its
    literal pair of mapping spaces. The inverse uses disjoint cube
    ranges, and the homotopies use the injections and diagonal fold. -/
def compareInverse : Inverse (eval.map (compare P Q)) := by
  let first : Inverse (nativeRealization.nerveFunctor.map (project P Q)) :=
    ⟨nativeRealization.nerveFunctor.map (combine P Q),
      (nativeRealization.nerveFunctor.map_comp _ _).symm.trans
        ((nativeRealization.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (collapse P Q)))).trans
          (eval.map_id _)),
      (nativeRealization.nerveFunctor.map_comp _ _).symm.trans
        ((nativeRealization.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (twoInclusions P Q)))).symm.trans
          (eval.map_id _))⟩
  let second := nativeRealization.strictInverse (nervePair (E P) (E Q)) (nerveUnpair (E P) (E Q)) rfl rfl
  exact nativeRealization.composed first second

variable {P Q} {R S : Context.{u}} (f : Map P R) (g : Map Q S)

theorem compare_natural :
    (elementMap (tensor f g)).thenMap (compare R S) =
      (compare P Q).thenMap (productMap (elementMap f) (elementMap g)) :=
  rfl

theorem productWeak (left : Weak f) (right : Weak g) : Weak (tensor f g) := by
  have below := SignatureSimplicialProductRealization.productInverse nativeRealization
    (elementMap f) (elementMap g) (Classical.choice left) (Classical.choice right)
  have square := (eval.map_comp _ (compare R S)).symm.trans
    ((congrArg eval.map (compare_natural f g)).trans (eval.map_comp (compare P Q) _))
  exact ⟨GuardedCarrierReflection.InvertibleSquare.top square (compareInverse P Q) (compareInverse R S) below⟩

end
end NatCubical.Glue.Sections.SignatureCubicalElementProducts
