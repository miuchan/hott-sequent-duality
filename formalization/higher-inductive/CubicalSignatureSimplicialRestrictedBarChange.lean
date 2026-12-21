import CubicalSignatureSimplicialBarChange
import CubicalSignatureSimplicialBarWeight
import CubicalSignatureSimplicialWeightLifting

namespace NatCubical.Glue.Sections.SignatureSimplicialRestrictedBarChange

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open GuardedCarrierReflection.LocalizedEquivalence (postcomp)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram tensor mapping pre post preInverse transformation_ext)
open SignatureSimplicialRepresentableWeight (Weight)
open SignatureSimplicialWeightSkeleta (restrictTo)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialBarWeight (weight)
open SignatureSimplicialRepresentableBar (toLast)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u
noncomputable section

section Subweight

variable {C : SortCategory.{u,u}} (W : Weight C) (S : Subobject W.shapes)

/-- Regard the exact simplicial subobject of indexing shapes as a
     representable weight in its own right. Original sources and
     surjective restrictions are inherited along inclusion. -/
def subweight : Weight C where
  shapes := S.domain
  sources := (SignatureSimplicialLastVertex.mapCategory S.domain S.include_).comp W.sources
  degeneracy f onto := W.degeneracy ((SignatureSimplicialLastVertex.mapCategory S.domain S.include_).map f) onto

private abbrev subDiagram := SignatureSimplicialRepresentableWeight.diagram (subweight W S)

/-- Reassociate the shape membership proof and keep the represented
    arrow unchanged. -/
def pack : Transformation (subDiagram W S) (restrictTo W S) :=
  ⟨fun _ => ⟨fun x => ⟨⟨x.1.val, x.2⟩, x.1.property⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

def unpack : Transformation (restrictTo W S) (subDiagram W S) :=
  ⟨fun _ => ⟨fun x => ⟨⟨x.val.1, x.property⟩, x.val.2⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- Mapping out of the exact restricted weight preserves pointwise
    trivial fibrations on the actual strict mapping presheaves. -/
def postTrivial {F G : Diagram.{u,u} C} (move : Transformation F G)
    (pointwise : ∀ i, SignatureSimplicialTrivialExtension.Trivial (move.component i)) :
    SignatureSimplicialTrivialExtension.Trivial (post (F := restrictTo W S) move) := fun test mono square => by
  let pF := pre (G := F) (pack W S)
  let pG := pre (G := G) (pack W S)
  let upF := pre (G := F) (unpack W S)
  let upG := pre (G := G) (unpack W S)
  let a := post (F := subDiagram W S) move
  have down : pF.thenMap a = (post (F := restrictTo W S) move).thenMap pG := rfl
  have up : upF.thenMap (post (F := restrictTo W S) move) = a.thenMap upG := rfl
  let carried : SignatureSimplicialFiltrationLifting.Square test a :=
    ⟨square.top.thenMap pF, square.bottom.thenMap pG,
      (congrArg square.top.thenMap down).trans (congrArg (fun t => t.thenMap pG) square.commutes)⟩
  let chosen := SignatureSimplicialWeightLifting.postTrivial (subweight W S) move pointwise test mono carried
  exact ⟨chosen.map.thenMap upF,
    congrArg (fun x => x.thenMap upF) chosen.readsTop,
    (congrArg chosen.map.thenMap up).trans (congrArg (fun x => x.thenMap upG) chosen.readsBottom)⟩

end Subweight

section Bar

variable {J C : SortCategory.{u,u}} (S : Subobject (Simplicial.nerve J))
  (P : Functor J C) (H : Diagram.{u,u} C)

abbrev barOn := restrictTo (weight P) S
private abbrev slices := barOn S (Nerve.identity J)
private abbrev chainLast {n : Nat} (x : Nerve.Simplex J n) := x.obj (Fin.last n)

private def send : Transformation (slices S) (P.comp (barOn S P)) where
  component _ := ⟨fun x => ⟨⟨x.val.1, P.map x.val.2⟩, x.property⟩,
    fun _ _ => Subtype.ext (Sigma.ext rfl (heq_of_eq (P.map_comp _ _)))⟩
  natural _ := Simplicial.Map.ext fun _ => Subtype.ext (Sigma.ext rfl (heq_of_eq (P.map_comp _ _)))

private def atLast {n : Nat} (chain : Nerve.Simplex J n) (inside : S.holds chain) :
    ((slices S).obj (chainLast chain)).grade n := ⟨⟨chain, J.id _⟩, inside⟩

variable {K : Simplicial.{u}}

private def toCone (t : Transformation (tensor (barOn S P) K) H) :
    Transformation (tensor (slices S) K) (P.comp H) where
  component j := ⟨fun x => (t.component (P.obj j)).apply (((send S P).component j).apply x.1, x.2), fun a x =>
    (congrArg (fun p => (t.component (P.obj j)).apply (p, K.restrict a x.2))
      (((send S P).component j).natural a x.1)).trans
      ((t.component (P.obj j)).natural a (((send S P).component j).apply x.1, x.2))⟩
  natural {a b} f := Simplicial.Map.ext fun x => by
    have names := congrArg (fun m : Simplicial.Map ((slices S).obj a) ((barOn S P).obj (P.obj b)) =>
      m.apply x.1) ((send S P).natural f)
    exact (congrArg (fun v => (t.component (P.obj b)).apply (v, x.2)) names).trans
      (congrArg (fun m => m.apply (((send S P).component a).apply x.1, x.2)) (t.natural (P.map f)))

private def value (t : Transformation (tensor (slices S) K) (P.comp H)) (Y : C.Obj) {n : Nat}
    (x : ((barOn S P).obj Y).grade n) (k : K.grade n) : (H.obj Y).grade n :=
  (H.map x.val.2).apply ((t.component (chainLast x.val.1)).apply (atLast S x.val.1 x.property, k))

private theorem value_restrict (t : Transformation (tensor (slices S) K) (P.comp H)) (Y : C.Obj) {m n : Nat}
    (a : Nerve.OrdinalMap m n) (x : ((barOn S P).obj Y).grade n) (k : K.grade n) :
    value S P H t Y (((barOn S P).obj Y).restrict a x) (K.restrict a k) =
      (H.obj Y).restrict a (value S P H t Y x k) := by
  let y := Nerve.restrict x.val.1 a
  let tail := x.val.1.map (toLast a)
  let smaller := atLast S y (S.restrict a x.val.1 x.property)
  let larger := atLast S x.val.1 x.property
  let early := (t.component (chainLast y)).apply (smaller, K.restrict a k)
  have shape : ((slices S).map tail).apply smaller = ((slices S).obj (chainLast x.val.1)).restrict a larger :=
    Subtype.ext (Sigma.ext rfl (heq_of_eq ((J.id_then tail).trans (J.then_id tail).symm)))
  have across :=
    (congrArg (fun m => m.apply (smaller, K.restrict a k)) (t.natural tail)).symm
  have back := (t.component (chainLast x.val.1)).natural a (larger, k)
  change (H.map (C.thenDo (P.map tail) x.val.2)).apply early = _
  exact (congrArg (fun m => m.apply early) (H.map_comp (P.map tail) x.val.2)).trans
    ((congrArg (H.map x.val.2).apply (across.trans ((congrArg (fun p =>
      (t.component (chainLast x.val.1)).apply (p, K.restrict a k)) shape).trans back))).trans
      ((H.map x.val.2).natural a _))

private def fromCone (t : Transformation (tensor (slices S) K) (P.comp H)) :
    Transformation (tensor (barOn S P) K) H where
  component Y := ⟨fun x => value S P H t Y x.1 x.2, fun a x => value_restrict S P H t Y a x.1 x.2⟩
  natural f := Simplicial.Map.ext fun x =>
    congrArg (fun m => m.apply ((t.component (chainLast x.1.val.1)).apply (atLast S x.1.val.1 x.1.property, x.2)))
      (H.map_comp x.1.val.2 f)

private theorem cone_to_from (t : Transformation (tensor (slices S) K) (P.comp H)) :
    toCone S P H (fromCone S P H t) = t := by
  apply transformation_ext
  intro j
  apply Simplicial.Map.ext
  intro n x
  let probe := atLast S x.1.val.1 x.1.property
  have equals : ((slices S).map x.1.val.2).apply probe = x.1 :=
    Subtype.ext (Sigma.ext rfl (heq_of_eq (J.id_then _)))
  exact (congrArg (fun m => m.apply (probe, x.2)) (t.natural x.1.val.2)).symm.trans
    (congrArg (fun y => (t.component j).apply (y, x.2)) equals)

private theorem cone_from_to (t : Transformation (tensor (barOn S P) K) H) :
    fromCone S P H (toCone S P H t) = t := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n x
  let j := chainLast x.1.val.1
  let chart := ((send S P).component j).apply (atLast S x.1.val.1 x.1.property)
  have equals : ((barOn S P).map x.1.val.2).apply chart = x.1 :=
    Subtype.ext (Sigma.ext rfl (heq_of_eq ((congrArg (fun m => C.thenDo m x.1.val.2)
      (P.map_id j)).trans (C.id_then _))))
  exact (congrArg (fun m => m.apply (chart, x.2)) (t.natural x.1.val.2)).symm.trans
    (congrArg (fun y => (t.component Y).apply (y, x.2)) equals)

/-- Strict weighted comparison for an arbitrary simplicial
    subobject of actual index chains. -/
def compare : Simplicial.Map (mapping (barOn S P) H) (mapping (slices S) (P.comp H)) :=
  ⟨toCone S P H, fun _ _ => transformation_ext fun _ => rfl⟩

def compareInverse : Inverse (E := Simplicial.category) (compare S P H) :=
  ⟨⟨fromCone S P H, fun _ _ => transformation_ext fun _ => rfl⟩,
    Simplicial.Map.ext (cone_from_to S P H), Simplicial.Map.ext (cone_to_from S P H)⟩

section Change

variable {P} {Q : Functor J C} (change : Transformation P Q)

/-- Changing the represented final object acts on each surviving
    shape by precomposition and keeps the exact indexing simplex. -/
def names : Transformation (barOn S Q) (barOn S P) where
  component _ := ⟨fun x => ⟨((SignatureSimplicialBarChange.names change).component _).apply x.val, x.property⟩,
    fun a x => Subtype.ext (((SignatureSimplicialBarChange.names change).component _).natural a x.val)⟩
  natural f := Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun m => m.apply x.val) ((SignatureSimplicialBarChange.names change).natural f))

private theorem compare_change :
    (pre (G := H) (names S change)).thenMap (compare S Q H) =
      (compare S P H).thenMap (post (postcomp change H)) := by
  apply Simplicial.Map.ext
  intro n t
  apply transformation_ext
  intro j
  apply Simplicial.Map.ext
  intro m x
  have naturality := congrArg (fun v => v.apply (((send S P).component j).apply x.1, x.2))
    (t.natural (change.component j))
  have reads :
      ((names S change).component (Q.obj j)).apply (((send S Q).component j).apply x.1) =
        ((barOn S P).map (change.component j)).apply (((send S P).component j).apply x.1) :=
    Subtype.ext (Sigma.ext rfl (heq_of_eq (change.natural x.1.val.2).symm))
  exact (congrArg (fun p => (t.component (Q.obj j)).apply (p, x.2)) reads).trans naturality

/-- Objectwise local change of names remains invertible after
    restriction to any simplicial subobject of the index chains. -/
def namesInverse
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ i, Inverse (nativeRealization.functor.map (H.map (change.component i)))) :
    Inverse (nativeRealization.functor.map (pre (G := H) (names S change))) := by
  let R := nativeRealization.functor
  let a := compare S P H
  let b := compare S Q H
  let aIso := compareInverse S P H
  let bIso := compareInverse S Q H
  have square := (R.map_comp (pre (G := H) (names S change)) b).symm.trans
    ((congrArg R.map (compare_change S H change)).trans (R.map_comp a (post (postcomp change H))))
  exact InvertibleSquare.top square
    (nativeRealization.strictInverse a aIso.inv aIso.forward_inv aIso.inv_forward)
    (nativeRealization.strictInverse b bIso.inv bIso.forward_inv bIso.inv_forward)
    (SignatureSimplicialBarLocality.postInverseOfTrivial (slices S) (postcomp change H)
      (fun move => postTrivial (weight (Nerve.identity J)) S move)
      (fun d => kan (P.obj d)) (fun d => kan (Q.obj d)) locality)

end Change

end Bar
end
end NatCubical.Glue.Sections.SignatureSimplicialRestrictedBarChange
