import CubicalSignatureSimplicialRepresentableBar
import CubicalSignatureSimplicialDiagramYoneda

namespace NatCubical.Glue.Sections.SignatureSimplicialBarMapping

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram tensor mapping transformation_ext)
open SignatureSimplicialRepresentableBar (diagram sliceWeight Simplex restrict post toLast)
open SignatureSimplicialDiagramMapping (pre)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureCocycleNerveInitiality (constant)

universe u

variable {D C : SortCategory.{u,u}} (P : Functor D C) (H : Diagram.{u,u} C) {K : Simplicial.{u}}

local infixr:70 " ≫ " => C.thenDo

/-- Send a chain over an index object to the represented arrow out of
    its last vertex, without changing the indexing simplex. -/
def send : Transformation (sliceWeight D) (P.comp (diagram P)) where
  component _ := ⟨fun x => ⟨x.1, P.map x.2⟩,
    fun _ _ => Sigma.ext rfl (heq_of_eq (P.map_comp _ _))⟩
  natural _ := Simplicial.Map.ext fun _ => Sigma.ext rfl (heq_of_eq (P.map_comp _ _))

/-- A natural map from the replacement restricts to a compatible
    family of maps out of the entire slice nerves. -/
def toCone (t : Transformation (tensor (diagram P) K) H) : Transformation (tensor (sliceWeight D) K) (P.comp H) where
  component d := ⟨fun x => (t.component (P.obj d)).apply (⟨x.1.1, P.map x.1.2⟩, x.2), fun a x => by
    have named := (send P).component d |>.natural a x.1
    exact (congrArg (fun p => (t.component (P.obj d)).apply (p, K.restrict a x.2)) named).trans
      ((t.component (P.obj d)).natural a (⟨x.1.1, P.map x.1.2⟩, x.2))⟩
  natural {d e} arrow := by
    apply Simplicial.Map.ext
    intro n x
    have names := congrArg (fun map : Simplicial.Map ((sliceWeight D).obj d) ((diagram P).obj (P.obj e)) =>
      map.apply x.1) ((send P).natural arrow)
    exact (congrArg (fun value => (t.component (P.obj e)).apply (value, x.2)) names).trans
      (congrArg (fun map => map.apply (⟨x.1.1, P.map x.1.2⟩, x.2)) (t.natural (P.map arrow)))

private def atLast {n : Nat} (chain : Nerve.Simplex D n) : Simplex (Nerve.identity D) (chain.obj (Fin.last n)) n :=
  ⟨chain, D.id (chain.obj (Fin.last n))⟩

private def value (t : Transformation (tensor (sliceWeight D) K) (P.comp H)) (Y : C.Obj) {n : Nat}
    (x : Simplex P Y n) (k : K.grade n) : (H.obj Y).grade n :=
  (H.map x.2).apply ((t.component (x.1.obj (Fin.last n))).apply (atLast x.1, k))

private theorem value_restrict (t : Transformation (tensor (sliceWeight D) K) (P.comp H)) (Y : C.Obj) {m n : Nat}
    (a : Nerve.OrdinalMap m n) (x : Simplex P Y n) (k : K.grade n) :
    value P H t Y (restrict P a x) (K.restrict a k) = (H.obj Y).restrict a (value P H t Y x k) := by
  let smallEnd := (Nerve.restrict x.1 a).obj (Fin.last m)
  let oldEnd := x.1.obj (Fin.last n)
  let tail := x.1.map (toLast a)
  let early := (t.component smallEnd).apply (atLast (Nerve.restrict x.1 a), K.restrict a k)
  let now := (t.component oldEnd).apply (atLast x.1, k)
  have shape : ((sliceWeight D).map tail).apply (atLast (Nerve.restrict x.1 a)) =
      restrict (Nerve.identity D) a (atLast x.1) :=
    Sigma.ext rfl (heq_of_eq ((D.id_then tail).trans (D.then_id tail).symm))
  have across : (H.map (P.map tail)).apply early = (t.component oldEnd).apply
      (((sliceWeight D).map tail).apply (atLast (Nerve.restrict x.1 a)), K.restrict a k) :=
    (congrArg (fun map => map.apply (atLast (Nerve.restrict x.1 a), K.restrict a k)) (t.natural tail)).symm
  have back : (t.component oldEnd).apply (restrict (Nerve.identity D) a (atLast x.1), K.restrict a k) =
      (H.obj (P.obj oldEnd)).restrict a now := (t.component oldEnd).natural a (atLast x.1, k)
  change (H.map (P.map tail ≫ x.2)).apply early = (H.obj Y).restrict a ((H.map x.2).apply now)
  exact (congrArg (fun map => map.apply early) (H.map_comp (P.map tail) x.2)).trans
    ((congrArg (H.map x.2).apply (across.trans ((congrArg (fun p => (t.component oldEnd).apply (p, K.restrict a k))
      shape).trans back))).trans ((H.map x.2).natural a now))

/-- A compatible family determines the value on each simplex from
    its last index and its original represented arrow. -/
def fromCone (t : Transformation (tensor (sliceWeight D) K) (P.comp H)) : Transformation (tensor (diagram P) K) H where
  component Y := ⟨fun p => value P H t Y p.1 p.2, fun a p => value_restrict P H t Y a p.1 p.2⟩
  natural f := by
    apply Simplicial.Map.ext
    intro d p
    exact congrArg (fun m => m.apply ((t.component (p.1.1.obj (Fin.last d))).apply (atLast p.1.1, p.2)))
      (H.map_comp p.1.2 f)

theorem to_from (t : Transformation (tensor (sliceWeight D) K) (P.comp H)) :
    toCone P H (fromCone P H t) = t := by
  apply transformation_ext
  intro e
  apply Simplicial.Map.ext
  intro _ x
  let d := x.1.1.obj (Fin.last _)
  let tail := x.1.2
  have names : ((sliceWeight D).map tail).apply (atLast x.1.1) = x.1 :=
    Sigma.ext rfl (heq_of_eq (D.id_then tail))
  change (H.map (P.map tail)).apply ((t.component d).apply (atLast x.1.1, x.2)) = _
  exact (congrArg (fun map => map.apply (atLast x.1.1, x.2)) (t.natural tail)).symm.trans
    (congrArg (fun p => (t.component e).apply (p, x.2)) names)

theorem from_to (t : Transformation (tensor (diagram P) K) H) :
    fromCone P H (toCone P H t) = t := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro _ x
  let d := x.1.1.obj (Fin.last _)
  let chart : Simplex P (P.obj d) _ := ⟨x.1.1, P.map (D.id d)⟩
  have names : ((diagram P).map x.1.2).apply chart = x.1 :=
    Sigma.ext rfl (heq_of_eq ((congrArg (fun m => m ≫ x.1.2) (P.map_id d)).trans (C.id_then x.1.2)))
  change (H.map x.1.2).apply ((t.component (P.obj d)).apply (chart, x.2)) = _
  exact (congrArg (fun map => map.apply (chart, x.2)) (t.natural x.1.2)).symm.trans
    (congrArg (fun p => (t.component Y).apply (p, x.2)) names)

/-- The mapping object of the simplicial replacement is strictly
    isomorphic to the compatible slice-family object, in every degree. -/
def compare : Simplicial.Map (mapping (diagram P) H) (mapping (sliceWeight D) (P.comp H)) :=
  ⟨toCone P H, fun _ _ => transformation_ext (fun _ => rfl)⟩

def compareInverse : Inverse (E := Simplicial.category) (compare P H) :=
  ⟨⟨fromCone P H, fun _ _ => transformation_ext (fun _ => rfl)⟩,
    Simplicial.Map.ext (from_to P H), Simplicial.Map.ext (to_from P H)⟩

private abbrev constantChain (i : D.Obj) (n : Nat) := constant (Nerve.ordinal n) D i

/-- Read the weighted family on the constant chain at a specified
    original index, with its identity right arrow. -/
def readAt (i : D.Obj) (K : Diagram.{u,u} D) : Simplicial.Map (mapping (sliceWeight D) K) (K.obj i) where
  apply {n} t := (t.component i).apply (⟨constantChain i n, D.id i⟩, ⟨Nerve.OrdinalMap.identity n⟩)
  natural {m n} a t := by
    let point : Simplex (Nerve.identity D) i n := ⟨constantChain i n, D.id i⟩
    have reads : restrict (Nerve.identity D) a point = (⟨constantChain i m, D.id i⟩ : Simplex (Nerve.identity D) i m) :=
      Sigma.ext rfl (heq_of_eq (D.id_then _))
    exact (congrArg (fun x => (t.component i).apply (x, ⟨a⟩)) reads).symm.trans
      ((t.component i).natural a (point, ⟨Nerve.OrdinalMap.identity n⟩))

/-- The representable summand at any original index of a bar. -/
def summandAt (i : D.Obj) : Transformation (homDiagram (P.obj i)) (diagram P) where
  component _ := ⟨fun {n} f => ⟨constantChain i n, f⟩, fun _ _ =>
    Sigma.ext rfl (heq_of_eq ((congrArg (fun m => m ≫ _) (P.map_id i)).trans (C.id_then _))).symm⟩
  natural _ := rfl

/-- The weighted chart identifies evaluation at any original index
    with the actual represented summand followed by Yoneda. -/
theorem compare_readAt (i : D.Obj) :
    (compare P H).thenMap (readAt i (P.comp H)) =
      (pre (G := H) (summandAt P i)).thenMap (SignatureSimplicialDiagramYoneda.read (P.obj i) H) := by
  apply Simplicial.Map.ext
  intro n family
  exact congrArg (fun r => (family.component (P.obj i)).apply
    (⟨constantChain i n, r⟩, ⟨Nerve.OrdinalMap.identity n⟩)) (P.map_id i)

end NatCubical.Glue.Sections.SignatureSimplicialBarMapping
