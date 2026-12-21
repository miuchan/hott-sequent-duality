import CubicalSignatureSimplicialNerveHomotopyWhiskering
import CubicalSignatureSimplicialMappingObject
import CubicalSignatureSimplicialHorn

namespace NatCubical.Glue.Sections.SignatureSimplicialNerveTriangle

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.LocalizedEquivalence
  (compose)
open SignatureSimplicialMappingObject (product)
open SignatureSimplicialRealization (Simplicial)

universe u

variable {D E : SortCategory.{u,u}} {F G H : Functor D E}
  (first : Transformation F G) (later : Transformation G H)

private def phase (F G H : Functor D E) (i : Fin 3) : Functor D E :=
  match i.val with
  | 0 => F
  | 1 => G
  | _ => H

private def route (x : D.Obj) (i j : Fin 3) (step : i ≤ j) :
    E.Hom ((phase F G H i).obj x) ((phase F G H j).obj x) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  change i ≤ j at step
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
    first | exact E.id (F.obj x) | exact E.id (G.obj x) | exact E.id (H.obj x) |
      exact first.component x | exact later.component x | exact (compose first later).component x | (exfalso; omega)

private theorem route_id (x : D.Obj) (i : Fin 3) :
    route first later x i i (Fin.le_refl i) = E.id ((phase F G H i).obj x) := by
  obtain ⟨i, hi⟩ := i
  rcases i with _ | _ | _ | i <;> first | rfl | omega

private theorem route_composes (x : D.Obj) (i j k : Fin 3) (p : i ≤ j) (q : j ≤ k) :
    E.thenDo (route first later x i j p) (route first later x j k q) =
      route first later x i k (Fin.le_trans p q) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain ⟨k, hk⟩ := k
  change i ≤ j at p
  change j ≤ k at q
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> rcases k with _ | _ | _ | k <;>
    first | rfl | exact E.id_then _ | exact E.then_id _ | omega

private theorem route_natural {x y : D.Obj} (f : D.Hom x y) (i j : Fin 3) (p : i ≤ j) :
    E.thenDo ((phase F G H i).map f) (route first later y i j p) =
      E.thenDo (route first later x i j p) ((phase F G H j).map f) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  change i ≤ j at p
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
    first | exact first.natural f | exact later.natural f | exact (compose first later).natural f |
      exact (E.then_id _).trans (E.id_then _).symm | omega

private def tagged {n : Nat} (x : Nerve.Simplex D n) (time : Nerve.OrdinalMap n 2) : Nerve.Simplex E n where
  obj j := (phase F G H (time.value j)).obj (x.obj j)
  map {i j} f := E.thenDo ((phase F G H (time.value i)).map (x.map f))
    (route first later (x.obj j) (time.value i) (time.value j) (time.mono f.down))
  map_id i := by
    rw [x.map_id, (phase F G H (time.value i)).map_id, route_id]
    exact E.then_id _
  map_comp {i j k} f g := by
    let Fi := phase F G H (time.value i)
    let Fj := phase F G H (time.value j)
    let r := route first later (x.obj j) (time.value i) (time.value j) (time.mono f.down)
    let s := route first later (x.obj k) (time.value j) (time.value k) (time.mono g.down)
    let t := route first later (x.obj k) (time.value i) (time.value j) (time.mono f.down)
    change E.thenDo (Fi.map (x.map ((Nerve.ordinal _).thenDo f g))) _ =
      E.thenDo (E.thenDo (Fi.map (x.map f)) r) (E.thenDo (Fj.map (x.map g)) s)
    rw [x.map_comp, Fi.map_comp]
    calc
      _ = E.thenDo (E.thenDo (Fi.map (x.map f)) (Fi.map (x.map g))) (E.thenDo t s) :=
        congrArg _ (route_composes first later (x.obj k) _ _ _ (time.mono f.down) (time.mono g.down)).symm
      _ = E.thenDo (Fi.map (x.map f)) (E.thenDo (Fi.map (x.map g)) (E.thenDo t s)) := E.assoc _ _ _
      _ = E.thenDo (Fi.map (x.map f)) (E.thenDo (E.thenDo (Fi.map (x.map g)) t) s) :=
        congrArg (E.thenDo _) (E.assoc _ _ _).symm
      _ = E.thenDo (Fi.map (x.map f)) (E.thenDo (E.thenDo r (Fj.map (x.map g))) s) :=
        congrArg (fun arrow => E.thenDo _ (E.thenDo arrow s)) (route_natural first later (x.map g) _ _ _)
      _ = E.thenDo (Fi.map (x.map f)) (E.thenDo r (E.thenDo (Fj.map (x.map g)) s)) :=
        congrArg (E.thenDo _) (E.assoc _ _ _)
      _ = _ := (E.assoc _ _ _).symm

/-- Two composable natural transformations give a simplicial map on
    the product of the original nerve and the entire standard 2-simplex. -/
def triangle : Simplicial.Map
    (product (Simplicial.nerve D) (SignatureBisimplicialSkeletalAttachment.representable 2)) (Simplicial.nerve E) :=
  ⟨fun x => tagged first later x.1 x.2.down, fun _ _ => rfl⟩


private abbrev faceMap (face : Fin 3) := SignatureSimplicialHorn.omitVertex (n := 1) face

private abbrev faceSource (face : Fin 3) := phase F G H ((faceMap face).value 0)
private abbrev faceTarget (face : Fin 3) := phase F G H ((faceMap face).value 1)

private def edgeTransformation (face : Fin 3) : Transformation (faceSource (F := F) (G := G) (H := H) face)
    (faceTarget (F := F) (G := G) (H := H) face) := by
  obtain ⟨value, bound⟩ := face
  rcases value with _ | _ | _ | value
  · exact later
  · exact compose first later
  · exact first
  · omega

private abbrev intervalPhase (i : Fin 2) : Bool := if i.val = 0 then false else true

private abbrev intervalObject {P Q : Functor D E} (x : D.Obj) (side : Bool) :=
  if side then Q.obj x else P.obj x

private def intervalEdge {P Q : Functor D E} (change : Transformation P Q)
    {x y : D.Obj} (f : D.Hom x y) {a b : Bool} (step : Nerve.TimeArrow a b) :
    E.Hom (intervalObject (P := P) (Q := Q) x a) (intervalObject (P := P) (Q := Q) y b) :=
  match step with
  | .stay false => P.map f
  | .stay true => Q.map f
  | .cross => E.thenDo (P.map f) (change.component y)

private theorem edgeObj (face : Fin 3) (i : Fin 2) (x : D.Obj) :
    (phase F G H ((faceMap face).value i)).obj x =
      intervalObject (P := faceSource (F := F) (G := G) (H := H) face)
        (Q := faceTarget (F := F) (G := G) (H := H) face) x (intervalPhase i) := by
  obtain ⟨i, bound⟩ := i
  rcases i with _ | _ | i <;> first | rfl | omega

private theorem edgeMap (face : Fin 3) (i j : Fin 2) (monotone : i ≤ j)
    {x y : D.Obj} (f : D.Hom x y) (time : Nerve.TimeArrow (intervalPhase i) (intervalPhase j)) :
    HEq (E.thenDo ((phase F G H ((faceMap face).value i)).map f)
      (route first later y ((faceMap face).value i) ((faceMap face).value j) ((faceMap face).mono monotone)))
      (intervalEdge (edgeTransformation first later face) f time) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  change i ≤ j at monotone
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> try omega
  · have same := route_id first later y ((faceMap face).value 0)
    cases time
    exact heq_of_eq ((congrArg (E.thenDo ((faceSource face).map f)) same).trans (E.then_id _))
  · obtain ⟨face, bound⟩ := face
    cases time
    rcases face with _ | _ | _ | face <;> first | rfl | omega
  · have same := route_id first later y ((faceMap face).value 1)
    cases time
    exact heq_of_eq ((congrArg (E.thenDo ((faceTarget face).map f)) same).trans (E.then_id _))

private theorem face_value (face : Fin 3) {n : Nat} (x : Nerve.Simplex D n) (time : Nerve.OrdinalMap n 1) :
    (triangle first later).apply (x, ⟨time.comp (faceMap face)⟩) =
      (Nerve.transformationHomotopy (edgeTransformation first later face)).value x time := by
  apply Functor.ext_pointwise
  · intro i
    exact edgeObj face (time.value i) (x.obj i)
  · intro i j f
    exact edgeMap first later face (time.value i) (time.value j) (time.mono f.down) (x.map f) _

/-- The edge through vertices zero and one is the whole nerve
    homotopy of the first transformation. -/
theorem first_edge {n : Nat} (x : Nerve.Simplex D n) (time : Nerve.OrdinalMap n 1) :
    (triangle first later).apply (x, ⟨time.comp (faceMap 2)⟩) =
      (Nerve.transformationHomotopy first).value x time :=
  face_value first later 2 x time

/-- The edge through vertices one and two is the whole nerve
    homotopy of the later transformation. -/
theorem later_edge {n : Nat} (x : Nerve.Simplex D n) (time : Nerve.OrdinalMap n 1) :
    (triangle first later).apply (x, ⟨time.comp (faceMap 0)⟩) =
      (Nerve.transformationHomotopy later).value x time :=
  face_value first later 0 x time

/-- The edge through vertices zero and two reads the whole nerve
    homotopy of the original composite transformation. -/
theorem composite_edge {n : Nat} (x : Nerve.Simplex D n) (time : Nerve.OrdinalMap n 1) :
    (triangle first later).apply (x, ⟨time.comp (faceMap 1)⟩) =
      (Nerve.transformationHomotopy (compose first later)).value x time :=
  face_value first later 1 x time

end NatCubical.Glue.Sections.SignatureSimplicialNerveTriangle
