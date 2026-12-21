import CubicalSignatureSimplicialMonoProduct
import CubicalSignatureSimplicialKanHomotopyCategory

namespace NatCubical.Glue.Sections.SignatureSimplicialKanFibrationInversion

open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialRealization.Simplicial (Homotopy)
open SignatureSimplicialHomotopyCategory (Zigzag homClass homClass_eq_iff)
open SignatureSimplicialKanHomotopyCategory (KanComplex)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialMonoProduct (boxMap endpointHorn endpoint_exact hornBoxLifts)
open SignatureSimplicialMappingObject (product)
open SignatureSimplicialFiltrationLifting (Lifts)
open SignatureSimplicialHorn (Shape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)

universe u
noncomputable section

local notation "Δ" => SignatureBisimplicialSkeletalAttachment.representable

variable {D E B : Simplicial.{u}}

private def emptySubobject (X : Simplicial.{u}) : Subobject X :=
  ⟨fun _ => False, fun _ _ impossible => impossible⟩

private def emptyCylinder (X Y : Simplicial.{u}) (rank : Nat) :
    Simplicial.Map (product (emptySubobject X).domain (Δ rank)) Y :=
  ⟨fun point => point.1.property.elim, fun _ point => point.1.property.elim⟩

def homotopyMap {f g : Simplicial.Map D E} (h : Homotopy f g) : Simplicial.Map (product D (Δ 1)) E :=
  ⟨fun point => h.value point.1 point.2.down, fun a point => h.natural a point.1 point.2.down⟩

private def constantHomotopy (f : Simplicial.Map D E) : Homotopy f f :=
  ⟨fun point _ => f.apply point, fun _ => rfl, fun _ => rfl, fun a point _ => f.natural a point⟩

structure EndpointBoundary (p : Simplicial.Map E B) (A : Subobject D) (side : Bool) where
  base : Simplicial.Map (product D (Δ 1)) B
  cap : Simplicial.Map D E
  wall : Simplicial.Map (product A.domain (Δ 1)) E
  agrees : ∀ {n} (point : A.domain.grade n),
    wall.apply (point, ⟨constantTime n side⟩) = cap.apply point.val
  capProject : ∀ {n} (point : D.grade n),
    p.apply (cap.apply point) = base.apply (point, ⟨constantTime n side⟩)
  wallProject : ∀ {n} (point : A.domain.grade n) (time : OrdinalMap n 1),
    p.apply (wall.apply (point, ⟨time⟩)) = base.apply (point.val, ⟨time⟩)

namespace EndpointBoundary

variable {p : Simplicial.Map E B} {A : Subobject D} {side : Bool} (data : EndpointBoundary p A side)

private abbrev collar (A : Subobject D) (side : Bool) := SignatureSimplicialMonoProduct.union A (SignatureSimplicialHorn.subobject.{u} (endpointHorn side))

private def value {n : Nat} (point : ((collar A side).domain.diagonal).grade n) : E.grade n :=
  open Classical in
    if old : A.holds point.val.1 then data.wall.apply (⟨point.val.1, old⟩, point.val.2)
    else data.cap.apply point.val.1

private theorem value_wall {n : Nat} (point : ((collar A side).domain.diagonal).grade n) (old : A.holds point.val.1) :
    data.value point = data.wall.apply (⟨point.val.1, old⟩, point.val.2) := by
  unfold value
  rw [dite_eq_left old]

private theorem value_cap {n : Nat} (point : ((collar A side).domain.diagonal).grade n)
    (time : point.val.2.down = constantTime n side) : data.value point = data.cap.apply point.val.1 := by
  unfold value
  by_cases old : A.holds point.val.1
  · rw [dite_eq_left old]
    exact (congrArg (fun t => data.wall.apply (⟨point.val.1, old⟩, ⟨t⟩)) time).trans (data.agrees _)
  · rw [dite_eq_right old]

private def wallAndCap : Simplicial.Map (collar A side).domain.diagonal E where
  apply := data.value
  natural a point := by
    let smaller := (collar A side).domain.diagonal.restrict a point
    change data.value smaller = E.restrict a (data.value point)
    rcases point.property with old | onSide
    · have restricted := A.restrict a point.val.1 old
      rw [data.value_wall point old, data.value_wall smaller restricted]
      exact data.wall.natural a (⟨point.val.1, old⟩, point.val.2)
    · have time := (endpoint_exact side point.val.2.down).mp onSide
      have smallerTime : smaller.val.2.down = constantTime _ side :=
        congrArg a.comp time
      rw [data.value_cap point time, data.value_cap smaller smallerTime]
      exact data.cap.natural a point.val.1

private theorem boundaryProjects : data.wallAndCap.thenMap p =
    (boxMap A (SignatureSimplicialHorn.subobject.{u} (endpointHorn side))).thenMap data.base := by
  apply Simplicial.Map.ext
  intro n point
  change p.apply (data.value point) = data.base.apply point.val
  rcases point.property with old | onSide
  · rw [data.value_wall point old]
    exact data.wallProject ⟨point.val.1, old⟩ point.val.2.down
  · have time := (endpoint_exact side point.val.2.down).mp onSide
    rw [data.value_cap point time]
    exact (data.capProject point.val.1).trans
      (congrArg (fun t => data.base.apply (point.val.1, ⟨t⟩)) time.symm)

structure Lifted where
  line : Simplicial.Map (product D (Δ 1)) E
  project : line.thenMap p = data.base
  readsCap : ∀ {n} (point : D.grade n), line.apply (point, ⟨constantTime n side⟩) = data.cap.apply point
  readsWall : ∀ {n} (point : A.domain.grade n) (time : OrdinalMap n 1),
    line.apply (point.val, ⟨time⟩) = data.wall.apply (point, ⟨time⟩)

def lift (kan : SignatureSimplicialHorn.Kan p) : data.Lifted := by
  let chosen := hornBoxLifts A p (endpointHorn side) kan ⟨data.wallAndCap, data.base, data.boundaryProjects⟩
  refine ⟨chosen.map, chosen.readsBottom, ?_, ?_⟩
  · intro n point
    let onSide : ((collar A side).domain.diagonal).grade n :=
      ⟨(point, ⟨constantTime n side⟩), Or.inr ((endpoint_exact side _).mpr rfl)⟩
    exact (congrArg (fun map => map.apply onSide) chosen.readsTop).trans (data.value_cap onSide rfl)
  · intro n point time
    let onWall : ((collar A side).domain.diagonal).grade n := ⟨(point.val, ⟨time⟩), Or.inl point.property⟩
    exact (congrArg (fun map => map.apply onWall) chosen.readsTop).trans (data.value_wall onWall point.property)

end EndpointBoundary

section Triangle

private def triangleHorn (missing : Fin 3) : Shape := ⟨1, missing⟩

private abbrev faceMap (face : Fin 3) := SignatureSimplicialHorn.omitVertex (n := 1) face

private def vertexTime (n : Nat) (vertex : Fin 3) : OrdinalMap n 2 :=
  ⟨fun _ => vertex, fun _ => Fin.le_refl _⟩

private def triangleVertex (triangle : Simplicial.Map (product D (Δ 2)) E) (vertex : Fin 3) : Simplicial.Map D E :=
  ⟨fun point => triangle.apply (point, ⟨vertexTime _ vertex⟩), fun a point => triangle.natural a (point, ⟨vertexTime _ vertex⟩)⟩

private def triangleEdge (triangle : Simplicial.Map (product D (Δ 2)) E) (face : Fin 3) :
    Homotopy (triangleVertex triangle ((faceMap face).value 0)) (triangleVertex triangle ((faceMap face).value 1)) where
  value point time := triangle.apply (point, ⟨time.comp (faceMap face)⟩)
  zero _ := rfl
  one _ := rfl
  natural a point time := triangle.natural a (point, ⟨time.comp (faceMap face)⟩)

private theorem finThree (value : Fin 3) : value = 0 ∨ value = 1 ∨ value = 2 := by
  have bounded := value.isLt
  by_cases zero : value.val = 0
  · exact Or.inl (Fin.ext zero)
  · by_cases one : value.val = 1
    · exact Or.inr (Or.inl (Fin.ext one))
    · exact Or.inr (Or.inr (Fin.ext (by omega)))

private theorem complementUnique {a b x y : Fin 3} (different : a ≠ b)
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) : x = y := by
  have ab : a.val ≠ b.val := fun t => different (Fin.ext t)
  have xA : x.val ≠ a.val := fun t => xa (Fin.ext t)
  have xB : x.val ≠ b.val := fun t => xb (Fin.ext t)
  have yA : y.val ≠ a.val := fun t => ya (Fin.ext t)
  have yB : y.val ≠ b.val := fun t => yb (Fin.ext t)
  have := a.isLt
  have := b.isLt
  have := x.isLt
  have := y.isLt
  exact Fin.ext (by omega)

private theorem findSide (point : Fin 2) : ∃ side : Bool, point = (constantTime 0 side).value 0 := by
  have bounded := point.isLt
  by_cases zero : point.val = 0
  · exact ⟨false, Fin.ext zero⟩
  · exact ⟨true, Fin.ext (show point.val = 1 by omega)⟩

private def TriangleSides (missing : Fin 3) (vertices : Fin 3 → Simplicial.Map D E) : Type u :=
  ∀ face : Fin 3, face ≠ missing →
    Homotopy (vertices ((faceMap face).value 0)) (vertices ((faceMap face).value 1))

variable {missing : Fin 3} {vertices : Fin 3 → Simplicial.Map D E} (sides : TriangleSides missing vertices)

private def readSide {n : Nat} (point : D.grade n) (time : OrdinalMap n 2) (face : Fin 3)
    (available : face ≠ missing) (avoids : ∀ i, time.value i ≠ face) : E.grade n :=
  (sides face available).value point (SignatureSimplicialHorn.delete time face avoids)

private theorem sideOnVertex {n : Nat} (point : D.grade n) (time : OrdinalMap n 2) (face : Fin 3)
    (available : face ≠ missing) (avoids : ∀ i, time.value i ≠ face) (constant : ∀ i, time.value i = time.value 0) :
    readSide sides point time face available avoids = (vertices (time.value 0)).apply point := by
  let narrow := SignatureSimplicialHorn.delete time face avoids
  have covering := congrArg (fun (a : OrdinalMap n 2) => a.value 0)
    (SignatureSimplicialHorn.delete_omit time face avoids)
  have narrowConstant (i : Fin (n+1)) : narrow.value i = narrow.value 0 := by
    apply Fin.ext
    change (if (time.value i).val < face.val then (time.value i).val else (time.value i).val-1) =
      (if (time.value 0).val < face.val then (time.value 0).val else (time.value 0).val-1)
    rw [constant i]
  obtain ⟨side, reads⟩ := findSide (narrow.value 0)
  have timeReads : narrow = constantTime n side := SignatureSimplicialOrdinals.ext fun i =>
    (narrowConstant i).trans reads
  unfold readSide
  change (sides face available).value point narrow = _
  rw [timeReads]
  cases side with
  | false =>
    change narrow.value 0 = 0 at reads
    change (faceMap face).value (narrow.value 0) = time.value 0 at covering
    rw [reads] at covering
    exact ((sides face available).zero point).trans (congrArg (fun v => (vertices v).apply point) covering)
  | true =>
    change narrow.value 0 = 1 at reads
    change (faceMap face).value (narrow.value 0) = time.value 0 at covering
    rw [reads] at covering
    exact ((sides face available).one point).trans (congrArg (fun v => (vertices v).apply point) covering)

private theorem sideIndependent {n : Nat} (point : D.grade n) (time : OrdinalMap n 2)
    (first next : Fin 3) (firstAvailable : first ≠ missing) (nextAvailable : next ≠ missing)
    (firstAvoids : ∀ i, time.value i ≠ first) (nextAvoids : ∀ i, time.value i ≠ next) :
    readSide sides point time first firstAvailable firstAvoids = readSide sides point time next nextAvailable nextAvoids := by
  by_cases same : first = next
  · subst next
    rfl
  · have constant (i : Fin (n+1)) : time.value i = time.value 0 :=
      complementUnique same (firstAvoids i) (nextAvoids i) (firstAvoids 0) (nextAvoids 0)
    exact (sideOnVertex sides point time first firstAvailable firstAvoids constant).trans
      (sideOnVertex sides point time next nextAvailable nextAvoids constant).symm

private def hornValue {n : Nat} (point : D.grade n)
    (time : (SignatureSimplicialHorn.domain.{u} (triangleHorn missing)).grade n) : E.grade n :=
  readSide sides point time.val.down (Classical.choose time.property)
    (Classical.choose_spec time.property).1 (Classical.choose_spec time.property).2

private theorem hornValue_reads {n : Nat} (point : D.grade n)
    (time : (SignatureSimplicialHorn.domain.{u} (triangleHorn missing)).grade n)
    (face : Fin 3) (available : face ≠ missing) (avoids : ∀ i, time.val.down.value i ≠ face) :
    hornValue sides point time = readSide sides point time.val.down face available avoids :=
  sideIndependent sides point time.val.down _ _ _ _ _ _

private theorem delete_comp {m n : Nat} (a : OrdinalMap m n) (time : OrdinalMap n 2) (face : Fin 3)
    (avoids : ∀ i, time.value i ≠ face) :
    SignatureSimplicialHorn.delete (a.comp time) face (fun i => avoids (a.value i)) =
      a.comp (SignatureSimplicialHorn.delete time face avoids) := rfl

private def hornMap : Simplicial.Map (product D (SignatureSimplicialHorn.domain.{u} (triangleHorn missing))) E where
  apply point := hornValue sides point.1 point.2
  natural a point := by
    let face : Fin 3 := Classical.choose point.2.property
    have available : face ≠ missing := (Classical.choose_spec point.2.property).1
    have avoids : ∀ i, point.2.val.down.value i ≠ face := (Classical.choose_spec point.2.property).2
    change hornValue sides (D.restrict a point.1) ((SignatureSimplicialHorn.domain (triangleHorn missing)).restrict a point.2) =
      E.restrict a (hornValue sides point.1 point.2)
    rw [hornValue_reads sides _ _ face available (fun i => avoids (a.value i)),
      hornValue_reads sides point.1 point.2 face available avoids]
    change (sides face available).value (D.restrict a point.1)
      (SignatureSimplicialHorn.delete (a.comp point.2.val.down) face (fun i => avoids (a.value i))) =
      E.restrict a ((sides face available).value point.1 (SignatureSimplicialHorn.delete point.2.val.down face avoids))
    exact (congrArg ((sides face available).value (D.restrict a point.1))
      (delete_comp a point.2.val.down face avoids)).trans ((sides face available).natural a point.1 _)

private theorem delete_face {n : Nat} (time : OrdinalMap n 1) (face : Fin 3) :
    SignatureSimplicialHorn.delete (time.comp (faceMap face)) face
        (fun i => SignatureSimplicialHorn.omit_avoids face (time.value i)) = time := by
  apply SignatureSimplicialOrdinals.ext
  intro i
  apply Fin.ext
  have identity := congrArg Fin.val (congrArg (fun (shape : OrdinalMap n 2) => shape.value i)
    (SignatureSimplicialHorn.delete_omit (time.comp (faceMap face)) face
      (fun i => SignatureSimplicialHorn.omit_avoids face (time.value i))))
  let read := SignatureSimplicialHorn.delete (time.comp (faceMap face)) face
    (fun i => SignatureSimplicialHorn.omit_avoids face (time.value i))
  change (if (read.value i).val < face.val then (read.value i).val else (read.value i).val+1) =
    (if (time.value i).val < face.val then (time.value i).val else (time.value i).val+1) at identity
  change (read.value i).val = (time.value i).val
  split at identity <;> split at identity <;> omega

private theorem hornFaceRead {n : Nat} (point : D.grade n) (time : OrdinalMap n 1) (face : Fin 3)
    (available : face ≠ missing) :
    (hornMap sides).apply (point, ⟨⟨time.comp (faceMap face)⟩,
      ⟨face, available, fun i => SignatureSimplicialHorn.omit_avoids face (time.value i)⟩⟩) =
      (sides face available).value point time := by
  exact (hornValue_reads sides point _ face available _).trans
    (congrArg ((sides face available).value point) (delete_face time face))

private def triangleTop : Simplicial.Map
    (SignatureSimplicialMonoProduct.union (emptySubobject D)
      (SignatureSimplicialHorn.subobject.{u} (triangleHorn missing))).domain.diagonal E where
  apply point := (hornMap sides).apply (point.val.1, ⟨point.val.2, point.property.elim False.elim id⟩)
  natural a point := (hornMap sides).natural a (point.val.1, ⟨point.val.2, point.property.elim False.elim id⟩)

private structure TriangleFiller (p : Simplicial.Map E B) (base : Simplicial.Map (product D (Δ 2)) B) where
  triangle : Simplicial.Map (product D (Δ 2)) E
  projects : triangle.thenMap p = base
  reads : ∀ face (available : face ≠ missing) {n : Nat} (point : D.grade n) (time : OrdinalMap n 1),
    triangle.apply (point, ⟨time.comp (faceMap face)⟩) = (sides face available).value point time

private def fillTriangle (p : Simplicial.Map E B) (kan : SignatureSimplicialHorn.Kan p)
    (base : Simplicial.Map (product D (Δ 2)) B)
    (compatible : ∀ face (available : face ≠ missing) {n : Nat} (point : D.grade n) (time : OrdinalMap n 1),
      p.apply ((sides face available).value point time) = base.apply (point, ⟨time.comp (faceMap face)⟩)) :
    TriangleFiller sides p base := by
  have agrees : (triangleTop sides).thenMap p =
      (boxMap (emptySubobject D) (SignatureSimplicialHorn.subobject.{u} (triangleHorn missing))).thenMap base := by
    apply Simplicial.Map.ext
    intro n point
    let cap := point.property.elim False.elim id
    have readFirst := (hornValue_reads sides point.val.1 ⟨point.val.2, cap⟩ (Classical.choose cap)
      (Classical.choose_spec cap).1 (Classical.choose_spec cap).2)
    let face := Classical.choose cap
    have available := (Classical.choose_spec cap).1
    have avoids := (Classical.choose_spec cap).2
    let time := SignatureSimplicialHorn.delete point.val.2.down face avoids
    have projects := compatible face available point.val.1 time
    exact (congrArg p.apply readFirst).trans (projects.trans (congrArg
      (fun t : OrdinalMap n 2 => base.apply (point.val.1, ⟨t⟩)) (SignatureSimplicialHorn.delete_omit _ _ _)))
  let lifted := hornBoxLifts (emptySubobject D) p (triangleHorn missing) kan ⟨triangleTop sides, base, agrees⟩
  refine ⟨lifted.map, lifted.readsBottom, ?_⟩
  intro face available n point time
  let fromFace : (SignatureSimplicialMonoProduct.union (emptySubobject D)
      (SignatureSimplicialHorn.subobject.{u} (triangleHorn missing))).domain.diagonal.grade n :=
    ⟨(point, ⟨time.comp (faceMap face)⟩), Or.inr
      ⟨face, available, fun i => SignatureSimplicialHorn.omit_avoids face (time.value i)⟩⟩
  exact (congrArg (fun map => map.apply fromFace) lifted.readsTop).trans (hornFaceRead sides point time face available)

end Triangle

section ComposeHomotopies

private def verticesAt (first middle last : Simplicial.Map D E) (vertex : Fin 3) : Simplicial.Map D E :=
  if vertex = 0 then first else if vertex = 1 then middle else last

private def innerSides {first middle last : Simplicial.Map D E} (front : Homotopy first middle)
    (back : Homotopy middle last) : TriangleSides 1 (verticesAt first middle last) := by
  intro face available
  by_cases zero : face = 0
  · subst face
    exact back
  · have two : face = 2 := (finThree face).elim (fun impossible => (zero impossible).elim)
      (fun remainder => remainder.elim (fun impossible => (available impossible).elim) id)
    subst face
    exact front

private def outerSides {first middle last : Simplicial.Map D E} (diagonal : Homotopy first last)
    (back : Homotopy middle last) : TriangleSides 2 (verticesAt first middle last) := by
  intro face available
  by_cases zero : face = 0
  · subst face
    exact back
  · have one : face = 1 := (finThree face).elim (fun impossible => (zero impossible).elim)
      (fun remainder => remainder.elim id (fun impossible => (available impossible).elim))
    subst face
    exact diagonal

private theorem readsStart {missing : Fin 3} {vertices : Fin 3 → Simplicial.Map D E}
    {sides : TriangleSides missing vertices} {p : Simplicial.Map E B} {base}
    (filled : TriangleFiller sides p base) (face : Fin 3) (available : face ≠ missing) :
    triangleVertex filled.triangle ((faceMap face).value 0) = vertices ((faceMap face).value 0) :=
  Simplicial.Map.ext fun point => (filled.reads face available point (constantTime _ false)).trans ((sides face available).zero point)

private theorem readsEnd {missing : Fin 3} {vertices : Fin 3 → Simplicial.Map D E}
    {sides : TriangleSides missing vertices} {p : Simplicial.Map E B} {base}
    (filled : TriangleFiller sides p base) (face : Fin 3) (available : face ≠ missing) :
    triangleVertex filled.triangle ((faceMap face).value 1) = vertices ((faceMap face).value 1) :=
  Simplicial.Map.ext fun point => (filled.reads face available point (constantTime _ true)).trans ((sides face available).one point)

private def edgeAt (triangle : Simplicial.Map (product D (Δ 2)) E) (face : Fin 3)
    {first last : Simplicial.Map D E} (starts : triangleVertex triangle ((faceMap face).value 0) = first)
    (ends : triangleVertex triangle ((faceMap face).value 1) = last) : Homotopy first last where
  value := (triangleEdge triangle face).value
  zero point := congrArg (fun map => map.apply point) starts
  one point := congrArg (fun map => map.apply point) ends
  natural := (triangleEdge triangle face).natural

private def fillIntoKan {K : KanComplex.{u}} {missing : Fin 3} {vertices : Fin 3 → Simplicial.Map D K.val}
    (sides : TriangleSides missing vertices) :
    TriangleFiller sides (Simplicial.point K.val) (Simplicial.point (product D (Δ 2))) :=
  fillTriangle sides (Simplicial.point K.val) (Classical.choice K.property) (Simplicial.point _) (fun _ _ {_} _ _ => rfl)

private def joinHomotopy {K : KanComplex.{u}} {first middle last : Simplicial.Map D K.val}
    (front : Homotopy first middle) (back : Homotopy middle last) : Homotopy first last :=
  let filled := fillIntoKan (K := K) (innerSides front back)
  edgeAt filled.triangle 1 (readsStart filled 2 (by decide)) (readsEnd filled 0 (by decide))

private def reverseHomotopy {K : KanComplex.{u}} {first last : Simplicial.Map D K.val}
    (path : Homotopy first last) : Homotopy last first :=
  let filled := fillIntoKan (K := K) (outerSides (constantHomotopy last) path)
  edgeAt filled.triangle 2 (readsStart filled 1 (by decide)) (readsStart filled 0 (by decide))

theorem zigzagHasHomotopy {K : KanComplex.{u}} {first last : Simplicial.Map D K.val} (z : Zigzag first last) :
    Nonempty (Homotopy first last) := by
  induction z with
  | refl f => exact ⟨constantHomotopy f⟩
  | forward h => exact ⟨h⟩
  | backward h => exact ⟨reverseHomotopy (K := K) h⟩
  | trans _ _ first next =>
    obtain ⟨first⟩ := first
    obtain ⟨next⟩ := next
    exact ⟨joinHomotopy (K := K) first next⟩

end ComposeHomotopies

section Fibration

variable (p : Simplicial.Map E B) (kan : SignatureSimplicialHorn.Kan p)

private def endpointMap (line : Simplicial.Map (product D (Δ 1)) E) (side : Bool) : Simplicial.Map D E :=
  ⟨fun point => line.apply (point, ⟨constantTime _ side⟩), fun a point => line.natural a (point, ⟨constantTime _ side⟩)⟩

private structure Strictified (original : Simplicial.Map B E) where
  sectionMap : Simplicial.Map B E
  split : sectionMap.thenMap p = Simplicial.Map.identity B
  changes : Homotopy original sectionMap

private def strictify (back : Simplicial.Map B E)
    (right : Homotopy (back.thenMap p) (Simplicial.Map.identity B)) : Strictified p back := by
  let data : EndpointBoundary p (emptySubobject B) false :=
    ⟨homotopyMap right, back, emptyCylinder B E 1, fun point => point.property.elim,
      fun point => (right.zero point).symm, fun point _ => point.property.elim⟩
  let lifted := data.lift kan
  let newSection := endpointMap lifted.line true
  have split : newSection.thenMap p = Simplicial.Map.identity B :=
    Simplicial.Map.ext fun point => (congrArg (fun map => map.apply (point, ⟨constantTime _ true⟩))
      lifted.project).trans (right.one point)
  exact ⟨newSection, split, ⟨fun point time => lifted.line.apply (point, ⟨time⟩),
    lifted.readsCap, fun _ => rfl, fun a point time => lifted.line.natural a (point, ⟨time⟩)⟩⟩

structure VerticalContraction where
  sectionMap : Simplicial.Map B E
  split : sectionMap.thenMap p = Simplicial.Map.identity B
  contraction : Homotopy (p.thenMap sectionMap) (Simplicial.Map.identity E)
  projectsStationary : ∀ {n} (point : E.grade n) (time : OrdinalMap n 1),
    p.apply (contraction.value point time) = p.apply point

private def contractVertically (baseKan : Nonempty (SignatureSimplicialHorn.Kan (Simplicial.point B)))
    (sectionMap : Simplicial.Map B E) (split : sectionMap.thenMap p = Simplicial.Map.identity B)
    (contraction : Homotopy (p.thenMap sectionMap) (Simplicial.Map.identity E)) : VerticalContraction p := by
  let projected : Homotopy p p :=
    ⟨fun point time => p.apply (contraction.value point time),
      fun point => (congrArg p.apply (contraction.zero point)).trans
        (congrArg (fun map => map.apply (p.apply point)) split),
      fun point => congrArg p.apply (contraction.one point),
      fun a point time => (congrArg p.apply (contraction.natural a point time)).trans
        (p.natural a (contraction.value point time))⟩
  let downstairs := fillIntoKan (K := ⟨B, baseKan⟩) (outerSides (constantHomotopy p) projected)
  let inverseLoop : Homotopy p p :=
    edgeAt downstairs.triangle 2 (readsStart downstairs 1 (by decide)) (readsStart downstairs 0 (by decide))
  let upstairs := innerSides (SignatureSimplicialHomotopyCategory.Homotopy.postcompose inverseLoop sectionMap) contraction
  have compatible (face : Fin 3) (available : face ≠ 1) {n : Nat} (point : E.grade n) (time : OrdinalMap n 1) :
      p.apply ((upstairs face available).value point time) =
        downstairs.triangle.apply (point, ⟨time.comp (faceMap face)⟩) := by
    rcases finThree face with rfl | rfl | rfl
    · change projected.value point time = _
      exact (downstairs.reads 0 (by decide) point time).symm
    · exact (available rfl).elim
    · change p.apply (sectionMap.apply (inverseLoop.value point time)) = inverseLoop.value point time
      exact congrArg (fun map => map.apply (inverseLoop.value point time)) split
  let filled := fillTriangle upstairs p kan downstairs.triangle compatible
  let vertical := edgeAt filled.triangle 1 (readsStart filled 2 (by decide)) (readsEnd filled 0 (by decide))
  refine ⟨sectionMap, split, vertical, fun point time => ?_⟩
  exact (congrArg (fun map => map.apply (point, ⟨time.comp (faceMap 1)⟩)) filled.projects).trans
    (downstairs.reads 1 (by decide) point time)

private theorem inverseRepresented {K L : KanComplex.{u}} (map : Simplicial.Map K.val L.val)
    (inverse : Inverse (E := SignatureSimplicialKanHomotopyCategory.category)
      (a := K) (b := L) (homClass map)) :
    ∃ back : Simplicial.Map L.val K.val, Zigzag (map.thenMap back) (Simplicial.Map.identity K.val) ∧
      Zigzag (back.thenMap map) (Simplicial.Map.identity L.val) := by
  obtain ⟨back, reads⟩ := Quotient.exists_rep inverse.inv
  have left := inverse.forward_inv
  have right := inverse.inv_forward
  change SignatureSimplicialHomotopyCategory.compose (homClass map) inverse.inv = homClass (Simplicial.Map.identity _) at left
  change SignatureSimplicialHomotopyCategory.compose inverse.inv (homClass map) = homClass (Simplicial.Map.identity _) at right
  rw [← reads] at left right
  exact ⟨back, homClass_eq_iff.mp left, homClass_eq_iff.mp right⟩

omit p kan in
/-- Replace a quotient inverse by a strict section and a contraction
    whose image under the original fibration is pointwise constant. -/
def verticalOfInverse {K L : KanComplex.{u}} (p : Simplicial.Map K.val L.val) (kan : SignatureSimplicialHorn.Kan p)
    (inverse : Inverse (E := SignatureSimplicialKanHomotopyCategory.category)
      (a := K) (b := L) (SignatureSimplicialKanHomotopyCategory.quotient.map p)) : VerticalContraction p := by
  let represented := inverseRepresented p inverse
  let back := Classical.choose represented
  have laws := Classical.choose_spec represented
  let chosen := strictify p kan back (Classical.choice (zigzagHasHomotopy (K := L) laws.2))
  have left : Zigzag (p.thenMap chosen.sectionMap) (Simplicial.Map.identity K.val) :=
    (Zigzag.backward (SignatureSimplicialHomotopyCategory.Homotopy.precompose chosen.changes p)).trans laws.1
  exact contractVertically p kan L.property chosen.sectionMap chosen.split
    (Classical.choice (zigzagHasHomotopy (K := K) left))

open SignatureSimplicialMonoProduct (image imageRead imageName imageName_read)

def liftsOfVertical (vertical : VerticalContraction p) {W Z : Simplicial.{u}} (i : Simplicial.Map W Z)
    (mono : ∀ n, Function.Injective (i.apply (n := n))) : Lifts i p := fun square => by
  let wallRead := (imageRead i mono).thenMap square.top
  let cap := square.bottom.thenMap vertical.sectionMap
  have matching {n} (point : (image i).domain.grade n) : p.apply (wallRead.apply point) = square.bottom.apply point.val := by
    have agree := congrArg (fun map => map.apply ((imageRead i mono).apply point)) square.commutes
    have exactRead : i.apply ((imageRead i mono).apply point) = point.val := Classical.choose_spec point.property
    exact agree.trans (congrArg square.bottom.apply exactRead)
  let input : EndpointBoundary p (image i) false :=
    { base := homotopyMap (constantHomotopy square.bottom)
      cap := cap
      wall := homotopyMap (SignatureSimplicialHomotopyCategory.Homotopy.precompose vertical.contraction wallRead)
      agrees := fun point => (vertical.contraction.zero (wallRead.apply point)).trans
        (congrArg vertical.sectionMap.apply (matching point))
      capProject := fun point => congrArg (fun map => map.apply (square.bottom.apply point)) vertical.split
      wallProject := fun point time => (vertical.projectsStationary (wallRead.apply point) time).trans (matching point) }
  let filled := input.lift kan
  let proposed := endpointMap filled.line true
  refine ⟨proposed, Simplicial.Map.ext fun point => ?_, Simplicial.Map.ext fun point => ?_⟩
  · let named := (imageName i).apply point
    exact (filled.readsWall named (constantTime _ true)).trans
      ((vertical.contraction.one (wallRead.apply named)).trans
        (congrArg (fun map : Simplicial.Map W W => square.top.apply (map.apply point)) (imageName_read i mono)))
  · exact congrArg (fun map => map.apply (point, ⟨constantTime _ true⟩)) filled.project

omit p kan in
/-- A Kan fibration between Kan complexes whose original map is
    invertible in the Kan homotopy quotient lifts against every mono. -/
def liftsOfInverse {K L : KanComplex.{u}} (p : Simplicial.Map K.val L.val) (kan : SignatureSimplicialHorn.Kan p)
    (inverse : Inverse (E := SignatureSimplicialKanHomotopyCategory.category)
      (a := K) (b := L) (SignatureSimplicialKanHomotopyCategory.quotient.map p))
    {W Z : Simplicial.{u}} (i : Simplicial.Map W Z) (mono : ∀ n, Function.Injective (i.apply (n := n))) :
    Lifts i p :=
  liftsOfVertical p kan (verticalOfInverse p kan inverse) i mono

end Fibration

end
end NatCubical.Glue.Sections.SignatureSimplicialKanFibrationInversion
