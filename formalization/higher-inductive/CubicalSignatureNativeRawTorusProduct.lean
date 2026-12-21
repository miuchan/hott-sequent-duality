import CubicalSignatureNativeAttachmentMappingFamilies
import CubicalSignatureNativePrefixCellAttachmentCubes
import CubicalSignatureNativeClockEndpoints
import CubicalSignatureNativeSquareBoundaryChart

namespace NatCubical.Glue.Sections.SignatureNativeRawTorusProduct

open BoundSides (CubeSub)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff endPosition_restrict)
open RelativeMapHomotopy (endPosition)
open SignatureNativeGuardedCellFilling (faceContext inclusion pullFace)
open SignatureNativeGuardedCellCorners (onePoint precompose)
open SignatureNativePrefixRelativeMapSpaces (Product fst snd tensor)
open SignatureNativePrefixCellAttachment (Identify pushout seed cell glue descend)
open SignatureNativeTorusSquareCubeChart (fuse fuse_restrict fuse_tick fuse_exterior fuse_split)
open SignatureNativeUniverseCotensors (exterior clocks join clocks_join)
open SignatureNativeRecursiveLoopCell (ends ends_allowed)
open SignatureAlgebraMapCubes (Parameters)
open SignatureNativePointedChoiceFilling (Cube maps)
open SignatureNativePrefixCellAttachmentCubes (descendProduct descendProduct_seed descendProduct_cell product_ext)
open PrincipalMatching.DecodedConstructors.RepresentableSeedCubes (cubeParameters)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

abbrev Ends := faceContext clockGuard.{u}

def toVertex : Map Ends.{u} onePoint.{u+1} := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

abbrev Circle := pushout (inclusion clockGuard.{u}) toVertex

abbrev vertex : Map onePoint.{u+1} Circle.{u} := seed (inclusion clockGuard) toVertex

abbrev clock : Map Clock.{u} Circle.{u} := cell (inclusion clockGuard) toVertex

def signed {d : Nat} (side : Bool) : Clock.{u}.At d := ⟨endPosition side⟩

theorem signed_restrict {d e : Nat} (side : Bool) (sub : CubeSub d e) :
    Clock.{u}.restrict (signed side) sub = signed side :=
  congrArg ULift.up (endPosition_restrict side sub)

theorem signed_onFace {d : Nat} (side : Bool) : clockGuard.{u}.Holds (signed (d := d) side) :=
  (clockGuard_iff _).mpr ⟨side, rfl⟩

theorem clock_vertex {d : Nat} (point : Clock.{u}.At d) (active : clockGuard.Holds point) :
    clock.apply point = vertex.apply PUnit.unit :=
  (congrArg (fun map => map.apply ⟨point, active⟩) (glue (inclusion clockGuard) toVertex)).symm

theorem clock_end {d : Nat} (side : Bool) :
    clock.apply (signed (d := d) side) = vertex.apply PUnit.unit :=
  clock_vertex _ (signed_onFace side)

theorem clock_vertex_iff {d : Nat} (point : Clock.{u}.At d) :
    clock.apply point = vertex.apply PUnit.unit ↔ clockGuard.Holds point := by
  refine ⟨fun same => ?_, clock_vertex point⟩
  obtain ⟨guard, found, -⟩ := (SignatureNativePrefixCellAttachment.seed_cell_iff (inclusion clockGuard) toVertex
    (fun _ _ _ => Subtype.ext) PUnit.unit point).mp same.symm
  exact found ▸ guard.property

abbrev CirclePair := Product Circle.{u} Circle.{u}

/-- The two axes meet at exactly the original common vertex. -/
def Wedge : Presheaf.{u+1} :=
  (⟨fun xy : CirclePair.At _ => xy.1 = vertex.apply PUnit.unit ∨ xy.2 = vertex.apply PUnit.unit,
    fun {d e xy} active (sub : CubeSub d e) => by
      change Circle.restrict xy.1 sub = vertex.apply PUnit.unit ∨
        Circle.restrict xy.2 sub = vertex.apply PUnit.unit
      exact active.imp (fun same => congrArg (fun x => Circle.restrict x sub) same)
        (fun same => congrArg (fun y => Circle.restrict y sub) same)⟩ : Face CirclePair).context

def wedgeInclusion : Map Wedge.{u} CirclePair.{u} := ⟨Subtype.val, fun _ _ => rfl⟩

def sharedPoint : Map onePoint.{u+1} Wedge.{u} :=
  ⟨fun _ => ⟨(vertex.apply PUnit.unit, vertex.apply PUnit.unit), .inl rfl⟩, fun _ _ => rfl⟩

def firstAxis : Map Circle.{u} Wedge.{u} :=
  ⟨fun value => ⟨(value, vertex.apply PUnit.unit), .inr rfl⟩, fun _ _ => rfl⟩

def secondAxis : Map Circle.{u} Wedge.{u} :=
  ⟨fun value => ⟨(vertex.apply PUnit.unit, value), .inl rfl⟩, fun _ _ => rfl⟩

theorem firstAxis_vertex : vertex.thenMap firstAxis = sharedPoint.{u} := rfl
theorem secondAxis_vertex : vertex.thenMap secondAxis = sharedPoint.{u} := rfl

section WedgeUniversal

variable {E : Presheaf.{u+1}} (left right : Map Circle.{u} E)
  (agree : vertex.thenMap left = vertex.thenMap right)

private noncomputable def onAxis {d : Nat} (point : Wedge.{u}.At d) : E.At d := by
  classical
  exact if point.val.1 = vertex.apply PUnit.unit then right.apply point.val.2 else left.apply point.val.1

/-- The two axes really form the pushout of the two circles over
    their common point, independently of the subsequent square. -/
def wedgeDescend : Map Wedge.{u} E where
  apply := onAxis left right
  natural := by
    intro d e point sub
    classical
    let moved := Wedge.restrict point sub
    change E.restrict (onAxis left right point) sub = onAxis left right moved
    have leftRead (atVertex : point.val.1 = vertex.apply PUnit.unit) :
        moved.val.1 = vertex.apply PUnit.unit :=
      congrArg (fun x => Circle.restrict x sub) atVertex
    by_cases atVertex : point.val.1 = vertex.apply PUnit.unit
    · rw [onAxis, ite_eq_left atVertex, onAxis, ite_eq_left (leftRead atVertex)]
      exact right.natural point.val.2 sub
    · have rightAt := point.property.resolve_left atVertex
      have rightNow : moved.val.2 = vertex.apply PUnit.unit :=
        congrArg (fun y => Circle.restrict y sub) rightAt
      have atBoth : left.apply (d := e) (vertex.apply PUnit.unit) = right.apply (d := e) (vertex.apply PUnit.unit) :=
        congrArg (fun (map : Map onePoint.{u+1} E) => map.apply (d := e) PUnit.unit) agree
      by_cases arrived : moved.val.1 = vertex.apply PUnit.unit
      · have read : left.apply moved.val.1 = right.apply moved.val.2 :=
          (congrArg left.apply arrived).trans (atBoth.trans (congrArg right.apply rightNow).symm)
        rw [onAxis, ite_eq_right atVertex, onAxis, ite_eq_left arrived]
        exact (left.natural point.val.1 sub).trans read
      · rw [onAxis, ite_eq_right atVertex, onAxis, ite_eq_right arrived]
        exact left.natural point.val.1 sub

theorem wedgeDescend_first : firstAxis.thenMap (wedgeDescend left right agree) = left := by
  classical
  apply Map.equal_of_apply_eq
  intro d point
  change onAxis left right (firstAxis.apply point) = _
  unfold onAxis
  split
  · rename_i atVertex
    exact (congrArg (fun (map : Map onePoint.{u+1} E) => map.apply (d := d) PUnit.unit) agree).symm.trans
      (congrArg left.apply atVertex).symm
  · rfl

theorem wedgeDescend_second : secondAxis.thenMap (wedgeDescend left right agree) = right := by
  classical
  apply Map.equal_of_apply_eq
  intro d point
  change onAxis left right (secondAxis.apply point) = _
  exact ite_eq_left rfl

theorem wedge_ext {first next : Map Wedge.{u} E}
    (onFirst : firstAxis.thenMap first = firstAxis.thenMap next)
    (onSecond : secondAxis.thenMap first = secondAxis.thenMap next) : first = next := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point.property with atSecond | atFirst
  · have same : secondAxis.apply point.val.2 = point := Subtype.ext (Prod.ext atSecond.symm rfl)
    exact (congrArg first.apply same.symm).trans
      ((congrArg (fun map => map.apply point.val.2) onSecond).trans (congrArg next.apply same))
  · have same : firstAxis.apply point.val.1 = point := Subtype.ext (Prod.ext rfl atFirst.symm)
    exact (congrArg first.apply same.symm).trans
      ((congrArg (fun map => map.apply point.val.1) onFirst).trans (congrArg next.apply same))

theorem wedgeDescend_unique (candidate : Map Wedge.{u} E)
    (onFirst : firstAxis.thenMap candidate = left) (onSecond : secondAxis.thenMap candidate = right) :
    candidate = wedgeDescend left right agree :=
  wedge_ext (onFirst.trans (wedgeDescend_first left right agree).symm)
    (onSecond.trans (wedgeDescend_second left right agree).symm)

end WedgeUniversal

section ProductUniversal

variable {S Q E : Presheaf.{u+1}}

private def productProbe {d : Nat} (site : S.At d) : Map (Parameters Q d) (Product S Q) where
  apply point := ((nameMap site).apply point.2, point.1)
  natural point sub := Prod.ext ((nameMap site).natural point.2 sub) rfl

private def transpose (value : Map (Product S Q) E) : Map S (maps Q E) where
  apply site := (productProbe site).thenMap value
  natural site sub := by
    apply Map.equal_of_apply_eq
    intro e point
    exact congrArg value.apply (Prod.ext
      (congrArg (fun map => map.apply point.2) (nameMap_restrict site sub).symm) rfl)

private def untranspose (named : Map S (maps Q E)) : Map (Product S Q) E where
  apply {d} point := (named.apply point.1).apply (point.2, genericCube d)
  natural := by
    intro d e point sub
    exact ((named.apply point.1).natural (point.2, genericCube d) sub).trans
      ((congrArg (fun tick => (named.apply point.1).apply (Q.restrict point.2 sub, tick))
        (Russell.generic_restrict sub)).trans
      (congrArg (fun cube : Cube Q E e => cube.apply (Q.restrict point.2 sub, genericCube e))
        (named.natural point.1 sub)))

private theorem untranspose_transpose (value : Map (Product S Q) E) :
    untranspose (transpose value) = value :=
  Map.equal_of_apply_eq fun point => congrArg value.apply (Prod.ext (nameMap_generic point.1) rfl)

variable (left right : Map (Product Circle.{u} Q) E)
  (agree : (tensor vertex (Map.identityMap Q)).thenMap left = (tensor vertex (Map.identityMap Q)).thenMap right)

include agree in
private theorem transposes_agree : vertex.thenMap (transpose left) = vertex.thenMap (transpose right) := by
  apply Map.equal_of_apply_eq
  intro d point
  cases point
  apply Map.equal_of_apply_eq
  rintro e ⟨parameter, tick⟩
  induction tick using Quot.ind with
  | mk move =>
    exact congrArg (fun map => map.apply (PUnit.unit, parameter)) agree

/-- The strict wedge pushout with an arbitrary exterior parameter.
    Both original inclusions retain that parameter. -/
def wedgeDescendProduct : Map (Product Wedge.{u} Q) E :=
  untranspose (wedgeDescend (transpose left) (transpose right) (transposes_agree left right agree))

theorem wedgeDescendProduct_first : (tensor firstAxis (Map.identityMap Q)).thenMap (wedgeDescendProduct left right agree) = left :=
  (congrArg untranspose (wedgeDescend_first (transpose left) (transpose right) (transposes_agree left right agree))).trans
    (untranspose_transpose left)

theorem wedgeDescendProduct_second : (tensor secondAxis (Map.identityMap Q)).thenMap (wedgeDescendProduct left right agree) = right :=
  (congrArg untranspose (wedgeDescend_second (transpose left) (transpose right) (transposes_agree left right agree))).trans
    (untranspose_transpose right)

theorem wedgeProduct_ext {first next : Map (Product Wedge.{u} Q) E}
    (onFirst : (tensor firstAxis (Map.identityMap Q)).thenMap first = (tensor firstAxis (Map.identityMap Q)).thenMap next)
    (onSecond : (tensor secondAxis (Map.identityMap Q)).thenMap first = (tensor secondAxis (Map.identityMap Q)).thenMap next) :
    first = next := by
  have compare (axis : Map Circle.{u} Wedge.{u})
      (same : (tensor axis (Map.identityMap Q)).thenMap first = (tensor axis (Map.identityMap Q)).thenMap next) :
      axis.thenMap (transpose first) = axis.thenMap (transpose next) := by
    apply Map.equal_of_apply_eq
    intro d point
    apply Map.equal_of_apply_eq
    intro e input
    let source := (nameMap point).apply input.2
    have natural : (nameMap (axis.apply point)).apply input.2 = axis.apply ((nameMap point).apply input.2) := by
      induction input.2 using Quot.ind with
      | mk move => exact axis.natural point move
    change first.apply ((nameMap (axis.apply point)).apply input.2, input.1) =
      next.apply ((nameMap (axis.apply point)).apply input.2, input.1)
    have along : first.apply (axis.apply source, input.1) = next.apply (axis.apply source, input.1) :=
      congrArg (fun map => map.apply (source, input.1)) same
    exact (congrArg (fun x => first.apply (x, input.1)) natural).trans
      (along.trans (congrArg (fun x => next.apply (x, input.1)) natural).symm)
  have same := wedge_ext (compare firstAxis onFirst) (compare secondAxis onSecond)
  exact (untranspose_transpose first).symm.trans ((congrArg untranspose same).trans (untranspose_transpose next))

end ProductUniversal

section CubeUniversal

variable {E : Presheaf.{u+1}} {d : Nat}

def liftParameters (S : Presheaf.{u+1}) (d : Nat) :
    Map (Parameters S d) (Product S (cubeParameters.{u+1} d)) :=
  ⟨fun point => (point.1, ULift.up point.2), fun _ _ => rfl⟩

def unliftParameters (S : Presheaf.{u+1}) (d : Nat) :
    Map (Product S (cubeParameters.{u+1} d)) (Parameters S d) :=
  ⟨fun point => (point.1, point.2.down), fun _ _ => rfl⟩

variable (left right : Cube Circle.{u} E d)
  (agree : (precompose vertex E).apply left = (precompose vertex E).apply right)

/-- Name the whole wedge cube from its two parameterized circle maps. -/
def wedgeCube : Cube Wedge.{u} E d :=
  (liftParameters Wedge d).thenMap (wedgeDescendProduct
    ((unliftParameters Circle d).thenMap left) ((unliftParameters Circle d).thenMap right)
    (congrArg (unliftParameters onePoint d).thenMap agree))

theorem wedgeCube_first : (precompose firstAxis E).apply (wedgeCube left right agree) = left :=
  congrArg (liftParameters Circle d).thenMap (wedgeDescendProduct_first
    ((unliftParameters Circle d).thenMap left) ((unliftParameters Circle d).thenMap right)
    (congrArg (unliftParameters onePoint d).thenMap agree))

theorem wedgeCube_second : (precompose secondAxis E).apply (wedgeCube left right agree) = right :=
  congrArg (liftParameters Circle d).thenMap (wedgeDescendProduct_second
    ((unliftParameters Circle d).thenMap left) ((unliftParameters Circle d).thenMap right)
    (congrArg (unliftParameters onePoint d).thenMap agree))

theorem wedgeCube_ext {first next : Cube Wedge.{u} E d}
    (onFirst : (precompose firstAxis E).apply first = (precompose firstAxis E).apply next)
    (onSecond : (precompose secondAxis E).apply first = (precompose secondAxis E).apply next) : first = next :=
  congrArg (liftParameters Wedge d).thenMap (wedgeProduct_ext
    (first := (unliftParameters Wedge d).thenMap first) (next := (unliftParameters Wedge d).thenMap next)
    (congrArg (unliftParameters Circle d).thenMap onFirst)
    (congrArg (unliftParameters Circle d).thenMap onSecond))

variable {K D S : Presheaf.{u+1}} (under : Map K D) (boundary : Map K S)
  (old : Cube S E d) (added : Cube D E d)
  (fits : (precompose boundary E).apply old = (precompose under E).apply added)

abbrev attachmentCube := SignatureNativeAttachmentMappingFamilies.joinCube (E := E) under boundary old added fits

abbrev circleDescend (point : Cube onePoint.{u+1} E d) (loop : Cube Clock.{u} E d)
    (endsAtPoint : (precompose toVertex E).apply point = (precompose (inclusion clockGuard) E).apply loop) :
    Cube Circle.{u} E d :=
  attachmentCube (inclusion clockGuard) toVertex point loop endsAtPoint

end CubeUniversal

abbrev ClockSquare := Product Clock.{u} Clock.{u}

def squareBoundary : CofibrantParameterFace Cofibrations.original ClockSquare.{u} :=
  (pullFace clockGuard (fst Clock Clock)).union (pullFace clockGuard (snd Clock Clock))

abbrev Boundary := faceContext squareBoundary.{u}

abbrev boundaryInclusion : Map Boundary.{u} ClockSquare.{u} := inclusion squareBoundary

def quotientSquare : Map ClockSquare.{u} CirclePair.{u} := tensor clock clock

def boundaryToWedge : Map Boundary.{u} Wedge.{u} where
  apply point := ⟨quotientSquare.apply point.val, point.property.imp (clock_vertex _) (clock_vertex _)⟩
  natural point sub := Subtype.ext (quotientSquare.natural point.val sub)

/-- Attach one whole square. Its opposite k-faces trace the first
    written loop, and its opposite j-faces trace the second one. -/
abbrev Torus := pushout boundaryInclusion.{u} boundaryToWedge

abbrev wedge : Map Wedge.{u} Torus.{u} := seed boundaryInclusion boundaryToWedge

abbrev square : Map ClockSquare.{u} Torus.{u} := cell boundaryInclusion boundaryToWedge

abbrev torusVertex : Map onePoint.{u+1} Torus.{u} := sharedPoint.thenMap wedge
abbrev firstLoop : Map Clock.{u} Torus.{u} := clock.thenMap (firstAxis.thenMap wedge)
abbrev secondLoop : Map Clock.{u} Torus.{u} := clock.thenMap (secondAxis.thenMap wedge)

def kFace (side : Bool) : Map Clock.{u} ClockSquare.{u} :=
  ⟨fun x => (x, signed side), fun _ sub => Prod.ext rfl (signed_restrict side sub)⟩

def jFace (side : Bool) : Map Clock.{u} ClockSquare.{u} :=
  ⟨fun y => (signed side, y), fun _ sub => Prod.ext (signed_restrict side sub) rfl⟩

theorem square_k (side : Bool) : (kFace side).thenMap square = firstLoop.{u} := by
  apply Map.equal_of_apply_eq
  intro d x
  let point : Boundary.{u}.At d := ⟨(x, signed side), .inr (signed_onFace.{u} side)⟩
  refine (congrArg (fun map => map.apply point) (glue boundaryInclusion boundaryToWedge)).symm.trans ?_
  exact congrArg wedge.apply (Subtype.ext (Prod.ext rfl (clock_end side)))

theorem square_j (side : Bool) : (jFace side).thenMap square = secondLoop.{u} := by
  apply Map.equal_of_apply_eq
  intro d y
  let point : Boundary.{u}.At d := ⟨(signed side, y), .inl (signed_onFace.{u} side)⟩
  refine (congrArg (fun map => map.apply point) (glue boundaryInclusion boundaryToWedge)).symm.trans ?_
  exact congrArg wedge.apply (Subtype.ext (Prod.ext (clock_end side) rfl))

/-- The forward map is the literal pushout map on the vertex, axes,
    and all generalized cubes of the attached square. -/
def toProduct : Map Torus.{u} CirclePair.{u} :=
  descend boundaryInclusion boundaryToWedge wedgeInclusion quotientSquare rfl

theorem toProduct_wedge : wedge.thenMap toProduct = wedgeInclusion.{u} := rfl
theorem toProduct_square : square.thenMap toProduct = quotientSquare.{u} := rfl

private abbrev Raw (d : Nat) := (onePoint.{u+1}).At d ⊕ Clock.{u}.At d

private def representative {d : Nat} : Raw.{u} d → Clock.{u}.At d
  | .inl _ => signed false
  | .inr tick => tick

private theorem guard_signed {d : Nat} (guard : Ends.{u}.At d) : ∃ side, guard.val = signed side := by
  obtain ⟨side, found⟩ := (clockGuard_iff.{u} guard.val.down).mp guard.property
  exact ⟨side, ULift.ext found⟩

private theorem clock_representative {d : Nat} (site : Raw.{u} d) :
    clock.apply (representative site) = (Quot.mk (Identify (inclusion clockGuard) toVertex) site : Circle.{u}.At d) := by
  cases site with
  | inl point =>
    cases point
    exact clock_end false
  | inr tick => rfl

theorem clock_surjective (d : Nat) : Function.Surjective (@clock.{u}.apply d) := by
  intro point
  induction point using Quot.ind with
  | mk site => exact ⟨representative site, clock_representative site⟩

private theorem square_change_right {d : Nat} (x : Clock.{u}.At d) (guard : Ends.{u}.At d) :
    square.apply (x, signed false) = square.apply (x, guard.val) := by
  obtain ⟨side, named⟩ := guard_signed guard
  rw [named]
  exact (congrArg (fun map => map.apply x) (square_k false)).trans
    (congrArg (fun map => map.apply x) (square_k side)).symm

private theorem square_change_left {d : Nat} (y : Clock.{u}.At d) (guard : Ends.{u}.At d) :
    square.apply (signed false, y) = square.apply (guard.val, y) := by
  obtain ⟨side, named⟩ := guard_signed guard
  rw [named]
  exact (congrArg (fun map => map.apply y) (square_j false)).trans
    (congrArg (fun map => map.apply y) (square_j side)).symm

private def squareWithRight {d : Nat} (x : Clock.{u}.At d) (y : Circle.{u}.At d) : Torus.{u}.At d :=
  Quot.lift (fun site => square.apply (x, representative site))
    (fun _ _ same => by cases same with | guard guard => exact square_change_right x guard) y

private def squareWithQuotients {d : Nat} (xy : CirclePair.{u}.At d) : Torus.{u}.At d :=
  Quot.lift (fun site => squareWithRight (representative site) xy.2)
    (fun _ _ same => by
      cases same with
      | guard guard =>
        change squareWithRight (signed false) xy.2 = squareWithRight guard.val xy.2
        generalize xy.2 = y
        induction y using Quot.ind with
        | mk site => exact square_change_left (representative site) guard) xy.1

/-- Quotient descent in the two clock coordinates uses the four
    original edges. No extra identifications of interiors are needed. -/
def fromProduct : Map CirclePair.{u} Torus.{u} where
  apply := squareWithQuotients
  natural := by
    rintro d e ⟨x, y⟩ sub
    induction x using Quot.ind with
    | mk x =>
      induction y using Quot.ind with
      | mk y =>
        cases x <;> cases y
        · exact (square.natural _ sub).trans (congrArg square.apply
            (Prod.ext (signed_restrict false sub) (signed_restrict false sub)))
        · exact (square.natural _ sub).trans (congrArg square.apply (Prod.ext (signed_restrict false sub) rfl))
        · exact (square.natural _ sub).trans (congrArg square.apply (Prod.ext rfl (signed_restrict false sub)))
        · exact square.natural _ sub

theorem fromProduct_square : quotientSquare.thenMap fromProduct = square.{u} := rfl

theorem fromProduct_wedge : wedgeInclusion.thenMap fromProduct = wedge.{u} := by
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨x, foundX⟩ := clock_surjective d point.val.1
  obtain ⟨y, foundY⟩ := clock_surjective d point.val.2
  have matchPair : quotientSquare.apply (x, y) = point.val := Prod.ext foundX foundY
  have inside : squareBoundary.Holds (x, y) := point.property.imp
    (fun h => (clock_vertex_iff x).mp (foundX.trans h))
    (fun h => (clock_vertex_iff y).mp (foundY.trans h))
  let original : Boundary.{u}.At d := ⟨(x, y), inside⟩
  exact (congrArg fromProduct.apply matchPair.symm).trans
    ((congrArg (fun map => map.apply original) (glue boundaryInclusion boundaryToWedge)).symm.trans
      (congrArg wedge.apply (Subtype.ext matchPair)))

/-- The complete raw torus is the categorical presheaf product of
    the two one-loop pushouts, retaining the order of the loops. -/
def productIso : Iso Torus.{u} CirclePair.{u} where
  forward := toProduct
  backward := fromProduct
  backward_forward site := by
    induction site using Quot.ind with
    | mk site =>
      cases site with
      | inl x => exact congrArg (fun map => map.apply x) fromProduct_wedge
      | inr _ => rfl
  forward_backward site := by
    obtain ⟨x, foundX⟩ := clock_surjective _ site.1
    obtain ⟨y, foundY⟩ := clock_surjective _ site.2
    have matchPair : quotientSquare.apply (x, y) = site := Prod.ext foundX foundY
    exact (congrArg ((fromProduct.thenMap toProduct).apply) matchPair.symm).trans matchPair

/-- The actual written loop maps and square determine every map out
    of the raw torus, on all generalized probes. -/
theorem map_ext {E : Presheaf.{u+1}} {first next : Map Torus.{u} E}
    (onFirst : firstLoop.thenMap first = firstLoop.thenMap next)
    (onSecond : secondLoop.thenMap first = secondLoop.thenMap next)
    (onSquare : square.thenMap first = square.thenMap next) : first = next := by
  refine SignatureNativePrefixCellAttachment.ext boundaryInclusion boundaryToWedge ?_ onSquare
  apply wedge_ext
  · apply Map.equal_of_apply_eq
    intro d point
    obtain ⟨tick, rfl⟩ := clock_surjective d point
    exact congrArg (fun map => map.apply tick) onFirst
  · apply Map.equal_of_apply_eq
    intro d point
    obtain ⟨tick, rfl⟩ := clock_surjective d point
    exact congrArg (fun map => map.apply tick) onSecond

/-- The square is the actual rank-two representable. The first
    coordinate is older (j) and the second coordinate is newest (k). -/
def geometricSquare : Iso ClockSquare.{u} (cubeParameters.{u+1} 2) where
  forward := ⟨fun point => ⟨fuse point.2.down point.1.down⟩, fun point sub =>
    congrArg ULift.up (fuse_restrict point.2.down point.1.down sub)⟩
  backward := ⟨fun point => (⟨(cubeMap (clocks 1 1)).apply point.down⟩,
    ⟨(cubeMap (exterior 1 1)).apply point.down⟩), fun point sub =>
      Prod.ext (congrArg ULift.up ((cubeMap (clocks 1 1)).natural point.down sub))
        (congrArg ULift.up ((cubeMap (exterior 1 1)).natural point.down sub))⟩
  backward_forward point := Prod.ext (congrArg ULift.up (fuse_exterior point.2.down point.1.down))
    (congrArg ULift.up (fuse_tick point.2.down point.1.down))
  forward_backward point := congrArg ULift.up (fuse_split (n := 1) (d := 1) point.down)

abbrev ChartFace := SignatureNativeTorusCells.SquareBoundaryChart.face.{u}

theorem geometricSquare_active {d : Nat} (point : ClockSquare.{u}.At d) :
    squareBoundary.Holds point ↔ ChartFace.Holds (geometricSquare.forward.apply point) := by
  rcases point with ⟨⟨first⟩, ⟨next⟩⟩
  induction first using Quot.ind with
  | mk first =>
    induction next using Quot.ind with
    | mk next =>
      have firstActive : clockGuard.{u}.Holds ⟨Quot.mk _ first⟩ ↔ ends.holds first :=
        CofibrantParameterFace.ofExtent_holds_name _ ends_allowed _ _ first rfl
      have nextActive : clockGuard.{u}.Holds ⟨Quot.mk _ next⟩ ↔ ends.holds next :=
        CofibrantParameterFace.ofExtent_holds_name _ ends_allowed _ _ next rfl
      have chartActive : ChartFace.{u}.Holds ⟨Quot.mk _ (join (n := 1) next first)⟩ ↔
          (SignatureNativeTorusCells.squareBoundary 0).holds (join (n := 1) next first) :=
        CofibrantParameterFace.ofExtent_holds_name _ _ _ _ (join (n := 1) next first) rfl
      have k (side : Bool) : (SquareAxes.onK 0 side).holds (join (n := 1) next first) ↔
          (Extent.newest 0 side).holds next :=
        (Extent.newest_holds side (join (n := 1) next first)).trans (Extent.newest_holds side next).symm
      have j (side : Bool) : (SquareAxes.onJ 0 side).holds (join (n := 1) next first) ↔
          (Extent.newest 0 side).holds first := by
        change (Extent.newest 0 side).holds ((CubeSub.weaken : CubeSub 1 2).thenDo (join (n := 1) next first)) ↔ _
        have read : (CubeSub.weaken : CubeSub 1 2).thenDo (join (n := 1) next first) = first :=
          clocks_join next first
        rw [read]
      exact (or_congr firstActive nextActive).trans
        (or_comm.trans ((or_congr (or_congr (k false) (k true)) (or_congr (j false) (j true))).symm.trans chartActive.symm))

/-- The exact guard comparison keeps all compatible generalized
    signed-face points and commutes with the original inclusions. -/
def squareGuardIso : Iso Boundary.{u} (faceContext ChartFace.{u}) where
  forward := ⟨fun point => ⟨geometricSquare.forward.apply point.val, (geometricSquare_active point.val).mp point.property⟩,
    fun point sub => Subtype.ext (geometricSquare.forward.natural point.val sub)⟩
  backward := ⟨fun point => ⟨geometricSquare.backward.apply point.val,
    (geometricSquare_active _).mpr ((geometricSquare.forward_backward point.val).symm ▸ point.property)⟩,
    fun point sub => Subtype.ext (geometricSquare.backward.natural point.val sub)⟩
  backward_forward point := Subtype.ext (geometricSquare.backward_forward point.val)
  forward_backward point := Subtype.ext (geometricSquare.forward_backward point.val)

theorem squareGuardIso_inclusion : squareGuardIso.forward.thenMap (inclusion ChartFace.{u}) =
    boundaryInclusion.thenMap geometricSquare.forward := rfl

def liftedCubeMap {n m : Nat} (sub : CubeSub n m) : Map (cubeParameters.{u+1} m) (cubeParameters.{u+1} n) :=
  ⟨fun point => ⟨(cubeMap sub).apply point.down⟩, fun point move =>
    congrArg ULift.up ((cubeMap sub).natural point.down move)⟩

theorem geometricSquare_k (side : Bool) :
    (kFace side).thenMap geometricSquare.forward = liftedCubeMap.{u} (CubeSub.close side : CubeSub 2 1) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨clockName⟩
  induction clockName using Quot.ind with
  | mk clockName =>
    cases side <;> exact congrArg ULift.up (congrArg (Quot.mk _) (funext fun axis =>
      Fin.cases rfl (fun other => Fin.cases rfl (fun impossible => impossible.elim0) other) axis))

theorem geometricSquare_j (side : Bool) :
    (jFace side).thenMap geometricSquare.forward = liftedCubeMap.{u} (SquareAxes.closeJ 0 side) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨clockName⟩
  induction clockName using Quot.ind with
  | mk clockName =>
    cases side <;> exact congrArg ULift.up (congrArg (Quot.mk _) (funext fun axis =>
      Fin.cases rfl (fun other => Fin.cases rfl (fun impossible => impossible.elim0) other) axis))

def squareGenerator : ClockSquare.{u}.At 2 := geometricSquare.backward.apply ⟨genericCube 2⟩

def loopGenerator : Clock.{u}.At 1 := ⟨genericCube 1⟩

private theorem map_clock_ext {E : Presheaf.{u+1}} {n : Nat} {left right : Map (cubeParameters.{u+1} n) E}
    (agrees : left.apply (d := n) ⟨genericCube n⟩ = right.apply ⟨genericCube n⟩) : left = right := by
  apply Map.equal_of_apply_eq
  rintro d ⟨site⟩
  induction site using Quot.ind with
  | mk sub =>
    let point : (cubeParameters.{u+1} n).At n := ⟨genericCube n⟩
    have generated : (cubeParameters.{u+1} n).restrict point sub = ⟨Quot.mk _ sub⟩ :=
      congrArg ULift.up ((Russell.generic_restrict sub).trans (nameMap_generic (context := representable n) (Quot.mk _ sub)))
    exact (congrArg left.apply generated.symm).trans ((left.natural point sub).symm.trans
      ((congrArg (fun v => E.restrict v sub) agrees).trans
        ((right.natural point sub).trans (congrArg right.apply generated))))

/-- It is enough to inspect the two generic loops and the single
    generic square. Their restrictions include the actual common vertex. -/
theorem map_ext_generators {E : Presheaf.{u+1}} {first next : Map Torus.{u} E}
    (onFirst : first.apply (firstLoop.apply loopGenerator) = next.apply (firstLoop.apply loopGenerator))
    (onSecond : first.apply (secondLoop.apply loopGenerator) = next.apply (secondLoop.apply loopGenerator))
    (onSquare : first.apply (square.apply squareGenerator) = next.apply (square.apply squareGenerator)) :
    first = next := by
  apply map_ext (map_clock_ext onFirst) (map_clock_ext onSecond)
  have represented : geometricSquare.backward.thenMap (square.thenMap first) =
      geometricSquare.backward.thenMap (square.thenMap next) := map_clock_ext onSquare
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (square.thenMap first).apply (geometricSquare.backward_forward point).symm).trans
    ((congrArg (fun move => move.apply (geometricSquare.forward.apply point)) represented).trans
      (congrArg (square.thenMap next).apply (geometricSquare.backward_forward point)))

end
end NatCubical.Glue.Sections.SignatureNativeRawTorusProduct
