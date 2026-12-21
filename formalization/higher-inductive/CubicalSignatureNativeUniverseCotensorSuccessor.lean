import CubicalSignatureNativeUniverseCotensorOnePaths
import CubicalSignatureNativeUniverseCotensorContraction
import CubicalSignatureNativeUniverseCotensorDiagonal

namespace NatCubical.Glue.Sections.SignatureNativeUniverseCotensorSuccessor

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureNativeUniverseCotensors (cotensor Cube element readFamily nameFamily read_name name_read cotensor_value_ext)
open SignatureNativeUniverseCotensorContraction (shuffle)
open SignatureNativeSmallAttachmentCotensor (restrictFamily evaluateFamily element_restrict)
open SignatureNativeUniverseCotensorOnePaths (oneUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u

noncomputable section

private def unshuffle (E : Context.{u}) (rank : Nat) : Map (Parameters E (rank+1)) (Parameters (Parameters E 1) rank) where
  apply point :=
    let times := (Russell.intervalRectangle rank).apply point.2
    ((point.1, times.2), times.1)
  natural {_ e} point sub := by
    have rectangle := (Russell.intervalRectangle rank).natural point.2 sub
    let before := (Russell.intervalRectangle rank).apply point.2
    let after := (Russell.intervalRectangle rank).apply ((representable (rank+1)).restrict point.2 sub)
    change ((E.restrict point.1 sub, (representable 1).restrict before.2 sub),
      (representable rank).restrict before.1 sub) = ((E.restrict point.1 sub, after.2), after.1)
    exact Prod.ext (Prod.ext rfl (congrArg (fun value : (RelativeMapHomotopy.intervalBase (representable rank)).At e => value.2) rectangle))
      (congrArg (fun value : (RelativeMapHomotopy.intervalBase (representable rank)).At e => value.1) rectangle)

variable {B : Context.{u}} (family : Fibrant.{u+1,u} B) (rank : Nat)

private abbrev prior := cotensor family rank
private abbrev whole := cotensor family (rank+1)
private abbrev nested := cotensor (prior family rank) 1

private abbrev generic (F : Fibrant.{u+1,u} B) (n : Nat) :=
  readFamily F n (FamilyMap.identityFamily (cotensor F n).family.projection)

private abbrev seen (F : Fibrant.{u+1,u} B) (n : Nat) {d : Nat} (point : (cotensor F n).family.total.At d)
    (ticks : (representable n).At d) := (generic F n).value.apply (point, ticks)

private theorem seen_named (F : Fibrant.{u+1,u} B) (n : Nat) {E : Context.{u}} {over : Map E B}
    (cube : Cube over F n) {d : Nat} (point : E.At d) (ticks : (representable n).At d) :
    seen F n ((nameFamily F n cube).value.apply point) ticks = cube.value.apply (point, ticks) :=
  congrArg (fun move => move.value.apply (point, ticks)) (read_name F n cube)

private def grouped : Cube ((forget (whole family rank).family.total 1).thenMap (whole family rank).family.projection) family rank where
  value := (shuffle (whole family rank).family.total rank).thenMap (generic family (rank+1)).value
  over point := (generic family (rank+1)).over ((shuffle (whole family rank).family.total rank).apply point)

/-- Curry the newest parameter separately, retaining the whole remaining block. -/
def curry : FamilyMap (whole family rank).family.projection (nested family rank).family.projection (Map.identityMap B) :=
  nameFamily (prior family rank) 1 (nameFamily family rank (grouped family rank))

private abbrev readNested :=
  readFamily family rank (generic (prior family rank) 1)

private def joined : Cube (nested family rank).family.projection family (rank+1) where
  value := (unshuffle (nested family rank).family.total rank).thenMap (readNested family rank).value
  over point := (readNested family rank).over ((unshuffle (nested family rank).family.total rank).apply point)

def uncurry : FamilyMap (nested family rank).family.projection (whole family rank).family.projection (Map.identityMap B) :=
  nameFamily family (rank+1) (joined family rank)

theorem curry_reads {d : Nat} (point : (whole family rank).family.total.At d)
    (time : (representable 1).At d) (ticks : (representable rank).At d) :
    seen family rank (seen (prior family rank) 1 ((curry family rank).value.apply point) time) ticks =
      seen family (rank+1) point ((Russell.intervalRectangleInv rank).apply (ticks, time)) :=
  (congrArg (fun item => seen family rank item ticks)
    (seen_named (prior family rank) 1 (nameFamily family rank (grouped family rank)) point time)).trans
      (seen_named family rank (grouped family rank) (point, time) ticks)

theorem uncurry_reads {d : Nat} (point : (nested family rank).family.total.At d)
    (ticks : (representable (rank+1)).At d) :
    seen family (rank+1) ((uncurry family rank).value.apply point) ticks =
      seen family rank
        (seen (prior family rank) 1 point ((Russell.intervalRectangle rank).apply ticks).2)
        ((Russell.intervalRectangle rank).apply ticks).1 :=
  seen_named family (rank+1) (joined family rank) point ticks

private theorem curry_uncurry :
    (curry family rank).value.thenMap (uncurry family rank).value = Map.identityMap _ := by
  apply cotensor_value_ext family (rank+1)
  intro d point raw
  let ticks : (representable (rank+1)).At d := Quot.mk _ raw
  let halves := (Russell.intervalRectangle rank).apply ticks
  change seen family (rank+1) ((uncurry family rank).value.apply ((curry family rank).value.apply point)) ticks =
    seen family (rank+1) point ticks
  exact (uncurry_reads family rank _ ticks).trans
    ((curry_reads family rank point halves.2 halves.1).trans
      (congrArg (seen family (rank+1) point) (Russell.intervalRectangle_left ticks)))

private theorem uncurry_curry :
    (uncurry family rank).value.thenMap (curry family rank).value = Map.identityMap _ := by
  let first := (uncurry family rank).thenFamily (curry family rank)
  let second := FamilyMap.identityFamily (nested family rank).family.projection
  let readOne := @readFamily B (nested family rank).family.total (prior family rank) 1
    (nested family rank).family.projection
  let readRest := @readFamily B (Parameters (nested family rank).family.total 1) family rank
    ((forget (nested family rank).family.total 1).thenMap (nested family rank).family.projection)
  have twice : readRest (readOne first) = readRest (readOne second) := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    rcases point with ⟨⟨argument, time⟩, ticks⟩
    change seen family rank
      (seen (prior family rank) 1 ((curry family rank).value.apply ((uncurry family rank).value.apply argument)) time) ticks =
        seen family rank (seen (prior family rank) 1 argument time) ticks
    let joinedTimes := (Russell.intervalRectangleInv rank).apply (ticks, time)
    exact (curry_reads family rank ((uncurry family rank).value.apply argument) time ticks).trans
      ((uncurry_reads family rank argument joinedTimes).trans
        (congrArg (fun halves => seen family rank (seen (prior family rank) 1 argument halves.2) halves.1)
          (Russell.intervalRectangle_right (ticks, time))))
  have once : readOne first = readOne second :=
    (name_read family rank (readOne first)).symm.trans
      ((congrArg (nameFamily family rank) twice).trans (name_read family rank (readOne second)))
  exact congrArg FamilyMap.value ((name_read (prior family rank) 1 first).symm.trans
    ((congrArg (nameFamily (prior family rank) 1) once).trans (name_read (prior family rank) 1 second)))

/-- The nested and single-block cotensor names are literal inverses
    as maps of presheaves, with no choice of Kan operation needed. -/
def chart : Iso (whole family rank).family.total (nested family rank).family.total where
  forward := (curry family rank).value
  backward := (uncurry family rank).value
  backward_forward point := congrArg (fun map => map.apply point) (curry_uncurry family rank)
  forward_backward point := congrArg (fun map => map.apply point) (uncurry_curry family rank)

private theorem signedRectangle {d : Nat} (side : Bool) (ticks : (representable rank).At d) :
    (Russell.intervalRectangleInv rank).apply (ticks, RelativeMapHomotopy.endPosition side) =
      (cubeMap (CubeSub.close side : CubeSub (rank+1) rank)).apply ticks := by
  have reads := congrArg (fun map => map.apply ticks) (Russell.intervalRectangle_end rank side)
  exact (congrArg (Russell.intervalRectangleInv rank).apply reads.symm).trans (Russell.intervalRectangle_left _)

theorem close_reads (side : Bool) :
    (chart family rank).forward.thenMap (evaluateFamily (prior family rank) (CubeSub.close side : CubeSub 1 0)).value =
      (restrictFamily family (CubeSub.close side : CubeSub (rank+1) rank)).value := by
  apply cotensor_value_ext family rank
  intro d point raw
  let ticks : (representable rank).At d := Quot.mk _ raw
  let rounded := (curry family rank).value.apply point
  have endpoint : (evaluateFamily (prior family rank) (CubeSub.close side : CubeSub 1 0)).value.apply rounded =
      seen (prior family rank) 1 rounded (RelativeMapHomotopy.endPosition side) := by
    change seen (prior family rank) 1 rounded (Quot.mk _ ((CubeSub.close side : CubeSub 1 0).thenDo Fin.elim0)) = _
    apply congrArg (seen (prior family rank) 1 rounded)
    apply congrArg (Quot.mk _)
    funext axis
    refine Fin.cases ?_ (fun impossible => impossible.elim0) axis
    cases side <;> rfl
  exact (congrArg (fun value => seen family rank value ticks) endpoint).trans
    ((curry_reads family rank point _ ticks).trans
      ((congrArg (seen family (rank+1) point) (signedRectangle rank side ticks)).trans
        (element_restrict family (CubeSub.close side) point raw).symm))

/-- Closing one actual parameter admits uniform fillers for every original face. -/
def closeUniform (side : Bool) : UniformFillers
    (over := (restrictFamily family (CubeSub.close side : CubeSub (rank+1) rank)).value) Cofibrations.original :=
  let endpoint := (evaluateFamily (prior family rank) (CubeSub.close side : CubeSub 1 0)).value
  UniformFillers.retract (larger := endpoint)
    { intoDomain := (chart family rank).forward
      backDomain := (chart family rank).backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare point := congrArg (fun map => map.apply point) (close_reads family rank side)
      backSquare point := (congrArg (fun map => map.apply ((chart family rank).backward.apply point))
          (close_reads family rank side)).symm.trans
        (congrArg endpoint.apply ((chart family rank).forward_backward point))
      domainCancel := (chart family rank).backward_forward
      baseCancel _ := rfl }
    (oneUniform (prior family rank) side)

end
end NatCubical.Glue.Sections.SignatureNativeUniverseCotensorSuccessor
