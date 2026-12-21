import CubicalSignatureNativePrefixAttachmentTestMaps
import CubicalSignatureNativePrefixRecursiveCellAcyclic
import CubicalSignatureNativeClockEndpoints

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentCylinder

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePathInputRule (Clock)
open SignatureNativeClockEndpoints (endPosition_restrict)
open RelativeMapHomotopy (endPosition)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst)
open SignatureNativePrefixCellAttachment (pushout seed cell descend glue ext)
open SignatureNativePrefixLoopPairLifting (Mono Union inclusion inclusionMono fromX fromK glue_left glue_right)
open SignatureNativePrefixRecursiveCellAcyclic (IsPushout Laws)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion)

universe u

noncomputable section

variable {K D S : Context.{u}} (guard : Map K D) (hom : Map (Product K Clock.{u}) S)

def clockEnd (side : Bool) : Map onePoint.{u+1} Clock.{u} :=
  ⟨fun _ => ⟨endPosition side⟩, fun _ sub => congrArg ULift.up (endPosition_restrict side sub)⟩

theorem clockEnd_mono (side : Bool) : Mono (clockEnd.{u} side) := fun _ first next _ => by
  cases first
  cases next
  rfl

def atClock (X : Context.{u}) (side : Bool) : Map X (Product X Clock.{u}) :=
  ⟨fun point => (point, (clockEnd side).apply PUnit.unit), fun _point sub =>
    Prod.ext rfl ((clockEnd side).natural PUnit.unit sub)⟩

abbrev endpoint (side : Bool) : Map K S := (atClock K side).thenMap hom

abbrev cellFamily := tensor guard (Map.identityMap Clock.{u})
abbrev Cylinder := pushout (cellFamily guard) hom
abbrev End (side : Bool) := pushout guard (endpoint hom side)
abbrev cylinderSeed := seed (cellFamily guard) hom
abbrev cylinderCell := cell (cellFamily guard) hom
abbrev endSeed (side : Bool) := seed guard (endpoint hom side)
abbrev endCell (side : Bool) := cell guard (endpoint hom side)

variable (side : Bool)

private theorem enter_fits : (endpoint hom side).thenMap (cylinderSeed guard hom) =
    guard.thenMap ((atClock D side).thenMap (cylinderCell guard hom)) :=
  congrArg (atClock K side).thenMap (glue (cellFamily guard) hom)

/-- Retain the original seed and the actual cell at the named time. -/
def enter : Map (End guard hom side) (Cylinder guard hom) :=
  descend guard (endpoint hom side) (cylinderSeed guard hom) ((atClock D side).thenMap (cylinderCell guard hom))
    (enter_fits guard hom side)

theorem enter_seed : (endSeed guard hom side).thenMap (enter guard hom side) = cylinderSeed guard hom := rfl
theorem enter_cell : (endCell guard hom side).thenMap (enter guard hom side) =
    (atClock D side).thenMap (cylinderCell guard hom) := rfl

abbrev Collar := Union guard (clockEnd side)

private abbrev firstBranch := hom.thenMap (endSeed guard hom side)
private abbrev nextBranch := (fst D onePoint.{u+1}).thenMap (endCell guard hom side)

private theorem branch_fits : (tensor (Map.identityMap K) (clockEnd side)).thenMap (firstBranch guard hom side) =
    (tensor guard (Map.identityMap onePoint.{u+1})).thenMap (nextBranch guard hom side) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨source, point⟩
  cases point
  exact congrArg (fun map => map.apply source) (glue guard (endpoint hom side))

variable (mono : Mono guard)

/-- The original cell at one time and the guard along the whole
    motion give the attaching map of the actual cylinder collar. -/
def collarMap : Map (Collar guard side) (End guard hom side) :=
  SignatureNativePrefixLoopPairLifting.glue guard (clockEnd side) (firstBranch guard hom side) (nextBranch guard hom side)
    (branch_fits guard hom side) mono (clockEnd_mono side)

theorem collar_guard : (fromX guard (clockEnd side)).thenMap (collarMap guard hom side mono) = firstBranch guard hom side :=
  glue_left guard _ _ _ (branch_fits guard hom side) mono (clockEnd_mono side)

theorem collar_end : (fromK guard (clockEnd side)).thenMap (collarMap guard hom side mono) = nextBranch guard hom side :=
  glue_right guard _ _ _ (branch_fits guard hom side) mono (clockEnd_mono side)

private theorem collar_ext {E : Context.{u}} {first next : Map (Collar guard side) E}
    (onGuard : (fromX guard (clockEnd side)).thenMap first = (fromX guard (clockEnd side)).thenMap next)
    (onEnd : (fromK guard (clockEnd side)).thenMap first = (fromK guard (clockEnd side)).thenMap next) : first = next := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point.property with ⟨x, read⟩ | ⟨endValue, read⟩
  · let original := (x, point.val.2)
    have same : (fromX guard (clockEnd side)).apply original = point := Subtype.ext (Prod.ext read rfl)
    exact (congrArg first.apply same.symm).trans
      ((congrArg (fun map => map.apply original) onGuard).trans (congrArg next.apply same))
  · let original := (point.val.1, endValue)
    have same : (fromK guard (clockEnd side)).apply original = point := Subtype.ext (Prod.ext rfl read)
    exact (congrArg first.apply same.symm).trans
      ((congrArg (fun map => map.apply original) onEnd).trans (congrArg next.apply same))

theorem collar_commutes : (collarMap guard hom side mono).thenMap (enter guard hom side) =
    (inclusion guard (clockEnd side)).thenMap (cylinderCell guard hom) := by
  apply collar_ext guard side
  · exact (congrArg (fun f => f.thenMap (enter guard hom side)) (collar_guard guard hom side mono)).trans
      (glue (cellFamily guard) hom)
  · apply Map.equal_of_apply_eq
    rintro d ⟨site, point⟩
    cases point
    exact congrArg (fun f => f.apply (site, PUnit.unit))
      (congrArg (fun f => f.thenMap (enter guard hom side)) (collar_end guard hom side mono))

/-- Reassociate the *actual* pushouts: the endpoint comparison is the
    pushout of a signed-end pushout product. -/
theorem enter_pushout : IsPushout (inclusion guard (clockEnd side)) (collarMap guard hom side mono)
    (cylinderCell guard hom) (enter guard hom side) where
  square := collar_commutes guard hom side mono
  factors onEnd onWhole agree := by
    let onSeed := (endSeed guard hom side).thenMap onEnd
    have fits : hom.thenMap onSeed = (cellFamily guard).thenMap onWhole :=
      (congrArg (fun f => f.thenMap onEnd) (collar_guard guard hom side mono)).symm.trans
        (congrArg (fromX guard (clockEnd side)).thenMap agree)
    let map := descend (cellFamily guard) hom onSeed onWhole fits
    refine ⟨map, ?_, rfl⟩
    apply ext guard (endpoint hom side)
    · rfl
    · have read := (congrArg (fun f => f.thenMap onEnd) (collar_end guard hom side mono)).symm.trans
        (congrArg (fromK guard (clockEnd side)).thenMap agree)
      exact Map.equal_of_apply_eq fun point => (congrArg (fun f => f.apply (point, PUnit.unit)) read).symm
  ext atEnd atWhole := ext (cellFamily guard) hom (congrArg (endSeed guard hom side).thenMap atEnd) atWhole

include mono in
theorem enter_mono : Mono (enter guard hom side) :=
  (enter_pushout guard hom side mono).bottom_mono (inclusionMono guard (clockEnd side))

include mono in
/-- Homotopic attaching maps have a span of genuine test-trivial
    monomorphisms under the same original seed. -/
theorem enter_weak {test : Tests.{u}} (laws : Laws test.weak) (cartesian : CartesianUnion test)
    (endWeak : test.weak (clockEnd.{u} side)) : test.weak (enter guard hom side) :=
  laws.pushout (enter_pushout guard hom side mono) (inclusionMono guard (clockEnd side))
    (cartesian guard (clockEnd side) mono (clockEnd_mono side) (.inr endWeak))

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentCylinder
