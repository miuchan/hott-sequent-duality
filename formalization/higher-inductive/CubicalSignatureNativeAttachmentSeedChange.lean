import CubicalSignatureNativeSignedAttachmentMotion

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentSeedChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCellAttachment (pushout seed cell descend glue ext)
open SignatureNativePrefixRecursiveCellAcyclic (IsPushout Laws)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativePathInputRule (Clock)
open SignatureNativeAttachmentCylinder (endpoint enter enter_seed enter_mono enter_weak Cylinder cylinderSeed clockEnd_weak)

universe u

variable {K D S T : Context.{u}} (guard : Map K D) (boundary : Map K S) (change : Map S T)

/-- Change the old seed while retaining the entire same named cell. -/
def map : Map (pushout guard boundary) (pushout guard (boundary.thenMap change)) :=
  descend guard boundary (change.thenMap (seed guard (boundary.thenMap change)))
    (cell guard (boundary.thenMap change)) (glue guard (boundary.thenMap change))

theorem map_seed : (seed guard boundary).thenMap (map guard boundary change) =
    change.thenMap (seed guard (boundary.thenMap change)) := rfl

theorem map_cell : (cell guard boundary).thenMap (map guard boundary change) =
    cell guard (boundary.thenMap change) := rfl

/-- Changing the seed is itself pushout of the original change of seed.
    The identity on the attached cell is part of the calculation. -/
theorem map_pushout : IsPushout change (seed guard boundary)
    (seed guard (boundary.thenMap change)) (map guard boundary change) where
  square := rfl
  factors onOld onMoved agrees := by
    let onCell := (cell guard boundary).thenMap onOld
    have fits : (boundary.thenMap change).thenMap onMoved = guard.thenMap onCell :=
      (congrArg boundary.thenMap agrees).symm.trans (congrArg (fun arrow => arrow.thenMap onOld) (glue guard boundary))
    let whole := descend guard (boundary.thenMap change) onMoved onCell fits
    refine ⟨whole, ?_, rfl⟩
    exact ext guard boundary agrees.symm rfl
  ext atOld atMoved := ext guard (boundary.thenMap change) atMoved (congrArg (cell guard boundary).thenMap atOld)

theorem map_mono (mono : Mono change) : Mono (map guard boundary change) :=
  (map_pushout guard boundary change).bottom_mono mono

theorem map_weak {test : Tests.{u}} (laws : Laws test.weak) (mono : Mono change) (weak : test.weak change) :
    test.weak (map guard boundary change) :=
  laws.pushout (map_pushout guard boundary change) mono weak

section MovingBoundary

variable (motion : Map (Product K Clock.{u}) T)

private def retag {named : Map K T} (same : endpoint motion false = named) :
    Map (pushout guard named) (Cylinder guard motion) := same ▸ enter guard motion false

private theorem retag_seed {named : Map K T} (same : endpoint motion false = named) :
    (seed guard named).thenMap (retag guard motion same) = cylinderSeed guard motion := by
  subst named
  exact enter_seed guard motion false

private theorem retag_mono {named : Map K T} (same : endpoint motion false = named) (guardMono : Mono guard) :
    Mono (retag guard motion same) := by
  subst named
  exact enter_mono guard motion false guardMono

private theorem retag_weak {test : Tests.{u}} {named : Map K T} (same : endpoint motion false = named)
    (ambient : SignatureNativePrefixSliceTestHomotopies.Laws test) (laws : Laws test.weak)
    (cartesian : CartesianUnion test) (guardMono : Mono guard) : test.weak (retag guard motion same) := by
  subst named
  exact enter_weak guard motion false guardMono laws cartesian (clockEnd_weak ambient false)

variable (startsAt : boundary.thenMap change = endpoint motion false)

/-- In the common cylinder the old seed still enters by the originally
    specified change of seed. The boundary motion starts at that image. -/
def intoCylinder : Map (pushout guard boundary) (Cylinder guard motion) :=
  (map guard boundary change).thenMap (retag guard motion startsAt.symm)

theorem intoCylinder_seed : (seed guard boundary).thenMap (intoCylinder guard boundary change motion startsAt) =
    change.thenMap (cylinderSeed guard motion) :=
  congrArg change.thenMap (retag_seed guard motion startsAt.symm)

theorem intoCylinder_mono (seedMono : Mono change) (guardMono : Mono guard) :
    Mono (intoCylinder guard boundary change motion startsAt) :=
  fun d _ _ same => map_mono guard boundary change seedMono d (retag_mono guard motion startsAt.symm guardMono d same)

theorem intoCylinder_weak {test : Tests.{u}} (ambient : SignatureNativePrefixSliceTestHomotopies.Laws test)
    (proper : SignatureNativePrefixCompatibleTestArity.RightProper test) (laws : Laws test.weak)
    (cartesian : CartesianUnion test) (seedMono : Mono change) (seedWeak : test.weak change) (guardMono : Mono guard) :
    test.weak (intoCylinder guard boundary change motion startsAt) :=
  proper.compose _ _ (map_weak guard boundary change laws seedMono seedWeak)
    (retag_weak guard motion startsAt.symm ambient laws cartesian guardMono)

end MovingBoundary
end NatCubical.Glue.Sections.SignatureNativeAttachmentSeedChange
