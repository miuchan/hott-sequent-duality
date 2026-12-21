import CubicalSignatureNativeCheckedTorusJointReplacement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofMotion

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusHornReplacement (Original)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns)
open SignatureNativeCheckedTorusJointReplacement
  (jointMap jointLeft jointRight jointBase joint_base joint_compatible_iff canonicalApex
    displayLine displayLine_start displayLine_leg displayLine_selected)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (tensor)

universe u v w

noncomputable section

section Data

variable {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C)

/-- Input to the joint name motion after reification into the original
    four declarations. Both original whole-name readbacks are required. -/
structure Setup (left right : RecordedModel D) where
  old : C.Obj
  before : Original (D.object old)
  first : C.Hom old left.old
  next : C.Hom old right.old
  first_reads : before.map.value.thenMap (D.family first).value =
    (tensor (Map.identityMap Globular.{u}) (D.base first)).thenMap left.geometry.map.value
  next_reads : before.map.value.thenMap (D.family next).value =
    (tensor (Map.identityMap Globular.{u}) (D.base next)).thenMap right.geometry.map.value
  first_horns : PreservesHorns (D.object old) (D.object left.old) (D.base first) (D.family first).value
  next_horns : PreservesHorns (D.object old) (D.object right.old) (D.base next) (D.family next).value
  kan : Kan Cofibrations.original (jointMap D (left := left) (right := right) first next)

namespace Setup

variable {D} {left right : RecordedModel D} (data : Setup D left right)

abbrev together := jointMap D (left := left) (right := right) data.first data.next
abbrev parameters := jointBase D (left := left) (right := right) data.first data.next
abbrev keeps := joint_base D (left := left) (right := right) data.first data.next
abbrev fits := (joint_compatible_iff D data.first data.next data.before data.first_reads data.next_reads).mpr
  ⟨data.first_horns, data.next_horns⟩

abbrev localLine := displayLine (D.object data.old) data.before data.together
  data.kan data.fits data.parameters data.keeps

abbrev chosen := canonicalApex D data.first data.next data.before data.first_reads data.next_reads data.kan
  data.first_horns data.next_horns

theorem starts : (data.localLine.atEnd false).value = data.before.map.value :=
  displayLine_start (D.object data.old) data.before data.together data.kan data.fits data.parameters data.keeps

theorem selects : (data.localLine.atEnd true).value = data.chosen.geometry.map.value :=
  displayLine_selected (D.object data.old) data.before data.together data.kan data.fits data.parameters data.keeps

theorem holdsFirst {d : Nat} (point : (SignatureNativePrefixRelativeMapSpaces.Product Globular.{u}
    (SignatureNativeCheckedTorusHornReplacement.Q (D.object data.old))).At d) :
    (D.family data.first).value.apply (data.localLine.line point) =
      (D.object left.old).E.restrict ((D.family data.first).value.apply (data.before.map.value.apply point)) CubeSub.weaken :=
  displayLine_leg (D.object data.old) data.before data.together data.kan data.fits data.parameters data.keeps
    (jointLeft D (left := left) (right := right) data.first data.next) point

theorem holdsNext {d : Nat} (point : (SignatureNativePrefixRelativeMapSpaces.Product Globular.{u}
    (SignatureNativeCheckedTorusHornReplacement.Q (D.object data.old))).At d) :
    (D.family data.next).value.apply (data.localLine.line point) =
      (D.object right.old).E.restrict ((D.family data.next).value.apply (data.before.map.value.apply point)) CubeSub.weaken :=
  displayLine_leg (D.object data.old) data.before data.together data.kan data.fits data.parameters data.keeps
    (jointRight D (left := left) (right := right) data.first data.next) point

end Setup
end Data

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofMotion
