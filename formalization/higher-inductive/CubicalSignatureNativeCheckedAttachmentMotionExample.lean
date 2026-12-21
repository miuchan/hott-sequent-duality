import CubicalSignatureNativeCheckedAttachmentMotion
import CubicalSignatureNativeCheckedRetainedPathExample

namespace NatCubical.Glue.Sections.SignatureNativeCheckedAttachmentMotionExample

open SignatureNativeCheckedRetainedPathExample (selected model_distinct)
open SignatureNativeCheckedConstructorExample (finish model)
open SignatureNativeCheckedAttachmentMotion (cylinder)
open SignatureNativeAttachmentCylinder (atClock endpoint enter fromMotion_end)
open SignatureNativePrefixRelativeMapSpaces (Product fst)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixRecursiveCellAcyclic (Laws)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion)

noncomputable section

abbrev cell := Product finish.total Clock.{0}
abbrev guard : Map finish.total cell := atClock finish.total false

theorem guard_mono : Mono guard := fun _ _ _ same => congrArg Prod.fst same

theorem guard_over : guard.thenMap (fst finish.total Clock) = Map.identityMap _ := rfl

/-- The two actual written boundary values differ in one and the same
    Boolean-label Kan model, even though they have a checked whole path. -/
theorem distinct : model.thenMap (endpoint (cylinder selected) false) ≠ model.thenMap (endpoint (cylinder selected) true) := by
  intro same
  exact model_distinct (((congrArg model.thenMap (fromMotion_end selected.path false)).symm.trans same).trans
    (congrArg model.thenMap (fromMotion_end selected.path true)))

/-- Compare the two attachments of that actual checked identity proof,
    under the same original seed and with both original endpoint names. -/
theorem weak_comparison {test : Tests.{0}} (ambient : SignatureNativePrefixSliceTestHomotopies.Laws test)
    (laws : Laws test.weak) (cartesian : CartesianUnion test) :
    test.weak (enter guard (cylinder selected) false) ∧ test.weak (enter guard (cylinder selected) true) :=
  ⟨SignatureNativeCheckedAttachmentMotion.carrier_comparison selected guard ambient laws cartesian guard_mono false,
    SignatureNativeCheckedAttachmentMotion.carrier_comparison selected guard ambient laws cartesian guard_mono true⟩

end
end NatCubical.Glue.Sections.SignatureNativeCheckedAttachmentMotionExample
