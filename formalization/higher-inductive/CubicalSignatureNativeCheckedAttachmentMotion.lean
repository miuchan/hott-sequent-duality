import CubicalSignatureNativeCheckedMemberPath
import CubicalSignatureNativeSignedAttachmentMotion

namespace NatCubical.Glue.Sections.SignatureNativeCheckedAttachmentMotion

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeCheckedMemberPath (CheckedProof)
open SignatureNativeAttachmentCylinder
  (fromMotion fromMotion_end fromMotion_over endpoint atEnd_weak cellFamily clockEnd_weak enter enter_weak)
open SignatureNativePrefixRelativeMapSpaces (Space fst)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion)
open SignatureNativePrefixRecursiveCellAcyclic (Laws)
open SignatureNativePathInputRule (Clock)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {annotation lower upper raw : RawTerm}
  (checked : CheckedProof host scope annotation lower upper raw)

abbrev ambient := checked.identity.meaning.ambient.family.projection

abbrev cylinder := fromMotion checked.path

/-- The named ends of the actual cylinder are the two independently
    checked original written members, with their original order. -/
theorem endpoints (side : Bool) : endpoint (cylinder checked) side =
    if side then checked.identity.upper.term.name else checked.identity.lower.term.name :=
  (fromMotion_end checked.path side).trans (checked.path_end side)

variable {D : Context.{u}} (guard : Map scope.total D) (overD : Map D scope.total)
  (atGuard : guard.thenMap overD = Map.identityMap scope.total)

include atGuard in
theorem stationary : (cylinder checked).thenMap (ambient checked) = (cellFamily guard).thenMap ((fst D Clock).thenMap overD) :=
  (fromMotion_over checked.path).trans (congrArg (fst scope.total Clock).thenMap atGuard.symm)

/-- A checked path between written attaching terms gives the comparison
    of full relative mapping spaces under the original named seed. -/
theorem mapping_comparison {P E : Context.{u}} {test : Tests.{u}} (target : Map E scope.total)
    (old : Map P (Space (ambient checked) target))
    (motionLaws : SignatureNativePrefixSliceTestHomotopies.Laws test)
    (laws : Laws test.weak) (cartesian : CartesianUnion test) (lifting : TestLifting test)
    (mono : Mono guard) (fibrant : test.relative target) (side : Bool) :
    test.weak (SignatureNativeAttachmentCylinder.atEnd guard (cylinder checked) overD (ambient checked)
      (stationary checked guard overD atGuard) target old side) :=
  atEnd_weak guard (cylinder checked) overD (ambient checked) (stationary checked guard overD atGuard)
    target old side motionLaws laws cartesian lifting mono (clockEnd_weak motionLaws side) fibrant

/-- No choice of a target model is needed for the weak comparison of
    the two named raw carriers under their original seed. -/
theorem carrier_comparison {test : Tests.{u}} (motionLaws : SignatureNativePrefixSliceTestHomotopies.Laws test)
    (laws : Laws test.weak) (cartesian : CartesianUnion test) (mono : Mono guard) (side : Bool) :
    test.weak (enter guard (cylinder checked) side) :=
  enter_weak guard (cylinder checked) side mono laws cartesian (clockEnd_weak motionLaws side)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedAttachmentMotion
