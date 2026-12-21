import CubicalSignatureNativeCheckedTorusJointReplacement

namespace NatCubical.Glue.Sections.SignatureNativeTorusSingleLegReselection

open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusRecordedGuard (Recorded horns seedIn)
open SignatureNativeCheckedTorusRecordedArrows (PreservesHorns)
open SignatureNativeCheckedTorusHornReplacement (Original atQ)
open SignatureNativeCheckedTorusJointReplacement (Compatible)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (tensor)

universe u

noncomputable section

variable {S T : CheckedBoundary.{u}} (before : Original S) (after : Recorded T)
  (base : Map S.scope.total T.scope.total) (move : Map S.E T.E)
  (keeps : PreservesHorns S T base move)
  (reads : before.map.value.thenMap move = (tensor (Map.identityMap Globular.{u}) base).thenMap after.map.value)
include keeps reads in

/-- One checked leg is enough to reselect the full globular name in
    its fibres. Compatibility follows from the actual complete strict
    name equation and the two existing selected horns. -/
theorem compatible : Compatible S before move :=
  keeps.trans
    ((congrArg (tensor (Map.identityMap FilledWedge.{u}) base).thenMap after.selected_seed.symm).trans
      (congrArg (atQ S seedIn).thenMap reads).symm)

include keeps reads in
theorem compatible_along {V : Context.{u}} (forget : Map T.E V) :
    Compatible S before (move.thenMap forget) :=
  congrArg (fun name => name.thenMap forget) (compatible before after base move keeps reads)

end
end NatCubical.Glue.Sections.SignatureNativeTorusSingleLegReselection
