import CubicalSignatureNativeCheckedTorusRecordedArrows
import CubicalSignatureNativeCheckedTorusHornReplacement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedSeedDescent

open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusHornReplacement (Q atQ Original)
open SignatureNativeCheckedTorusRecordedArrows (PreservesHorns)
open SignatureNativeCheckedTorusRecordedGuard (Recorded horns seedIn)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

variable {source target : CheckedBoundary.{u}} (first : Recorded source) (next : Original target)
  (base : Map (Q source) (Q target)) (move : Map source.E target.E)
  (agrees : first.map.value.thenMap move = (tensor (Map.identityMap Globular.{u}) base).thenMap next.map.value)
  (keeps : PreservesHorns source target base move)
  (covers : ∀ d, Function.Surjective (@base.apply d))

include agrees keeps covers in
/-- A named display with a strict incoming map from a selected model
    has the selected seed when the incoming map covers all arity cubes
    and preserves both full checker horns. -/
theorem selected_seed :
    (atQ target seedIn).thenMap next.map.value = horns target := by
  have nameReads :
      (horns source).thenMap move =
        (tensor (Map.identityMap FilledWedge.{u}) base).thenMap ((atQ target seedIn).thenMap next.map.value) :=
    (congrArg (fun name => name.thenMap move) first.selected_seed.symm).trans
      (congrArg ((atQ source seedIn).thenMap) agrees)
  have same := nameReads.symm.trans keeps
  apply Map.equal_of_apply_eq
  rintro d ⟨horn, point⟩
  obtain ⟨prior, rfl⟩ := covers d point
  exact congrArg (fun map => map.apply (horn, prior)) same

end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedSeedDescent
