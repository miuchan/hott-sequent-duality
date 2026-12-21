import CubicalSignatureNativeCheckedTorusProfileMatching

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusProfileSeed

open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ)
open SignatureNativeCheckedTorusRecordedGuard (Recorded horns seedIn)
open SignatureNativeCheckedTorusRecordedArrows (PreservesHorns)
open SignatureNativeTorusCheckedHornNames (selected_over)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {S : CheckedBoundary.{u}} (original : Original S) {P : Context.{u}}
  (profile : Map S.E P) (arity : Map P (Q S)) (over : profile.thenMap arity = S.projection)
  (outer : Bool → CheckedBoundary.{u}) (selected : ∀ side, Recorded (outer side))
  (leg : ∀ side, Map P (outer side).E) (changes : ∀ side, Map (Q S) (Q (outer side)))
  (reads : ∀ side, original.map.value.thenMap (profile.thenMap (leg side)) =
    (tensor (Map.identityMap Globular.{u}) (changes side)).thenMap (selected side).map.value)
  (keeps : ∀ side, PreservesHorns S (outer side) (changes side) (profile.thenMap (leg side)))

include reads keeps in
private theorem outer_seed (side : Bool) :
    ((atQ S seedIn).thenMap (original.map.value.thenMap profile)).thenMap (leg side) =
      ((horns S).thenMap profile).thenMap (leg side) :=
  (congrArg (atQ S seedIn).thenMap (reads side)).trans
    ((congrArg (tensor (Map.identityMap FilledWedge.{u}) (changes side)).thenMap (selected side).selected_seed).trans (keeps side).symm)

include over reads keeps in
/-- Compare the two actual checker horn requests through the source
    parameter and both exterior legs. Joint injectivity of those
    coordinates gives the original full profile equation. -/
theorem seed (joint : ∀ d {first next : P.At d}, arity.apply first = arity.apply next →
    (∀ side, (leg side).apply first = (leg side).apply next) → first = next) :
    (atQ S seedIn).thenMap (original.map.value.thenMap profile) = (horns S).thenMap profile := by
  apply Map.equal_of_apply_eq
  intro d point
  apply joint d
  · calc
      arity.apply (profile.apply (original.map.value.apply ((atQ S seedIn).apply point))) =
          S.projection.apply (original.map.value.apply ((atQ S seedIn).apply point)) :=
        congrArg (fun map => map.apply (original.map.value.apply ((atQ S seedIn).apply point))) over
      _ = point.2 := original.map.over ((atQ S seedIn).apply point)
      _ = S.projection.apply ((horns S).apply point) :=
        (congrArg (fun map => map.apply point) (selected_over S.reader)).symm
      _ = arity.apply (profile.apply ((horns S).apply point)) :=
        (congrArg (fun map => map.apply ((horns S).apply point)) over).symm
  · intro side
    exact congrArg (fun map => map.apply point) (outer_seed original profile outer selected leg changes reads keeps side)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusProfileSeed
