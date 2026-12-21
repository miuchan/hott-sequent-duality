import CubicalPresheafBasedPathKan

namespace NatCubical.Glue.Sections.BasedPathKan

open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (endpoint)

universe u

noncomputable section

variable {A B E F : Presheaf.{u}} {before : Map E A} {after : Map F B}
    {source : Map A E} {target : Map B F}
    {sourceSplit : source.thenMap before = Map.identityMap A}
    {targetSplit : target.thenMap after = Map.identityMap B}
    {index : Map A B} (arrow : FamilyMap before after index)
    (sectionReads : source.thenMap arrow.value = index.thenMap target)

/-- Transport the entire anchored path along a square preserving its
    based section and the original stationary parameter. -/
def map : Map (Total before source sourceSplit) (Total after target targetSplit) where
  apply point := ⟨(index.apply point.val.1, arrow.value.apply point.val.2), by
    apply Subtype.ext
    apply Prod.ext
    · have read : E.restrict point.val.2 (CubeSub.close false) = source.apply point.val.1 :=
        congrArg (fun value => value.val.1) point.property
      exact (arrow.value.natural point.val.2 (CubeSub.close false)).trans
        ((congrArg arrow.value.apply read).trans (congrArg (fun value => value.apply point.val.1) sectionReads))
    · have read : before.apply point.val.2 = A.restrict point.val.1 CubeSub.weaken :=
        congrArg (fun value => value.val.2) point.property
      exact (arrow.over point.val.2).trans
        ((congrArg index.apply read).trans (index.natural point.val.1 CubeSub.weaken).symm)⟩
  natural point sub := Subtype.ext (Prod.ext (index.natural point.val.1 sub) (arrow.value.natural point.val.2 sub.lift))

theorem map_projection : (map (sourceSplit := sourceSplit) (targetSplit := targetSplit) arrow sectionReads).thenMap
    (projection after target targetSplit) = (projection before source sourceSplit).thenMap index := rfl

theorem map_endpoint : (map (sourceSplit := sourceSplit) (targetSplit := targetSplit) arrow sectionReads).thenMap
    (freeEndpoint after target targetSplit).value = (freeEndpoint before source sourceSplit).value.thenMap arrow.value :=
  Map.equal_of_apply_eq fun point => arrow.value.natural point.val.2 (CubeSub.close true)

theorem map_stationary : (stationary before source sourceSplit).thenMap
    (map (sourceSplit := sourceSplit) (targetSplit := targetSplit) arrow sectionReads) =
      index.thenMap (stationary after target targetSplit) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext rfl ((arrow.value.natural (source.apply point) CubeSub.weaken).symm.trans
    (congrArg (fun value => F.restrict value CubeSub.weaken) (congrArg (fun value => value.apply point) sectionReads))))

end
end NatCubical.Glue.Sections.BasedPathKan
