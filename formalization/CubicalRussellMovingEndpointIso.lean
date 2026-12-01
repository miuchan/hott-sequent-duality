import CubicalFibrantReindexIso
import CubicalRussellMovingPatch
import CubicalRussellMovingComparison

namespace NatCubical.Glue.Sections.Russell.MovingUa

open BoundSides (CubeSub)

universe u

noncomputable section

variable {d : Nat} (A B : RussellCode.{u} d)
variable (path : (pathOfCodes A B).Member (genericCube d))

private abbrev extension := patchEndpoints A B path (movingExtension A B path)
private abbrev patchedCode := movingCode A B path (extension A B path)

variable (side : Bool)

private abbrev closedRawKan :=
  let input := closedInput A B path side
  input.glueData.cchmGlueKan input.base.kan input.part.kan input.test input.presented (closedExtension A B path side)

private abbrev movingRawKan :=
  let input := movingInput A B path
  input.glueData.cchmGlueKan input.base.kan input.part.kan input.test input.presented (extension A B path)

private theorem raw_preserves : (endpointComparison A B path side).familyMap.Preserves
    (closedRawKan A B path side) (movingRawKan A B path) := by
  intro e box allowed
  let a := closedInput A B path side
  let b := movingInput A B path
  exact (endpointComparison A B path side).cchmGlueKan_preserves a.base.kan b.base.kan a.part.kan b.part.kan
    (closedBaseMap_preserves B side) (endpointPart_preserves A B path side)
    a.test b.test a.presented b.presented (closedExtension A B path side) (extension A B path)
    (patchEndpoints_preserves A B path side (movingExtension A B path)) box allowed

private abbrev oldPresentation := (closedInput A B path side).normalizedPresentation
private abbrev newPresentation := (movingInput A B path).normalizedPresentation

private def toDisplayed : FamilyMap (closedCode A B path side).family.projection
    (patchedCode A B path).family.projection (cubeMap (CubeSub.close side)) :=
  ((oldPresentation A B path side).encode.thenFamily (endpointComparison A B path side).familyMap).thenFamily
    (newPresentation A B path).decode

private def toDisplayed_lift : (toDisplayed A B path side).Lift := by
  let first := oldPresentation A B path side
  let last := newPresentation A B path
  let inverse : FamilyMap.Presentation (movingInput A B path).normalizedGlueFamily.projection
      (movingInput A B path).glueData.contextMap :=
    { encode := last.decode
      decode := last.encode
      encode_decode := last.decode_encode
      decode_encode := last.encode_decode }
  exact (first.exactLift.thenLift (endpointComparison_lift A B path side)).thenLift inverse.exactLift

private theorem toDisplayed_preserves : (toDisplayed A B path side).Preserves
    (closedCode A B path side).kan (patchedCode A B path).kan :=
  FamilyMap.Preserves.thenFamily
    (FamilyMap.Preserves.thenFamily
      ((oldPresentation A B path side).encode_preserves (closedRawKan A B path side))
      (raw_preserves A B path side))
    ((newPresentation A B path).decode_preserves (movingRawKan A B path))

private noncomputable def endpointReindexIso : FibrantIso (closedCode A B path side)
    (russellUniverse.restrict (patchedCode A B path) (CubeSub.close side)) :=
  Fibrant.reindexIso (toDisplayed A B path side) (toDisplayed_lift A B path side) (toDisplayed_preserves A B path side)

private theorem cast_heq {first next : Type u} (same : first = next) (value : first) : HEq (cast same value) value := by
  subst next
  rfl

private theorem toDisplayed_active {e : Nat} (site : (representable (d+1)).At e)
    (active : (uaExtent d).asFace.holds site)
    (before : (closedCode A B path side).family.fibre site)
    (after : (patchedCode A B path).family.fibre ((cubeMap (CubeSub.close side)).apply site))
    (same : HEq before after) :
    (toDisplayed A B path side).value.apply ⟨site, before⟩ = ⟨(cubeMap (CubeSub.close side)).apply site, after⟩ := by
  let a := closedInput A B path side
  let b := movingInput A B path
  let compare := endpointComparison A B path side
  let newSite := (cubeMap (CubeSub.close side)).apply site
  let visible := (compare.face site).mp active
  let oldMember := cast (a.normalizedGlueFibre_active site active) before
  let newMember := cast (b.normalizedGlueFibre_active newSite visible) after
  let oldPart : a.glueData.PartAt site := ⟨⟨⟨site, active⟩, oldMember⟩, rfl⟩
  let newPart : b.glueData.PartAt newSite := ⟨⟨⟨newSite, visible⟩, newMember⟩, rfl⟩
  have partEq : compare.mapPartAt oldPart = newPart := by
    apply Subtype.ext
    apply Sigma.ext
    · exact Subtype.ext (compare.part.over oldPart.val)
    · exact (closedPartMap_member A B path side oldPart.val).trans
        ((cast_heq _ _).trans (same.trans (cast_heq _ _).symm))
  have beforeRaw : a.normalizedGlueEncode.apply ⟨site, before⟩ = ⟨site, a.glueData.fromPart oldPart⟩ :=
    Sigma.ext rfl (heq_of_eq (a.normalizedGlueEncodeAt_active before active))
  have afterRaw : b.normalizedGlueEncode.apply ⟨newSite, after⟩ = ⟨newSite, b.glueData.fromPart newPart⟩ :=
    Sigma.ext rfl (heq_of_eq (b.normalizedGlueEncodeAt_active after visible))
  have rawEq : compare.familyMap.value.apply ⟨site, a.glueData.fromPart oldPart⟩ =
      ⟨newSite, b.glueData.fromPart newPart⟩ := by
    refine Sigma.ext ?_ ?_
    · rfl
    · exact heq_of_eq ((compare.map_fromPart oldPart).trans (congrArg b.glueData.fromPart partEq))
  have covers : compare.familyMap.value.apply (a.normalizedGlueEncode.apply ⟨site, before⟩) =
      b.normalizedGlueEncode.apply ⟨newSite, after⟩ :=
    (congrArg compare.familyMap.value.apply beforeRaw).trans (rawEq.trans afterRaw.symm)
  exact (congrArg b.normalizedGlueDecode.apply covers).trans
    ((newPresentation A B path).decode_encode ⟨newSite, after⟩)

/-- The endpoint isomorphism is the literal common member identification
    at every cube of the exterior face. -/
noncomputable def patchedEndpoint : EndpointIso A B path (extension A B path) side where
  iso := endpointReindexIso A B path side
  fixed site active before after same := by
    let change := cubeMap (CubeSub.close side : CubeSub ((d+1)+1) (d+1))
    apply ((patchedCode A B path).family.reindexLift change).ext
    · exact (endpointReindexIso A B path side).forward.over ⟨site, before⟩
    · exact (Fibrant.reindexIso_forward_project (toDisplayed A B path side)
        (toDisplayed_lift A B path side) (toDisplayed_preserves A B path side) ⟨site, before⟩).trans
        (toDisplayed_active A B path side site active before after same)

/-- The identity-right Glue path of actual chosen path transport is
    homotopic to the original path with both endpoint codes fixed. -/
noncomputable def identityRightUaInverse :
    CodeSquare.Homotopy
      (uaPathOfEquivalence A B (leftMap A B path) (pathToEquivalence A B path).fibreExtension) path :=
  identityRightComparison A B path (extension A B path)
    (patchedEndpoint A B path false) (patchedEndpoint A B path true)

end

end NatCubical.Glue.Sections.Russell.MovingUa
