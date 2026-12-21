import CubicalSignatureNativeCheckedTorusLoggedRawDecode
import CubicalSignatureNativeCheckedTorusLoggedMarkKernel

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedMarked

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusLoggedGeometry (src geometry rawProjection)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCheckedTorusFifthCoherentTransport (family_exact nativeBoundary)
open SignatureNativeCheckedLoopArrows (read_projects)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusLoggedNameCover (Labels projection liftedName lifted_projects kan)
open SignatureNativeTorusCheckedFillers (ambient)
open SignatureNativeCheckedTorusShapeKanBridge (nameArrow rawMatch nameArrow_marked nameArrow_preserves)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Arrow Marked)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeSmallKanDisplay (encode decode iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

private theorem retag_inverse {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) {d : Nat} (p : F.family.total.At d) :
    (readSame same).apply ((readSame same.symm).apply p) = p := by cases same; rfl

private def retag {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    FamilyMap F.family.projection G.family.projection (Map.identityMap A) where
  value := readSame same.symm
  over point := congrArg (fun map => map.apply point) (read_projects same.symm)

private theorem retag_keeps {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (retag same).Preserves F.kan G.kan := by
  cases same
  exact FamilyMap.identity_preserves F.kan

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) (X : RecordedModel (@diagram K P scope site host converts))
  (size : Small.{u} (src site host converts X).scope.total) (small : Small.{u} (src site host converts X).E)

private abbrev localAt := src site host converts X
private abbrev old := (display site host converts X.old).old
private abbrev target := (@global K P scope site host (@converts)).obj X
private abbrev stored := liftedName (localAt site host converts X) X.geometry
private abbrev smallCover := SignatureNativeTorusLoggedNameCover.small (localAt site host converts X) size small
private abbrev identity := site.input.change (P.models.id (old site host converts X))

private theorem aligns : Russell.decodeFibrant (localAt site host converts X).reader.domain.name =
    (target site host converts X).family :=
  family_exact (nativeBoundary site host converts X.old) (checkedReader site host converts)
    (actualChart site host converts X.old) (chosen_family site host converts X.old)

private abbrev render := readSame (aligns site host converts X).symm
private abbrev scene := readSame (aligns site host converts X)

private def baseChart : CubicalMaps.Iso (localAt site host converts X).E (target site host converts X).total where
  forward := render site host converts X
  backward := scene site host converts X
  backward_forward := retag_inverse (aligns site host converts X)
  forward_backward := retag_inverse (aligns site host converts X).symm

private theorem index_kept : (baseChart site host converts X).forward.thenMap (target site host converts X).project =
    (localAt site host converts X).projection :=
  read_projects (aligns site host converts X).symm

private abbrev into := SignatureNativeCheckedTorusLoggedMarkKernel.covering site.input Globular.{u}
  (target site host converts X) (projection (localAt site host converts X)) (localAt site host converts X).projection
  (baseChart site host converts X) (index_kept site host converts X)

private theorem name_reads : (stored site host converts X).value.thenMap (into site host converts X).value =
    (tensor (Map.identityMap Globular.{u}) (identity site host converts X)).thenMap (swap.thenMap (target site host converts X).name.value) := by
  have values := congrArg (fun m => m.thenMap (render site host converts X))
    (lifted_projects (localAt site host converts X) X.geometry)
  refine values.trans (Map.equal_of_apply_eq fun p => ?_)
  exact (congrArg (fun q => (render site host converts X).apply (X.geometry.map.value.apply (p.1, q)))
    (congrArg (fun m => m.apply p.2) (site.input.change_id (old site host converts X)))).symm

/-- The concrete projection out of the native protected name cover,
    preserving the old recorded name as a literal strict arrow. -/
def project : Arrow (geometry site host converts X size small) (target site host converts X) :=
  nameArrow site.input Globular.{u} (old site host converts X) (rawProjection site host converts X)
    (smallCover site host converts X size small) (kan (localAt site host converts X))
    (stored site host converts X) (P.models.id (old site host converts X)) (into site host converts X)
    (name_reads site host converts X)

/-- The literal native projection remains marked after small-display
    reification and the checked lexical chart. -/
theorem project_marked : Marked (attachment site.input Globular.{u})
    (project site host converts X size small) := by
  have exactLift := SignatureNativeCheckedTorusLoggedMarkKernel.matching site.input Globular.{u}
    (target site host converts X) (projection (localAt site host converts X)) (localAt site host converts X).projection
    (baseChart site host converts X) (index_kept site host converts X)
    (SignatureNativeTorusLoggedNameCover.marked (localAt site host converts X))
  exact nameArrow_marked _ _ _ _ _ _ _ _ _ _ (P.identityMarked _) exactLift

/-- The marked projection also preserves the chosen Kan compositions
    of the original checked target. -/
theorem project_preserves :
    (project site host converts X size small).display.value.Preserves
      (geometry site host converts X size small).family.kan (target site host converts X).family.kan :=
  nameArrow_preserves _ _ _ _ _ _ _ _ _ _
    (SignatureNativeCheckedTorusLoggedMarkKernel.covering_keeps site.input Globular.{u}
      (target site host converts X) (projection (localAt site host converts X)) (localAt site host converts X).projection
      (baseChart site host converts X) (index_kept site host converts X)
      (kan (localAt site host converts X)) (ambient (localAt site host converts X).reader)
      (SignatureNativeTorusLoggedNameCover.preserves (localAt site host converts X))
      (retag_keeps (aligns site host converts X)))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedMarked
