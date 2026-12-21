import CubicalSignatureNativeSmallAttachmentStationaryCommonRoof
import CubicalSignatureNativeCheckedTorusRoofNormalization
import CubicalSignatureNativeCheckedTorusRoofGraphFunctor

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusStationaryCommonRoof

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentRoofConnector (Roof Marks)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentMovingRoofs (startRoof)
open SignatureNativeCheckedTorusPhysicalFullAssembly (GeometricRoof witnessAt)
open SignatureNativeCheckedTorusPhysicalMotion (left_chart right_chart)
open SignatureNativeCheckedTorusPathReification (leftLeg rightLeg)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeCheckedTorusRoofGraphFunctor (pushed)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

section Geometric

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
  {X Y : Model (attachment site.input Globular.{u})}
  {R : Roof site.input Globular.{u} (X := X) (Y := Y)} (M : ReifiedMotion site.input Globular.{u} R)

/-- The original geometric start display and its two reified legs
    coincide with the strict pushed graph. -/
theorem lower_matches : startRoof M.left M.right M.mark = pushed site small R := by
  let apexSmall := displayedSmall R.apex.family.family (small R.apex.old)
  let endSmall := displayedSmall Y.family.family (small Y.old)
  have first : M.left.start = leftLeg site R.left R.right R.cover apexSmall endSmall :=
    Arrow.ext M.left_old (M.left_map.trans (left_chart site R apexSmall endSmall).symm)
  have next : M.right.start = rightLeg site R.left R.right R.cover apexSmall endSmall :=
    Arrow.ext M.right_old (M.right_map.trans (right_chart site R apexSmall endSmall).symm)
  change (⟨(pushed site small R).apex, M.left.start, M.right.start, M.mark⟩ : Roof site.input Globular.{u}) =
    pushed site small R
  unfold pushed
  congr 1

private theorem retag_marked {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {cell : Context.{u}}
    {X Y : Model (attachment arity cell)} {R A B : Roof arity cell (X := X) (Y := Y)}
    (same : A = B) (leg : Cocycle.Refinement (@Marks K P arity cell) R A)
    (mark : Marked (attachment arity cell) leg.value) :
    Marked (attachment arity cell) (same ▸ leg : Cocycle.Refinement (@Marks K P arity cell) R B).value := by
  cases same
  exact mark

/-- The graph-pushed start and the actual upper share the same common refinement. -/
def refinePushed : Cocycle.Refinement (@Marks K P site.input Globular.{u})
    (SignatureNativeSmallAttachmentStationaryCommonRoof.common site.input Globular.{u} M) (pushed site small R) :=
  (lower_matches site small M) ▸ SignatureNativeSmallAttachmentStationaryCommonRoof.toLower site.input Globular.{u} M

theorem refinePushed_marked : Marked (attachment site.input Globular.{u}) (refinePushed site small M).value :=
  retag_marked (lower_matches site small M) (SignatureNativeSmallAttachmentStationaryCommonRoof.toLower site.input Globular.{u} M)
    (SignatureNativeSmallAttachmentStationaryCommonRoof.toLower_marked site.input Globular.{u} M)

end Geometric

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
  {X Y : RecordedModel (D site host converts)} (R : GeometricRoof site host converts X Y)

private abbrev read := @SignatureNativeCheckedTorusRoofNormalization.reader K P scope site host (@converts)
private abbrev witness := @witnessAt K P scope site host (@converts) small (read site host converts) X Y R
abbrev motion := (witness site host converts small R).motion
abbrev lower := startRoof (motion site host converts small R).left (motion site host converts small R).right
  (motion site host converts small R).mark

/-- The actual canonical upper roof, before any ordinary localization. -/
abbrev upper := (motion site host converts small R).upper

abbrev upper_apex := (witness site host converts small R).chosen
abbrev upper_reads := (witness site host converts small R).reads

/-- Both ends of physical roof normalization have a direct common marked refinement. -/
abbrev common := SignatureNativeSmallAttachmentStationaryCommonRoof.common site.input Globular.{u}
  (motion site host converts small R)

abbrev toLower := SignatureNativeSmallAttachmentStationaryCommonRoof.toLower site.input Globular.{u}
  (motion site host converts small R)

abbrev toUpper := SignatureNativeSmallAttachmentStationaryCommonRoof.toUpper site.input Globular.{u}
  (motion site host converts small R)

abbrev toLower_marked := SignatureNativeSmallAttachmentStationaryCommonRoof.toLower_marked site.input Globular.{u}
  (motion site host converts small R)

abbrev toUpper_marked := SignatureNativeSmallAttachmentStationaryCommonRoof.toUpper_marked site.input Globular.{u}
  (motion site host converts small R)

/-- The canonical reified lower roof is exactly the functorial pushed graph roof. -/
theorem lower_is_pushed : lower site host converts small R = pushed site small R :=
  lower_matches site small (motion site host converts small R)

/-- This strict refinement has the identical target used by the graph functor. -/
abbrev toPushed := @refinePushed K P scope site small ((view site host converts).obj X) ((view site host converts).obj Y)
  R (motion site host converts small R)

abbrev toPushed_marked := @refinePushed_marked K P scope site small ((view site host converts).obj X) ((view site host converts).obj Y)
  R (motion site host converts small R)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusStationaryCommonRoof
