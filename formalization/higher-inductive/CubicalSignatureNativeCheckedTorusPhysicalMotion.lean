import CubicalSignatureNativeSmallAttachmentPhysicalMotion
import CubicalSignatureNativeCheckedTorusPathReification

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPhysicalMotion

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentRoofConnector (Roof towardLeft towardRight normalProject)
open SignatureNativeSmallAttachmentPhysicalMotion (reified)
open SignatureNativeCheckedTorusPathReification (apex leftLeg rightLeg smallApex)
open SignatureNativeSmallKanDisplay (decode)
open SignatureNativeRelativeKanSmallness (Small)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  {X Y : Model (attachment site.input Globular.{u})}
  (R : Roof site.input Globular.{u} (X := X) (Y := Y)) (smallA : Small.{u} R.apex.total) (smallY : Small.{u} Y.total)

private abbrev pathSmall := smallApex site R.right smallA smallY

/-- The physical connector and the checked refinement use exactly the
    same path display, initial name and chosen Kan operation. -/
theorem reified_path :
    reified site.input Globular.{u} R (pathSmall site R smallA smallY) =
      apex site R.left R.right R.cover smallA smallY := rfl

theorem left_chart :
    (leftLeg site R.left R.right R.cover smallA smallY).value =
      (decode (normalProject site.input Globular.{u} R) (pathSmall site R smallA smallY)).value.thenMap
        (towardLeft site.input Globular.{u} R).value := rfl

theorem right_chart :
    (rightLeg site R.left R.right R.cover smallA smallY).value =
      (decode (normalProject site.input Globular.{u} R) (pathSmall site R smallA smallY)).value.thenMap
        (towardRight site.input Globular.{u} R).value := rfl

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPhysicalMotion
