import CubicalSignatureNativeCheckedTorusAnchorNameReadback
import CubicalSignatureNativeCheckedTorusJointReplacement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusJointAnchorRead

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original)
open SignatureNativeCheckedTorusJointReplacement (Compatible selected_leg)
open SignatureNativeCheckedTorusAnchorNameReadback (localObject physical geometricName keepsDisplay joint_images)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeSmallAttachmentAnchorReadback (GeometricComparison)
open SignatureNativeSmallAttachmentReselectedAnchor (Reselection fromJoint rightTrack)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev shape := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)

variable (W : Model (shape site)) {Request : Context.{u}} (joint : Map W.total Request)
  (chosen : Kan Cofibrations.original joint)

private abbrev localModel := localObject site host converts W
private abbrev chart := physical site host converts W
private abbrev before := original site host converts W

abbrev lexical := (chart site host converts W).forward.thenMap joint

private def lexicalKan : Kan Cofibrations.original (lexical site host converts W joint) :=
  ((chart site host converts W).symm.backwardLift joint).liftKan chosen

variable (parameter : Map Request (localModel site host converts W).scope.total)
  (over : (lexical site host converts W joint).thenMap parameter =
    (localModel site host converts W).projection)
  (fits : Compatible (localModel site host converts W) (before site host converts W) (lexical site host converts W joint))

private abbrev name :=
  SignatureNativeCheckedTorusJointReplacement.selected (localModel site host converts W) (before site host converts W)
    (lexical site host converts W joint) (lexicalKan site host converts W joint chosen) fits parameter over

/-- A compatible reselected joint name in the actual recorded model
    on the given geometric display and its exact chosen Kan. -/
abbrev selected : RecordedModel (D site host converts) :=
  ⟨recovered site host converts W, name site host converts W joint chosen parameter over fits⟩

private theorem held :
    (name site host converts W joint chosen parameter over fits).map.value.thenMap (lexical site host converts W joint) =
      (before site host converts W).map.value.thenMap (lexical site host converts W joint) :=
  selected_leg (localModel site host converts W) (before site host converts W) (lexical site host converts W joint)
    (lexicalKan site host converts W joint chosen) fits parameter over (Map.identityMap Request)

variable {X Y : Model (shape site)} {old new : Roof site.input Globular.{u} (X := X) (Y := Y)}
  (comparison : GeometricComparison Globular.{u} W old new)
  (oldRead : Map Request old.apex.total) (newRead : Map Request new.apex.total) (pathRead : Map Request (paths Y.total))
  (oldReads : joint.thenMap oldRead = comparison.toOld.value)
  (newReads : joint.thenMap newRead = comparison.toNew.value)
  (pathReads : joint.thenMap pathRead = rightTrack comparison)

include oldReads newReads pathReads in
/-- Reselecting over the three retained outputs gives the exact
    stationary comparison in the checked global recorded category. -/
theorem read :
    Reselection comparison ((view site host converts).obj (selected site host converts W joint chosen parameter over fits)) :=
  fromJoint comparison joint oldRead newRead pathRead oldReads newReads pathReads
    (keepsDisplay site host converts W (name site host converts W joint chosen parameter over fits).map)
    (joint_images site host converts W (name site host converts W joint chosen parameter over fits).map
      joint (held site host converts W joint chosen parameter over fits))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusJointAnchorRead
