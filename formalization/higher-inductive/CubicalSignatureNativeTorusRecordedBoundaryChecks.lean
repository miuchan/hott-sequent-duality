import CubicalSignatureNativeCheckedTorusGeometricSelectedChecks
import CubicalSignatureNativeCheckedTorusRecordedRoofView
import CubicalSignatureNativeRoofDiagramLifting
import CubicalSignatureNativeTorusRoofLexicalProfile

namespace NatCubical.Glue.Sections.SignatureNativeTorusRecordedBoundaryChecks

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedArrows.Native (RecordedMarked)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureSubdivisionBoundaryAnchor (Flag OnBoundary)
open SignatureNativeRoofDiagramLifting (fixedCategory includeFixed)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev marked := @RecordedMarked K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))

private abbrev view := SignatureNativeCheckedTorusRecordedRoofView.geometric site host converts X Y

theorem checks_of_roof (roof : Cocycle (marked site host converts) X Y) :
    ChecksJ site host converts ((view site host converts X Y).obj roof).apex :=
  SignatureNativeCheckedTorusGeometricSelectedChecks.checks site host converts roof.apex

variable {V : Type (u+1)} (precedes : V → V → Prop) (boundary : V → Bool)
  (input : Functor (SignatureSubdivisionBoundaryAnchor.category precedes)
    (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (original : Functor (@fixedCategory (SignatureSubdivisionBoundaryAnchor.category precedes) (OnBoundary boundary))
    (Cocycle.category (marked site host converts) X Y))
  (exactBoundary : (@includeFixed (SignatureSubdivisionBoundaryAnchor.category precedes) (OnBoundary boundary)).comp input =
    original.comp (view site host converts X Y))

include exactBoundary in
private theorem exact_label (i : Flag precedes) (hit : OnBoundary boundary i) :
    input.obj i = (view site host converts X Y).obj (original.obj ⟨i, hit⟩) :=
  congrArg (fun diagram : Functor
    (@fixedCategory (SignatureSubdivisionBoundaryAnchor.category precedes) (OnBoundary boundary))
    (Roofs site (geometric site host converts X) (geometric site host converts Y)) => diagram.obj ⟨i, hit⟩) exactBoundary

include exactBoundary in
/-- A diagram with a prescribed recorded boundary obtains all required
    geometric name checks from that very boundary diagram. -/
theorem checks (i : Flag precedes) (hit : OnBoundary boundary i) :
    ChecksJ site host converts (input.obj i).apex :=
  (congrArg (fun roof : (Roofs site (geometric site host converts X) (geometric site host converts Y)).Obj =>
    ChecksJ site host converts roof.apex)
    (exact_label site host converts X Y precedes boundary input original exactBoundary i hit)).mpr
      (checks_of_roof site host converts X Y (original.obj ⟨i, hit⟩))

end
end NatCubical.Glue.Sections.SignatureNativeTorusRecordedBoundaryChecks
