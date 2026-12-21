import CubicalSignatureNativeCheckedTorusGraphAnchorName

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphAnchorRecorded

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusGraphAnchorName (rawAnchor localAnchor initial request localChoice shapeName name)
open SignatureNativeCheckedTorusAnchorNameReadback (geometricName keepsDisplay)
open SignatureNativeCheckedTorusJointReplacement (Compatible)
open SignatureNativeAttachmentAnchoredFactor (anchor)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentReselectedAnchor (readName)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeTorusRecordedModels (Globular)

universe u

noncomputable section

private theorem read_display {K : Context.{u}} {P : Prefix K}
    {arity : Shape P.paths} {cell : Context.{u}}
    {chosen original : Model (attachment arity cell)} (same : chosen.display = original.display) :
    (⟨original.display, readName same⟩ : Model (attachment arity cell)) = chosen := by
  rcases original with ⟨carrier, named⟩
  dsimp at same
  subst carrier
  rfl

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private abbrev shape := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host converts
private abbrev view := @global K P scope site host converts

variable {X Y : Model (shape site)} (f : Arrow X Y) (smallX : Small.{u} X.total) (smallY : Small.{u} Y.total)
  (fits : Compatible (localAnchor site host converts f smallX smallY)
    (initial site host converts f smallX smallY) (request site host converts f smallX smallY))

def recorded : RecordedModel (D site host converts) :=
  ⟨recovered site host converts (rawAnchor site f smallX smallY), localChoice site host converts f smallX smallY fits⟩

/-- The new physical anchor name really is the image of an actual
    selected recorded model. Its chosen display remains the original
    small based-path display. -/
theorem reads :
    anchor f smallX smallY (name site host converts f smallX smallY fits) =
      (view site host converts).obj (recorded site host converts f smallX smallY fits) :=
  read_display (chosen := geometricName site host converts (rawAnchor site f smallX smallY)
    (shapeName site host converts f smallX smallY fits))
    (original := rawAnchor site f smallX smallY)
    (keepsDisplay site host converts (rawAnchor site f smallX smallY)
      (shapeName site host converts f smallX smallY fits))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphAnchorRecorded
