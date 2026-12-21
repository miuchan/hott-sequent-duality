import CubicalSignatureNativeCheckedTorusGraphHornFactor
import CubicalSignatureNativeCheckedTorusGraphIntoCoverage
import CubicalSignatureNativeCheckedTorusGraphSelectionDescent

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphSelectedFactor

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusGraphHornFactor (frame preserves_horns)
open SignatureNativeCheckedTorusGraphIntoCoverage (covers)
open SignatureNativeCheckedTorusGraphSelectionDescent (checks)
open SignatureNativeRelativeKanSmallness (Small)

universe u
noncomputable section

private def firstProp {P Q R : Prop} (_ : P → Q → R) : Prop := P
private def secondProp {P Q R : Prop} (_ : P → Q → R) : Prop := Q

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev D := @diagram K P scope site host converts
private abbrev view := @global K P scope site host converts

variable {X Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y)
  (smallX : Small.{u} ((view site host converts).obj X).total)
  (smallY : Small.{u} ((view site host converts).obj Y).total)

private abbrev descent := checks site host converts
  (@frame K P scope site host converts X Y f smallX smallY)

private abbrev horns := @preserves_horns K P scope site host converts X Y f smallX smallY

private abbrev covering := fun d => @covers K P scope site host converts X Y f smallX smallY d

private theorem horn_type :
    (type_of% (horns site host converts f smallX smallY)) =
      firstProp (descent site host converts f smallX smallY) := rfl

private theorem cover_type :
    (type_of% (covering site host converts f smallX smallY)) =
      secondProp (descent site host converts f smallX smallY) := rfl

/-- The pushed graph-completion name is the actual checker selection
    at both written J computations. -/
abbrev selected_packet :=
  (descent site host converts f smallX smallY)
    (no_implicit_lambda% (@Eq.mp (type_of% (horns site host converts f smallX smallY))
      (firstProp (descent site host converts f smallX smallY)) (horn_type site host converts f smallX smallY)
      (horns site host converts f smallX smallY)))
    (no_implicit_lambda% (@Eq.mp (type_of% (covering site host converts f smallX smallY))
      (secondProp (descent site host converts f smallX smallY)) (cover_type site host converts f smallX smallY)
      (covering site host converts f smallX smallY)))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphSelectedFactor
