import CubicalSignatureNativeCheckedTorusRecordedRoofReading
import CubicalSignatureNativeCheckedTorusReadRefinement
import CubicalSignatureNativeCheckedTorusRecordedImageEquality
import CubicalSignatureNativeCheckedTorusRecordedPreserves
import CubicalSignatureLocalizedRoofPreservingAction

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedFaithfulByPick

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusPhysicalFullAssembly (PhysicalReader GeometricRoof)
open SignatureNativeCheckedTorusRecordedRoofReading (chosen chosen_represents chosen_keeps)
open SignatureNativeCheckedTorusRecordedImageEquality (RecordedFaithful)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves PreservingFractions preserves_id preserves_comp)
open SignatureLocalizedRoofWordDescent (Normalization Roof)
open SignatureLocalizedRoofAnchors (presentRoof)
open SignatureLocalizedRoofPreservingAction (Fractions)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Arrow Model Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u v x y

noncomputable section

section Generic

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}} (present : Functor S C)
  (marked : ∀ {X Y}, C.Hom X Y → Prop) (system : HypercoverSystem marked)
  (weak : ∀ {X Y}, S.Hom X Y → Prop) (agrees : ∀ {X Y} (a : S.Hom X Y), marked (present.map a) ↔ weak a)
  (good : ∀ {X Y}, S.Hom X Y → Prop)

variable (pick : ∀ {X Y : S.Obj}, Roof present marked X Y → Cocycle weak X Y)

private abbrev readPicked {X Y : S.Obj} (r : Roof present marked X Y) : (Localization.category weak).Hom X Y :=
  Localization.fraction weak (pick r)

/-- The fractions read from a chosen roof function respect every
    literal geometric refinement. -/
abbrev PickRefines : Prop := ∀ {X Y : S.Obj} {r t : Roof present marked X Y},
  Cocycle.Refinement marked r t → readPicked present marked weak pick r = readPicked present marked weak pick t

/-- A chosen roof function reads the original fraction of every
    presented roof in the designated class. -/
abbrev PickAnchors : Prop := ∀ {X Y : S.Obj} (roof : Cocycle weak X Y), good roof.left → good roof.right →
  readPicked present marked weak pick (presentRoof present marked weak agrees roof) = Localization.fraction weak roof

/-- A choice of source roofs determines the reader. Package the
    properties for this reader without a second independent read map. -/
structure Tests where
  keep : ∀ {X Y : S.Obj} (r : Roof present marked X Y), good (pick r).left ∧ good (pick r).right
  correct : ∀ {X Y : S.Obj} (r : Roof present marked X Y),
    Localization.fraction marked (presentRoof present marked weak agrees (pick r)) = Localization.fraction marked r
  refine : PickRefines present marked weak pick
  anchors : PickAnchors present marked weak agrees good pick

variable (compose : ∀ {X Y Z : S.Obj} {a : S.Hom X Y} {b : S.Hom Y Z}, good a → good b → good (S.thenDo a b))
  (ids : ∀ X : S.Obj, good (S.id X))
  (tests : Tests present marked weak agrees good pick)
  (factors : Fractions weak good)

/-- Apply the preserving action to the canonical fraction reading of a
    roof choice, over the exact original chosen marks. -/
def actionFromPick : Normalization present marked system weak :=
  @SignatureLocalizedRoofPreservingAction.normalization S C present marked system weak agrees
    (@readPicked S C present marked weak (@pick)) good compose (@pick) (@tests.keep) (@tests.correct)
    (@tests.refine) (@tests.anchors) ids factors

abbrev faithfulFromPick := @SignatureLocalizedRoofWordDescent.faithful S C present marked system weak
  (actionFromPick present marked system weak agrees good (@pick) (@compose) ids tests factors) agrees

end Generic

section Native

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev S := @recorded K P scope site host (@converts)
private abbrev F := @global K P scope site host (@converts)
private abbrev weak := @RecordedMarked K P scope site host (@converts)
private abbrev attached := attachment site.input Globular.{u}
private abbrev C := category (attached site)
private abbrev mark := @Marked K P site.input (attached site)
private abbrev agrees := @mark_agrees K P scope site host (@converts)
private abbrev good := @Preserves K P scope site host (@converts)
private abbrev system := hypercovers (attached site)

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model)) (read : @PhysicalReader K P scope site host (@converts))

private abbrev nativeRoof (X Y : (S site host converts).Obj) :=
  @Roof (S site host converts) (C site) (F site host converts) (mark site) X Y

private def physicalRoof {X Y : (S site host converts).Obj} (roof : nativeRoof site host converts X Y) :
    @GeometricRoof K P scope site host (@converts) X Y := roof

/-- The actual selected upper roof, read on the nominal geometric
    roof type of the original recorded presentation. -/
def pick {X Y : (S site host converts).Obj} (roof : nativeRoof site host converts X Y) :=
  @chosen K P scope site host (@converts) small (@read) X Y (physicalRoof site host converts roof)

private abbrev keepNative {X Y : (S site host converts).Obj} (roof : nativeRoof site host converts X Y) :=
  @chosen_keeps K P scope site host (@converts) small (@read) X Y (physicalRoof site host converts roof)

private abbrev correctNative {X Y : (S site host converts).Obj} (roof : nativeRoof site host converts X Y) :=
  @chosen_represents K P scope site host (@converts) small (@read) X Y (physicalRoof site host converts roof)

abbrev selected {X Y : (S site host converts).Obj} (roof : nativeRoof site host converts X Y) :=
  Localization.fraction (@weak K P scope site host (@converts))
    (@pick K P scope site host (@converts) small (@read) X Y roof)

/-- The original native geometric refinements act on the two selected
    source fractions exactly. -/
abbrev Refinement := @PickRefines (S site host converts) (C site) (F site host converts) (mark site)
  (@weak K P scope site host (@converts)) (@pick K P scope site host (@converts) small (@read))

/-- The source reading is anchored on the roofs with two actual
    chosen-preserving strict legs. -/
abbrev Anchor := @PickAnchors (S site host converts) (C site) (F site host converts) (mark site)
  (@weak K P scope site host (@converts)) (@agrees K P scope site host (@converts)) (@good K P scope site host (@converts))
  (@pick K P scope site host (@converts) small (@read))

private abbrev tests (refine : Refinement site host converts small read) (anchor : Anchor site host converts small read) :=
    @Tests.mk (S site host converts) (C site) (F site host converts) (mark site)
      (@weak K P scope site host (@converts)) (@agrees K P scope site host (@converts)) (@good K P scope site host (@converts))
      (@pick K P scope site host (@converts) small (@read))
      (@keepNative K P scope site host (@converts) small (@read))
      (@correctNative K P scope site host (@converts) small (@read)) refine anchor

/-- The explicitly stated native refinement, anchoring and preserving
    fractions give faithfulness in the original recorded localization. -/
abbrev faithful (refine : Refinement site host converts small read) (anchor : Anchor site host converts small read)
    (factors : PreservingFractions site host converts) :=
  @faithfulFromPick (S site host converts) (C site) (F site host converts) (mark site) (system site)
    (@weak K P scope site host (@converts)) (@agrees K P scope site host (@converts)) (@good K P scope site host (@converts))
    (@pick K P scope site host (@converts) small (@read)) (@preserves_comp K P scope site host (@converts))
    (preserves_id site host converts) (tests site host converts small read refine anchor) factors

/-- The actual geometric refinement theorem discharges the refinement
    test for the same literal chosen upper roofs. -/
theorem respects_refinement : Refinement site host converts small read := by
  intro X Y r t edge
  exact @SignatureNativeCheckedTorusReadRefinement.selected_eq K P scope site host (@converts) small (@read) X Y
    (physicalRoof site host converts r) (physicalRoof site host converts t) edge

/-- With the actual refinement proof, the remaining assumptions are
    anchoring the preserving roofs and factoring native strict arrows. -/
abbrev fromChecks (anchor : Anchor site host converts small read)
    (factors : PreservingFractions site host converts) :=
  @faithful K P scope site host (@converts) small (@read)
    (respects_refinement site host converts small read) anchor factors

end Native
end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedFaithfulByPick
