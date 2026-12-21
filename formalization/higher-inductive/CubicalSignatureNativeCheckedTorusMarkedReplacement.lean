import CubicalSignatureNativeCheckedTorusHornReplacement
import CubicalSignatureNativeSmallAttachmentMovingNames
import CubicalSignatureNativeCheckedTorusShapeModels
import CubicalSignatureNativeCheckedTorusWedgeAgreement
import CubicalSignatureLocalizedFullImage

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedReplacement

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCheckedTorusFifthCoherentTransport (family_exact nativeBoundary)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusRecordedGuard (present)
open SignatureNativeCheckedTorusHornReplacement (Original line_starts line_selected line_wedge chosenMember)
open SignatureNativeRelativeSectionCubes (pathMap)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativeSmallAttachmentModels (Attachment Arrow Model Marked)
open SignatureNativeSmallAttachmentProducts (attachment restrict restrictModel)
open SignatureNativeSmallAttachmentMovingNames (Stationary endModel end_matches end_named backToStart backToStartInverse
  restrict_end_value underEnd underMiddle underEvaluate under_marked localizedIso localizedInverse)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativeRawTorusProduct (Wedge Torus)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open BrownMappingPaths (paths applyPaths constant)
open GuardedCarrierReflection

universe u

noncomputable section

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusHornReplacement.line

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) (X : (installed site host converts).models.Obj)

abbrev checked := SignatureNativeCheckedTorusFifthStrict.Native.checked site host converts X
private abbrev Q := site.input.space (display site host converts X).old
private abbrev native := (display site host converts X).family

private theorem display_eq : (Russell.decodeFibrant (checked site host converts X).reader.domain.name) = native site host converts X :=
  family_exact (nativeBoundary site host converts X) (checkedReader site host converts)
    (actualChart site host converts X) (chosen_family site host converts X)

private def identify {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    FamilyMap F.family.projection G.family.projection (Map.identityMap A) where
  value := readSame same.symm
  over point := by
    cases same
    rfl

private abbrev intoNative := identify (display_eq site host converts X)

private def swap {A D : Context.{u}} : Map (Product A D) (Product D A) := ⟨Prod.swap, fun _ _ => rfl⟩

private theorem transfer_stationary {Q A D E F : Context.{u}} (along : Map A D)
    (old : Map (Product D Q) E) (line : Map (Product D Q) (paths E)) (read : Map E F)
    (still : (SignatureNativePrefixRelativeMapSpaces.tensor along (Map.identityMap Q)).thenMap line =
      ((SignatureNativePrefixRelativeMapSpaces.tensor along (Map.identityMap Q)).thenMap old).thenMap (constant E)) :
    (SignatureNativePrefixRelativeMapSpaces.tensor (Map.identityMap Q) along).thenMap
      ((swap.thenMap line).thenMap (applyPaths read)) =
      ((SignatureNativePrefixRelativeMapSpaces.tensor (Map.identityMap Q) along).thenMap
        ((swap.thenMap old).thenMap read)).thenMap (constant F) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨parameter, wedge⟩
  let original := ((SignatureNativePrefixRelativeMapSpaces.tensor along (Map.identityMap Q)).thenMap old).apply (wedge, parameter)
  exact (congrArg (fun map => read.apply (map.apply (wedge, parameter))) still).trans (read.natural original CubeSub.weaken).symm

/-- Translate the literal shape argument order and the chosen family
    chart, retaining the actual installed native display. -/
def nativeName {Shape : Context.{u}}
    (name : FamilyMap (snd Shape (Q site host converts X)) (checked site host converts X).projection (Map.identityMap _)) :
    Model (attachment site.input Shape) where
  display := display site host converts X
  name := ⟨(swap.thenMap name.value).thenMap (intoNative site host converts X).value, fun point =>
    ((intoNative site host converts X).over (name.value.apply point.swap)).trans (name.over point.swap)⟩

section Read

variable {Shape : Context.{u}} (model : Model (attachment site.input Shape))
  (same : model.display = display site host converts X)

/-- Retain the original name on its equal chosen display, for exact
    reading and writing without changing the underlying model. -/
def atDisplay : Model (attachment site.input Shape) :=
  ⟨display site host converts X, same ▸ model.name⟩

theorem atDisplay_eq : atDisplay site host converts X model same = model := by
  rcases model with ⟨prior, names⟩
  dsimp at same
  subst prior
  rfl

private abbrev fromNative := identify (display_eq site host converts X).symm

private theorem identify_roundtrip {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (identify same.symm).value.thenMap (identify same).value = Map.identityMap _ := by
  cases same
  rfl

/-- Read a name in the exact local checker family, preserving the
    two product coordinates of the literal shape. -/
def readName : FamilyMap (snd Shape (Q site host converts X)) (checked site host converts X).projection (Map.identityMap _) where
  value := (swap.thenMap (atDisplay site host converts X model same).name.value).thenMap (fromNative site host converts X).value
  over point := ((fromNative site host converts X).over _).trans ((atDisplay site host converts X model same).name.over point.swap)

theorem readName_roundtrip : nativeName site host converts X (readName site host converts X model same) = model := by
  have reads : (nativeName site host converts X (readName site host converts X model same)).name =
      (atDisplay site host converts X model same).name := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    exact congrArg (fun map => map.apply ((atDisplay site host converts X model same).name.value.apply point))
      (identify_roundtrip (display_eq site host converts X))
  exact (congrArg (Model.mk (display site host converts X)) reads).trans (atDisplay_eq site host converts X model same)

end Read

variable (old : Original (checked site host converts X))

abbrev original := nativeName site host converts X old.map
abbrev selected := nativeName site host converts X
  (present (checked site host converts X) (chosenMember (checked site host converts X) old)).map

/-- The moving original fifth attachment in the actual native family,
    with both selected whole horn names at its true face. -/
def track : RelativeMapHomotopy ((attachment site.input Globular.{u}).project (display site host converts X).old)
    (display site host converts X).projection where
  line point := (intoNative site host converts X).value.apply
    ((SignatureNativeCheckedTorusHornReplacement.line (checked site host converts X) old).line point.swap)
  lineAt point := ((intoNative site host converts X).over _).trans
    ((SignatureNativeCheckedTorusHornReplacement.line (checked site host converts X) old).lineAt point.swap)
  natural point sub := ((intoNative site host converts X).value.natural _ sub.lift).trans
    (congrArg (intoNative site host converts X).value.apply
      ((SignatureNativeCheckedTorusHornReplacement.line (checked site host converts X) old).natural point.swap sub))

private theorem at_end_value (side : Bool) : ((track site host converts X old).atEnd side).value =
    (nativeName site host converts X ((SignatureNativeCheckedTorusHornReplacement.line (checked site host converts X) old).atEnd side)).name.value :=
  Map.equal_of_apply_eq fun point => (intoNative site host converts X).value.natural
    ((SignatureNativeCheckedTorusHornReplacement.line (checked site host converts X) old).line point.swap) (CubeSub.close side)

theorem track_initial : ((track site host converts X old).atEnd false).value = (original site host converts X old).name.value :=
  (at_end_value site host converts X old false).trans
    (congrArg (fun map => (swap.thenMap map).thenMap (intoNative site host converts X).value)
      (line_starts (checked site host converts X) old))

theorem track_final : ((track site host converts X old).atEnd true).value = (selected site host converts X old).name.value :=
  (at_end_value site host converts X old true).trans
    (congrArg (fun map => (swap.thenMap map).thenMap (intoNative site host converts X).value)
      (line_selected (checked site host converts X) old))

set_option backward.isDefEq.respectTransparency false in
theorem track_fixed : Stationary (arity := site.input) (A := Wedge.{u}) (D := Globular.{u})
    globularWedge (original site host converts X old) (track site host converts X old) := by
  let prior := checked site host converts X
  let read := (intoNative site host converts X).value
  let motion := SignatureNativeCheckedTorusHornReplacement.line prior old
  let whole := pathMap (snd Globular.{u} prior.scope.total) motion
  let inclusion := SignatureNativeCheckedTorusHornReplacement.atQ prior SignatureNativeCheckedTorusHornReplacement.wedgeIn
  have held : inclusion.thenMap whole = (inclusion.thenMap old.map.value).thenMap (constant prior.E) :=
    Map.equal_of_apply_eq (line_wedge prior old)
  exact @transfer_stationary prior.scope.total Wedge.{u} Globular.{u} prior.E (display site host converts X).total
    globularWedge old.map.value whole read held

theorem initial_model :
    endModel (attachment site.input Globular.{u}) (original site host converts X old) (track site host converts X old) false =
      original site host converts X old :=
  end_matches _ _ _ false (track_initial site host converts X old)

theorem final_model :
    endModel (attachment site.input Globular.{u}) (original site host converts X old) (track site host converts X old) true =
      selected site host converts X old :=
  end_named _ _ _ true (selected site host converts X old).name (track_final site host converts X old)

/-- The literal restriction of the selected replacement keeps the
    original displayed wedge, including the full list of its names. -/
theorem selected_wedge : restrictModel site.input globularWedge (selected site host converts X old) =
    restrictModel site.input globularWedge (original site host converts X old) := by
  let large := original site host converts X old
  let moving := track site host converts X old
  let new := restrictModel site.input globularWedge (selected site host converts X old)
  let prior := restrictModel site.input globularWedge large
  let after := restrictModel site.input globularWedge (endModel _ large moving true)
  have before : after.name.value = new.name.value :=
    congrArg (SignatureNativePrefixRelativeMapSpaces.tensor (Map.identityMap (Q site host converts X)) globularWedge).thenMap
      (track_final site host converts X old)
  have fixed : after.name.value = prior.name.value :=
    restrict_end_value globularWedge large moving (track_fixed site host converts X old) true
  have names : new.name = prior.name := FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.apply point) (before.symm.trans fixed)
  exact congrArg (Model.mk (display site host converts X)) names

private def transportInverse {C : PrincipalMatching.SortCategory} {X X' Y Y' : C.Obj} (source : X = X') (target : Y = Y')
    {map : C.Hom X Y} (invert : Inverse map) : Inverse (MarkedComma.castArrow source target map) := by
  cases source
  cases target
  exact invert

/-- Read the replacement from the selected actual member to the
    original arbitrary recorded name in the geometric localization. -/
def comparison : (Localized (attachment site.input Globular.{u})).Hom
    (selected site host converts X old) (original site host converts X old) :=
  MarkedComma.castArrow (final_model site host converts X old) (initial_model site host converts X old)
    (backToStart _ (original site host converts X old) (track site host converts X old))

def comparisonInverse : Inverse (comparison site host converts X old) :=
  transportInverse (final_model site host converts X old) (initial_model site host converts X old)
    (backToStartInverse _ (original site host converts X old) (track site host converts X old))

variable {seed : Model (attachment site.input Wedge.{u})}
  (route : Arrow seed (restrictModel site.input globularWedge (original site host converts X old)))

private abbrev origin := original site host converts X old
private abbrev movingLine := track site host converts X old
private abbrev fixed := track_fixed site host converts X old

abbrev replacementMiddle := underMiddle globularWedge (origin site host converts X old) (movingLine site host converts X old)
  (fixed site host converts X old) route

abbrev replacementEnd (side : Bool) := underEnd globularWedge (origin site host converts X old) (movingLine site host converts X old)
  (fixed site host converts X old) route side

def replacementArrow (side : Bool) : MarkedComma.Arrow (replacementMiddle site host converts X old route)
    (replacementEnd site host converts X old route side) :=
  underEvaluate globularWedge (origin site host converts X old) (movingLine site host converts X old)
    (fixed site host converts X old) route side

theorem replacement_marked (side : Bool) : Marked (attachment site.input Globular.{u})
    (replacementArrow site host converts X old route side).val :=
  under_marked globularWedge (origin site host converts X old) (movingLine site host converts X old)
    (fixed site host converts X old) route side

/-- An arbitrary matched recorded model and its selected replacement
    are isomorphic after marking, under the original whole wedge route. -/
abbrev replacementIso := localizedIso globularWedge (origin site host converts X old) (movingLine site host converts X old)
  (fixed site host converts X old) route

def replacementInverse : Inverse (replacementIso site host converts X old route) :=
  localizedInverse globularWedge (origin site host converts X old) (movingLine site host converts X old)
    (fixed site host converts X old) route

section AllModels

open SignatureNativeCheckedTorusShapeModels (forgetPrefix geometricBoundary)
open SignatureNativeCheckedTorusWedgeAgreement.Native (nativeWedge native_name native_seed recorded_wedge)
open SignatureNativeCheckedTorusRecordedGuard (horns)
open SignatureNativeTorusHornAttachment (namedWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeCheckedTorusHornReplacement (atQ wedgeIn)

variable (Y : Model (attachment site.input Globular.{u}))

abbrev recovered := (forgetPrefix site host converts globularWedge).obj Y

private theorem recorded_display : Y.display = display site host converts (recovered site host converts Y) :=
  (congrArg Model.display (recorded_wedge site host converts Y)).symm

private abbrev reread := readName site host converts (recovered site host converts Y) Y (recorded_display site host converts Y)

private theorem justName {applied : Attachment site.input} (carrier : SignatureNativePrefixUniverseModels.Model site.input)
    {first next : FamilyMap (applied.project carrier.old) carrier.projection (Map.identityMap _)}
    (same : (⟨carrier, first⟩ : Model applied) = ⟨carrier, next⟩) : first.value = next.value :=
  congrArg FamilyMap.value (eq_of_heq (Model.mk.inj same).2)

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Recover the original recorded name on the exact checked display.
    The whole wedge equality is derived from the recovered prefix. -/
def recover : Original (checked site host converts (recovered site host converts Y)) where
  map := reread site host converts Y
  wedge := by
    let X := recovered site host converts Y
    let S := checked site host converts X
    let initial := atDisplay site host converts X Y (recorded_display site host converts Y)
    let geometric := geometricBoundary site globularWedge
    let forget := (fromNative site host converts X).value
    have models : (geometric.obj initial) = nativeWedge site host converts X :=
      (congrArg geometric.obj (atDisplay_eq site host converts X Y (recorded_display site host converts Y))).trans
        (recorded_wedge site host converts Y).symm
    have chosen : ((atQ S namedWedge).thenMap (horns S)).thenMap (intoNative site host converts X).value =
        (nativeWedge site host converts X).name.value :=
      (native_seed site host converts X).trans (congrArg FamilyMap.value (native_name site host converts X)).symm
    let prior := (geometric.obj initial).name.value
    have names : prior = (nativeWedge site host converts X).name.value :=
      justName site (display site host converts X) models
    have readsBack : (intoNative site host converts X).value.thenMap forget = Map.identityMap _ :=
      identify_roundtrip (display_eq site host converts X).symm
    change prior.thenMap forget = (atQ S namedWedge).thenMap (horns S)
    exact (congrArg (fun map => map.thenMap forget) (names.trans chosen.symm)).trans
      (congrArg ((atQ S namedWedge).thenMap (horns S)).thenMap readsBack)

theorem recover_original : original site host converts (recovered site host converts Y) (recover site host converts Y) = Y :=
  readName_roundtrip site host converts (recovered site host converts Y) Y (recorded_display site host converts Y)

abbrev NativeProofModels := (SignatureNativeCheckedTorusFifthStrict.Native.models site host converts).Obj

/-- Every actual native fifth member names a geometric model with its
    original checker-selected whole horn pair. -/
def presentModel (model : NativeProofModels site host converts) : Model (attachment site.input Globular.{u}) :=
  nativeName site host converts model.old (present (checked site host converts model.old) model.member).map

def normalized (Y : Model (attachment site.input Globular.{u})) : NativeProofModels site host converts :=
  ⟨recovered site host converts Y, chosenMember (checked site host converts (recovered site host converts Y))
    (recover site host converts Y)⟩

theorem normalization_wedge :
    restrictModel site.input globularWedge (presentModel site host converts (normalized site host converts Y)) =
      restrictModel site.input globularWedge Y :=
  (selected_wedge site host converts (recovered site host converts Y) (recover site host converts Y)).trans
    (congrArg (restrictModel site.input globularWedge) (recover_original site host converts Y))

def normalizationComparison : (Localized (attachment site.input Globular.{u})).Hom
    (presentModel site host converts (normalized site host converts Y)) Y :=
  MarkedComma.castArrow rfl (recover_original site host converts Y)
    (comparison site host converts (recovered site host converts Y) (recover site host converts Y))

def normalizationInverse : Inverse (normalizationComparison site host converts Y) :=
  transportInverse rfl (recover_original site host converts Y)
    (comparisonInverse site host converts (recovered site host converts Y) (recover site host converts Y))

/-- The geometric localization is presented by the actual native fifth
    objects with the full ambient localized arrows between their images. -/
def selectedPresentation := LocalizedEquivalence.fullImageComparison (C := Localized (attachment site.input Globular.{u}))
  (presentModel site host converts) (normalized site host converts) (normalizationComparison site host converts)
  (normalizationInverse site host converts)

/-- Compare the original four-face torus with the actual fifth models
    in the ambient localization, via the recorded globular shape. -/
def rawToSelected (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model)) :=
  (SignatureNativeCheckedTorusShapeModels.geometricToRecorded site small).through (selectedPresentation site host converts)

end AllModels

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedReplacement
