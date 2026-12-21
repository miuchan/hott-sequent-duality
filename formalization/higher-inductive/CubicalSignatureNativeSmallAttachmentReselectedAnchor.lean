import CubicalSignatureNativeSmallAttachmentAnchorReadback

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentReselectedAnchor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalRoof)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentStationaryRoofReading (originalImage)
open SignatureNativeSmallAttachmentAnchorReadback (GeometricComparison anchor_selected physical)
open SignatureNativeSmallAttachmentAnchorConnector (apex)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureLocalizedRoofRefinements (StrictLift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {cell : Context.{u}}
  {X Y : Model (attachment arity cell)} {old new : Roof arity cell (X := X) (Y := Y)}

section KeepNameImages

variable {original chosen : Model (attachment arity cell)}
  (comparison : GeometricComparison cell original old new)

abbrev rightTrack : Map original.total (paths Y.total) :=
  ⟨comparison.line.line, comparison.line.natural⟩

/-- Read the new name on the same literal displayed family. -/
def readName (same : chosen.display = original.display) :
    FamilyMap ((attachment arity cell).project original.old) original.project (Map.identityMap _) :=
  cast (congrArg (fun display : SignatureNativePrefixUniverseModels.Model arity =>
    FamilyMap ((attachment arity cell).project display.old) display.projection (Map.identityMap _)) same) chosen.name

/-- Reselection can move the whole name, provided its images at both
    strict target apices and along the complete right trajectory stay
    fixed. The chosen filler on the common display is retained. -/
structure Reselection (chosen : Model (attachment arity cell)) where
  display : chosen.display = original.display
  toOld :
    (readName (chosen := chosen) (original := original) display).value.thenMap comparison.toOld.value =
      original.name.value.thenMap comparison.toOld.value
  toNew :
    (readName (chosen := chosen) (original := original) display).value.thenMap comparison.toNew.value =
      original.name.value.thenMap comparison.toNew.value
  track :
    (readName (chosen := chosen) (original := original) display).value.thenMap (rightTrack comparison) =
      original.name.value.thenMap (rightTrack comparison)

private theorem same_over_display (same : chosen.display = original.display) :
    (⟨original.display, readName (chosen := chosen) (original := original) same⟩ : Model (attachment arity cell)) = chosen := by
  cases chosen with
  | mk c n =>
    cases original with
    | mk d prior =>
      change c = d at same
      cases same
      rfl

variable (change : Reselection comparison chosen)

private abbrev renamed : Model (attachment arity cell) :=
  ⟨original.display, readName (chosen := chosen) (original := original) change.display⟩

private def oldLeg : Arrow (renamed comparison change) old.apex :=
  ⟨comparison.toOld.display, change.toOld.trans comparison.toOld.reads⟩

private def newLeg : Arrow (renamed comparison change) new.apex :=
  ⟨comparison.toNew.display, change.toNew.trans comparison.toNew.reads⟩

private def onDisplay : GeometricComparison cell (renamed comparison change) old new where
  toOld := oldLeg comparison change
  toNew := newLeg comparison change
  markedNew := comparison.markedNew
  leftAgrees := by
    apply Arrow.ext
    · change (comparison.toNew.thenDo new.left).old = (comparison.toOld.thenDo old.left).old
      exact congrArg Arrow.old comparison.leftAgrees
    · change (comparison.toNew.thenDo new.left).value = (comparison.toOld.thenDo old.left).value
      exact congrArg Arrow.value comparison.leftAgrees
  baseAgrees := comparison.baseAgrees
  line := comparison.line
  fixed point := (congrArg (fun map => map.apply point) change.track).trans (comparison.fixed point)
  lower := comparison.lower
  upper := comparison.upper

/-- The same displayed comparison still anchors the roof after
    reselection of the name over its joint request. -/
def reselected : GeometricComparison cell chosen old new :=
  (same_over_display (chosen := chosen) (original := original) change.display) ▸ onDisplay comparison change

variable {Request : Context.{u}} (joint : Map original.total Request)
  (oldComponent : Map Request old.apex.total) (newComponent : Map Request new.apex.total)
  (trackComponent : Map Request (paths Y.total))
  (readsOld : joint.thenMap oldComponent = comparison.toOld.value)
  (readsNew : joint.thenMap newComponent = comparison.toNew.value)
  (readsTrack : joint.thenMap trackComponent = rightTrack comparison)
  (same : chosen.display = original.display)
  (stationary : (readName (chosen := chosen) (original := original) same).value.thenMap joint = original.name.value.thenMap joint)

include readsOld readsNew readsTrack stationary in
/-- Holding a single joint request retains every component needed for
    the selected roof comparison. -/
theorem fromJoint : Reselection comparison chosen where
  display := same
  toOld := (congrArg (readName (chosen := chosen) (original := original) same).value.thenMap readsOld.symm).trans
    ((congrArg (fun map => map.thenMap oldComponent) stationary).trans (congrArg original.name.value.thenMap readsOld))
  toNew := (congrArg (readName (chosen := chosen) (original := original) same).value.thenMap readsNew.symm).trans
    ((congrArg (fun map => map.thenMap newComponent) stationary).trans (congrArg original.name.value.thenMap readsNew))
  track := (congrArg (readName (chosen := chosen) (original := original) same).value.thenMap readsTrack.symm).trans
    ((congrArg (fun map => map.thenMap trackComponent) stationary).trans (congrArg original.name.value.thenMap readsTrack))

end KeepNameImages

section Fractions

variable {S : SortCategory.{v,w}} (select : Functor S (category (attachment arity cell)))
  (strict : StrictLift select) (weak : ∀ {A B}, S.Hom A B → Prop)
  (agrees : ∀ {A B : S.Obj} (f : S.Hom A B), Marked (attachment arity cell) (select.map f) ↔ weak f)
  {A B C pathB : S.Obj} (source normalized : Cocycle weak A B)
  (pathChart : select.obj pathB =
    SignatureNativeSmallAttachmentPointwisePath.model (attachment arity cell) (select.obj B))
  (move : ReifiedMotion arity cell (originalImage select weak agrees source))
  (smallOld : Small.{u} (select.obj source.apex).total) (smallRight : Small.{u} (select.obj B).total)
  (upperReads : originalImage select weak agrees normalized = move.upper)
  (change : Reselection (physical cell move smallOld smallRight) (select.obj C))

include strict pathChart upperReads change in
/-- The common connector can be reselected while its three visible
    outputs are held fixed. Its stationary right comparison then
    identifies the two actual selected fractions. -/
theorem anchor_reselected :
    Localization.fraction weak source = Localization.fraction weak normalized := by
  have upper := upperReads.trans move.upper_eq.symm
  have comparison : GeometricComparison cell (select.obj C)
      (originalImage select weak agrees source) (originalImage select weak agrees normalized) :=
    upper.symm ▸ reselected (physical cell move smallOld smallRight) change
  exact anchor_selected select strict weak agrees source normalized pathChart comparison.toOld comparison.toNew
    comparison.markedNew comparison.leftAgrees comparison.baseAgrees comparison.line comparison.fixed comparison.lower comparison.upper

end Fractions
end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentReselectedAnchor
