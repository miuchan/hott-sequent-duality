import CubicalSignatureNativeSmallAttachmentPushout
import CubicalSignatureNativeKanLeftLifting

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentExtensionUnit

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeSmallAttachmentProducts (attachment restrictModel)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativeSmallAttachmentPushout (Source Total old projection seedData totalSmall extendModel unit)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeGuardedCellFilling (pathRequest)
open SignatureNativeSmallAttachmentHomotopy (includeMaps FixesAttachment JoinedPaths constantArrow constant_endpoint
  endpointArrow witness witness_endpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant constant_endpoint)
open BrownMappingPathFibration (relativeEndsMap relativeEndsKan RelativeEnds)
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) {A D : Context.{u}} (along : Map A D)
  (smallBase : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (smallCell : Small.{u} D)
  (X : Source arity (A := A))

private abbrev Y := restrictModel arity along (extendModel arity along X smallBase smallCell)
private abbrev uMap := unit arity along X smallBase smallCell

/-- Left lifting of the actual parameterized shape inclusion is
    retained by its pushout and the small Kan completion. -/
theorem unit_lifts (lifts : Lifts (tensor (Map.identityMap (arity.space X.old)) along)) :
    Lifts (uMap arity along smallBase smallCell X).value :=
  SignatureNativeKanLeftLifting.comp (SignatureNativeKanLeftLifting.pushout _ X.name.value lifts)
    (SignatureNativeKanLeftLifting.nativeCompletion (seedData arity along X).carrier (smallBase X.old)
      (totalSmall arity along X smallBase smallCell))

private theorem projects : (uMap arity along smallBase smallCell X).value.thenMap (Y arity along smallBase smallCell X).project = X.project :=
  Map.equal_of_apply_eq fun point => ((uMap arity along smallBase smallCell X).display.value.over point).trans
    (congrArg (fun map => map.apply (X.project.apply point)) (arity.change_id X.old))

private theorem reads : X.name.value.thenMap (uMap arity along smallBase smallCell X).value =
    (Y arity along smallBase smallCell X).name.value :=
  (uMap arity along smallBase smallCell X).reads.trans
    (congrArg (fun map => map.thenMap (Y arity along smallBase smallCell X).name.value) ((attachment arity A).map_id X.old))

variable (lifts : Lifts (uMap arity along smallBase smallCell X).value)

include lifts in
private theorem retract_exists : ∃ back : Map (Y arity along smallBase smallCell X).total X.total,
    (uMap arity along smallBase smallCell X).value.thenMap back = Map.identityMap _ ∧
      back.thenMap X.project = (Y arity along smallBase smallCell X).project :=
  lifts X.project X.family.kan (Map.identityMap _) (Y arity along smallBase smallCell X).project
    (projects arity along smallBase smallCell X).symm

private abbrev back := Classical.choose (retract_exists arity along smallBase smallCell X lifts)

private theorem back_reads : (uMap arity along smallBase smallCell X).value.thenMap (back arity along smallBase smallCell X lifts) =
    Map.identityMap _ := (Classical.choose_spec (retract_exists arity along smallBase smallCell X lifts)).1

private theorem back_projects : (back arity along smallBase smallCell X lifts).thenMap X.project =
    (Y arity along smallBase smallCell X).project := (Classical.choose_spec (retract_exists arity along smallBase smallCell X lifts)).2

def retraction : Arrow (Y arity along smallBase smallCell X) X where
  display := ⟨P.models.id X.old, ⟨back arity along smallBase smallCell X lifts, fun point =>
    (congrArg (fun map => map.apply point) (back_projects arity along smallBase smallCell X lifts)).trans
      (congrArg (fun map => map.apply ((Y arity along smallBase smallCell X).project.apply point)) (arity.change_id X.old)).symm⟩⟩
  reads := (congrArg (fun map => map.thenMap (back arity along smallBase smallCell X lifts))
    (reads arity along smallBase smallCell X).symm).trans
      ((congrArg X.name.value.thenMap (back_reads arity along smallBase smallCell X lifts)).trans
        (congrArg (fun map => map.thenMap X.name.value) ((attachment arity A).map_id X.old)).symm)

theorem retract_unit : (uMap arity along smallBase smallCell X).thenDo (retraction arity along smallBase smallCell X lifts) = Arrow.id X :=
  Arrow.ext (P.models.id_then _) (back_reads arity along smallBase smallCell X lifts)

private abbrev p := (Y arity along smallBase smallCell X).project
private abbrev first := (retraction arity along smallBase smallCell X lifts).thenDo (uMap arity along smallBase smallCell X)
private abbrev next := Arrow.id (Y arity along smallBase smallCell X)

private abbrev ends (side : Bool) : Map (Y arity along smallBase smallCell X).total (Y arity along smallBase smallCell X).total :=
  if side then Map.identityMap _ else (first arity along smallBase smallCell X lifts).value

private theorem ends_over (side : Bool) : (ends arity along smallBase smallCell X lifts side).thenMap (p arity along smallBase smallCell X) =
    p arity along smallBase smallCell X := by
  cases side
  · exact (congrArg (back arity along smallBase smallCell X lifts).thenMap (projects arity along smallBase smallCell X)).trans
      (back_projects arity along smallBase smallCell X lifts)
  · rfl

private def baseLine : ConstructorIdentityIntegration.NamedLine (Y arity along smallBase smallCell X).total (arity.space X.old) where
  value point := (arity.space X.old).restrict ((p arity along smallBase smallCell X).apply point) CubeSub.weaken
  natural point sub := (restrict_weaken_lift (arity.space X.old) ((p arity along smallBase smallCell X).apply point) sub).trans
    (congrArg (fun value => (arity.space X.old).restrict value CubeSub.weaken) ((p arity along smallBase smallCell X).natural point sub))
  endpoint _ := p arity along smallBase smallCell X
  end_at point side := restrict_weaken_close (arity.space X.old) ((p arity along smallBase smallCell X).apply point) side

private abbrev goal := pathRequest (p arity along smallBase smallCell X) (baseLine arity along smallBase smallCell X)
  (ends arity along smallBase smallCell X lifts) (ends_over arity along smallBase smallCell X lifts)

private abbrev start := (uMap arity along smallBase smallCell X).value.thenMap (constant (Y arity along smallBase smallCell X).total)

private theorem start_fits : (start arity along smallBase smallCell X).thenMap (relativeEndsMap (p arity along smallBase smallCell X)) =
    (uMap arity along smallBase smallCell X).value.thenMap (goal arity along smallBase smallCell X lifts) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply RelativeEnds.ext
  · exact ((p arity along smallBase smallCell X).natural ((uMap arity along smallBase smallCell X).value.apply point) CubeSub.weaken).symm
  · funext side
    have const := congrArg (fun map => map.apply ((uMap arity along smallBase smallCell X).value.apply point))
      (constant_endpoint (Y arity along smallBase smallCell X).total side)
    refine const.trans ?_
    cases side
    · exact (congrArg (fun map => (uMap arity along smallBase smallCell X).value.apply (map.apply point))
        (back_reads arity along smallBase smallCell X lifts)).symm
    · rfl

private theorem line_exists : ∃ line : Map (Y arity along smallBase smallCell X).total (paths (Y arity along smallBase smallCell X).total),
    (uMap arity along smallBase smallCell X).value.thenMap line = start arity along smallBase smallCell X ∧
    line.thenMap (relativeEndsMap (p arity along smallBase smallCell X)) = goal arity along smallBase smallCell X lifts :=
  lifts (relativeEndsMap (p arity along smallBase smallCell X)) (relativeEndsKan (p arity along smallBase smallCell X)
      (Y arity along smallBase smallCell X).family.kan)
    (start arity along smallBase smallCell X) (goal arity along smallBase smallCell X lifts) (start_fits arity along smallBase smallCell X lifts)

private abbrev line := Classical.choose (line_exists arity along smallBase smallCell X lifts)

private abbrev line_reads := Classical.choose_spec (line_exists arity along smallBase smallCell X lifts)

private def homotopy : RelativeMapHomotopy
    ((p arity along smallBase smallCell X).thenMap (arity.change (P.models.id X.old))) (p arity along smallBase smallCell X) where
  line := (line arity along smallBase smallCell X lifts).apply
  lineAt point := (congrArg (fun map => (map.apply point).named) (line_reads arity along smallBase smallCell X lifts).2).trans
    (congrArg (fun map => (arity.space X.old).restrict (map.apply ((p arity along smallBase smallCell X).apply point)) CubeSub.weaken)
      (arity.change_id X.old).symm)
  natural := (line arity along smallBase smallCell X lifts).natural

private theorem fixes : FixesAttachment (attachment arity A) (Y arity along smallBase smallCell X)
    (source := Y arity along smallBase smallCell X) (P.models.id X.old)
    (homotopy arity along smallBase smallCell X lifts) := by
  intro d point
  have triangle := congrArg (fun map => map.apply point) (reads arity along smallBase smallCell X)
  have named := congrArg (fun map => map.apply (X.name.value.apply point)) (line_reads arity along smallBase smallCell X lifts).1
  have afterName := congrArg (fun map => map.apply point) ((attachment arity A).map_id X.old)
  exact (congrArg (line arity along smallBase smallCell X lifts).apply triangle.symm).trans (named.trans
    (congrArg (fun value => (Y arity along smallBase smallCell X).total.restrict value CubeSub.weaken)
      (triangle.trans (congrArg (Y arity along smallBase smallCell X).name.value.apply afterName.symm))))

def unit_retract_paths : JoinedPaths (attachment arity A) (first arity along smallBase smallCell X lifts)
    (next arity along smallBase smallCell X) := by
  let Y := Y arity along smallBase smallCell X
  let attached := attachment arity A
  let first := first arity along smallBase smallCell X lifts
  let next := next arity along smallBase smallCell X
  let path := homotopy arity along smallBase smallCell X lifts
  have held : FixesAttachment attached Y (source := Y) (P.models.id X.old) path :=
    fun point => fixes arity along smallBase smallCell X lifts point
  have ends (side : Bool) : (path.atEnd side).value = if side then next.value else first.value :=
    Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).point side) (line_reads arity along smallBase smallCell X lifts).2
  let firstPath := first.thenDo (constantArrow attached Y)
  let nextPath := witness attached Y (source := Y) (P.models.id X.old) path held
  have stationary (side : Bool) : firstPath.thenDo (endpointArrow attached Y side) = first :=
    ((category attached).assoc first (constantArrow attached Y) (endpointArrow attached Y side)).trans
      ((congrArg first.thenDo (constant_endpoint attached Y side)).trans ((category attached).then_id first))
  refine ⟨firstPath, nextPath, P.models.then_id _, rfl, stationary true, ?_, ?_⟩
  · exact witness_endpoint attached Y (source := Y) (P.models.id X.old) path held true next rfl (ends true).symm
  · exact (stationary false).trans
      (witness_endpoint attached Y (source := Y) (P.models.id X.old) path held false first (P.models.id_then _) (ends false).symm).symm

theorem unit_retract_localized : (includeMaps (attachment arity A)).map (first arity along smallBase smallCell X lifts) =
    (includeMaps (attachment arity A)).map (next arity along smallBase smallCell X) :=
  (unit_retract_paths arity along smallBase smallCell X lifts).localized

/-- Invert the unit in the actual marked localization, using the
    witnessed homotopy that fixes all original constructor names. -/
def unitInverse : Inverse ((includeMaps (attachment arity A)).map (uMap arity along smallBase smallCell X)) :=
  let Q := includeMaps (attachment arity A)
  ⟨Q.map (retraction arity along smallBase smallCell X lifts),
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (retract_unit arity along smallBase smallCell X lifts)).trans (Q.map_id _)),
    (Q.map_comp _ _).symm.trans ((unit_retract_localized arity along smallBase smallCell X lifts).trans (Q.map_id _))⟩

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentExtensionUnit
