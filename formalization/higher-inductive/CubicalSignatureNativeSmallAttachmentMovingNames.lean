import CubicalSignatureNativeSmallAttachmentProducts
import CubicalSignatureMarkedCommaHomotopy

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentMovingNames

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentHomotopy (pathModel endpointArrow endpointMarked constantArrow includeMaps Localized)
open SignatureNativeSmallAttachmentProducts (attachment restrict restrictArrow restrictModel)
open SignatureNativeCheckedLoopHomotopy (stationary constantFamily constantFamily_trajectory evaluateFamily_trajectory constant_evaluate)
open SignatureNativeLinePathSpans (trajectory nameMap_trajectory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant endpoint constant_endpoint)
open RoofLocalization (Inverse)
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} (attached : Attachment arity)
  (target : Model attached) (line : RelativeMapHomotopy (attached.project target.old) target.project)

private abbrev whole : Map (attached.total target.old) (paths target.total) := ⟨line.line, line.natural⟩

private abbrev family := (target.family : SignatureNativeUniverseRoofs.Model _)

private abbrev moving := SignatureNativeLinePathSpans.nameMap stationary (family attached target)
  (attached.project target.old) (whole attached target line) line.lineAt

/-- Name a moving attachment in the actual stationary path display. -/
def model : Model attached :=
  ⟨(pathModel attached target).display, ⟨(moving attached target line).value, (moving attached target line).over⟩⟩

def endModel (side : Bool) : Model attached := ⟨target.display, line.atEnd side⟩

/-- Read either signed end by the original strict display evaluation. -/
def atEnd (side : Bool) : Arrow (model attached target line) (endModel attached target line side) where
  display := (endpointArrow attached target side).display
  reads := by
    apply Map.equal_of_apply_eq
    intro d point
    have exposes := congrArg (fun map => map.apply ((model attached target line).name.value.apply point))
      (evaluateFamily_trajectory target.family side)
    exact exposes.trans
      ((congrArg (endpoint target.total side).apply
        (nameMap_trajectory stationary (family attached target) (attached.project target.old) (whole attached target line) line.lineAt point)).trans
        (congrArg (line.atEnd side).value.apply
          (congrArg (fun map => map.apply point) (attached.map_id target.old)).symm))

theorem end_marked (side : Bool) : Marked attached (atEnd attached target line side) := endpointMarked attached target side

theorem end_matches (side : Bool) (value : (line.atEnd side).value = target.name.value) :
    endModel attached target line side = target := by
  have same : line.atEnd side = target.name := FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) value
  exact congrArg (Model.mk target.display) same

theorem end_named (side : Bool) (newName : FamilyMap (attached.project target.old) target.project (Map.identityMap _))
    (value : (line.atEnd side).value = newName.value) :
    endModel attached target line side = ⟨target.display, newName⟩ := by
  have same : line.atEnd side = newName := FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) value
  exact congrArg (Model.mk target.display) same

private def markedEnd (side : Bool) : Inverse ((includeMaps attached).map (atEnd attached target line side)) :=
  Localization.inverts (D := category attached) (Marked attached) (atEnd attached target line side)
    (end_marked attached target line side)

/-- Read the comparison from the new endpoint to the original one. -/
def backToStart : (Localized attached).Hom (endModel attached target line true) (endModel attached target line false) :=
  (Localized attached).thenDo (markedEnd attached target line true).inv ((includeMaps attached).map (atEnd attached target line false))

def backToStartInverse : Inverse (backToStart attached target line) :=
  let opposite := markedEnd attached target line true
  composeInverse (D := Localized attached)
    ⟨(includeMaps attached).map (atEnd attached target line true), opposite.inv_forward, opposite.forward_inv⟩
    (markedEnd attached target line false)

section Names

variable {A D : Context.{u}} (restricts : Map A D) (Y : Model (attachment arity D))
  (change : RelativeMapHomotopy ((attachment arity D).project Y.old) Y.project)

private abbrev lower := attachment arity A
private abbrev larger := attachment arity D
private abbrev prior := restrictModel arity restricts Y
private abbrev restrictShape := tensor (Map.identityMap (arity.space Y.old)) restricts
private abbrev movingModel := model (larger (arity := arity) (D := D)) Y change
private abbrev fixedModel := pathModel (lower (arity := arity) (A := A)) (prior restricts Y)
private abbrev corner (side : Bool) := endModel (larger (arity := arity) (D := D)) Y change side

/-- Every generalized point of the prescribed subattachment is
    constant on the entire name path. -/
def Stationary : Prop :=
  (restrictShape restricts Y).thenMap (whole (larger (arity := arity) (D := D)) Y change) =
    (prior restricts Y).name.value.thenMap (constant Y.total)

variable (held : Stationary restricts Y change)

include held in
theorem restrict_path_value : (restrictModel arity restricts (movingModel Y change)).name.value =
    (fixedModel restricts Y).name.value := by
  apply Map.equal_of_apply_eq
  intro d point
  let incoming := restrictShape restricts Y
  let actual := family (larger (arity := arity) (D := D)) Y
  apply SignatureNativeLinePathSpans.ext stationary actual
  · exact ((restrictModel arity restricts (movingModel Y change)).name.over point).trans
      ((fixedModel restricts Y).name.over point).symm
  · exact (nameMap_trajectory stationary actual ((larger (arity := arity) (D := D)).project Y.old)
      (whole (larger (arity := arity) (D := D)) Y change) change.lineAt (incoming.apply point)).trans
      ((congrArg (fun map => map.apply point) held).trans
        (congrArg (fun map => map.apply ((prior restricts Y).name.value.apply point)) (constantFamily_trajectory Y.family)).symm)

include held in
theorem restrict_end_value (side : Bool) : (restrictModel arity restricts (corner Y change side)).name.value =
    (prior restricts Y).name.value :=
  (congrArg (fun map => map.thenMap (endpoint Y.total side)) held).trans
    (congrArg (prior restricts Y).name.value.thenMap (BrownMappingPaths.constant_endpoint Y.total side))

private def enterPath : Arrow (prior restricts Y) (restrictModel arity restricts (movingModel Y change)) where
  display := (constantArrow (lower (arity := arity) (A := A)) (prior restricts Y)).display
  reads := (constantArrow (lower (arity := arity) (A := A)) (prior restricts Y)).reads.trans
    (congrArg (((lower (arity := arity) (A := A)).map (P.models.id Y.old)).value.thenMap)
      (restrict_path_value restricts Y change held).symm)

private def enterEnd (side : Bool) : Arrow (prior restricts Y) (restrictModel arity restricts (corner Y change side)) where
  display := (Arrow.id (prior restricts Y)).display
  reads := (Arrow.id (prior restricts Y)).reads.trans
    (congrArg (((lower (arity := arity) (A := A)).map (P.models.id Y.old)).value.thenMap)
      (restrict_end_value restricts Y change held side).symm)

private theorem enter_evaluate (side : Bool) : (enterPath restricts Y change held).thenDo
    (restrictArrow arity restricts (atEnd (larger (arity := arity) (D := D)) Y change side)) = enterEnd restricts Y change held side :=
  Arrow.ext (P.models.id_then _) (constant_evaluate Y.family side)

variable {seed : Model (lower (arity := arity) (A := A))} (route : Arrow seed (prior restricts Y))

abbrev underMiddle : MarkedComma.Object (restrict arity restricts) seed :=
  ⟨movingModel Y change, route.thenDo (enterPath restricts Y change held)⟩

abbrev underEnd (side : Bool) : MarkedComma.Object (restrict arity restricts) seed :=
  ⟨corner Y change side, route.thenDo (enterEnd restricts Y change held side)⟩

/-- The two marked evaluations preserve the entire original incoming
    arrow in the strict comma category. -/
def underEvaluate (side : Bool) : MarkedComma.Arrow (underMiddle restricts Y change held route)
    (underEnd restricts Y change held route side) :=
  ⟨atEnd (larger (arity := arity) (D := D)) Y change side,
    ((category (lower (arity := arity) (A := A))).assoc _ _ _).trans
      (congrArg route.thenDo (enter_evaluate restricts Y change held side))⟩

theorem under_marked (side : Bool) :
    Marked (larger (arity := arity) (D := D)) (underEvaluate restricts Y change held route side).val :=
  end_marked _ Y change side

private abbrev underlying := MarkedComma.category (restrict arity restricts) seed
private abbrev underMarks := fun {X Y} (arrow : (underlying restricts (seed := seed)).Hom X Y) =>
  Marked (larger (arity := arity) (D := D)) arrow.val
private abbrev underMaps := Localization.includeMaps (D := underlying restricts (seed := seed)) (underMarks restricts (seed := seed))
private abbrev localized := Localization.category (D := underlying restricts (seed := seed)) (underMarks restricts (seed := seed))

private def endInverse (side : Bool) :
    Inverse ((underMaps restricts).map (underEvaluate restricts Y change held route side)) :=
  Localization.inverts (D := underlying restricts (seed := seed)) (underMarks restricts (seed := seed))
    (underEvaluate restricts Y change held route side) (under_marked restricts Y change held route side)

/-- The two differently named models are equivalent at the original
    marks under the prescribed full route. -/
def localizedIso : (localized restricts (seed := seed)).Hom
    (underEnd restricts Y change held route false) (underEnd restricts Y change held route true) :=
  (localized restricts (seed := seed)).thenDo (endInverse restricts Y change held route false).inv
    ((underMaps restricts).map (underEvaluate restricts Y change held route true))

def localizedInverse : Inverse (localizedIso restricts Y change held route) :=
  let left := endInverse restricts Y change held route false
  let reversed : Inverse left.inv :=
    ⟨(underMaps restricts).map (underEvaluate restricts Y change held route false), left.inv_forward, left.forward_inv⟩
  composeInverse (D := localized restricts (seed := seed)) reversed (endInverse restricts Y change held route true)

/-- The comparison in the ambient geometric localization preserves
    the same complete incoming wedge arrow, after restricting each end. -/
theorem backToStart_over_route :
    (Localized (lower (arity := arity) (A := A))).thenDo
      ((includeMaps (lower (arity := arity) (A := A))).map (route.thenDo (enterEnd restricts Y change held true)))
      ((SignatureNativeSmallAttachmentProducts.localized arity restricts).map
        (backToStart (larger (arity := arity) (D := D)) Y change)) =
    (includeMaps (lower (arity := arity) (A := A))).map (route.thenDo (enterEnd restricts Y change held false)) := by
  let AModel := lower (arity := arity) (A := A)
  let DModel := larger (arity := arity) (D := D)
  let U := SignatureNativeSmallAttachmentProducts.localized arity restricts
  let Q := includeMaps AModel
  let L := Localized AModel
  let start := Q.map (route.thenDo (enterPath restricts Y change held))
  let first := (includeMaps DModel).map (atEnd DModel Y change true)
  let last := (includeMaps DModel).map (atEnd DModel Y change false)
  let inv := markedEnd DModel Y change true
  let transported := mapInverse U inv
  have reads (side : Bool) : L.thenDo start (U.map ((includeMaps DModel).map (atEnd DModel Y change side))) =
      Q.map (route.thenDo (enterEnd restricts Y change held side)) :=
    (Q.map_comp _ _).symm.trans (congrArg Q.map
      (((category AModel).assoc _ _ _).trans (congrArg route.thenDo (enter_evaluate restricts Y change held side))))
  change L.thenDo (Q.map (route.thenDo (enterEnd restricts Y change held true)))
    (U.map ((Localized DModel).thenDo inv.inv last)) = _
  have readComp : L.thenDo (Q.map (route.thenDo (enterEnd restricts Y change held true)))
      (U.map ((Localized DModel).thenDo inv.inv last)) =
      L.thenDo (L.thenDo start (U.map first)) (L.thenDo transported.inv (U.map last)) :=
    (congrArg (fun map => L.thenDo map (U.map ((Localized DModel).thenDo inv.inv last))) (reads true).symm).trans
      (congrArg (L.thenDo (L.thenDo start (U.map first))) (U.map_comp inv.inv last))
  exact readComp.trans ((L.assoc _ _ _).trans ((congrArg (L.thenDo start)
    ((L.assoc _ _ _).symm.trans ((congrArg (fun map => L.thenDo map (U.map last)) transported.forward_inv).trans (L.id_then _)))).trans
      (reads false)))

end Names

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentMovingNames
