import CubicalSignatureNativeSmallAttachmentMovingNaturality
import CubicalSignatureNativeSmallAttachmentHypercovers
import CubicalSignatureLocalizedCocyclePresentation
import CubicalSignatureLocalizedInitialCone
import CubicalSignatureLocalizedRoofRefinements

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentMovingRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentHomotopy
  (endpointArrow constantArrow constant_endpoint includeMaps Localized)
open SignatureNativeSmallAttachmentMovingNaturality (Motion Move pathFunctor endFunctor evaluation)
open SignatureNativeSmallAttachmentMovingNames (atEnd end_marked)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownMappingPaths (constant)
open RoofNerves
open PrincipalMatching (SortCategory)
open RoofLocalization (Functor)
open SignatureLocalizedRoofRefinements (StrictLift mapRoof lift_roof originalAmbient original_ext original_full_of_connected_roofs)
open GuardedCarrierReflection
open LocalizedEquivalence (fullImage includeFullImage)

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}

private def constantLine (X : Model attached) : RelativeMapHomotopy (attached.project X.old) X.project where
  line := (X.name.value.thenMap (constant X.total)).apply
  natural := (X.name.value.thenMap (constant X.total)).natural
  lineAt point := (X.project.natural (X.name.value.apply point) CubeSub.weaken).symm.trans
    (congrArg (fun cube => (arity.space X.old).restrict cube CubeSub.weaken) (X.name.over point))

private theorem constant_end (X : Model attached) (side : Bool) :
    ((constantLine X).atEnd side).value = X.name.value :=
  Map.equal_of_apply_eq fun point => restrict_weaken_close X.total (X.name.value.apply point) side

def fixed (X : Model attached) : Motion attached :=
  ⟨X, constantLine X, constant_end X false⟩

variable {moving : Motion attached} {X Y : Model attached}

/-- Regard a leg with stationary image as a map of whole moving names. -/
def stationaryMove (f : Arrow moving.start X)
    (held : ∀ {d} (point : (attached.total moving.start.old).At d),
      f.value.apply (moving.line.line point) =
        X.total.restrict (X.name.value.apply ((attached.map f.old).value.apply point)) CubeSub.weaken) :
    Move moving (fixed X) where
  start := f
  reads := Map.equal_of_apply_eq held

private abbrev path := (pathFunctor attached).obj
private abbrev corner (side : Bool) := (endFunctor attached side).obj
private abbrev eval (side : Bool) (M : Motion attached) := (evaluation attached side).component M

private def cap (X : Model attached) (side : Bool) : Arrow (path (fixed X)) X where
  display := (eval side (fixed X)).display
  reads := (eval side (fixed X)).reads.trans
    (congrArg ((attached.map (P.models.id X.old)).value.thenMap) (constant_end X side))

private def capSection (X : Model attached) : Arrow X (path (fixed X)) where
  display := (constantArrow attached X).display
  reads := by
    have equals : (SignatureNativeSmallAttachmentHomotopy.pathModel attached X).name.value =
        (path (fixed X)).name.value := by
      let fibre := X.family
      apply Map.equal_of_apply_eq
      intro d point
      apply SignatureNativeLinePathSpans.ext SignatureNativeCheckedLoopHomotopy.stationary fibre
      · exact ((SignatureNativeSmallAttachmentHomotopy.pathModel attached X).name.over point).trans
          ((path (fixed X)).name.over point).symm
      · exact (congrArg (fun map => map.apply (X.name.value.apply point))
          (SignatureNativeCheckedLoopHomotopy.constantFamily_trajectory fibre)).trans
          (SignatureNativeLinePathSpans.nameMap_trajectory SignatureNativeCheckedLoopHomotopy.stationary
            fibre (attached.project X.old) ⟨(constantLine X).line, (constantLine X).natural⟩
            (constantLine X).lineAt point).symm
    exact (constantArrow attached X).reads.trans
      (congrArg ((attached.map (P.models.id X.old)).value.thenMap) equals)

private theorem cap_split (X : Model attached) (side : Bool) :
    (capSection X).thenDo (cap X side) = Arrow.id X :=
  Arrow.ext (P.models.id_then _) (SignatureNativeCheckedLoopHomotopy.constant_evaluate X.family side)

private theorem cap_localized (X : Model attached) :
    (includeMaps attached).map (cap X false) = (includeMaps attached).map (cap X true) :=
  Localization.equal_of_marked_section (D := category attached) (Marked attached)
    (cap X false) (cap X true) (capSection X) (end_marked attached X (constantLine X) false)
    (cap_split X false) (cap_split X true)

/-- The displayed leg itself stays fixed, while its source name moves. -/
def endLeg (f : Move moving (fixed X)) (side : Bool) : Arrow (corner side moving) X where
  display := f.start.display
  reads := ((endFunctor attached side).map f).reads.trans
    (congrArg ((attached.map f.start.old).value.thenMap) (constant_end X side))

private theorem leg_natural (f : Move moving (fixed X)) (side : Bool) :
    (eval side moving).thenDo (endLeg f side) =
      ((pathFunctor attached).map f).thenDo (cap X side) := by
  have same := ((evaluation attached side).natural f).symm
  have sameOld := congrArg (fun a : Arrow (path moving) (corner side (fixed X)) => a.old) same
  have sameValue := congrArg (fun a : Arrow (path moving) (corner side (fixed X)) => a.value) same
  exact Arrow.ext sameOld sameValue

private theorem leg_localized (f : Move moving (fixed X)) :
    (Localized attached).thenDo ((includeMaps attached).map (eval false moving))
        ((includeMaps attached).map (endLeg f false)) =
      (Localized attached).thenDo ((includeMaps attached).map (eval true moving))
        ((includeMaps attached).map (endLeg f true)) := by
  let Q := includeMaps attached
  let L := Localized attached
  let track := Q.map ((pathFunctor attached).map f)
  have atSide (side : Bool) : L.thenDo (Q.map (eval side moving)) (Q.map (endLeg f side)) =
      L.thenDo track (Q.map (cap X side)) :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (leg_natural f side)).trans (Q.map_comp _ _))
  exact (atSide false).trans ((congrArg (L.thenDo track) (cap_localized X)).trans (atSide true).symm)

variable (left : Move moving (fixed X)) (right : Move moving (fixed Y)) (cover : Marked attached left.start)

def startRoof : Cocycle (D := category attached) (Marked attached) X Y :=
  ⟨moving.start, left.start, right.start, cover⟩

def roof (side : Bool) : Cocycle (D := category attached) (Marked attached) X Y where
  apex := corner side moving
  left := endLeg left side
  right := endLeg right side
  cover := cover

private def startArrow : Arrow moving.start (corner false moving) where
  display := (Arrow.id moving.start).display
  reads := (Arrow.id moving.start).reads.trans
    (congrArg ((attached.map (P.models.id moving.start.old)).value.thenMap) moving.starts.symm)

private theorem start_leg (f : Move moving (fixed X)) :
    (startArrow (moving := moving)).thenDo (endLeg f false) = f.start :=
  Arrow.ext (P.models.id_then f.start.old) rfl

def start_refines :
    Cocycle.Refinement (D := category attached) (Marked attached) (startRoof left right cover) (roof left right cover false) :=
  ⟨startArrow, start_leg left, start_leg right⟩

private def compareApex : (Localized attached).Hom (corner false moving) (corner true moving) :=
  let inv := Localization.inverts (D := category attached) (Marked attached) (eval false moving)
    (end_marked attached moving.start moving.line false)
  (Localized attached).thenDo inv.inv ((includeMaps attached).map (eval true moving))

private theorem compare_leg (f : Move moving (fixed X)) :
    (Localized attached).thenDo (compareApex (moving := moving)) ((includeMaps attached).map (endLeg f true)) =
      (includeMaps attached).map (endLeg f false) := by
  let Q := includeMaps attached
  let L := Localized attached
  let inv := Localization.inverts (D := category attached) (Marked attached) (eval false moving)
    (end_marked attached moving.start moving.line false)
  exact (L.assoc inv.inv (Q.map (eval true moving)) (Q.map (endLeg f true))).trans
    ((congrArg (L.thenDo inv.inv) (leg_localized f).symm).trans
      ((L.assoc _ _ _).symm.trans
        ((congrArg (fun g => L.thenDo g (Q.map (endLeg f false))) inv.inv_forward).trans (L.id_then _))))

/-- A motion of the apex name over both fixed targets preserves the represented arrow. -/
theorem same_fraction :
    Localization.fraction (D := category attached) (Marked attached) (roof left right cover false) =
      Localization.fraction (D := category attached) (Marked attached) (roof left right cover true) :=
  Localization.fraction_over (D := category attached) (Marked attached) compareApex
    (compare_leg left) (compare_leg right)

/-- In the original attachment category the two roof presentations
    lie in the same component of the strict refinement category. -/
theorem strict_refinements :
    Nonempty (Nerve.EdgePath (Cocycle.category (D := category attached) (Marked attached) X Y)
      (roof left right cover false) (roof left right cover true)) :=
  (Localization.fraction_eq_iff (D := category attached) (Marked attached) (hypercovers attached)
    (roof left right cover false) (roof left right cover true)).mp (same_fraction left right cover)

/-- A strict refinement into the moving roof followed by a stationary
    motion realizes a chain to the upper roof. -/
theorem refined_motion (original : Cocycle (D := category attached) (Marked attached) X Y)
    (first : Cocycle.Refinement (D := category attached) (Marked attached) original (startRoof left right cover)) :
    Nonempty (Nerve.EdgePath (Cocycle.category (D := category attached) (Marked attached) X Y)
      original (roof left right cover true)) := by
  obtain ⟨steps⟩ := strict_refinements left right cover
  exact ⟨Nerve.EdgePath.thenPath (Nerve.EdgePath.edge first)
    (Nerve.EdgePath.thenPath (Nerve.EdgePath.edge (start_refines left right cover)) steps)⟩

section Selected

variable {S : SortCategory.{v,w}} (select : Functor S (category attached))

/-- A strict refinement followed by a joint stationary motion whose
    upper apex is one of the strictly presented models. -/
structure StationaryRefinement {X Y : S.Obj}
    (original : Cocycle (D := category attached) (Marked attached) (select.obj X) (select.obj Y)) where
  moving : Motion attached
  left : Move moving (fixed (select.obj X))
  right : Move moving (fixed (select.obj Y))
  cover : Marked attached left.start
  graph : Cocycle.Refinement (D := category attached) (Marked attached) original (startRoof left right cover)
  apex : S.Obj
  reads : (roof left right cover true).apex = select.obj apex

abbrev StationaryReplacement :=
  ∀ {X Y : S.Obj}
    (original : Cocycle (D := category attached) (Marked attached) (select.obj X) (select.obj Y)),
    StationaryRefinement select original

theorem connected_selected (strict : StrictLift select) {X Y : S.Obj}
    (original : Cocycle (D := category attached) (Marked attached) (select.obj X) (select.obj Y))
    (motion : StationaryRefinement select original) :
    ∃ selected : Cocycle (SignatureLocalizedRoofRefinements.selectedMarks select (Marked attached)) X Y, Nonempty (Nerve.EdgePath (Cocycle.category (D := category attached) (Marked attached) (select.obj X) (select.obj Y))
      (mapRoof select (Marked attached) selected) original) := by
  let upper := roof motion.left motion.right motion.cover true
  obtain ⟨selected, reads⟩ := lift_roof select (Marked attached) strict upper motion.apex motion.reads
  refine ⟨selected, ?_⟩
  rw [reads]
  have steps := refined_motion motion.left motion.right motion.cover original motion.graph
  let system := hypercovers attached
  exact (Localization.fraction_eq_iff (D := category attached) (Marked attached) system upper original).mp
    ((Localization.fraction_eq_iff (D := category attached) (Marked attached) system original upper).mpr steps).symm

theorem full_from_stationary (strict : StrictLift select)
    (replace : StationaryReplacement select)
    (weak : ∀ {X Y}, S.Hom X Y → Prop)
    (agrees : ∀ {X Y} (f : S.Hom X Y), Marked attached (select.map f) ↔ weak f)
    {X Y : S.Obj} (arrow : (Localized attached).Hom (select.obj X) (select.obj Y)) :
    ∃ preimage : (Localization.category weak).Hom X Y,
      (originalAmbient select (Marked attached) weak agrees).map preimage = arrow :=
  original_full_of_connected_roofs select (Marked attached) (hypercovers attached) weak agrees
    (fun original => connected_selected select strict original (replace original)) arrow

theorem image_full_from_stationary (strict : StrictLift select)
    (replace : StationaryReplacement select)
    (weak : ∀ {X Y}, S.Hom X Y → Prop)
    (agrees : ∀ {X Y} (f : S.Hom X Y), Marked attached (select.map f) ↔ weak f)
    (names : S.Obj → (category attached).Obj)
    (F : Functor (Localization.category weak) (fullImage (C := Localized attached) names))
    (onGraph : ((Localization.includeMaps weak).comp F).comp (includeFullImage (C := Localized attached) names) =
      select.comp (includeMaps attached))
    {X Y : S.Obj} (arrow : (fullImage (C := Localized attached) names).Hom (F.obj X) (F.obj Y)) :
    ∃ preimage : (Localization.category weak).Hom X Y, F.map preimage = arrow := by
  let G := F.comp (includeFullImage (C := Localized attached) names)
  have same : G = originalAmbient select (Marked attached) weak agrees :=
    original_ext select (Marked attached) weak agrees G onGraph
  have full (H : Functor (Localization.category weak) (Localized attached))
      (eq : H = originalAmbient select (Marked attached) weak agrees)
      (value : (Localized attached).Hom (H.obj X) (H.obj Y)) :
      ∃ preimage : (Localization.category weak).Hom X Y, H.map preimage = value := by
    subst H
    exact full_from_stationary select strict replace weak agrees value
  exact full G same arrow

end Selected

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentMovingRoofs
