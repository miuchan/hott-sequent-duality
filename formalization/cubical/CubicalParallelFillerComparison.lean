import CubicalPresheafLineEquivalence

namespace NatCubical.Glue.Sections.FillingImage

open BoundSides (CubeSub)

universe u v

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable {d : Nat} {box : Box over d} (first next : FillingImage box)

private def sideConstant : Wall family (box.extent.pull CubeSub.weaken) where
  value sub active := box.side.value (exteriorMap sub) active
  natural sub further before after := by
    have square : (exteriorMap sub).thenDo further = exteriorMap (sub.thenDo further) :=
      cube_compose CubeSub.weaken sub further
    exact (box.side.natural (exteriorMap sub) further before (box.extent.stable before further)).trans
      (box.side.value_congr square _ after)
  congruent equal before after := box.side.congruent (equal.before CubeSub.weaken) before after

private def faceChoice (side : Bool) : FillingImage box := if side then next else first

private abbrev endpointExtent (d : Nat) := (Extent.newest d false).union (Extent.newest d true)

private theorem endpointActive (side : Bool) (sub : CubeSub (d+1) e) (active : (Extent.newest d side).holds sub) :
    (endpointExtent d).holds sub := by
  cases side
  · exact Or.inl active
  · exact Or.inr active

private def endpointWalls : Wall family (endpointExtent d) :=
  @Wall.union _ _ _ _ (Wall.atNewest first.value false) (Wall.atNewest next.value true)
    (fun {_} sub => Extent.newestDecidable false sub)
    (fun sub zero one => (Extent.newest_disjoint sub zero one).elim)

private theorem endpoint_value (side : Bool) (sub : CubeSub (d+1) e) (active : (Extent.newest d side).holds sub) :
    (endpointWalls first next).value sub (endpointActive side sub active) =
      family.restrict (faceChoice first next side).value (exteriorMap sub).lift := by
  letI {f} (sub : CubeSub (d+1) f) := Extent.newestDecidable false sub
  cases side
  · exact Wall.union_left _ _ (fun sub zero one => (Extent.newest_disjoint sub zero one).elim) sub active
  · exact Wall.union_right _ _ (fun sub zero one => (Extent.newest_disjoint sub zero one).elim) sub active

private theorem walls_agree (sub : CubeSub (d+1) e) (endFace : (endpointExtent d).holds sub)
    (outside : (box.extent.pull CubeSub.weaken).holds sub) :
    (endpointWalls first next).value sub endFace = (sideConstant (box := box)).value sub outside := by
  rcases endFace with zero | one
  · exact (endpoint_value first next false sub zero).trans (first.onSide (exteriorMap sub) outside)
  · exact (endpoint_value first next true sub one).trans (next.onSide (exteriorMap sub) outside)

private def endpointsDecidable (sub : CubeSub (d+1) e) : Decidable ((endpointExtent d).holds sub) :=
  @instDecidableOr _ _ (Extent.newestDecidable false sub) (Extent.newestDecidable true sub)

abbrev comparisonExtent := (endpointExtent d).union (box.extent.pull CubeSub.weaken)

private def comparisonSide : Wall family (comparisonExtent (box := box)) :=
  @Wall.union _ _ _ _ (endpointWalls first next) (sideConstant (box := box))
    (fun {_} sub => endpointsDecidable sub) (walls_agree first next)

private theorem comparisonSide_end (side : Bool) (sub : CubeSub (d+1) e) (active : (Extent.newest d side).holds sub) :
    (comparisonSide first next).value sub (.inl (endpointActive side sub active)) =
      family.restrict (faceChoice first next side).value (exteriorMap sub).lift := by
  letI {f} (sub : CubeSub (d+1) f) := endpointsDecidable sub
  exact (Wall.union_left (endpointWalls first next) _ (walls_agree first next) sub _).trans
    (endpoint_value first next side sub active)

private theorem comparisonSide_given (sub : CubeSub (d+1) e) (visible : (box.extent.pull CubeSub.weaken).holds sub) :
    (comparisonSide first next).value sub (.inr visible) = box.side.value (exteriorMap sub) visible := by
  letI {f} (sub : CubeSub (d+1) f) := endpointsDecidable sub
  exact Wall.union_right (endpointWalls first next) _ (walls_agree first next) sub visible

private theorem upperCoordinates (sub : CubeSub (d+1) e) :
    context.restrict box.parameter (exteriorMap sub).lift =
      context.restrict (context.restrict box.parameter CubeSub.weaken.lift) sub.lift := by
  rw [context.compose, CubeSub.lift_compose]

private theorem end_wall_at (side : Bool) (sub : CubeSub (d+1) e) (active : (Extent.newest d side).holds sub) :
    over.apply ((comparisonSide first next).value sub (.inl (endpointActive side sub active))) =
      context.restrict (context.restrict box.parameter CubeSub.weaken.lift) sub.lift := by
  rw [comparisonSide_end first next side sub active]
  have named := (faceChoice first next side).atParameter
  rw [← over.natural, named, upperCoordinates]

private theorem given_wall_at (sub : CubeSub (d+1) e) (visible : (box.extent.pull CubeSub.weaken).holds sub) :
    over.apply ((comparisonSide first next).value sub (.inr visible)) =
      context.restrict (context.restrict box.parameter CubeSub.weaken.lift) sub.lift :=
  (congrArg over.apply (comparisonSide_given first next sub visible)).trans
    ((box.sideAt (exteriorMap sub) visible).trans (upperCoordinates sub))

private theorem end_wall_lower (side : Bool) (sub : CubeSub (d+1) e) (active : (Extent.newest d side).holds sub) :
    family.restrict ((comparisonSide first next).value sub (.inl (endpointActive side sub active))) (CubeSub.close false) =
      family.restrict (family.restrict box.cap CubeSub.weaken) sub := by
  rw [comparisonSide_end first next side sub active, ← Box.end_restrict]
  exact (congrArg (fun value => family.restrict value (exteriorMap sub)) (faceChoice first next side).lower).trans
    (family.compose box.cap CubeSub.weaken sub).symm

private theorem given_wall_lower (sub : CubeSub (d+1) e) (visible : (box.extent.pull CubeSub.weaken).holds sub) :
    family.restrict ((comparisonSide first next).value sub (.inr visible)) (CubeSub.close false) =
      family.restrict (family.restrict box.cap CubeSub.weaken) sub :=
  (congrArg (fun value => family.restrict value (CubeSub.close false)) (comparisonSide_given first next sub visible)).trans
    ((box.lower (exteriorMap sub) visible).trans (family.compose box.cap CubeSub.weaken sub).symm)

/-- Exact matched cap and side data determine a real comparison box. -/
def comparisonBox : Box over (d+1) where
  parameter := context.restrict box.parameter CubeSub.weaken.lift
  extent := comparisonExtent
  cap := family.restrict box.cap CubeSub.weaken
  side := comparisonSide first next
  capAt := (over.natural box.cap CubeSub.weaken).symm.trans
    ((congrArg (fun value => context.restrict value CubeSub.weaken) box.capAt).trans
      (Box.end_restrict box.parameter CubeSub.weaken false))
  sideAt sub visible := by
    rcases visible with (zero | one) | given
    · exact end_wall_at first next false sub zero
    · exact end_wall_at first next true sub one
    · exact given_wall_at first next sub given
  lower sub visible := by
    rcases visible with (zero | one) | given
    · exact end_wall_lower first next false sub zero
    · exact end_wall_lower first next true sub one
    · exact given_wall_lower first next sub given

theorem comparisonAllowed (allowed : Cofibrations.original.allows box.extent) :
    Cofibrations.original.allows (comparisonBox first next).extent :=
  Cofibrations.original.union
    (Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true))
    (Cofibrations.original.pull allowed CubeSub.weaken)

variable (kan : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)

/-- A homotopy of the whole fillers, preserving their input cap and
    every original prescribed wall. -/
def homotopy : family.At ((d+1)+1) :=
  kan.cchmFilling.fill (comparisonBox first next) (comparisonAllowed first next allowed)

theorem homotopy_at :
    over.apply (homotopy first next kan allowed) = context.restrict box.parameter CubeSub.weaken.lift :=
  kan.cchmFilling.atParameter _ _

theorem homotopy_lower :
    family.restrict (homotopy first next kan allowed) (CubeSub.close false) = family.restrict box.cap CubeSub.weaken :=
  kan.cchmFilling.lower _ _

theorem homotopy_endpoint (side : Bool) :
    family.restrict (homotopy first next kan allowed) (CubeSub.close side).lift = (faceChoice first next side).value := by
  let sub : CubeSub (d+1) d := CubeSub.close side
  let face := Extent.newest_close_active d side
  refine (kan.cchmFilling.onSide (comparisonBox first next) _ sub (.inl (endpointActive side sub face))).trans ?_
  refine (comparisonSide_end first next side sub face).trans ?_
  change family.restrict (faceChoice first next side).value (CubeSub.weaken.thenDo (CubeSub.close side)).lift = _
  rw [weaken_close, cube_lift_identity, family.identity]

theorem homotopy_onGiven (sub : CubeSub (d+1) e) (visible : (box.extent.pull CubeSub.weaken).holds sub) :
    family.restrict (homotopy first next kan allowed) sub.lift = box.side.value (exteriorMap sub) visible :=
  (kan.cchmFilling.onSide (comparisonBox first next) _ sub (.inr visible)).trans
    (comparisonSide_given first next sub visible)

end NatCubical.Glue.Sections.FillingImage
