import CubicalPresheafLineEquivalence

namespace NatCubical.Glue.Sections.FillingImage

open BoundSides (CubeSub)

universe u v

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable {d : Nat} (box : Box over (d+1))
variable (lowerFill : FillingImage (box.pull (CubeSub.close false)))
variable (upperFill : FillingImage (box.pull (CubeSub.close true)))

def atEndpoint : (side : Bool) → FillingImage (box.pull (CubeSub.close side))
  | false => lowerFill
  | true => upperFill

private abbrev parameterEnds (d : Nat) : Extent (d+1) :=
  (Extent.newest d false).union (Extent.newest d true)

private theorem endpointHolds (side : Bool) (sub : CubeSub (d+1) e) (active : (Extent.newest d side).holds sub) :
    (parameterEnds d).holds sub := by
  cases side
  · exact Or.inl active
  · exact Or.inr active

private def endpointSystem : Wall family (parameterEnds d) :=
  @Wall.union _ _ _ _ (Wall.atNewest lowerFill.value false) (Wall.atNewest upperFill.value true)
    (fun {_} sub => Extent.newestDecidable false sub)
    (fun sub zero one => (Extent.newest_disjoint sub zero one).elim)

private theorem endpointSystem_value (side : Bool) (sub : CubeSub (d+1) e) (active : (Extent.newest d side).holds sub) :
    (endpointSystem box lowerFill upperFill).value sub (endpointHolds side sub active) =
      family.restrict (atEndpoint box lowerFill upperFill side).value (exteriorMap sub).lift := by
  letI {f} (sub : CubeSub (d+1) f) := Extent.newestDecidable false sub
  cases side
  · exact Wall.union_left _ _ (fun sub zero one => (Extent.newest_disjoint sub zero one).elim) sub active
  · exact Wall.union_right _ _ (fun sub zero one => (Extent.newest_disjoint sub zero one).elim) sub active

private theorem agreement_at (side : Bool) (sub : CubeSub (d+1) e)
    (endpoint : (Extent.newest d side).holds sub) (given : box.extent.holds sub) :
    (endpointSystem box lowerFill upperFill).value sub (endpointHolds side sub endpoint) =
      box.side.value sub given := by
  have factor := Extent.factor_newest side sub endpoint
  have oldGiven : (box.pull (CubeSub.close side)).extent.holds (exteriorMap sub) := (box.extent.congruent factor).mpr given
  exact (endpointSystem_value box lowerFill upperFill side sub endpoint).trans
    (((atEndpoint box lowerFill upperFill side).onSide (exteriorMap sub) oldGiven).trans
      (box.side.congruent factor oldGiven given))

private theorem systems_agree (sub : CubeSub (d+1) e) (endpoint : (parameterEnds d).holds sub) (given : box.extent.holds sub) :
    (endpointSystem box lowerFill upperFill).value sub endpoint = box.side.value sub given := by
  rcases endpoint with zero | one
  · exact agreement_at box lowerFill upperFill false sub zero given
  · exact agreement_at box lowerFill upperFill true sub one given

private def endpointTest (sub : CubeSub (d+1) e) : Decidable ((parameterEnds d).holds sub) :=
  @instDecidableOr _ _ (Extent.newestDecidable false sub) (Extent.newestDecidable true sub)

private def expandedSide : Wall family ((parameterEnds d).union box.extent) :=
  @Wall.union _ _ _ _ (endpointSystem box lowerFill upperFill) box.side
    (fun {_} sub => endpointTest sub) (systems_agree box lowerFill upperFill)

private theorem expandedSide_end (side : Bool) (sub : CubeSub (d+1) e) (active : (Extent.newest d side).holds sub) :
    (expandedSide box lowerFill upperFill).value sub (.inl (endpointHolds side sub active)) =
      family.restrict (atEndpoint box lowerFill upperFill side).value (exteriorMap sub).lift := by
  letI {f} (sub : CubeSub (d+1) f) := endpointTest sub
  exact (Wall.union_left (endpointSystem box lowerFill upperFill) _ (systems_agree box lowerFill upperFill) sub _).trans
    (endpointSystem_value box lowerFill upperFill side sub active)

private theorem expandedSide_given (sub : CubeSub (d+1) e) (active : box.extent.holds sub) :
    (expandedSide box lowerFill upperFill).value sub (.inr active) = box.side.value sub active := by
  letI {f} (sub : CubeSub (d+1) f) := endpointTest sub
  exact Wall.union_right (endpointSystem box lowerFill upperFill) _ (systems_agree box lowerFill upperFill) sub active

private theorem closedSystem_at (side : Bool) (sub : CubeSub (d+1) e) (active : (Extent.newest d side).holds sub) :
    over.apply ((expandedSide box lowerFill upperFill).value sub (.inl (endpointHolds side sub active))) =
      context.restrict box.parameter sub.lift := by
  rw [expandedSide_end box lowerFill upperFill side sub active, ← over.natural,
    (atEndpoint box lowerFill upperFill side).atParameter]
  change context.restrict (context.restrict box.parameter (CubeSub.close side).lift) (exteriorMap sub).lift = _
  rw [context.compose, CubeSub.lift_compose]
  exact context.congruent _ (Extent.factor_newest side sub active).lift

private theorem closedSystem_lower (side : Bool) (sub : CubeSub (d+1) e) (active : (Extent.newest d side).holds sub) :
    family.restrict ((expandedSide box lowerFill upperFill).value sub (.inl (endpointHolds side sub active)))
      (CubeSub.close false) = family.restrict box.cap sub := by
  rw [expandedSide_end box lowerFill upperFill side sub active, ← Box.end_restrict, (atEndpoint box lowerFill upperFill side).lower]
  change family.restrict (family.restrict box.cap (CubeSub.close side)) (exteriorMap sub) = _
  rw [family.compose]
  exact family.congruent _ (Extent.factor_newest side sub active)

/-- Patch a moving open box using the two actual endpoint fillers.
    Overlaps are decided by factorization through the closed endpoint
    of the exterior parameter. -/
def endpointPatchBox : Box over (d+1) where
  parameter := box.parameter
  extent := (parameterEnds d).union box.extent
  cap := box.cap
  side := expandedSide box lowerFill upperFill
  capAt := box.capAt
  sideAt sub active := by
    rcases active with (zero | one) | given
    · exact closedSystem_at box lowerFill upperFill false sub zero
    · exact closedSystem_at box lowerFill upperFill true sub one
    · exact (congrArg over.apply (expandedSide_given box lowerFill upperFill sub given)).trans (box.sideAt sub given)
  lower sub active := by
    rcases active with (zero | one) | given
    · exact closedSystem_lower box lowerFill upperFill false sub zero
    · exact closedSystem_lower box lowerFill upperFill true sub one
    · exact (congrArg (fun value => family.restrict value (CubeSub.close false))
        (expandedSide_given box lowerFill upperFill sub given)).trans (box.lower sub given)

theorem endpointPatchAllowed (allowed : Cofibrations.original.allows box.extent) :
    Cofibrations.original.allows (endpointPatchBox box lowerFill upperFill).extent :=
  Cofibrations.original.union
    (Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true)) allowed

variable (kan : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)

/-- A whole filler of the moving box with the original cap and sides,
    and with both supplied whole endpoint fillings held exactly. -/
def patchEndpoints : FillingImage box where
  value := kan.cchmFilling.fill (endpointPatchBox box lowerFill upperFill) (endpointPatchAllowed box lowerFill upperFill allowed)
  atParameter := kan.cchmFilling.atParameter _ _
  lower := kan.cchmFilling.lower _ _
  onSide sub active := (kan.cchmFilling.onSide (endpointPatchBox box lowerFill upperFill) _ sub (.inr active)).trans
    (expandedSide_given box lowerFill upperFill sub active)

theorem patchEndpoints_end (side : Bool) :
    family.restrict (patchEndpoints box lowerFill upperFill kan allowed).value (CubeSub.close side).lift =
      (atEndpoint box lowerFill upperFill side).value := by
  let close : CubeSub (d+1) d := CubeSub.close side
  let active := Extent.newest_close_active d side
  refine (kan.cchmFilling.onSide (endpointPatchBox box lowerFill upperFill)
    (endpointPatchAllowed box lowerFill upperFill allowed) close (.inl (endpointHolds side close active))).trans ?_
  refine (expandedSide_end box lowerFill upperFill side close active).trans ?_
  change family.restrict (atEndpoint box lowerFill upperFill side).value (CubeSub.weaken.thenDo (CubeSub.close side)).lift = _
  rw [weaken_close, cube_lift_identity, family.identity]

end NatCubical.Glue.Sections.FillingImage
