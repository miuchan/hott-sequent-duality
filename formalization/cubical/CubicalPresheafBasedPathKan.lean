import CubicalPresheafPathKan
import CubicalSignatureBrownMappingPaths

namespace NatCubical.Glue.Sections.BasedPathKan

open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint relativeLower relativeLowerUniform)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A E : Presheaf.{u}} (over : Map E A) (sectionMap : Map A E)
  (sectionEq : sectionMap.thenMap over = Map.identityMap A)

include sectionEq in
private theorem section_at {d : Nat} (point : A.At d) : over.apply (sectionMap.apply point) = point :=
  congrArg (fun map => map.apply point) sectionEq

private def request : Map A ((endpoint A false).pullback over) where
  apply point := ⟨(sectionMap.apply point, A.restrict point CubeSub.weaken),
    (restrict_weaken_close A point false).trans (section_at over sectionMap sectionEq point).symm⟩
  natural point sub := Subtype.ext (Prod.ext (sectionMap.natural point sub) (restrict_weaken_lift A point sub))

/-- Paths over a constant parameter, with the lower endpoint specified
    by the given section and the upper endpoint free. -/
abbrev Total := (relativeLower over).pullback (request over sectionMap sectionEq)

abbrev projection : Map (Total over sectionMap sectionEq) A :=
  (relativeLower over).pullbackProjection (request over sectionMap sectionEq)

abbrev trajectory : Map (Total over sectionMap sectionEq) (paths E) :=
  (relativeLower over).pullbackForget (request over sectionMap sectionEq)

private theorem path_lower {d : Nat} (point : (Total over sectionMap sectionEq).At d) :
    E.restrict point.val.2 (CubeSub.close false) = sectionMap.apply point.val.1 :=
  congrArg (fun pair => pair.val.1) point.property

private theorem path_parameter {d : Nat} (point : (Total over sectionMap sectionEq).At d) :
    over.apply point.val.2 = A.restrict point.val.1 CubeSub.weaken :=
  congrArg (fun pair => pair.val.2) point.property

/-- The based paths have uniform original-face extensions over the
    original parameter. -/
def uniform (kan : Kan Cofibrations.original over) :
    UniformFillers (over := projection over sectionMap sectionEq) Cofibrations.original :=
  (relativeLowerUniform over kan).pullback (request over sectionMap sectionEq)

/-- Read the free endpoint over the same stationary parameter. -/
def freeEndpoint : FamilyMap (projection over sectionMap sectionEq) over (Map.identityMap A) where
  value := (trajectory over sectionMap sectionEq).thenMap (endpoint E true)
  over point := (over.natural point.val.2 (CubeSub.close true)).symm.trans
    ((congrArg (fun q => A.restrict q (CubeSub.close true)) (path_parameter over sectionMap sectionEq point)).trans
      (restrict_weaken_close A point.val.1 true))

/-- The constant path at the original section. -/
def stationary : Map A (Total over sectionMap sectionEq) where
  apply point := ⟨(point, E.restrict (sectionMap.apply point) CubeSub.weaken),
    Subtype.ext (Prod.ext (restrict_weaken_close E (sectionMap.apply point) false)
      ((over.natural (sectionMap.apply point) CubeSub.weaken).symm.trans
        (congrArg (fun parameter => A.restrict parameter CubeSub.weaken)
          (section_at over sectionMap sectionEq point))))⟩
  natural point sub := Subtype.ext (Prod.ext rfl
    ((restrict_weaken_lift E (sectionMap.apply point) sub).trans
      (congrArg (fun value => E.restrict value CubeSub.weaken) (sectionMap.natural point sub))))

theorem stationary_left :
    (stationary over sectionMap sectionEq).thenMap (projection over sectionMap sectionEq) = Map.identityMap A := rfl

theorem stationary_right :
    (stationary over sectionMap sectionEq).thenMap (freeEndpoint over sectionMap sectionEq).value = sectionMap :=
  Map.equal_of_apply_eq fun point => restrict_weaken_close E (sectionMap.apply point) true

section Boxes

variable {d : Nat} (box : Box (projection over sectionMap sectionEq) d)

private def given : Wall E (box.extent.pull CubeSub.weaken) where
  value sub active := E.restrict (box.side.value (exteriorMap sub) active).val.2
    (FibreAxes.specializePath (sub 0))
  natural sub next active after := by
    have middle := box.extent.stable active next
    have moved : (exteriorMap sub).thenDo next = exteriorMap (sub.thenDo next) :=
      cube_compose CubeSub.weaken sub next
    have raw := congrArg (fun (member : (Total over sectionMap sectionEq).At _) => member.val.2)
      ((box.side.natural (exteriorMap sub) next active middle).trans
        (box.side.value_congr moved middle after))
    change E.restrict (E.restrict _ (FibreAxes.specializePath (sub 0))) next.lift =
      E.restrict (box.side.value (exteriorMap (sub.thenDo next)) after).val.2
        (FibreAxes.specializePath ((sub 0).subst next))
    erw [E.compose, FibreAxes.specializePath_natural, ← E.compose]
    exact congrArg (fun value => E.restrict value (FibreAxes.specializePath ((sub 0).subst next))) raw
  congruent same active after := by
    rename_i e before next
    exact (E.congruent _ (FibreAxes.specializePath_congruent (same 0))).trans
      (congrArg (fun (member : (Total over sectionMap sectionEq).At _) =>
        E.restrict member.val.2 (FibreAxes.specializePath (next 0)))
        (box.side.congruent (same.before CubeSub.weaken) active after))

private abbrev fixed := Wall.atNewest (sectionMap.apply box.parameter) false

private theorem walls_agree {e : Nat} (sub : CubeSub (d+1) e)
    (cap : (Extent.newest d false).holds sub) (active : (box.extent.pull CubeSub.weaken).holds sub) :
    (fixed over sectionMap sectionEq box).value sub cap = (given over sectionMap sectionEq box).value sub active := by
  let provided := box.side.value (exteriorMap sub) active
  symm
  exact (E.congruent provided.val.2 (FibreAxes.specializePath_face false sub cap)).trans
    ((path_lower over sectionMap sectionEq provided).trans
      ((congrArg sectionMap.apply (box.sideAt (exteriorMap sub) active)).trans
        (sectionMap.natural box.parameter (exteriorMap sub).lift).symm))

private abbrev extent := (Extent.newest d false).union (box.extent.pull CubeSub.weaken)

private def walls : Wall E (extent over sectionMap sectionEq box) :=
  @Wall.union _ _ _ _ (fixed over sectionMap sectionEq box) (given over sectionMap sectionEq box)
    (fun {_} sub => Extent.newestDecidable false sub) (walls_agree over sectionMap sectionEq box)

private theorem wall_fixed {e : Nat} (sub : CubeSub (d+1) e) (active : (Extent.newest d false).holds sub) :
    (walls over sectionMap sectionEq box).value sub (.inl active) = (fixed over sectionMap sectionEq box).value sub active := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable false next
  exact Wall.union_left (fixed over sectionMap sectionEq box) (given over sectionMap sectionEq box)
    (walls_agree over sectionMap sectionEq box) sub active

private theorem wall_given {e : Nat} (sub : CubeSub (d+1) e) (active : (box.extent.pull CubeSub.weaken).holds sub) :
    (walls over sectionMap sectionEq box).value sub (.inr active) = (given over sectionMap sectionEq box).value sub active := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable false next
  exact Wall.union_right (fixed over sectionMap sectionEq box) (given over sectionMap sectionEq box)
    (walls_agree over sectionMap sectionEq box) sub active

private theorem fixed_lower {e : Nat} (sub : CubeSub (d+1) e) (active : (Extent.newest d false).holds sub) :
    E.restrict ((fixed over sectionMap sectionEq box).value sub active) (CubeSub.close false) = E.restrict box.cap.val.2 sub := by
  change E.restrict (E.restrict (sectionMap.apply box.parameter) (exteriorMap sub).lift) (CubeSub.close false) = _
  rw [← Box.end_restrict]
  have cap := (sectionMap.natural box.parameter (CubeSub.close false)).trans
    ((congrArg sectionMap.apply box.capAt.symm).trans (path_lower over sectionMap sectionEq box.cap).symm)
  exact (congrArg (fun value => E.restrict value (exteriorMap sub)) cap).trans
    ((E.compose _ _ _).trans (E.congruent _ (Extent.factor_newest false sub active)))

private theorem given_lower {e : Nat} (sub : CubeSub (d+1) e) (active : (box.extent.pull CubeSub.weaken).holds sub) :
    E.restrict ((given over sectionMap sectionEq box).value sub active) (CubeSub.close false) = E.restrict box.cap.val.2 sub := by
  have cap := congrArg (fun (member : (Total over sectionMap sectionEq).At _) => member.val.2)
    (box.lower (exteriorMap sub) active)
  change E.restrict (box.side.value (exteriorMap sub) active).val.2 (CubeSub.close false).lift =
      E.restrict box.cap.val.2 (exteriorMap sub).lift at cap
  change E.restrict (E.restrict (box.side.value (exteriorMap sub) active).val.2
    (FibreAxes.specializePath (sub 0))) (CubeSub.close false) = _
  erw [E.compose, FibreAxes.specializePath_close, ← E.compose, cap, E.compose, FibreAxes.lift_specialize_exterior]

/-- Compose with the lower wall and the actual exterior guard. No wall
    is added on the free upper endpoint. -/
def compositionBox : Box over (d+1) where
  parameter := A.restrict box.parameter CubeSub.weaken.lift
  extent := extent over sectionMap sectionEq box
  cap := box.cap.val.2
  side := walls over sectionMap sectionEq box
  capAt := (path_parameter over sectionMap sectionEq box.cap).trans
    ((congrArg (fun point => A.restrict point CubeSub.weaken) box.capAt).trans
      (Box.end_restrict box.parameter CubeSub.weaken false))
  sideAt sub active := by
    rw [A.compose, CubeSub.lift_compose]
    rcases active with cap | givenActive
    · rw [wall_fixed over sectionMap sectionEq box sub cap]
      change over.apply (E.restrict (sectionMap.apply box.parameter) (exteriorMap sub).lift) = _
      rw [← over.natural, section_at over sectionMap sectionEq]
    · rw [wall_given over sectionMap sectionEq box sub givenActive]
      let sample := box.side.value (exteriorMap sub) givenActive
      change over.apply (E.restrict sample.val.2 (FibreAxes.specializePath (sub 0))) = _
      erw [← over.natural, path_parameter over sectionMap sectionEq sample]
      change A.restrict (A.restrict (projection over sectionMap sectionEq |>.apply sample) CubeSub.weaken)
        (FibreAxes.specializePath (sub 0)) = _
      rw [box.sideAt (exteriorMap sub) givenActive, A.compose, FibreAxes.weaken_specializePath, A.identity]
  lower sub active := by
    change E.restrict ((walls over sectionMap sectionEq box).value sub active) (CubeSub.close false) = _
    rcases active with fixedActive | givenActive
    · rw [wall_fixed over sectionMap sectionEq box sub fixedActive]
      exact fixed_lower over sectionMap sectionEq box sub fixedActive
    · rw [wall_given over sectionMap sectionEq box sub givenActive]
      exact given_lower over sectionMap sectionEq box sub givenActive

theorem composition_allowed (allowed : Cofibrations.original.allows box.extent) :
    Cofibrations.original.allows (compositionBox over sectionMap sectionEq box).extent :=
  Cofibrations.original.union (Extent.newest_allowed d false) (Cofibrations.original.pull allowed CubeSub.weaken)

theorem composition_pull {e : Nat} (sub : CubeSub d e) :
    (compositionBox over sectionMap sectionEq box).pull sub.lift = compositionBox over sectionMap sectionEq (box.pull sub) := by
  apply Box.ext_components
  · change A.restrict (A.restrict box.parameter CubeSub.weaken.lift) sub.lift.lift =
      A.restrict (A.restrict box.parameter sub.lift) CubeSub.weaken.lift
    rw [A.compose, A.compose, CubeSub.lift_compose, CubeSub.lift_compose, weaken_lift]
  · apply Extent.ext_holds
    intro f next
    change ((Extent.newest d false).holds (sub.lift.thenDo next) ∨
      box.extent.holds (exteriorMap (sub.lift.thenDo next))) ↔
      ((Extent.newest e false).holds next ∨ box.extent.holds (sub.thenDo (exteriorMap next)))
    rw [exteriorMap_lift]
    exact or_congr ((Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm) Iff.rfl
  · rfl
  · intro f next old after
    rcases old with atCap | givenActive
    · have moved : (Extent.newest e false).holds next := (Extent.newest_holds _ _).mpr ((Extent.newest_holds _ _).mp atCap)
      erw [wall_fixed over sectionMap sectionEq box _ atCap,
        wall_fixed over sectionMap sectionEq (box.pull sub) next moved]
      change E.restrict (sectionMap.apply box.parameter) (exteriorMap (sub.lift.thenDo next)).lift =
        E.restrict (sectionMap.apply (A.restrict box.parameter sub.lift)) (exteriorMap next).lift
      rw [exteriorMap_lift, ← CubeSub.lift_compose, ← E.compose, sectionMap.natural]
    · have moved : ((box.pull sub).extent.pull CubeSub.weaken).holds next := by
        change box.extent.holds (sub.thenDo (exteriorMap next))
        exact exteriorMap_lift sub next ▸ givenActive
      erw [wall_given over sectionMap sectionEq box _ givenActive,
        wall_given over sectionMap sectionEq (box.pull sub) next moved]
      change E.restrict (box.side.value (exteriorMap (sub.lift.thenDo next)) givenActive).val.2
        (FibreAxes.specializePath (next 0)) =
        E.restrict (box.side.value (sub.thenDo (exteriorMap next)) moved).val.2 (FibreAxes.specializePath (next 0))
      exact congrArg (fun (member : (Total over sectionMap sectionEq).At _) =>
        E.restrict member.val.2 (FibreAxes.specializePath (next 0)))
        (box.side.value_congr (exteriorMap_lift sub next) givenActive moved)

private theorem opposite {e : Nat} (probe : CubeSub d e) :
    ¬ (Extent.newest d false).holds ((CubeSub.close true).thenDo probe) := by
  intro active
  have impossible := (Extent.newest_holds false _).mp active
  change false = true at impossible
  contradiction

/-- At the free end the only additional wall disappears. The exact
    resulting ambient box is the box of free endpoint values. -/
theorem composition_free :
    (compositionBox over sectionMap sectionEq box).pull (CubeSub.close true) =
      (freeEndpoint over sectionMap sectionEq).mapBox box := by
  apply Box.ext_components
  · change A.restrict (A.restrict box.parameter CubeSub.weaken.lift) (CubeSub.close true).lift = box.parameter
    rw [A.compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, A.identity]
  · apply Extent.ext_holds
    intro e probe
    change ((Extent.newest d false).holds ((CubeSub.close true).thenDo probe) ∨
      box.extent.holds (exteriorMap ((CubeSub.close true).thenDo probe))) ↔ box.extent.holds probe
    rw [exteriorMap_close]
    exact ⟨fun active => active.resolve_left (opposite probe), Or.inr⟩
  · rfl
  · intro e probe before after
    let sub : CubeSub (d+1) e := (CubeSub.close true).thenDo probe
    have active := before.resolve_left (opposite probe)
    have onUpper : (Extent.newest d true).holds sub := (Extent.newest_holds true sub).mpr rfl
    change (walls over sectionMap sectionEq box).value sub (.inr active) =
      E.restrict (box.side.value probe after).val.2 (CubeSub.close true)
    rw [wall_given over sectionMap sectionEq box sub active]
    change E.restrict (box.side.value (exteriorMap sub) active).val.2 (FibreAxes.specializePath (sub 0)) = _
    exact (E.congruent _ (FibreAxes.specializePath_face true sub onUpper)).trans
      (congrArg (fun (member : (Total over sectionMap sectionEq).At (e+1)) =>
        E.restrict member.val.2 (CubeSub.close true))
        (box.side.value_congr (exteriorMap_close true probe) active after))

end Boxes

variable (ambient : Kan Cofibrations.original over)

private abbrev output {d : Nat} (box : Box (projection over sectionMap sectionEq) d)
    (allowed : Cofibrations.original.allows box.extent) :=
  ambient.compose (compositionBox over sectionMap sectionEq box) (composition_allowed over sectionMap sectionEq box allowed)

private theorem output_lower {d : Nat} (box : Box (projection over sectionMap sectionEq) d)
    (allowed : Cofibrations.original.allows box.extent) :
    E.restrict (output over sectionMap sectionEq ambient box allowed) (CubeSub.close false) =
      sectionMap.apply box.upper := by
  let fixedFace := Extent.newest_close_active d false
  refine (ambient.onSide (compositionBox over sectionMap sectionEq box) (composition_allowed over sectionMap sectionEq box allowed)
    (CubeSub.close false) (.inl fixedFace)).trans ?_
  change E.restrict ((walls over sectionMap sectionEq box).value (CubeSub.close false) (.inl fixedFace))
    (CubeSub.close true) = _
  rw [wall_fixed over sectionMap sectionEq box _ fixedFace]
  change E.restrict (E.restrict (sectionMap.apply box.parameter) (exteriorMap (CubeSub.close false)).lift)
    (CubeSub.close true) = _
  rw [show exteriorMap (CubeSub.close false : CubeSub (d+1) d) = CubeSub.identity from weaken_close d false,
    cube_lift_identity, E.identity]
  exact sectionMap.natural box.parameter (CubeSub.close true)

private def chosenPoint {d : Nat} (box : Box (projection over sectionMap sectionEq) d)
    (allowed : Cofibrations.original.allows box.extent) : (Total over sectionMap sectionEq).At d :=
  ⟨(box.upper, output over sectionMap sectionEq ambient box allowed),
    Subtype.ext (Prod.ext (output_lower over sectionMap sectionEq ambient box allowed)
      ((ambient.atUpper (compositionBox over sectionMap sectionEq box) _).trans
        (Box.end_restrict box.parameter CubeSub.weaken true).symm))⟩

private theorem output_full {d : Nat} (box : Box (projection over sectionMap sectionEq) d)
    (allowed : Cofibrations.original.allows box.extent) (active : box.extent.holds CubeSub.identity) :
    output over sectionMap sectionEq ambient box allowed = ((box.side.endpoint true).value CubeSub.identity active).val.2 := by
  let sub : CubeSub (d+1) (d+1) := CubeSub.identity
  have exterior : exteriorMap sub = (CubeSub.weaken : CubeSub d (d+1)) := cube_right_identity CubeSub.weaken
  have expanded := box.extent.stable active CubeSub.weaken
  have shown : (box.extent.pull CubeSub.weaken).holds sub := exterior.symm ▸ expanded
  refine (ambient.full (compositionBox over sectionMap sectionEq box) _ (.inr shown)).trans ?_
  change E.restrict ((walls over sectionMap sectionEq box).value sub (.inr shown)) (CubeSub.close true) = _
  rw [wall_given over sectionMap sectionEq box sub shown]
  have sideValue : box.side.value (exteriorMap sub) shown =
      (Total over sectionMap sectionEq).restrict (box.side.value CubeSub.identity active) CubeSub.weaken.lift :=
    (box.side.value_congr (exterior.trans (cube_left_identity CubeSub.weaken).symm) shown expanded).trans
      (box.side.natural CubeSub.identity CubeSub.weaken active expanded).symm
  have raw := congrArg (fun (member : (Total over sectionMap sectionEq).At _) => member.val.2) sideValue
  change (box.side.value (exteriorMap sub) shown).val.2 =
    E.restrict (box.side.value CubeSub.identity active).val.2 CubeSub.weaken.lift.lift at raw
  change E.restrict (E.restrict (box.side.value (exteriorMap sub) shown).val.2
    (FibreAxes.specializePath (.literal 0 true))) (CubeSub.close true) =
    E.restrict (box.side.value CubeSub.identity active).val.2 (CubeSub.close true).lift
  erw [raw, E.compose, E.compose, ← cube_compose, FibreAxes.specialize_collapse]

/-- Relative Kan composition on paths with one prescribed endpoint. -/
def kan : Kan Cofibrations.original (projection over sectionMap sectionEq) where
  compose := chosenPoint over sectionMap sectionEq ambient
  atUpper _ _ := rfl
  natural box allowed sub := Subtype.ext (Prod.ext (Box.end_restrict box.parameter sub true)
    ((ambient.natural (compositionBox over sectionMap sectionEq box) _ sub.lift).trans
      (ambient.compose_equal (composition_pull over sectionMap sectionEq box sub) _ _)))
  full box allowed active := by
    have atOuter : (box.side.value CubeSub.identity active).val.1 = box.parameter := by
      refine (box.sideAt CubeSub.identity active).trans ?_
      rw [cube_lift_identity, A.identity]
    refine Subtype.ext (Prod.ext ?_ (output_full over sectionMap sectionEq ambient box allowed active))
    exact (congrArg (fun parameter => A.restrict parameter (CubeSub.close true)) atOuter).symm

/-- The free endpoint preserves the literal chosen comp, by restricting
    the one-wall box to the opposite side. -/
theorem free_preserves : (freeEndpoint over sectionMap sectionEq).Preserves (kan over sectionMap sectionEq ambient) ambient :=
  fun box allowed => (ambient.natural (compositionBox over sectionMap sectionEq box)
    (composition_allowed over sectionMap sectionEq box allowed) (CubeSub.close true)).trans
    (ambient.compose_equal (composition_free over sectionMap sectionEq box) _ _)

end
end NatCubical.Glue.Sections.BasedPathKan
