import SyntacticCwFHoTTJudgmentalFunctionalReversals
import SyntacticCwFHoTTJudgmentalFunctionalRoofPullback

namespace SyntacticCwF.HoTTComprehension.Judgmental.FunctionalReversals

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open WeakRoofReplacement (WeakRoof FunctionalRoof joint_left joint_right)

local infixr:70 " ≫ " => Judgmental.comp
private abbrev D := Judgmental.category
private noncomputable abbrev roofJoint {X Y : TelescopeContext} (roof : WeakRoof X Y) :=
  WeakRoofReplacement.joint roof

namespace BaseChange

variable {arrow : WeakArrow} {next : Object} (base : WeakArrow.Square arrow next.arrow)

private theorem through {A B C E : TelescopeContext} (a : Arrow A B) {b : Arrow B C} {c : Arrow C E}
    {d : Arrow B E} (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  (D.assoc a b c).trans (congrArg (comp a) reads)

private theorem fromPrefix {A B C E : TelescopeContext} {a : Arrow A B} {b : Arrow B C} (c : Arrow C E)
    {d : Arrow A C} (reads : a ≫ b = d) : a ≫ b ≫ c = d ≫ c :=
  (D.assoc a b c).symm.trans (congrArg (fun f => f ≫ c) reads)

private def endpoints : FunctionalRoofPullback.Endpoints arrow.target arrow.source next.arrow.target next.arrow.source :=
  ⟨base.target, base.source, base.targetWeak, base.sourceWeak⟩

/-- Change both endpoints by the chosen cartesian pullback of the functional roof. -/
noncomputable abbrev selected :=
  FunctionalRoofPullback.selected (endpoints base) next.reversed.roof

noncomputable abbrev square := (selected base).square

noncomputable abbrev left := FunctionalRoofPullback.left (endpoints base) next.reversed.roof

noncomputable abbrev right := FunctionalRoofPullback.right (endpoints base) next.reversed.roof

theorem left_read :
    (square base).right ≫ next.reversed.roof.val.left = left base ≫ base.target :=
  FunctionalRoofPullback.left_read (endpoints base) next.reversed.roof

theorem right_read :
    (square base).right ≫ next.reversed.roof.val.right = right base ≫ base.source :=
  FunctionalRoofPullback.right_read (endpoints base) next.reversed.roof

theorem projection_weak : Weak (square base).right :=
  FunctionalRoofPullback.comparisonWeak (endpoints base) next.reversed.roof

theorem left_weak : Weak (left base) :=
  FunctionalRoofPullback.leftWeak (endpoints base) next.reversed.roof

noncomputable abbrev weakRoof := FunctionalRoofPullback.weakRoof (endpoints base) next.reversed.roof

theorem joint_read : roofJoint (weakRoof base) = (square base).left :=
  FunctionalRoofPullback.joint_read (endpoints base) next.reversed.roof

noncomputable abbrev roof := FunctionalRoofPullback.roof (endpoints base) next.reversed.roof

private noncomputable def pairedUnit (arrow : WeakArrow) : Arrow arrow.source (ProductBaseChange.object arrow.target arrow.source) :=
  ProductBaseChange.pair arrow.value (D.id arrow.source)

private theorem unitFits :
    pairedUnit arrow ≫ ProductBaseChange.map base.target base.source =
      (base.source ≫ next.reversed.unit) ≫ roofJoint next.reversed.roof.val := by
  let r := next.reversed.roof.val
  apply ProductBaseChange.hom_ext
  · calc
      _ = (pairedUnit arrow ≫ ProductBaseChange.fst arrow.target arrow.source) ≫ base.target :=
        (through (pairedUnit arrow) (ProductBaseChange.map_fst base.target base.source)).trans (D.assoc _ _ _).symm
      _ = arrow.value ≫ base.target := congrArg (fun a => a ≫ base.target) (ProductBaseChange.pair_fst _ _)
      _ = base.source ≫ next.arrow.value := base.commutes
      _ = base.source ≫ next.reversed.unit ≫ r.left :=
        congrArg (comp base.source) next.reversed.left_unit.symm
      _ = (base.source ≫ next.reversed.unit) ≫ r.left := (D.assoc _ _ _).symm
      _ = _ := (through (base.source ≫ next.reversed.unit) (joint_left r)).symm
  · calc
      _ = (pairedUnit arrow ≫ ProductBaseChange.snd arrow.target arrow.source) ≫ base.source :=
        (through (pairedUnit arrow) (ProductBaseChange.map_snd base.target base.source)).trans (D.assoc _ _ _).symm
      _ = D.id arrow.source ≫ base.source := congrArg (fun a => a ≫ base.source) (ProductBaseChange.pair_snd _ _)
      _ = base.source := D.id_then _
      _ = base.source ≫ D.id next.arrow.source := (D.then_id _).symm
      _ = base.source ≫ next.reversed.unit ≫ r.right :=
        congrArg (comp base.source) next.reversed.right_unit.symm
      _ = (base.source ≫ next.reversed.unit) ≫ r.right := (D.assoc _ _ _).symm
      _ = _ := (through (base.source ≫ next.reversed.unit) (joint_right r)).symm

noncomputable def unit : Arrow arrow.source (square base).apex :=
  (square base).lift (pairedUnit arrow) (base.source ≫ next.reversed.unit) (unitFits base)

theorem unit_projection : unit base ≫ (square base).left = pairedUnit arrow :=
  (square base).lift_left _ _ _

theorem unit_lift : unit base ≫ (square base).right = base.source ≫ next.reversed.unit :=
  (square base).lift_right _ _ _

theorem unit_left : unit base ≫ left base = arrow.value :=
  (fromPrefix (ProductBaseChange.fst arrow.target arrow.source) (unit_projection base)).trans
    (ProductBaseChange.pair_fst _ _)

theorem unit_right : unit base ≫ right base = D.id arrow.source :=
  (fromPrefix (ProductBaseChange.snd arrow.target arrow.source) (unit_projection base)).trans
    (ProductBaseChange.pair_snd _ _)

noncomputable def pull : Object :=
  ⟨arrow, ⟨roof base, ⟨unit base, unit_left base, unit_right base⟩⟩⟩

noncomputable def comparison : Object.Move (pull base) next :=
  ⟨base, (square base).right, left_read base, right_read base, unit_lift base⟩

section Cartesian

variable {original : Object} (move : Object.Move original next) (lower : WeakArrow.Square original.arrow arrow)
  (commutes : WeakArrow.thenDo lower base = move.square)

include commutes in
private theorem readsSource : lower.source ≫ base.source = move.square.source :=
  congrArg (fun a : WeakArrow.Square original.arrow next.arrow => a.source) commutes

include commutes in
private theorem readsTarget : lower.target ≫ base.target = move.square.target :=
  congrArg (fun a : WeakArrow.Square original.arrow next.arrow => a.target) commutes

private noncomputable def pairedLower : Arrow original.reversed.roof.val.apex (ProductBaseChange.object arrow.target arrow.source) :=
  ProductBaseChange.pair (original.reversed.roof.val.left ≫ lower.target) (original.reversed.roof.val.right ≫ lower.source)

include commutes in
private theorem liftFits :
    pairedLower lower ≫ ProductBaseChange.map base.target base.source =
      move.middle ≫ roofJoint next.reversed.roof.val := by
  let r := original.reversed.roof.val
  let s := next.reversed.roof.val
  apply ProductBaseChange.hom_ext
  · calc
      _ = (pairedLower lower ≫ ProductBaseChange.fst arrow.target arrow.source) ≫ base.target :=
        (through (pairedLower lower) (ProductBaseChange.map_fst base.target base.source)).trans (D.assoc _ _ _).symm
      _ = (r.left ≫ lower.target) ≫ base.target := congrArg (fun a => a ≫ base.target) (ProductBaseChange.pair_fst _ _)
      _ = r.left ≫ move.square.target := through r.left (readsTarget base move lower commutes)
      _ = move.middle ≫ s.left := move.left.symm
      _ = _ := (through move.middle (joint_left s)).symm
  · calc
      _ = (pairedLower lower ≫ ProductBaseChange.snd arrow.target arrow.source) ≫ base.source :=
        (through (pairedLower lower) (ProductBaseChange.map_snd base.target base.source)).trans (D.assoc _ _ _).symm
      _ = (r.right ≫ lower.source) ≫ base.source := congrArg (fun a => a ≫ base.source) (ProductBaseChange.pair_snd _ _)
      _ = r.right ≫ move.square.source := through r.right (readsSource base move lower commutes)
      _ = move.middle ≫ s.right := move.right.symm
      _ = _ := (through move.middle (joint_right s)).symm

private noncomputable def liftValue : Arrow original.reversed.roof.val.apex (square base).apex :=
  (square base).lift (pairedLower lower) move.middle (liftFits base move lower commutes)

private theorem liftValue_left :
    liftValue base move lower commutes ≫ (square base).left = pairedLower lower :=
  (square base).lift_left _ _ _

theorem liftValue_right :
    liftValue base move lower commutes ≫ (square base).right = move.middle :=
  (square base).lift_right _ _ _

private theorem pairedUnit_relation :
    original.reversed.unit ≫ pairedLower lower = lower.source ≫ pairedUnit arrow := by
  let r := original.reversed
  let fst := ProductBaseChange.fst arrow.target arrow.source
  let snd := ProductBaseChange.snd arrow.target arrow.source
  apply ProductBaseChange.hom_ext
  · calc
      _ = r.unit ≫ r.roof.val.left ≫ lower.target := through r.unit (ProductBaseChange.pair_fst _ _)
      _ = (r.unit ≫ r.roof.val.left) ≫ lower.target := (D.assoc _ _ _).symm
      _ = original.arrow.value ≫ lower.target := congrArg (fun a => a ≫ lower.target) r.left_unit
      _ = lower.source ≫ arrow.value := lower.commutes
      _ = _ := (through lower.source (ProductBaseChange.pair_fst _ _)).symm
  · calc
      _ = r.unit ≫ r.roof.val.right ≫ lower.source := through r.unit (ProductBaseChange.pair_snd _ _)
      _ = (r.unit ≫ r.roof.val.right) ≫ lower.source := (D.assoc _ _ _).symm
      _ = D.id original.arrow.source ≫ lower.source := congrArg (fun a => a ≫ lower.source) r.right_unit
      _ = lower.source := D.id_then _
      _ = lower.source ≫ D.id arrow.source := (D.then_id _).symm
      _ = _ := (through lower.source (ProductBaseChange.pair_snd _ _)).symm

private theorem pullback_ext {X Y Z T : TelescopeContext} {a : Arrow X Z} {b : Arrow Y Z}
    (p : Pullback (D := D) a b) {first next : Arrow T p.apex}
    (left : first ≫ p.left = next ≫ p.left) (right : first ≫ p.right = next ≫ p.right) : first = next := by
  have fits : (next ≫ p.left) ≫ a = (next ≫ p.right) ≫ b :=
    (through next p.square).trans (D.assoc next p.right b).symm
  exact (p.unique _ _ fits first left right).trans (p.unique _ _ fits next rfl rfl).symm

/-- The cartesian factor retains the supplied lower weak square and
    uses precisely the simultaneous lift into the chosen joint pullback. -/
noncomputable def lift : Object.Move original (pull base) where
  square := lower
  middle := liftValue base move lower commutes
  left := (fromPrefix (ProductBaseChange.fst arrow.target arrow.source)
    (liftValue_left base move lower commutes)).trans (ProductBaseChange.pair_fst _ _)
  right := (fromPrefix (ProductBaseChange.snd arrow.target arrow.source)
    (liftValue_left base move lower commutes)).trans (ProductBaseChange.pair_snd _ _)
  unit := by
    change original.reversed.unit ≫ liftValue base move lower commutes = lower.source ≫ unit base
    apply pullback_ext (square base)
    · exact (through original.reversed.unit (liftValue_left base move lower commutes)).trans
        ((pairedUnit_relation lower).trans (through lower.source (unit_projection base)).symm)
    · exact (through original.reversed.unit (liftValue_right base move lower commutes)).trans
        (move.unit.trans ((fromPrefix next.reversed.unit (readsSource base move lower commutes)).symm.trans
          (through lower.source (unit_lift base)).symm))

theorem lift_factors :
    Object.thenDo (lift base move lower commutes) (comparison base) = move :=
  Object.Move.ext commutes (liftValue_right base move lower commutes)

/-- Any other lift over the same weak square agrees by both projections
    of the actual displayed pullback. -/
theorem lift_unique (other : Object.Move original (pull base))
    (over : other.square = lower) (factors : Object.thenDo other (comparison base) = move) :
    other = lift base move lower commutes := by
  apply Object.Move.ext over
  apply pullback_ext (square base)
  · apply ProductBaseChange.hom_ext
    · have same : other.square.target = lower.target := congrArg (fun a => a.target) over
      exact ((D.assoc other.middle (square base).left (ProductBaseChange.fst arrow.target arrow.source)).trans
        (other.left.trans (congrArg (comp original.reversed.roof.val.left) same))).trans
          ((ProductBaseChange.pair_fst _ _).symm.trans
            (congrArg (fun g => g ≫ ProductBaseChange.fst arrow.target arrow.source) (liftValue_left base move lower commutes)).symm)
    · have same : other.square.source = lower.source := congrArg (fun a => a.source) over
      exact ((D.assoc other.middle (square base).left (ProductBaseChange.snd arrow.target arrow.source)).trans
        (other.right.trans (congrArg (comp original.reversed.roof.val.right) same))).trans
          ((ProductBaseChange.pair_snd _ _).symm.trans
            (congrArg (fun g => g ≫ ProductBaseChange.snd arrow.target arrow.source) (liftValue_left base move lower commutes)).symm)
  · exact (congrArg (fun step => step.middle) factors).trans (liftValue_right base move lower commutes).symm

end Cartesian

end BaseChange
end SyntacticCwF.HoTTComprehension.Judgmental.FunctionalReversals
