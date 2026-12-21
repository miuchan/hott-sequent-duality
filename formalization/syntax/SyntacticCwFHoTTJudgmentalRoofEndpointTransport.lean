import SyntacticCwFHammockRoofEndpointComma
import SyntacticCwFHoTTJudgmentalRefinedRoofLifts
import SyntacticCwFHoTTJudgmentalFibrantSliceFunctionalPullbacks

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.RoofEndpointTransport

open SyntacticCwF.Hammock.RoofEndpointComma
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

variable {B : TelescopeContext} {X A D : Object B}
local infixr:70 " ≫ " => Arrow.thenMap

private theorem through {A C D E : Object B} (a : Arrow A C) {b : Arrow C D} {c : Arrow D E}
    {d : Arrow C E} (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  ((category B).assoc _ _ _).trans (congrArg (a ≫ ·) reads)

private theorem fromPrefix {A C D E : Object B} {a : Arrow A C} {b : Arrow C D} (c : Arrow D E)
    {d : Arrow A D} (reads : a ≫ b = d) : a ≫ b ≫ c = d ≫ c :=
  ((category B).assoc _ _ _).symm.trans (congrArg (· ≫ c) reads)

private theorem detect {A C D E : Object B} {a : Arrow A E} {b : Arrow C E}
    (p : Pullback (D := category B) a b) {first next : Arrow D p.apex}
    (left : first ≫ p.left = next ≫ p.left) (right : first ≫ p.right = next ≫ p.right) : first = next := by
  have fits : (next ≫ p.left) ≫ a = (next ≫ p.right) ≫ b :=
    (through next p.square).trans ((category B).assoc _ _ _).symm
  exact (p.unique _ _ fits first left right).trans (p.unique _ _ fits next rfl rfl).symm

variable {d : Arrow A D} (display : Display d)

/-- At every actual weak boundary roof, pull the displayed endpoint
    comparison back along its original right leg. -/
noncomputable def chosen (boundary : WeakRoof X D) : Pullback (D := category B) boundary.right d :=
  pullback _ _ display

theorem chosenDisplayed (boundary : WeakRoof X D) : Display (chosen display boundary).left :=
  pullback_left_display _ _ display

variable (boundary : WeakRoof X D)

private abbrev Comma := Hammock.RoofEndpointComma.category (C := category B) Weak d boundary
private noncomputable abbrev Sections := RefinedRoofLifts.WeakSections (chosen display boundary).left

private theorem leftWeak (data : LiftObject (chosen display boundary)) :
    Weak (data.whole ≫ (chosen display boundary).left) :=
  (weak_two_of_three (data.whole ≫ (chosen display boundary).left).value boundary.left.value).2.2
    boundary.cover data.covered

/-- Reclassify the composite denominator in the weak over-comma
    using two-out-of-three. The actual whole lift is unchanged. -/
noncomputable def liftsToSections : Functor (lifts (chosen display boundary)) (Sections display boundary) where
  obj data := ⟨⟨data.apex, data.whole ≫ (chosen display boundary).left, data.whole, leftWeak display boundary data⟩, rfl⟩
  map f := ⟨f.value, fromPrefix (chosen display boundary).left f.reads, f.reads⟩
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def sectionsToLifts : Functor (Sections display boundary) (lifts (chosen display boundary)) where
  obj roof := by
    have reads : (roof.val.right ≫ (chosen display boundary).left) ≫ boundary.left =
        roof.val.left ≫ boundary.left := congrArg (· ≫ boundary.left) roof.property
    exact ⟨roof.val.apex, roof.val.right, by
      change Weak ((roof.val.right ≫ (chosen display boundary).left) ≫ boundary.left)
      rw [reads]
      exact (weak_two_of_three _ _).1 roof.val.cover boundary.cover⟩
  map f := ⟨f.value, f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem liftsSections_inverse :
    (liftsToSections display boundary).comp (sectionsToLifts display boundary) =
      Nerve.identity (lifts (chosen display boundary)) := rfl

private theorem sectionObjectExt {p : Arrow A X} {first next : (RefinedRoofLifts.WeakSections p).Obj}
    (apex : first.val.apex = next.val.apex) (right : HEq first.val.right next.val.right) : first = next := by
  obtain ⟨⟨_, l, f, _⟩, lead⟩ := first
  obtain ⟨⟨_, r, g, _⟩, trail⟩ := next
  change HEq f g at right
  cases apex
  cases eq_of_heq right
  change f ≫ p = l at lead
  change f ≫ p = r at trail
  have same := lead.symm.trans trail
  cases same
  rfl

private theorem sectionMoveHEq {Z E : Object B} {p : Arrow E Z}
    {first next first' next' : (RefinedRoofLifts.WeakSections p).Obj}
    {a : (RefinedRoofLifts.WeakSections p).Hom first next}
    {b : (RefinedRoofLifts.WeakSections p).Hom first' next'}
    (source : first = first') (target : next = next') (value : HEq a.value b.value) : HEq a b := by
  cases source
  cases target
  exact heq_of_eq (Cocycle.Refinement.ext (D := category B) Weak (eq_of_heq value))

private theorem sectionsLifts_inverse :
    (sectionsToLifts display boundary).comp (liftsToSections display boundary) =
      Nerve.identity (Sections display boundary) :=
  Functor.ext_pointwise (fun _ => sectionObjectExt rfl HEq.rfl)
    (fun {_ _} _ => sectionMoveHEq (sectionObjectExt rfl HEq.rfl) (sectionObjectExt rfl HEq.rfl) HEq.rfl)

/-- An actual weak-boundary over-comma is the category of named weak
    section roofs over the apex, with original entire right leg. -/
noncomputable def readBoundary : Functor (Comma (d := d) boundary) (Sections display boundary) :=
  (read (chosen display boundary)).comp (liftsToSections display boundary)

noncomputable def restoreBoundary : Functor (Sections display boundary) (Comma (d := d) boundary) :=
  (sectionsToLifts display boundary).comp (assemble (chosen display boundary))

theorem read_restore :
    (readBoundary display boundary).comp (restoreBoundary display boundary) =
      Nerve.identity (Comma (d := d) boundary) := by
  change (read (chosen display boundary)).comp
    (((liftsToSections display boundary).comp (sectionsToLifts display boundary)).comp
      (assemble (chosen display boundary))) = _
  rw [liftsSections_inverse]
  exact read_assemble_inverse (chosen display boundary)

theorem restore_read :
    (restoreBoundary display boundary).comp (readBoundary display boundary) =
      Nerve.identity (Sections display boundary) := by
  change (sectionsToLifts display boundary).comp (((assemble (chosen display boundary)).comp
    (read (chosen display boundary))).comp (liftsToSections display boundary)) = _
  exact (congrArg (fun G => (sectionsToLifts display boundary).comp (G.comp (liftsToSections display boundary)))
    (assemble_read_inverse (chosen display boundary))).trans (sectionsLifts_inverse display boundary)

noncomputable def realizedRead :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (readBoundary display boundary))) :=
  nativeRealization.strictInverse _ (Simplicial.nerveMap (restoreBoundary display boundary))
    (congrArg Simplicial.nerveMap (read_restore display boundary))
    (congrArg Simplicial.nerveMap (restore_read display boundary))

section Change

variable {first next : WeakRoof X D} (move : (weakRoofs X D).Hom first next)

private theorem mapsFits :
    ((chosen display first).left ≫ move.value) ≫ next.right = (chosen display first).right ≫ d :=
  (through (chosen display first).left move.right).trans (chosen display first).square

/-- The actual induced map of chosen endpoint pullbacks at a
    strict refinement. Both input roof coordinates survive exactly. -/
noncomputable def wholeMove : Arrow (chosen display first).apex (chosen display next).apex :=
  (chosen display next).lift ((chosen display first).left ≫ move.value) (chosen display first).right
    (mapsFits display move)

theorem wholeMove_left : wholeMove display move ≫ (chosen display next).left = (chosen display first).left ≫ move.value :=
  (chosen display next).lift_left _ _ _

theorem wholeMove_right : wholeMove display move ≫ (chosen display next).right = (chosen display first).right :=
  (chosen display next).lift_right _ _ _

/-- The induced whole path map has the original base-change universal
    property, without replacing either chosen endpoint pullback. -/
noncomputable def wholeChange :
    Pullback (D := category B) move.value (chosen display next).left where
  apex := (chosen display first).apex
  left := (chosen display first).left
  right := wholeMove display move
  square := (wholeMove_left display move).symm
  lift a b agrees := (chosen display first).lift a (b ≫ (chosen display next).right)
    ((congrArg (a ≫ ·) move.right).symm.trans
      ((fromPrefix next.right agrees).trans ((through b (chosen display next).square).trans ((category B).assoc _ _ _).symm)))
  lift_left _ _ _ := (chosen display first).lift_left _ _ _
  lift_right a b agrees := by
    let joined := (chosen display first).lift a (b ≫ (chosen display next).right)
      ((congrArg (a ≫ ·) move.right).symm.trans
        ((fromPrefix next.right agrees).trans ((through b (chosen display next).square).trans ((category B).assoc _ _ _).symm)))
    have fits : a ≫ first.right = (b ≫ (chosen display next).right) ≫ d :=
      (congrArg (a ≫ ·) move.right).symm.trans
        ((fromPrefix next.right agrees).trans ((through b (chosen display next).square).trans ((category B).assoc _ _ _).symm))
    apply detect (chosen display next)
    · exact (through joined (wholeMove_left display move)).trans
        ((fromPrefix move.value ((chosen display first).lift_left a _ fits)).trans agrees)
    · exact (through joined (wholeMove_right display move)).trans ((chosen display first).lift_right a _ fits)
  unique a b agrees other atLeft atRight := by
    apply (chosen display first).unique _ _ _ other atLeft
    exact ((through other (wholeMove_right display move)).symm.trans
      (congrArg (· ≫ (chosen display next).right) atRight))

private theorem namedMove (point : (Comma (d := d) first).Obj) :
    (readObject (chosen display first) point).whole ≫ wholeMove display move =
      (readObject (chosen display next) ((changeBoundary (C := category B) Weak d move).obj point)).whole := by
  apply detect (chosen display next)
  · exact (through (readObject (chosen display first) point).whole (wholeMove_left display move)).trans
      ((fromPrefix move.value (name_left (chosen display first) point)).trans
        (name_left (chosen display next) ((changeBoundary (C := category B) Weak d move).obj point)).symm)
  · exact (through (readObject (chosen display first) point).whole (wholeMove_right display move)).trans
      ((name_right (chosen display first) point).trans
        (name_right (chosen display next) ((changeBoundary (C := category B) Weak d move).obj point)).symm)

/-- The actual transport functor between over-commas is literally
    pushforward along the induced change of the named whole lift. -/
theorem change_commutes :
    (changeBoundary (C := category B) Weak d move).comp (readBoundary display next) =
      (readBoundary display first).comp (RefinedRoofLifts.push (wholeChange display move) (refinement_weak move)) := by
  have objects (point : (Comma (d := d) first).Obj) :
      ((changeBoundary (C := category B) Weak d move).comp (readBoundary display next)).obj point =
        ((readBoundary display first).comp (RefinedRoofLifts.push (wholeChange display move) (refinement_weak move))).obj point :=
    sectionObjectExt rfl (heq_of_eq (namedMove display move point).symm)
  exact Functor.ext_pointwise objects
    (fun {first next} _ => sectionMoveHEq (objects first) (objects next) HEq.rfl)

/-- The genuine Quillen-B fibrewise condition for roof postcomposition:
    every strict weak-roof refinement induces an invertible map of
    realized over-comma nerves. The factorization is into the actual
    pullback display and retains both original roof projections. -/
noncomputable def realizedChangeInverse :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (changeBoundary (C := category B) Weak d move))) := by
  let r := nativeRealization.nerveFunctor
  let top := changeBoundary (C := category B) Weak d move
  let lower := RefinedRoofLifts.push (wholeChange display move) (refinement_weak move)
  let firstRead := readBoundary display first
  let nextRead := readBoundary display next
  have square :=
    (r.map_comp top nextRead).symm.trans
      ((congrArg r.map (change_commutes display move)).trans (r.map_comp firstRead lower))
  exact InvertibleSquare.top square (realizedRead display first) (realizedRead display next)
    (RefinedRoofLifts.realizedPushInverse (wholeChange display move) (refinement_weak move) (chosenDisplayed display next))

end Change

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.RoofEndpointTransport
