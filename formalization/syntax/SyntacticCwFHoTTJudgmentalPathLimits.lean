import SyntacticCwFHoTTJudgmentalPathObjects
import SyntacticCwFHoTTJudgmentalPiLifting

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

variable {A B C : TelescopeContext}

namespace PullbackImage

/-- Move the quotient universal property along the strict written
    comparison preserving both original pullback legs. -/
def compare {f : Hom A C} {g : Hom B C}
    {first : Pullback (D := contexts) f g} (image : PullbackImage first)
    (next : Pullback (D := contexts) f g) : PullbackImage next := by
  let iso := comparePullbacks first next
  let forward := classOf iso.forward
  let backward := classOf iso.inverse.inv
  have leftRead : comp forward (classOf next.left) = classOf first.left := congrArg classOf iso.readsLeft
  have rightRead : comp forward (classOf next.right) = classOf first.right := congrArg classOf iso.readsRight
  have rightInverse : comp backward forward = category.id next.apex := congrArg classOf iso.inverse.inv_forward
  have leftBack : comp backward (classOf first.left) = classOf next.left :=
    (congrArg (comp backward) leftRead).symm.trans
      ((category.assoc backward forward (classOf next.left)).symm.trans
        ((congrArg (fun a => comp a (classOf next.left)) rightInverse).trans (category.id_then (classOf next.left))))
  have rightBack : comp backward (classOf first.right) = classOf next.right :=
    (congrArg (comp backward) rightRead).symm.trans
      ((category.assoc backward forward (classOf next.right)).symm.trans
        ((congrArg (fun a => comp a (classOf next.right)) rightInverse).trans (category.id_then (classOf next.right))))
  refine ⟨fun a b same => comp (image.lift a b same) forward, ?_, ?_, ?_⟩
  · intro X a b same
    exact (category.assoc _ _ _).trans ((congrArg (comp (image.lift a b same)) leftRead).trans (image.lift_left a b same))
  · intro X a b same
    exact (category.assoc _ _ _).trans ((congrArg (comp (image.lift a b same)) rightRead).trans (image.lift_right a b same))
  · intro X a b same candidate firstRead nextRead
    have inverseLift := image.unique a b same (comp candidate backward)
      ((category.assoc _ _ _).trans ((congrArg (comp candidate) leftBack).trans firstRead))
      ((category.assoc _ _ _).trans ((congrArg (comp candidate) rightBack).trans nextRead))
    exact (category.then_id candidate).symm.trans
      ((congrArg (comp candidate) rightInverse).symm.trans
        ((category.assoc _ _ _).symm.trans (congrArg (fun u => comp u forward) inverseLift)))

theorem ext {f : Hom A C} {g : Hom B C} {p : Pullback (D := contexts) f g} (image : PullbackImage p)
    {Z : TelescopeContext} {first next : Arrow Z p.apex}
    (left : comp first (classOf p.left) = comp next (classOf p.left))
    (right : comp first (classOf p.right) = comp next (classOf p.right)) : first = next := by
  let a := comp next (classOf p.left)
  let b := comp next (classOf p.right)
  have same : comp a (classOf f) = comp b (classOf g) :=
    (category.assoc next (classOf p.left) (classOf f)).trans
      ((congrArg (comp next) (congrArg classOf p.square)).trans
        (category.assoc next (classOf p.right) (classOf g)).symm)
  exact (image.unique a b same first left right).trans (image.unique a b same next rfl rfl).symm

end PullbackImage

/-- The actual interleaved pair of endpoint tuples is a product in the
    judgmental context category, with its two original projections. -/
noncomputable def actualEndpointLimit (X : TelescopeContext) : EndpointLimit X := by
  let tower := declarations X.written X.formed
  let raw := PathJointDisplay.endpointPair tower
  let image := (telescopePullbackImage tower.projection tower).compare raw
  have same {Z : TelescopeContext} (a b : Arrow Z X) :
      comp a (classOf tower.projection) = comp b (classOf tower.projection) :=
    (forget_unique (comp a (classOf tower.projection))).trans (forget_unique (comp b (classOf tower.projection))).symm
  exact ⟨fun a b => image.lift a b (same a b),
    fun a b => image.lift_left a b (same a b), fun a b => image.lift_right a b (same a b), image.ext⟩

/-- Quotient pullback along an iso-presented display. Reindex the
    original telescope by a written representative of the given
    quotient map, while using the display inverse on the other leg. -/
noncomputable def chosenDisplayedPullback : ChooseDisplayedPullbacks := by
  intro Z U T u p d
  let raw := representative u
  let pb := d.telescope.reindex raw
  let image := telescopePullbackImage raw d.telescope
  let left := classOf pb.pullback.left
  let qRight := classOf pb.pullback.right
  let right := comp qRight d.inverse.inv
  let projection := classOf d.telescope.projection
  have rightRead : comp right p = comp qRight projection :=
    (congrArg (comp right) d.over).symm.trans
      ((category.assoc qRight d.inverse.inv (comp d.order projection)).trans
        ((congrArg (comp qRight) (category.assoc d.inverse.inv d.order projection).symm).trans
          ((congrArg (fun a => comp qRight (comp a projection)) d.inverse.inv_forward).trans
            (congrArg (comp qRight) (category.id_then projection)))))
  have rightToOrder : comp right d.order = qRight :=
    (category.assoc qRight d.inverse.inv d.order).trans
      ((congrArg (comp qRight) d.inverse.inv_forward).trans (category.then_id qRight))
  have rawSquare {W : TelescopeContext} (p₀ : Arrow W Z) (p₁ : Arrow W U)
      (commutes : comp p₀ u = comp p₁ p) :
      comp p₀ (classOf raw) = comp (comp p₁ d.order) (classOf d.telescope.projection) :=
    (congrArg (comp p₀) (classOf_representative u)).trans
      (commutes.trans ((congrArg (comp p₁) d.over).symm.trans (category.assoc _ _ _).symm))
  let selected : Pullback (D := category) u p :=
    { apex := pb.pullback.apex
      left := left
      right := right
      square := (congrArg (comp left) (classOf_representative u)).symm.trans
        ((congrArg classOf pb.pullback.square).trans rightRead.symm)
      lift a b same := image.lift a (comp b d.order) (rawSquare a b same)
      lift_left a b same := image.lift_left a (comp b d.order) (rawSquare a b same)
      lift_right a b same :=
        (category.assoc _ _ _).symm.trans
          ((congrArg (fun a => comp a d.inverse.inv) (image.lift_right a (comp b d.order) (rawSquare a b same))).trans
            ((category.assoc _ _ _).trans ((congrArg (comp b) d.inverse.forward_inv).trans (category.then_id b))))
      unique a b same found alongLeft alongRight :=
        image.unique a (comp b d.order) (rawSquare a b same) found alongLeft
          ((congrArg (comp found) rightToOrder).symm.trans
            ((category.assoc _ _ _).symm.trans (congrArg (fun a => comp a d.order) alongRight))) }
  have reads : comp (category.id pb.pullback.apex) (classOf pb.telescope.projection) = selected.left :=
    (category.id_then (classOf pb.telescope.projection)).trans (congrArg classOf pb.projection_eq)
  exact ⟨selected, ⟨pb.pullback.apex, pb.telescope, category.id _,
    ⟨category.id _, category.id_then _, category.id_then _⟩, reads⟩⟩

private theorem lifts_postIso {i : Arrow A B} {v : Arrow B C}
    (lifts : LiftsWrittenDisplays i) (iso : Inverse (E := category) v) :
    LiftsWrittenDisplays (comp i v) := by
  intro G R upper lower fits
  obtain ⟨whole, left, right⟩ := lifts R upper (comp v lower) ((category.assoc _ _ _).symm.trans fits)
  refine ⟨comp iso.inv whole, ?_, ?_⟩
  · exact (category.assoc i v (comp iso.inv whole)).trans
      ((congrArg (comp i) (category.assoc v iso.inv whole).symm).trans
        ((congrArg (fun arrow => comp i (comp arrow whole)) iso.forward_inv).trans
          ((congrArg (comp i) (category.id_then whole)).trans left)))
  · exact (category.assoc _ _ _).trans ((congrArg (comp iso.inv) right).trans
      ((category.assoc _ _ _).symm.trans
        ((congrArg (fun arrow => comp arrow lower) iso.inv_forward).trans (category.id_then lower))))

/-- The selected quotient pullback preserves the actual left lifting
    tests. Π lifting is checked on the written representative and all
    of its reindexed declarations, then transported by the chart inverse. -/
theorem chosenDisplayedPullback_lifts {u : Arrow A C} {p : Arrow B C}
    (display : PresentedDisplay p) (good : LiftsWrittenDisplays u) :
    LiftsWrittenDisplays (chosenDisplayedPullback u display).square.right := by
  let raw := representative u
  have prior : LiftsDisplays (classOf raw) := (classOf_representative u).symm ▸ good
  have lifted : LiftsWrittenDisplays (classOf (display.telescope.reindex raw).pullback.right) :=
    telescope_lifting_stable raw prior display.telescope
  change LiftsWrittenDisplays (comp (classOf (display.telescope.reindex raw).pullback.right) display.inverse.inv)
  exact lifts_postIso lifted ⟨display.order, display.inverse.inv_forward, display.inverse.forward_inv⟩

theorem actualReflexivityPullbackLifting : ReflexivityPullbackLifting chosenDisplayedPullback :=
  fun X _ _ display => chosenDisplayedPullback_lifts display (reflexivity_liftsWritten (contextInduction X).eliminate)

/-- The written finite path telescope supplies a complete path calculus
    on the checked judgmental quotient, including concatenation. -/
noncomputable def actualContextualPathObjects : PathObjects category :=
  contextualPathObjects actualEndpointLimit chosenDisplayedPullback actualReflexivityPullbackLifting

end SyntacticCwF.HoTTComprehension.Judgmental
