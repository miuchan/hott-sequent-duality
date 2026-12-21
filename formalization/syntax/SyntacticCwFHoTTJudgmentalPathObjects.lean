import SyntacticCwFHoTTJudgmentalLifting
import SyntacticCwFHoTTPathJointDisplay

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

variable {X Y Z : TelescopeContext}

/-- The entire written path diagram has a strict image in the
    judgmental category, including the two reflexivity equations. -/
def mapContextPath (P : ContextPath HoTTComprehension.contexts X) : ContextPath category X where
  total := P.total
  source := classOf P.source
  target := classOf P.target
  refl := classOf P.refl
  refl_source := congrArg classOf P.refl_source
  refl_target := congrArg classOf P.refl_target

/-- Display projections in the quotient with a chosen raw finite
    telescope presentation. The comparison and its inverse are actual
    arrows of the judgmental category. -/
structure PresentedDisplay (arrow : Arrow X Y) where
  ordered : TelescopeContext
  telescope : Telescope comprehension Y ordered
  order : Arrow X ordered
  inverse : Inverse (E := category) order
  over : comp order (classOf telescope.projection) = arrow

def PresentedDisplay.ofWritten {p : Hom X Y} (displayed : PathSourceDisplay.Presentation p) :
    PresentedDisplay (classOf p) where
  ordered := displayed.ordered
  telescope := displayed.telescope
  order := classOf displayed.order
  inverse := ⟨classOf displayed.inverse.inv, congrArg classOf displayed.inverse.forward_inv,
    congrArg classOf displayed.inverse.inv_forward⟩
  over := congrArg classOf displayed.over

/-- The left lifting property is initially tested against the
    single-declaration written display projections. -/
def LiftsWrittenDisplays (i : Arrow X Y) : Prop :=
  ∀ {G : TelescopeContext} (A : TypeAt G), LeftLifts i (classOf (project A))

theorem LiftsWrittenDisplays.telescope {i : Arrow X Y} (good : LiftsWrittenDisplays i)
    {B : TelescopeContext} :
    ∀ {E : TelescopeContext} (tower : Telescope comprehension B E), LeftLifts i (classOf tower.projection)
  | _, .empty => LeftLifts.identity i
  | _, .snoc prior A => (good A).compose (telescope good prior)

/-- Passing to an isomorphic display does not change the test. -/
theorem LiftsWrittenDisplays.presented {i : Arrow X Y} (good : LiftsWrittenDisplays i)
    {E B : TelescopeContext} {p : Arrow E B} (d : PresentedDisplay p) : LeftLifts i p := by
  intro upper lower square
  let q := classOf d.telescope.projection
  have changed : comp i lower = comp (comp upper d.order) q :=
    square.trans ((congrArg (comp upper) d.over).symm.trans (category.assoc _ _ _).symm)
  obtain ⟨whole, first, next⟩ := good.telescope d.telescope (comp upper d.order) lower changed
  have inverseReads : comp d.inverse.inv p = q :=
    (congrArg (comp d.inverse.inv) d.over).symm.trans
      ((category.assoc _ _ _).symm.trans
        ((congrArg (fun a => comp a q) d.inverse.inv_forward).trans (category.id_then q)))
  exact ⟨comp whole d.inverse.inv, (category.assoc _ _ _).symm.trans
      ((congrArg (fun a => comp a d.inverse.inv) first).trans
        ((category.assoc _ _ _).trans
          ((congrArg (comp upper) d.inverse.forward_inv).trans (category.then_id _)))),
    (category.assoc _ _ _).trans ((congrArg (comp whole) inverseReads).trans next)⟩

theorem reflexivity_liftsWritten {P : ContextPath HoTTComprehension.contexts X} (elimination : PathElimination P) :
    LiftsWrittenDisplays (mapContextPath P).refl :=
  reflexivity_liftsDisplay elimination

/-- The original typed empty context is also terminal in the quotient. -/
theorem forget_unique (f : Arrow X emptyContext) :
    f = classOf (forgetAll X) :=
  Quotient.inductionOn f fun arrow => congrArg classOf (HoTTComprehension.forget_unique arrow)

/-- The quotient pullback structure on the actual written interleaved
    endpoint context. No choice of a different endpoint object occurs. -/
structure EndpointLimit (X : TelescopeContext) where
  lift : ∀ {Z : TelescopeContext} (_a _b : Arrow Z X), Arrow Z
    (PathJointDisplay.endpointFrame (declarations X.written X.formed)).total
  lift_left : ∀ {Z : TelescopeContext} (a b : Arrow Z X),
    comp (lift a b) (classOf (PathJointDisplay.endpointFrame (declarations X.written X.formed)).source) = a
  lift_right : ∀ {Z : TelescopeContext} (a b : Arrow Z X),
    comp (lift a b) (classOf (PathJointDisplay.endpointFrame (declarations X.written X.formed)).target) = b
  ext : ∀ {Z : TelescopeContext} {a b : Arrow Z (PathJointDisplay.endpointFrame (declarations X.written X.formed)).total},
    comp a (classOf (PathJointDisplay.endpointFrame (declarations X.written X.formed)).source) =
      comp b (classOf (PathJointDisplay.endpointFrame (declarations X.written X.formed)).source) →
    comp a (classOf (PathJointDisplay.endpointFrame (declarations X.written X.formed)).target) =
      comp b (classOf (PathJointDisplay.endpointFrame (declarations X.written X.formed)).target) → a = b

namespace EndpointLimit

variable {X : TelescopeContext} (endpoints : EndpointLimit X)

abbrev square : ContextSquare category X where
  total := (PathJointDisplay.endpointFrame (declarations X.written X.formed)).total
  first := classOf (PathJointDisplay.endpointFrame (declarations X.written X.formed)).source
  second := classOf (PathJointDisplay.endpointFrame (declarations X.written X.formed)).target
  pair := endpoints.lift
  pair_first := endpoints.lift_left
  pair_second := endpoints.lift_right
  ext := endpoints.ext

end EndpointLimit

private abbrev declarationsOf (X : TelescopeContext) := declarations X.written X.formed

abbrev contextualPath (X : TelescopeContext) : ContextPath category X :=
  mapContextPath (contextInduction X).path

def joint (X : TelescopeContext) : Arrow (contextualPath X).total
    (PathJointDisplay.endpointFrame (declarationsOf X)).total :=
  classOf (PathJointDisplay.readsBoth (declarationsOf X))

def sourceDisplay (X : TelescopeContext) : PresentedDisplay (contextualPath X).source :=
  PresentedDisplay.ofWritten (PathSourceDisplay.contextSource X)

def jointDisplay (X : TelescopeContext) : PresentedDisplay (joint X) :=
  PresentedDisplay.ofWritten (PathJointDisplay.jointDisplay emptyContext (declarationsOf X))

theorem joint_first (X : TelescopeContext) (endpoints : EndpointLimit X) :
    comp (joint X) endpoints.square.first = (contextualPath X).source :=
  congrArg classOf (PathJointDisplay.readsBoth_left (declarationsOf X))

theorem joint_second (X : TelescopeContext) (endpoints : EndpointLimit X) :
    comp (joint X) endpoints.square.second = (contextualPath X).target :=
  congrArg classOf (PathJointDisplay.readsBoth_right (declarationsOf X))

variable (limits : ∀ X : TelescopeContext, EndpointLimit X)
include limits

/-- Extend a path on the upper leg of a quotient square, with its
    two endpoints prescribed independently by the lower leg. -/
theorem extendContextPath {K L T : TelescopeContext} (i : Arrow K L) (good : LiftsWrittenDisplays i)
    (left right : Arrow L T) (h : Arrow K (contextualPath T).total)
    (atLeft : comp h (contextualPath T).source = comp i left)
    (atRight : comp h (contextualPath T).target = comp i right) :
    ∃ whole : Arrow L (contextualPath T).total,
      comp i whole = h ∧ comp whole (contextualPath T).source = left ∧ comp whole (contextualPath T).target = right := by
  let E := (limits T).square
  let lower := E.pair left right
  have fits : comp i lower = comp h (joint T) := by
    apply E.ext
    · exact (category.assoc _ _ _).trans ((congrArg (comp i) (E.pair_first _ _)).trans
        (atLeft.symm.trans (((category.assoc _ _ _).trans (congrArg (comp h) (joint_first T (limits T)))).symm)))
    · exact (category.assoc _ _ _).trans ((congrArg (comp i) (E.pair_second _ _)).trans
        (atRight.symm.trans (((category.assoc _ _ _).trans (congrArg (comp h) (joint_second T (limits T)))).symm)))
  obtain ⟨whole, fills, reads⟩ := good.presented (jointDisplay T) h lower fits
  exact ⟨whole, fills,
    (congrArg (comp whole) (joint_first T (limits T))).symm.trans
      ((category.assoc _ _ _).symm.trans ((congrArg (fun g => comp g E.first) reads).trans (E.pair_first _ _))),
    (congrArg (comp whole) (joint_second T (limits T))).symm.trans
      ((category.assoc _ _ _).symm.trans ((congrArg (fun g => comp g E.second) reads).trans (E.pair_second _ _)))⟩

omit limits in
private theorem contextualReflexivity (X : TelescopeContext) : LiftsWrittenDisplays (contextualPath X).refl :=
  reflexivity_liftsWritten (contextInduction X).eliminate

theorem reverseContextPath {f g : Arrow X Y} (same : (contextualPath Y).Rel f g) :
    (contextualPath Y).Rel g f := by
  let p := contextualPath Y
  obtain ⟨given, left, right⟩ := same
  obtain ⟨turn, _, readsLeft, readsRight⟩ := extendContextPath limits _ (contextualReflexivity Y)
    p.target p.source p.refl (p.refl_source.trans p.refl_target.symm) (p.refl_target.trans p.refl_source.symm)
  exact ⟨comp given turn, (category.assoc _ _ _).trans ((congrArg (comp given) readsLeft).trans right),
    (category.assoc _ _ _).trans ((congrArg (comp given) readsRight).trans left)⟩

theorem mapContextHomotopy {f g : Arrow X Y} (v : Arrow Y Z) (same : (contextualPath Y).Rel f g) :
    (contextualPath Z).Rel (comp f v) (comp g v) := by
  let p := contextualPath Y
  let q := contextualPath Z
  obtain ⟨given, left, right⟩ := same
  obtain ⟨graph, lower, upper⟩ := q.reflexive v
  have source : comp p.refl (comp p.source v) = v :=
    (category.assoc p.refl p.source v).symm.trans ((congrArg (fun g => comp g v) p.refl_source).trans (category.id_then v))
  have target : comp p.refl (comp p.target v) = v :=
    (category.assoc p.refl p.target v).symm.trans ((congrArg (fun g => comp g v) p.refl_target).trans (category.id_then v))
  obtain ⟨whole, _, atFirst, atNext⟩ := extendContextPath limits _ (contextualReflexivity Y)
    (comp p.source v) (comp p.target v) graph (lower.trans source.symm) (upper.trans target.symm)
  exact ⟨comp given whole,
    (category.assoc _ _ _).trans ((congrArg (comp given) atFirst).trans
      ((category.assoc _ _ _).symm.trans (congrArg (fun g => comp g v) left))),
    (category.assoc _ _ _).trans ((congrArg (comp given) atNext).trans
      ((category.assoc _ _ _).symm.trans (congrArg (fun g => comp g v) right)))⟩

theorem contractContextPath (X : TelescopeContext) :
    (contextualPath (contextualPath X).total).Rel
      (comp (contextualPath X).source (contextualPath X).refl) (category.id (contextualPath X).total) := by
  let p := contextualPath X
  obtain ⟨graph, lower, upper⟩ := (contextualPath p.total).reflexive p.refl
  have source : comp p.refl (comp p.source p.refl) = p.refl :=
    (category.assoc p.refl p.source p.refl).symm.trans ((congrArg (fun g => comp g p.refl) p.refl_source).trans (category.id_then p.refl))
  obtain ⟨whole, _, first, next⟩ := extendContextPath limits _ (contextualReflexivity X)
    (comp p.source p.refl) (category.id p.total) graph (lower.trans source.symm) (upper.trans (category.then_id _).symm)
  exact ⟨whole, first, next⟩

section Concatenation

/-- A pullback along a presented display, with a presentation of the
    actual pulled projection. -/
structure DisplayedPullback {Z U T : TelescopeContext} (f : Arrow Z T) (p : Arrow U T) where
  square : Pullback (D := category) f p
  display : PresentedDisplay square.left

abbrev ChooseDisplayedPullbacks :=
  ∀ {Z U T : TelescopeContext} (f : Arrow Z T) {p : Arrow U T}, PresentedDisplay p → DisplayedPullback f p

/-- Only stability of the actual contextual reflexivity test along
    those displayed pullbacks is needed for concatenation. -/
def ReflexivityPullbackLifting (choose : ChooseDisplayedPullbacks) : Prop :=
  ∀ (X : TelescopeContext) {Y : TelescopeContext} {p : Arrow Y (contextualPath X).total}
    (display : PresentedDisplay p),
    LiftsWrittenDisplays (choose (contextualPath X).refl display).square.right

variable (choose : ChooseDisplayedPullbacks) (stable : ReflexivityPullbackLifting choose)
include choose stable

/-- Use the actual pullback of ordered composable paths. Pulling the
    reflexivity lift back to the second path preserves that second
    path while filling the prescribed outer endpoints. -/
theorem concatenateContextPath {f g h : Arrow X Y}
    (first : (contextualPath Y).Rel f g) (next : (contextualPath Y).Rel g h) :
    (contextualPath Y).Rel f h := by
  let p := contextualPath Y
  let composable := choose p.target (sourceDisplay Y)
  let both := composable.square
  let reflexive := (choose p.refl composable.display).square
  let old := reflexive.right
  let left := both.left
  let right := both.right
  have shares : comp left p.target = comp right p.source := both.square
  have upper : comp old left = comp reflexive.left p.refl := reflexive.square.symm
  have sourceAt : comp old (comp left p.source) = reflexive.left :=
    (category.assoc old left p.source).symm.trans
      ((congrArg (fun arrow => comp arrow p.source) upper).trans
        ((category.assoc _ _ _).trans ((congrArg (comp reflexive.left) p.refl_source).trans (category.then_id _))))
  have targetAt : comp old (comp left p.target) = reflexive.left :=
    (category.assoc old left p.target).symm.trans
      ((congrArg (fun arrow => comp arrow p.target) upper).trans
        ((category.assoc _ _ _).trans ((congrArg (comp reflexive.left) p.refl_target).trans (category.then_id _))))
  have firstEndpoint : comp (comp old right) p.source = comp old (comp left p.source) :=
    (category.assoc old right p.source).trans
      ((congrArg (comp old) shares.symm).trans (targetAt.trans sourceAt.symm))
  obtain ⟨merged, _, atLeft, atRight⟩ := extendContextPath limits old (stable Y composable.display)
    (comp left p.source) (comp right p.target) (comp old right) firstEndpoint (category.assoc old right p.target)
  obtain ⟨firstPath, firstRead, between⟩ := first
  obtain ⟨nextPath, between', nextRead⟩ := next
  let actual := both.lift firstPath nextPath (between.trans between'.symm)
  exact ⟨comp actual merged,
    (category.assoc actual merged p.source).trans ((congrArg (comp actual) atLeft).trans
      ((category.assoc actual left p.source).symm.trans
        ((congrArg (fun arrow => comp arrow p.source) (both.lift_left _ _ _)).trans firstRead))),
    (category.assoc actual merged p.target).trans ((congrArg (comp actual) atRight).trans
      ((category.assoc actual right p.target).symm.trans
        ((congrArg (fun arrow => comp arrow p.target) (both.lift_right _ _ _)).trans nextRead)))⟩

/-- The path calculus on the actual judgmental category. Beyond the
    concrete endpoint limits it uses only the displayed reflexivity
    pullback condition for path concatenation. -/
def contextualPathObjects : PathObjects category :=
  ⟨contextualPath, reverseContextPath limits, concatenateContextPath limits choose stable,
    mapContextHomotopy limits, contractContextPath limits⟩

end Concatenation
end SyntacticCwF.HoTTComprehension.Judgmental
