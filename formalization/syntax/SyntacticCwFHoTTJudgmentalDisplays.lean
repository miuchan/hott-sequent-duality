import SyntacticCwFHoTTJudgmentalLocalization

namespace SyntacticCwF.Telescope

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)

universe u v w t

variable {C : Comprehension.{u,v,w,t}} {X Y : C.contexts.Obj}

/-- Append the declarations of one telescope after another. -/
def append (first : Telescope C X Y) : {Z : C.contexts.Obj} → Telescope C Y Z → Telescope C X Z
  | _, .empty => first
  | _, .snoc previous A => .snoc (append first previous) A

theorem append_projection (first : Telescope C X Y) : ∀ {Z : C.contexts.Obj} (next : Telescope C Y Z),
    (first.append next).projection = C.contexts.thenDo next.projection first.projection
  | _, .empty => (C.contexts.id_then first.projection).symm
  | _, .snoc previous A =>
    (congrArg (C.contexts.thenDo (C.project A)) (append_projection first previous)).trans (C.contexts.assoc _ _ _).symm

end SyntacticCwF.Telescope

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

variable {X Y Z : TelescopeContext}

/-- The display class on the typed syntactic category is closed under
    arbitrary base change, with the reindexed written presentation. -/
noncomputable def PresentedDisplay.pullback {p : Arrow X Y} (display : PresentedDisplay p) (along : Arrow Z Y) :
    DisplayedPullback along p := chosenDisplayedPullback along display

/-- A terminal map is a display, using the original list of declarations. -/
def terminalDisplay (f : Arrow X emptyContext) : PresentedDisplay f :=
  let tower := declarations X.written X.formed
  let p := classOf tower.projection
  ⟨X, tower, category.id X, ⟨category.id X, category.id_then _, category.id_then _⟩,
    (category.id_then p).trans ((forget_unique p).trans (forget_unique f).symm)⟩

/-- Isomorphisms are presented by the empty telescope over the codomain. -/
def isoDisplay (f : Arrow X Y) (inverse : Inverse (E := category) f) : PresentedDisplay f :=
  ⟨Y, .empty, f, inverse, category.then_id f⟩

/-- Changes of the domain by a strict isomorphism preserve the same
    written display telescope over the codomain. -/
def PresentedDisplay.precomposeIso {p : Arrow Y Z} (display : PresentedDisplay p)
    {f : Arrow X Y} (inverse : Inverse (E := category) f) : PresentedDisplay (comp f p) :=
  ⟨display.ordered, display.telescope, comp f display.order, compositeInverse inverse display.inverse,
    (category.assoc f display.order (classOf display.telescope.projection)).trans (congrArg (comp f) display.over)⟩

/-- Pulling back an isomorphism gives an isomorphism on the parallel leg. -/
def inverseOfPullbackRight {u : Arrow Z Y} {f : Arrow X Y}
    (square : Pullback (D := category) u f) (inverse : Inverse (E := category) u) : Inverse (E := category) square.right := by
  have span : comp (comp f inverse.inv) u = comp (category.id X) f :=
    (category.assoc _ _ _).trans ((congrArg (comp f) inverse.inv_forward).trans
      ((category.then_id f).trans (category.id_then f).symm))
  let lift := square.lift (comp f inverse.inv) (category.id X) span
  have right := square.lift_right (comp f inverse.inv) (category.id X) span
  have left := square.lift_left (comp f inverse.inv) (category.id X) span
  have determines : comp square.right (comp f inverse.inv) = square.left :=
    (category.assoc _ _ _).symm.trans
      ((congrArg (fun arrow => comp arrow inverse.inv) square.square.symm).trans
        ((category.assoc _ _ _).trans ((congrArg (comp square.left) inverse.forward_inv).trans (category.then_id square.left))))
  have leftRead : comp (comp square.right lift) square.left = square.left :=
    (category.assoc _ _ _).trans ((congrArg (comp square.right) left).trans determines)
  have rightRead : comp (comp square.right lift) square.right = square.right :=
    (category.assoc _ _ _).trans ((congrArg (comp square.right) right).trans (category.then_id square.right))
  exact ⟨lift,
    (square.unique square.left square.right square.square (comp square.right lift) leftRead rightRead).trans
      (square.unique square.left square.right square.square (category.id square.apex) (category.id_then _) (category.id_then _)).symm,
    right⟩

/-- Compose two displayed maps by pulling back the first presentation along
    the second's chart, then appending the two actual telescopes. -/
noncomputable def PresentedDisplay.compose {f : Arrow X Y} {g : Arrow Y Z}
    (first : PresentedDisplay f) (next : PresentedDisplay g) : PresentedDisplay (comp f g) := by
  let changeBase := first.pullback next.inverse.inv
  let square := changeBase.square
  let before := changeBase.display
  let appended := next.telescope.append before.telescope
  let rightIso := inverseOfPullbackRight square ⟨next.order, next.inverse.inv_forward, next.inverse.forward_inv⟩
  let into := comp rightIso.inv before.order
  let priorProjection := classOf before.telescope.projection
  let laterProjection := classOf next.telescope.projection
  have projectionRead : classOf appended.projection = comp (classOf before.telescope.projection) (classOf next.telescope.projection) :=
    congrArg classOf (Telescope.append_projection next.telescope before.telescope)
  have nextRead : classOf next.telescope.projection = comp next.inverse.inv g :=
    ((congrArg (comp next.inverse.inv) next.over).symm.trans
      ((category.assoc _ _ _).symm.trans
        ((congrArg (fun arrow => comp arrow (classOf next.telescope.projection)) next.inverse.inv_forward).trans
          (category.id_then (classOf next.telescope.projection))))).symm
  have read : comp into (classOf appended.projection) = comp f g := calc
    _ = comp (comp rightIso.inv before.order) (comp priorProjection laterProjection) :=
      congrArg (comp into) projectionRead
    _ = comp rightIso.inv (comp (comp before.order priorProjection) laterProjection) :=
      (category.assoc rightIso.inv before.order (comp priorProjection laterProjection)).trans
        (congrArg (comp rightIso.inv) (category.assoc before.order priorProjection laterProjection).symm)
    _ = comp rightIso.inv (comp square.left laterProjection) :=
      congrArg (fun arrow => comp rightIso.inv (comp arrow laterProjection)) before.over
    _ = comp rightIso.inv (comp square.left (comp next.inverse.inv g)) :=
      congrArg (fun arrow => comp rightIso.inv (comp square.left arrow)) nextRead
    _ = comp rightIso.inv (comp (comp square.left next.inverse.inv) g) :=
      congrArg (comp rightIso.inv) (category.assoc square.left next.inverse.inv g).symm
    _ = comp rightIso.inv (comp (comp square.right f) g) := congrArg (fun arrow => comp rightIso.inv (comp arrow g)) square.square
    _ = comp (comp rightIso.inv square.right) (comp f g) :=
      (congrArg (comp rightIso.inv) (category.assoc square.right f g)).trans
        (category.assoc rightIso.inv square.right (comp f g)).symm
    _ = comp f g := (congrArg (fun arrow => comp arrow (comp f g)) rightIso.inv_forward).trans (category.id_then (comp f g))
  exact ⟨before.ordered, appended, into,
    compositeInverse ⟨square.right, rightIso.inv_forward, rightIso.forward_inv⟩ before.inverse, read⟩

end SyntacticCwF.HoTTComprehension.Judgmental
