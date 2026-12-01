import CubicalRelativeTypes
import CubicalPresheafLineEquivalence

namespace NatCubical.Glue.Sections.DependentProduct

open BoundSides (CubeSub)

universe w u v

variable {context : Presheaf.{w}} {domain : Presheaf.{u}} {codomain : Presheaf.{v}}
  {a : Map domain context} {b : Map codomain domain}

private theorem cubeEq {first next : CubeSub d e} (same : first = next) : CubeEquivalent first next := by
  subst next
  exact fun _ _ => rfl

/-- A function over an actual base value can be applied to generalized
arguments on every incoming cube, with the result in that argument's fibre. -/
structure Section (a : Map domain context) (b : Map codomain domain) (parameter : context.At d) where
  apply : ∀ {e} (sub : CubeSub d e) (argument : domain.At e),
    a.apply argument = context.restrict parameter sub → codomain.At e
  atArgument : ∀ {e} (sub : CubeSub d e) (argument : domain.At e) (over : a.apply argument = context.restrict parameter sub),
    b.apply (apply sub argument over) = argument
  natural : ∀ {e f} (sub : CubeSub d e) (arg : domain.At e) (atArg : a.apply arg = context.restrict parameter sub)
    (next : CubeSub e f) (atNext : a.apply (domain.restrict arg next) = context.restrict parameter (sub.thenDo next)),
    codomain.restrict (apply sub arg atArg) next = apply (sub.thenDo next) (domain.restrict arg next) atNext
  congruent : ∀ {e} {sub next : CubeSub d e}, CubeEquivalent sub next →
    ∀ (argument : domain.At e) (atArg : a.apply argument = context.restrict parameter sub)
      (atNext : a.apply argument = context.restrict parameter next),
      apply sub argument atArg = apply next argument atNext

namespace Section

theorem ext {parameter : context.At d} {first next : Section a b parameter}
    (same : ∀ {e} (sub : CubeSub d e) (arg : domain.At e) (over : a.apply arg = context.restrict parameter sub),
      first.apply sub arg over = next.apply sub arg over) : first = next := by
  cases first
  cases next
  rw [Section.mk.injEq]
  exact funext fun _ => funext fun sub => funext fun arg => funext fun h => same sub arg h

theorem dependent_ext {parameter next : context.At d} (base : parameter = next)
    {first : Section a b parameter} {after : Section a b next}
    (same : ∀ {e} (sub : CubeSub d e) (arg : domain.At e)
      (firstAt : a.apply arg = context.restrict parameter sub) (nextAt : a.apply arg = context.restrict next sub),
        first.apply sub arg firstAt = after.apply sub arg nextAt) :
    HEq first after := by
  subst next
  exact heq_of_eq (ext fun sub arg over => same sub arg over over)

theorem apply_arg_eq {parameter : context.At d} (function : Section a b parameter)
    (sub : CubeSub d e) {first next : domain.At e} (args : first = next)
    (atFirst : a.apply first = context.restrict parameter sub)
    (atNext : a.apply next = context.restrict parameter sub) :
    function.apply sub first atFirst = function.apply sub next atNext := by
  subst next
  rfl

def restrict {parameter : context.At d} (function : Section a b parameter) (first : CubeSub d e) :
    Section a b (context.restrict parameter first) where
  apply next arg over := function.apply (first.thenDo next) arg (over.trans (context.compose parameter first next))
  atArgument next arg over := function.atArgument _ arg (over.trans (context.compose parameter first next))
  natural sub arg atArg next atNext := by
    let good := atNext.trans (context.compose parameter first (sub.thenDo next))
    let same := cube_compose first sub next
    have before : a.apply (domain.restrict arg next) =
        context.restrict parameter ((first.thenDo sub).thenDo next) :=
      good.trans (congrArg (context.restrict parameter) same.symm)
    exact (function.natural (first.thenDo sub) arg _ next before).trans
      (function.congruent (cubeEq same) _ before good)
  congruent same arg atArg atNext :=
    function.congruent (same.before first) arg
      (atArg.trans (context.compose parameter first _)) (atNext.trans (context.compose parameter first _))

theorem restrict_identity {parameter : context.At d} (function : Section a b parameter) :
    HEq (function.restrict CubeSub.identity) function := by
  apply dependent_ext (context.identity parameter)
  intro e sub arg atFirst atNext
  exact function.congruent (cubeEq (cube_left_identity sub)) arg _ atNext

theorem restrict_compose {parameter : context.At d} (function : Section a b parameter)
    (first : CubeSub d e) (next : CubeSub e f) :
    HEq ((function.restrict first).restrict next) (function.restrict (first.thenDo next)) := by
  apply dependent_ext (context.compose parameter first next)
  intro g sub arg atFirst atNext
  exact function.congruent (cubeEq (cube_compose first next sub).symm) arg _ _

theorem restrict_congruent {parameter : context.At d} (function : Section a b parameter)
    {first next : CubeSub d e} (same : CubeEquivalent first next) :
    HEq (function.restrict first) (function.restrict next) := by
  apply dependent_ext (context.congruent parameter same)
  intro f sub arg atFirst atNext
  exact function.congruent (same.after sub) arg _ _

end Section

/-- The presheaf of dependent functions at the actual parameter. -/
def displayed (a : Map domain context) (b : Map codomain domain) :
    Displayed.{w,max u v} context where
  fibre := Section a b
  restrict function sub := function.restrict sub
  identity := Section.restrict_identity
  compose := Section.restrict_compose
  congruent := Section.restrict_congruent

def evaluate (function : (displayed a b).total.At d)
    (argument : domain.At d) (same : a.apply argument = function.1) : codomain.At d :=
  function.2.apply CubeSub.identity argument (same.trans (context.identity function.1).symm)

theorem evaluate_at (function : (displayed a b).total.At d)
    (argument : domain.At d) (same : a.apply argument = function.1) :
    b.apply (evaluate function argument same) = argument :=
  function.2.atArgument _ _ _

theorem evaluate_eq {first next : (displayed a b).total.At d}
    {left right : domain.At d} (function : first = next) (argument : left = right)
    (atFirst : a.apply left = first.1) (atNext : a.apply right = next.1) :
    evaluate first left atFirst = evaluate next right atNext := by
  subst next
  subst right
  rfl

theorem evaluate_natural (function : (displayed a b).total.At d)
    (argument : domain.At d) (same : a.apply argument = function.1) (sub : CubeSub d e)
    (pulled : a.apply (domain.restrict argument sub) = ((displayed a b).total.restrict function sub).1) :
    codomain.restrict (evaluate function argument same) sub =
      evaluate ((displayed a b).total.restrict function sub) (domain.restrict argument sub) pulled := by
  let agrees := (cube_left_identity sub).trans (cube_right_identity sub).symm
  have early : a.apply (domain.restrict argument sub) = context.restrict function.1 (CubeSub.identity.thenDo sub) :=
    pulled
  exact (function.2.natural CubeSub.identity argument _ sub early).trans
    (function.2.congruent (cubeEq agrees) _ early _)

abbrev ProductBox (a : Map domain context) (b : Map codomain domain) (d : Nat) :=
  Box (displayed a b).projection d

private theorem argumentRestricts {function : (displayed a b).total.At d} {argument : domain.At d}
    (over : a.apply argument = function.1) (sub : CubeSub d e) :
    a.apply (domain.restrict argument sub) = ((displayed a b).total.restrict function sub).1 :=
  (a.natural argument sub).symm.trans (congrArg (fun parameter => context.restrict parameter sub) over)

private theorem capArgument (box : ProductBox a b d) (line : domain.At (d+1)) (named : a.apply line = box.parameter) :
    a.apply (domain.restrict line (CubeSub.close false)) = box.cap.1 :=
  (a.natural line _).symm.trans
    ((congrArg (fun parameter => context.restrict parameter (CubeSub.close false)) named).trans box.capAt.symm)

private theorem wallArgument (box : ProductBox a b d) (line : domain.At (d+1)) (named : a.apply line = box.parameter)
    (sub : CubeSub d e) (active : box.extent.holds sub) :
    a.apply (domain.restrict line sub.lift) = (box.side.value sub active).1 :=
  (a.natural line sub.lift).symm.trans
    ((congrArg (fun parameter => context.restrict parameter sub.lift) named).trans (box.sideAt sub active).symm)

private def evaluateWall (box : ProductBox a b d) (line : domain.At (d+1)) (named : a.apply line = box.parameter) :
    Wall codomain box.extent where
  value sub active := evaluate (box.side.value sub active) (domain.restrict line sub.lift)
    (wallArgument box line named sub active)
  natural sub next active after := by
    let fn := box.side.value sub active
    let arg := domain.restrict line sub.lift
    have fit := wallArgument box line named sub active
    have argument := (domain.compose line sub.lift next.lift).trans
      (congrArg (domain.restrict line) (sub.lift_compose next))
    exact (evaluate_natural fn arg fit next.lift (argumentRestricts fit next.lift)).trans
      (evaluate_eq (box.side.natural sub next active after) argument _ _)
  congruent same active after :=
    evaluate_eq (box.side.congruent same active after) (domain.congruent line same.lift) _ _

/-- Evaluate the cap and each whole side of a product box along the
same actual argument line. Its lower equation uses both old equations. -/
def evaluateBox (box : ProductBox a b d) (line : domain.At (d+1)) (named : a.apply line = box.parameter) :
    Box b d where
  parameter := line
  extent := box.extent
  cap := evaluate box.cap (domain.restrict line (CubeSub.close false)) (capArgument box line named)
  side := evaluateWall box line named
  capAt := evaluate_at box.cap _ (capArgument box line named)
  sideAt sub active := evaluate_at (box.side.value sub active) (domain.restrict line sub.lift)
    (wallArgument box line named sub active)
  lower sub active := by
    let sideFunction := box.side.value sub active
    let sideArg := domain.restrict line sub.lift
    have matchesSide := wallArgument box line named sub active
    have matchesCap := capArgument box line named
    exact (evaluate_natural sideFunction sideArg matchesSide (CubeSub.close false)
      (argumentRestricts matchesSide _)).trans ((
        evaluate_eq (box.lower sub active) (Box.end_restrict line sub false).symm _ _).trans
          (evaluate_natural box.cap _ matchesCap sub (argumentRestricts matchesCap sub)).symm)

private theorem pullNamed (box : ProductBox a b d) (line : domain.At (d+1))
    (named : a.apply line = box.parameter) (sub : CubeSub d e) :
    a.apply (domain.restrict line sub.lift) = (box.pull sub).parameter :=
  (a.natural line sub.lift).symm.trans (congrArg (fun parameter => context.restrict parameter sub.lift) named)

theorem evaluateBox_pull (box : ProductBox a b d) (line : domain.At (d+1))
    (named : a.apply line = box.parameter) (sub : CubeSub d e) :
    (evaluateBox box line named).pull sub =
      evaluateBox (box.pull sub) (domain.restrict line sub.lift) (pullNamed box line named sub) := by
  apply Box.ext_components (left := (evaluateBox box line named).pull sub)
    (right := evaluateBox (box.pull sub) (domain.restrict line sub.lift) (pullNamed box line named sub))
  · exact rfl
  · exact rfl
  · have matchesCap := capArgument box line named
    exact (evaluate_natural box.cap _ matchesCap sub (argumentRestricts matchesCap sub)).trans
      (evaluate_eq rfl (Box.end_restrict line sub false) (argumentRestricts matchesCap sub)
        (capArgument (box.pull sub) _ (pullNamed box line named sub)))
  · intro f next before after
    have argument := (congrArg (domain.restrict line) (sub.lift_compose next).symm).trans
      (domain.compose line sub.lift next.lift).symm
    have functions : box.side.value (sub.thenDo next) before = (box.pull sub).side.value next after := rfl
    exact evaluate_eq functions argument (wallArgument box line named (sub.thenDo next) before)
      (wallArgument (box.pull sub) _ (pullNamed box line named sub) next after)

theorem evaluateBox_eq (box : ProductBox a b d) {line next : domain.At (d+1)}
    (same : line = next) (named : a.apply line = box.parameter) (namedNext : a.apply next = box.parameter) :
    evaluateBox box line named = evaluateBox box next namedNext := by
  subst next
  rfl

variable (domainKan : Kan Cofibrations.original a) (codomainKan : Kan Cofibrations.original b)

def argumentLine (box : ProductBox a b d) (argument : domain.At d) (atUpper : a.apply argument = box.upper) :
    domain.At (d+1) :=
  domainKan.lineBackwardFill box.parameter argument atUpper

/-- Evaluate the product box along the backwards fill of the actual upper argument. -/
def codomainBox (box : ProductBox a b d) (argument : domain.At d) (atUpper : a.apply argument = box.upper) :
    Box b d :=
  evaluateBox box (argumentLine domainKan box argument atUpper) (domainKan.lineBackwardFill_at _ _ _)

def pointwise (box : ProductBox a b d) (allowed : Cofibrations.original.allows box.extent)
    (argument : domain.At d) (atUpper : a.apply argument = box.upper) : codomain.At d :=
  codomainKan.compose (codomainBox domainKan box argument atUpper) allowed

theorem pointwise_at (box : ProductBox a b d) (allowed : Cofibrations.original.allows box.extent)
    (argument : domain.At d) (atUpper : a.apply argument = box.upper) :
    b.apply (pointwise domainKan codomainKan box allowed argument atUpper) = argument :=
  (codomainKan.atUpper (codomainBox domainKan box argument atUpper) allowed).trans
    (domainKan.lineBackwardFill_upper box.parameter argument atUpper)

theorem codomainBox_pull (box : ProductBox a b d) (argument : domain.At d) (atUpper : a.apply argument = box.upper)
    (sub : CubeSub d e) (atPulled : a.apply (domain.restrict argument sub) = (box.pull sub).upper) :
    (codomainBox domainKan box argument atUpper).pull sub =
      codomainBox domainKan (box.pull sub) (domain.restrict argument sub) atPulled := by
  have moves := domainKan.lineBackwardFill_natural box.parameter argument atUpper sub atPulled
  exact (evaluateBox_pull box _ (domainKan.lineBackwardFill_at _ _ _) sub).trans
    (evaluateBox_eq (box.pull sub) moves _ _)

theorem pointwise_natural (box : ProductBox a b d) (allowed : Cofibrations.original.allows box.extent)
    (argument : domain.At d) (atUpper : a.apply argument = box.upper) (sub : CubeSub d e)
    (atPulled : a.apply (domain.restrict argument sub) = (box.pull sub).upper) :
    codomain.restrict (pointwise domainKan codomainKan box allowed argument atUpper) sub =
      pointwise domainKan codomainKan (box.pull sub) (Cofibrations.original.pull allowed sub)
        (domain.restrict argument sub) atPulled :=
  (codomainKan.natural (codomainBox domainKan box argument atUpper) allowed sub).trans
    (codomainKan.compose_equal (codomainBox_pull domainKan box argument atUpper sub atPulled)
      (Cofibrations.original.pull allowed sub) (Cofibrations.original.pull allowed sub))

private theorem pointwise_box_eq {box next : ProductBox a b d} (same : box = next)
    (firstAllowed : Cofibrations.original.allows box.extent) (nextAllowed : Cofibrations.original.allows next.extent)
    (argument : domain.At d) (firstAt : a.apply argument = box.upper) (nextAt : a.apply argument = next.upper) :
    pointwise domainKan codomainKan box firstAllowed argument firstAt =
      pointwise domainKan codomainKan next nextAllowed argument nextAt := by
  subst next
  rfl

private theorem upperName (box : ProductBox a b d) (sub : CubeSub d e) (argument : domain.At e)
    (over : a.apply argument = context.restrict box.upper sub) : a.apply argument = (box.pull sub).upper :=
  over.trans (Box.end_restrict box.parameter sub true)

def composeFunction (box : ProductBox a b d) (allowed : Cofibrations.original.allows box.extent) :
    Section a b box.upper where
  apply sub argument over :=
    pointwise domainKan codomainKan (box.pull sub) (Cofibrations.original.pull allowed sub)
      argument (upperName box sub argument over)
  atArgument sub argument over :=
    pointwise_at domainKan codomainKan (box.pull sub) (Cofibrations.original.pull allowed sub)
      argument (upperName box sub argument over)
  natural sub argument over next after := by
    have localAllowed := Cofibrations.original.pull allowed sub
    have firstAt := upperName box sub argument over
    have nextAt := upperName box (sub.thenDo next) (domain.restrict argument next) after
    have localAt := nextAt.trans (congrArg Box.upper (box.pull_compose sub next).symm)
    exact (pointwise_natural domainKan codomainKan (box.pull sub) localAllowed argument firstAt next localAt).trans
      (pointwise_box_eq domainKan codomainKan (box.pull_compose sub next)
        (Cofibrations.original.pull localAllowed next) (Cofibrations.original.pull allowed (sub.thenDo next))
        (domain.restrict argument next) localAt nextAt)
  congruent same argument over after :=
    pointwise_box_eq domainKan codomainKan (box.pull_congruent same) _ _ argument
      (upperName box _ argument over) (upperName box _ argument after)

theorem composeFunction_natural (box : ProductBox a b d) (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) :
    (displayed a b).total.restrict ⟨box.upper, composeFunction domainKan codomainKan box allowed⟩ sub =
      ⟨(box.pull sub).upper, composeFunction domainKan codomainKan (box.pull sub)
        (Cofibrations.original.pull allowed sub)⟩ := by
  have base := Box.end_restrict box.parameter sub true
  apply Sigma.ext base
  apply Section.dependent_ext base
  intro f next arg firstAt nextAt
  exact pointwise_box_eq domainKan codomainKan (box.pull_compose sub next).symm _ _ arg _ _

private def upperSide (box : ProductBox a b d) (active : box.extent.holds CubeSub.identity) :
    (displayed a b).total.At d :=
  (box.side.endpoint true).value CubeSub.identity active

private theorem upperSide_base (box : ProductBox a b d) (active : box.extent.holds CubeSub.identity) :
    (upperSide box active).1 = box.upper := by
  have original := box.sideAt CubeSub.identity active
  rw [cube_lift_identity, context.identity] at original
  exact congrArg (fun value => context.restrict value (CubeSub.close true)) original

private theorem fullAfter (box : ProductBox a b d) (active : box.extent.holds CubeSub.identity)
    (sub : CubeSub d e) : (box.pull sub).extent.holds CubeSub.identity := by
  change box.extent.holds (sub.thenDo CubeSub.identity)
  rw [cube_right_identity, ← cube_left_identity sub]
  exact box.extent.stable active sub

private theorem upperSide_pull (box : ProductBox a b d) (active : box.extent.holds CubeSub.identity)
    (sub : CubeSub d e) :
    upperSide (box.pull sub) (fullAfter box active sub) = (displayed a b).total.restrict (upperSide box active) sub := by
  let family := (displayed a b).total
  have equality := (cube_left_identity sub).trans (cube_right_identity sub).symm
  have wall := (box.side.natural CubeSub.identity sub active (box.extent.stable active sub)).trans
    (box.side.value_congr equality _ (fullAfter box active sub))
  change family.restrict (box.side.value (sub.thenDo CubeSub.identity) (fullAfter box active sub)) (CubeSub.close true) =
    family.restrict (family.restrict (box.side.value CubeSub.identity active) (CubeSub.close true)) sub
  rw [← wall]
  exact (Box.end_restrict (box.side.value CubeSub.identity active) sub true).symm

theorem pointwise_full (box : ProductBox a b d) (allowed : Cofibrations.original.allows box.extent)
    (argument : domain.At d) (atUpper : a.apply argument = box.upper) (active : box.extent.holds CubeSub.identity) :
    pointwise domainKan codomainKan box allowed argument atUpper =
      evaluate (upperSide box active) argument (atUpper.trans (upperSide_base box active).symm) := by
  let line := argumentLine domainKan box argument atUpper
  let function := box.side.value CubeSub.identity active
  let argAtSide := domain.restrict line (CubeSub.identity : CubeSub d d).lift
  have named := domainKan.lineBackwardFill_at box.parameter argument atUpper
  have fitted := wallArgument box line named CubeSub.identity active
  have actualArgument : domain.restrict argAtSide (CubeSub.close true) = argument := by
    unfold argAtSide
    rw [cube_lift_identity, domain.identity]
    exact domainKan.lineBackwardFill_upper box.parameter argument atUpper
  exact (codomainKan.full (codomainBox domainKan box argument atUpper) allowed active).trans
    ((evaluate_natural function argAtSide fitted (CubeSub.close true) (argumentRestricts fitted _)).trans
      (evaluate_eq rfl actualArgument (argumentRestricts fitted _) (atUpper.trans (upperSide_base box active).symm)))

private theorem evaluate_restrict (function : (displayed a b).total.At d) (sub : CubeSub d e)
    (argument : domain.At e) (over : a.apply argument = context.restrict function.1 sub) :
    evaluate ((displayed a b).total.restrict function sub) argument over = function.2.apply sub argument over := by
  exact function.2.congruent (cubeEq (cube_right_identity sub)) argument _ over

/-- Abstract a natural dependent body defined over the whole argument object. -/
def abstract (body : Map domain codomain) (over : ∀ {d} (arg : domain.At d), b.apply (body.apply arg) = arg) :
    Map context (displayed a b).total where
  apply parameter :=
    ⟨parameter, {
      apply := fun _ arg _ => body.apply arg
      atArgument := fun _ arg _ => over arg
      natural := fun _ arg _ next _ => body.natural arg next
      congruent := fun _ _ _ _ => rfl }⟩
  natural parameter sub := by
    apply Sigma.ext rfl
    exact heq_of_eq (Section.ext fun _ _ _ => rfl)

/-- Apply a function section to the actual argument in the extended prefix. -/
def applyMap (function : Map context (displayed a b).total)
    (over : ∀ {d} (parameter : context.At d), (function.apply parameter).1 = parameter) :
    Map domain codomain where
  apply arg := evaluate (function.apply (a.apply arg)) arg (over _).symm
  natural arg sub := by
    let fit := (over (a.apply arg)).symm
    have functor := (function.natural (a.apply arg) sub).trans (congrArg function.apply (a.natural arg sub))
    exact (evaluate_natural _ arg fit sub (argumentRestricts fit sub)).trans
      (evaluate_eq functor rfl (argumentRestricts fit sub) (over _).symm)

theorem applyMap_at (function : Map context (displayed a b).total)
    (over : ∀ {d} (parameter : context.At d), (function.apply parameter).1 = parameter)
    (arg : domain.At d) : b.apply ((applyMap function over).apply arg) = arg :=
  evaluate_at (function.apply (a.apply arg)) arg (over (a.apply arg)).symm

theorem abstraction_beta (body : Map domain codomain)
    (over : ∀ {d} (arg : domain.At d), b.apply (body.apply arg) = arg) :
    applyMap (abstract (a := a) (b := b) body over) (fun _ => rfl) = body := by
  apply Map.equal_of_apply_eq
  intro d arg
  rfl

theorem abstraction_eta (function : Map context (displayed a b).total)
    (over : ∀ {d} (parameter : context.At d), (function.apply parameter).1 = parameter) :
    abstract (a := a) (b := b) (applyMap function over) (applyMap_at function over) = function := by
  apply Map.equal_of_apply_eq
  intro d parameter
  have base := (over parameter).symm
  apply Sigma.ext base
  apply Section.dependent_ext base
  intro e sub arg atLeft atRight
  have structureMap : function.apply (a.apply arg) =
      (displayed a b).total.restrict (function.apply parameter) sub :=
    (congrArg function.apply atLeft).trans (function.natural parameter sub).symm
  exact (evaluate_eq structureMap rfl (over _).symm atRight).trans
    (evaluate_restrict (function.apply parameter) sub arg atRight)

theorem composeFunction_full (box : ProductBox a b d) (allowed : Cofibrations.original.allows box.extent)
    (active : box.extent.holds CubeSub.identity) :
    (⟨box.upper, composeFunction domainKan codomainKan box allowed⟩ : (displayed a b).total.At d) =
      upperSide box active := by
  have base := (upperSide_base box active).symm
  apply Sigma.ext base
  apply Section.dependent_ext base
  intro e sub arg start endAt
  let localActive := fullAfter box active sub
  let localAt := upperName box sub arg start
  exact (pointwise_full domainKan codomainKan (box.pull sub) (Cofibrations.original.pull allowed sub)
    arg localAt localActive).trans
    ((evaluate_eq (upperSide_pull box active sub) rfl
      (localAt.trans (upperSide_base (box.pull sub) localActive).symm) endAt).trans
      (evaluate_restrict (upperSide box active) sub arg endAt))

/-- The actual chosen CCHM operation on a dependent product. -/
def kan : Kan Cofibrations.original (displayed a b).projection where
  compose box allowed := ⟨box.upper, composeFunction domainKan codomainKan box allowed⟩
  atUpper _ _ := rfl
  natural := composeFunction_natural domainKan codomainKan
  full := composeFunction_full domainKan codomainKan

theorem kan_apply (box : ProductBox a b d) (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) (arg : domain.At e) (over : a.apply arg = context.restrict box.upper sub) :
    ((kan domainKan codomainKan).compose box allowed).2.apply sub arg over =
      codomainKan.compose (codomainBox domainKan (box.pull sub) arg (upperName box sub arg over))
        (Cofibrations.original.pull allowed sub) := rfl

end NatCubical.Glue.Sections.DependentProduct
