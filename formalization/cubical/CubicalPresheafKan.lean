import CubicalGlueSections

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

theorem cube_lift_identity (d : Nat) : (CubeSub.identity : CubeSub d d).lift = CubeSub.identity := by
  funext name
  exact Fin.cases rfl (fun _ => rfl) name

theorem CubeEquivalent.lift {first next : CubeSub d e} (same : CubeEquivalent first next) :
    CubeEquivalent first.lift next.lift := by
  intro name
  refine Fin.cases (fun _ => rfl) (fun old valuation => ?_) name
  exact (same.after CubeSub.weaken) old valuation

/-- A face on a representable, using representatives of its incoming cube maps. -/
structure Extent (d : Nat) where
  holds : ∀ {e}, CubeSub d e → Prop
  stable : ∀ {e f} {sub : CubeSub d e}, holds sub → (next : CubeSub e f) → holds (sub.thenDo next)
  congruent : ∀ {e} {first next : CubeSub d e}, CubeEquivalent first next → (holds first ↔ holds next)

namespace Extent

theorem ext_holds {left right : Extent d} (same : ∀ {e} (sub : CubeSub d e), left.holds sub ↔ right.holds sub) :
    left = right := by
  cases left
  cases right
  rw [Extent.mk.injEq]
  exact funext fun _ => funext fun sub => propext (same sub)

abbrev pull (face : Extent d) (sub : CubeSub d e) : Extent e where
  holds next := face.holds (sub.thenDo next)
  stable active next := by
    rw [← cube_compose]
    exact face.stable active next
  congruent same := face.congruent (same.before sub)

abbrev union (left right : Extent d) : Extent d where
  holds sub := left.holds sub ∨ right.holds sub
  stable active next := active.imp (left.stable · next) (right.stable · next)
  congruent same := or_congr (left.congruent same) (right.congruent same)

abbrev atParameter (face : Face context) (parameter : context.At d) : Extent d where
  holds sub := face.holds (context.restrict parameter sub)
  stable active next := by
    rw [← context.compose]
    exact face.stable active next
  congruent same := by rw [context.congruent parameter same]

theorem at_restrict (face : Face context) (parameter : context.At d) (sub : CubeSub d e) :
    atParameter face (context.restrict parameter sub) = (atParameter face parameter).pull sub := by
  apply ext_holds
  intro f next
  change face.holds (context.restrict (context.restrict parameter sub) next) ↔
    face.holds (context.restrict parameter (sub.thenDo next))
  rw [context.compose]

/-- The truth extent of an original CCHM face formula at its generic cube. -/
def formula (guard : Dimension d) : Extent d :=
  atParameter (representableFace guard) (Quot.mk _ CubeSub.identity)

theorem formula_holds (guard : Dimension d) (sub : CubeSub d e) :
    (formula guard).holds sub ↔ (guard.subst sub).erase.holds [] = true := Iff.rfl

theorem formula_pull (guard : Dimension d) (sub : CubeSub d e) :
    (formula guard).pull sub = formula (guard.subst sub) := by
  apply ext_holds
  intro f next
  change (formula guard).holds (sub.thenDo next) ↔ (formula (guard.subst sub)).holds next
  rw [formula_holds, formula_holds, Dimension.subst_compose]

theorem formula_union (left right : Dimension d) :
    (formula left).union (formula right) = formula (.join left right) := by
  apply ext_holds
  intro e sub
  change (formula left).holds sub ∨ (formula right).holds sub ↔ (formula (.join left right)).holds sub
  rw [formula_holds, formula_holds, formula_holds]
  exact iff_of_eq (Bool.or_eq_true _ _).symm

/-- Universal quantification of a face replaces both signed literals of
    the newest dimension by bottom and renumbers the remaining dimensions. -/
def quantifyNewest : Dimension (d+1) → Dimension d
  | .bottom => .bottom
  | .top => .top
  | .literal name sign => Fin.cases .bottom (fun old => .literal old sign) name
  | .meet left right => .meet (quantifyNewest left) (quantifyNewest right)
  | .join left right => .join (quantifyNewest left) (quantifyNewest right)

private theorem weaken_truth (expression : Dimension d) :
    (expression.subst CubeSub.weaken).erase.holds [] = expression.erase.holds [] := by
  induction expression with
  | bottom => rfl
  | top => rfl
  | literal name sign => cases sign <;> rfl
  | meet left right leftSame rightSame =>
    change ((left.subst CubeSub.weaken).erase.holds [] && (right.subst CubeSub.weaken).erase.holds []) =
      (left.erase.holds [] && right.erase.holds [])
    rw [leftSame, rightSame]
  | join left right leftSame rightSame =>
    change ((left.subst CubeSub.weaken).erase.holds [] || (right.subst CubeSub.weaken).erase.holds []) =
      (left.erase.holds [] || right.erase.holds [])
    rw [leftSame, rightSame]

theorem quantified_truth (guard : Dimension (d+1)) (sub : CubeSub d e) :
    ((quantifyNewest guard).subst sub).erase.holds [] = (guard.subst sub.lift).erase.holds [] := by
  induction guard with
  | bottom => rfl
  | top => rfl
  | literal name sign =>
    refine Fin.cases ?_ (fun old => ?_) name
    · cases sign <;> rfl
    · change ((sub old).signed sign).erase.holds [] = (((sub old).subst CubeSub.weaken).signed sign).erase.holds []
      cases sign
      · rw [Dimension.signed, Dimension.signed]
        change (sub old).neg.erase.holds [] = ((sub old).subst CubeSub.weaken).neg.erase.holds []
        rw [← Dimension.subst_neg]
        exact (weaken_truth (sub old).neg).symm
      · exact (weaken_truth (sub old)).symm
  | meet left right leftSame rightSame =>
    change (((quantifyNewest left).subst sub).erase.holds [] && ((quantifyNewest right).subst sub).erase.holds []) =
      ((left.subst sub.lift).erase.holds [] && (right.subst sub.lift).erase.holds [])
    rw [leftSame, rightSame]
  | join left right leftSame rightSame =>
    change (((quantifyNewest left).subst sub).erase.holds [] || ((quantifyNewest right).subst sub).erase.holds []) =
      ((left.subst sub.lift).erase.holds [] || (right.subst sub.lift).erase.holds [])
    rw [leftSame, rightSame]

end Extent

/-- A class of allowed extents, closed under base change and binary union. -/
structure Cofibrations where
  allows : ∀ {d}, Extent d → Prop
  pull : ∀ {d e} {face : Extent d}, allows face → (sub : CubeSub d e) → allows (face.pull sub)
  union : ∀ {d} {left right : Extent d}, allows left → allows right → allows (left.union right)

def Cofibrations.original : Cofibrations where
  allows extent := ∃ guard, Extent.formula guard = extent
  pull := by
    intro d e extent allowed sub
    obtain ⟨guard, rfl⟩ := allowed
    exact ⟨guard.subst sub, (Extent.formula_pull guard sub).symm⟩
  union := by
    intro d left right first second
    obtain ⟨guard, rfl⟩ := first
    obtain ⟨next, rfl⟩ := second
    exact ⟨.join guard next, (Extent.formula_union guard next).symm⟩

structure Partial (family : Presheaf.{u}) {d : Nat} (face : Extent d) where
  value : ∀ {e} (sub : CubeSub d e), face.holds sub → family.At e
  natural : ∀ {e f} (sub : CubeSub d e) (next : CubeSub e f)
    (active : face.holds sub) (after : face.holds (sub.thenDo next)),
    family.restrict (value sub active) next = value (sub.thenDo next) after
  congruent : ∀ {e} {sub next : CubeSub d e}, CubeEquivalent sub next →
    ∀ (active : face.holds sub) (after : face.holds next), value sub active = value next after

structure Wall (family : Presheaf.{u}) {d : Nat} (face : Extent d) where
  value : ∀ {e} (sub : CubeSub d e), face.holds sub → family.At (e+1)
  natural : ∀ {e f} (sub : CubeSub d e) (next : CubeSub e f)
    (active : face.holds sub) (after : face.holds (sub.thenDo next)),
    family.restrict (value sub active) next.lift = value (sub.thenDo next) after
  congruent : ∀ {e} {sub next : CubeSub d e}, CubeEquivalent sub next →
    ∀ (active : face.holds sub) (after : face.holds next), value sub active = value next after

namespace Wall

theorem values_eq {first next : Extent d} (same : first = next)
    {left : Wall family first} {right : Wall family next}
    (values : ∀ {e} (sub : CubeSub d e) (active : first.holds sub) (after : next.holds sub),
      left.value sub active = right.value sub after) : HEq left right := by
  subst next
  cases left
  cases right
  apply heq_of_eq
  rw [Wall.mk.injEq]
  exact funext fun _ => funext fun sub => funext fun active => values sub active active

theorem value_congr {face : Extent d} (wall : Wall family face) {sub next : CubeSub d e}
    (same : sub = next) (active : face.holds sub) (after : face.holds next) :
    wall.value sub active = wall.value next after := by
  cases same
  rfl

def pull {face : Extent d} (wall : Wall family face) (sub : CubeSub d e) : Wall family (face.pull sub) where
  value next active := wall.value (sub.thenDo next) active
  natural next last active after :=
    (wall.natural (sub.thenDo next) last active (face.stable active last)).trans
      (wall.value_congr (cube_compose sub next last) _ after)
  congruent same active after := wall.congruent (same.before sub) active after

def map {face : Extent d} (wall : Wall source face) (function : Map source target) : Wall target face where
  value sub active := function.apply (wall.value sub active)
  natural sub next active after :=
    (function.natural _ next.lift).trans (congrArg function.apply (wall.natural sub next active after))
  congruent same active after := congrArg function.apply (wall.congruent same active after)

def endpoint {face : Extent d} (wall : Wall family face) (upper : Bool) : Partial family face where
  value sub active := family.restrict (wall.value sub active) (CubeSub.close upper)
  natural sub next active after := by
    rw [family.compose, ← CubeSub.lift_close, ← family.compose, wall.natural sub next active after]
  congruent same active after := congrArg (fun value => family.restrict value (CubeSub.close upper))
    (wall.congruent same active after)

def union {left right : Extent d} (first : Wall family left) (next : Wall family right)
    [∀ {e} (sub : CubeSub d e), Decidable (left.holds sub)]
    (agree : ∀ {e} (sub : CubeSub d e) (inLeft : left.holds sub) (inRight : right.holds sub),
      first.value sub inLeft = next.value sub inRight) : Wall family (left.union right) where
  value sub active := if h : left.holds sub then first.value sub h else next.value sub (active.resolve_left h)
  natural sub after active full := by
    by_cases old : left.holds sub
    · rw [dite_eq_left old, dite_eq_left (left.stable old after)]
      exact first.natural sub after _ _
    · rw [dite_eq_right old]
      by_cases later : left.holds (sub.thenDo after)
      · rw [dite_eq_left later, next.natural sub after _ (right.stable (active.resolve_left old) after)]
        exact (agree _ later _).symm
      · rw [dite_eq_right later]
        exact next.natural sub after _ _
  congruent same active after := by
    rename_i e firstMap nextMap
    by_cases old : left.holds firstMap
    · rw [dite_eq_left old, dite_eq_left ((left.congruent same).mp old)]
      exact first.congruent same _ _
    · rw [dite_eq_right old, dite_eq_right (fun later => old ((left.congruent same).mpr later))]
      exact next.congruent same _ _

theorem union_left {left right : Extent d} (first : Wall family left) (next : Wall family right)
    [∀ {e} (sub : CubeSub d e), Decidable (left.holds sub)] (agree)
    (sub : CubeSub d e) (active : left.holds sub) :
    (first.union next agree).value sub (.inl active) = first.value sub active := by
  change (if h : left.holds sub then first.value sub h else _) = _
  rw [dite_eq_left active]

theorem union_right {left right : Extent d} (first : Wall family left) (next : Wall family right)
    [∀ {e} (sub : CubeSub d e), Decidable (left.holds sub)] (agree)
    (sub : CubeSub d e) (active : right.holds sub) :
    (first.union next agree).value sub (.inr active) = next.value sub active := by
  change (if h : left.holds sub then first.value sub h else _) = _
  split
  · exact agree sub ‹left.holds sub› active
  · rfl

end Wall

structure Box {family : Presheaf.{u}} {context : Presheaf.{v}} (over : Map family context) (d : Nat) where
  parameter : context.At (d+1)
  extent : Extent d
  cap : family.At d
  side : Wall family extent
  capAt : over.apply cap = context.restrict parameter (CubeSub.close false)
  sideAt : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub),
    over.apply (side.value sub active) = context.restrict parameter sub.lift
  lower : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub),
    (side.endpoint false).value sub active = family.restrict cap sub

namespace Box

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context} (box : Box over d)

def upper : context.At d := context.restrict box.parameter (CubeSub.close true)

theorem end_restrict (parameter : context.At (d+1)) (sub : CubeSub d e) (upper : Bool) :
    context.restrict (context.restrict parameter (CubeSub.close upper)) sub =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close upper) := by
  rw [context.compose, context.compose, CubeSub.lift_close]

def pull (sub : CubeSub d e) : Box over e where
  parameter := context.restrict box.parameter sub.lift
  extent := box.extent.pull sub
  cap := family.restrict box.cap sub
  side := box.side.pull sub
  capAt := by rw [← over.natural, box.capAt, end_restrict]
  sideAt next active := by
    change over.apply (box.side.value (sub.thenDo next) active) = _
    rw [box.sideAt, context.compose, CubeSub.lift_compose]
  lower next active := by
    change family.restrict (box.side.value (sub.thenDo next) active) (CubeSub.close false) = _
    exact (box.lower _ active).trans (family.compose box.cap sub next).symm

def map {target : Presheaf.{w}} {targetOver : Map target context} (function : Map family target)
    (commutes : ∀ {d} (value : family.At d), targetOver.apply (function.apply value) = over.apply value) :
    Box targetOver d where
  parameter := box.parameter
  extent := box.extent
  cap := function.apply box.cap
  side := box.side.map function
  capAt := (commutes box.cap).trans box.capAt
  sideAt sub active := (commutes _).trans (box.sideAt sub active)
  lower sub active := by
    change target.restrict (function.apply (box.side.value sub active)) (CubeSub.close false) = _
    rw [function.natural]
    exact (congrArg function.apply (box.lower sub active)).trans (function.natural box.cap sub).symm

theorem ext_components {left right : Box over d} (parameter : left.parameter = right.parameter)
    (face : left.extent = right.extent) (cap : left.cap = right.cap)
    (side : ∀ {e} (sub : CubeSub d e) (leftActive : left.extent.holds sub) (rightActive : right.extent.holds sub),
      left.side.value sub leftActive = right.side.value sub rightActive) : left = right := by
  have same := Wall.values_eq face side
  cases left
  cases right
  rw [Box.mk.injEq]
  exact ⟨parameter, face, cap, same⟩

theorem map_pull {target : Presheaf.{w}} {targetOver : Map target context} (function : Map family target)
    (commutes : ∀ {d} (value : family.At d), targetOver.apply (function.apply value) = over.apply value)
    (sub : CubeSub d e) : (box.map function commutes).pull sub = (box.pull sub).map function commutes := by
  apply ext_components (left := (box.map function commutes).pull sub)
    (right := (box.pull sub).map function commutes) rfl rfl (function.natural _ sub)
  intros
  rfl

theorem pull_compose (sub : CubeSub d e) (next : CubeSub e f) :
    (box.pull sub).pull next = box.pull (sub.thenDo next) := by
  apply ext_components
  · exact (context.compose box.parameter sub.lift next.lift).trans
      (congrArg (context.restrict box.parameter) (CubeSub.lift_compose sub next))
  · apply Extent.ext_holds
    intro g last
    change box.extent.holds (sub.thenDo (next.thenDo last)) ↔ box.extent.holds ((sub.thenDo next).thenDo last)
    rw [cube_compose]
  · exact family.compose box.cap sub next
  · intro g last before after
    exact box.side.value_congr (cube_compose sub next last).symm before after

theorem pull_congruent {sub next : CubeSub d e} (same : CubeEquivalent sub next) :
    box.pull sub = box.pull next := by
  apply ext_components
  · exact context.congruent box.parameter same.lift
  · exact Extent.ext_holds fun last => box.extent.congruent (same.after last)
  · exact family.congruent box.cap same
  · exact fun last before after => box.side.congruent (same.after last) before after

end Box

/-- Uniform relative CCHM composition of actual open boxes. -/
structure Kan (cof : Cofibrations) (over : Map family context) where
  compose : ∀ {d} (box : Box over d), cof.allows box.extent → family.At d
  atUpper : ∀ {d} (box : Box over d) (allowed : cof.allows box.extent),
    over.apply (compose box allowed) = box.upper
  natural : ∀ {d e} (box : Box over d) (allowed : cof.allows box.extent) (sub : CubeSub d e),
    family.restrict (compose box allowed) sub = compose (box.pull sub) (cof.pull allowed sub)
  full : ∀ {d} (box : Box over d) (allowed : cof.allows box.extent) (active : box.extent.holds CubeSub.identity),
    compose box allowed = (box.side.endpoint true).value CubeSub.identity active

theorem Kan.onSide {cof : Cofibrations} {over : Map family context} (kan : Kan cof over)
    (box : Box over d) (allowed : cof.allows box.extent) (sub : CubeSub d e) (active : box.extent.holds sub) :
    family.restrict (kan.compose box allowed) sub = (box.side.endpoint true).value sub active := by
  rw [kan.natural]
  have exposed : (box.pull sub).extent.holds CubeSub.identity := by
    change box.extent.holds (sub.thenDo CubeSub.identity)
    rw [cube_right_identity]
    exact active
  exact (kan.full _ _ exposed).trans
    (congrArg (fun value => family.restrict value (CubeSub.close true))
      (box.side.value_congr (cube_right_identity sub) _ _))

end NatCubical.Glue.Sections
