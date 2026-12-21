import NatBoundDeMorgan

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)
open CCHMGeometry (Formula dimensionImage endpoint eval_neg eval_subst)

theorem cube_left_identity (map : CubeSub d e) : CubeSub.identity.thenDo map = map := rfl

theorem cube_right_identity (map : CubeSub d e) : map.thenDo CubeSub.identity = map :=
  funext fun name => (map name).subst_identity

theorem cube_compose (first : CubeSub d e) (next : CubeSub e f) (last : CubeSub f g) :
    (first.thenDo next).thenDo last = first.thenDo (next.thenDo last) :=
  funext fun name => (first name).subst_compose next last

/-- Equality of arrows in the free De Morgan cube category. -/
def CubeEquivalent (first next : CubeSub d e) : Prop :=
  ∀ name valuation, (first name).erase.eval valuation = (next name).erase.eval valuation

theorem CubeEquivalent.after {first next : CubeSub d e} (same : CubeEquivalent first next)
    (sub : CubeSub e f) : CubeEquivalent (first.thenDo sub) (next.thenDo sub) := by
  intro name valuation
  simp only [CubeSub.thenDo, Dimension.erase_subst, eval_subst]
  exact same _ _

private theorem cube_image_equal {first next : CubeSub d e} (same : CubeEquivalent first next)
    (literal : CCHMGeometry.Literal) (valuation : CCHMGeometry.Literal → Bool) :
    (dimensionImage first.erase literal).eval valuation = (dimensionImage next.erase literal).eval valuation := by
  rcases literal with ⟨name, sign⟩
  by_cases bound : name < d
  · cases sign
    · simp only [dimensionImage, CubeSub.erase, dite_eq_left bound, endpoint, Bool.false_eq_true, ite_false, eval_neg]
      rw [same ⟨name, bound⟩]
    · simp only [dimensionImage, CubeSub.erase, dite_eq_left bound, endpoint, ite_true]
      exact same ⟨name, bound⟩ valuation
  · simp only [dimensionImage, CubeSub.erase, dite_eq_right bound]

theorem CubeEquivalent.before {first next : CubeSub d e} (same : CubeEquivalent first next)
    (earlier : CubeSub f d) : CubeEquivalent (earlier.thenDo first) (earlier.thenDo next) := by
  intro name valuation
  simp only [CubeSub.thenDo, Dimension.erase_subst, eval_subst]
  exact congrArg ((earlier name).erase.eval) (funext fun literal => cube_image_equal same literal valuation)

/-- Presheaves with strict contravariant action of signed dimension substitutions. -/
structure Presheaf where
  At : Nat → Type u
  restrict : {d e : Nat} → At d → CubeSub d e → At e
  identity : ∀ {d} (x : At d), restrict x CubeSub.identity = x
  compose : ∀ {d e f} (x : At d) (first : CubeSub d e) (next : CubeSub e f),
    restrict (restrict x first) next = restrict x (first.thenDo next)
  congruent : ∀ {d e} (x : At d) {first next : CubeSub d e}, CubeEquivalent first next →
    restrict x first = restrict x next

structure Map (source : Presheaf.{u}) (target : Presheaf.{v}) where
  apply : {d : Nat} → source.At d → target.At d
  natural : ∀ {d e} (x : source.At d) (sub : CubeSub d e),
    target.restrict (apply x) sub = apply (source.restrict x sub)

namespace Map

variable {total : Presheaf.{u}} {old : Presheaf.{v}} {new : Presheaf.{w}}

def pullback (over : Map total old) (change : Map new old) : Presheaf.{max u w} where
  At d := {pair : new.At d × total.At d // over.apply pair.2 = change.apply pair.1}
  restrict value sub := ⟨(new.restrict value.val.1 sub, total.restrict value.val.2 sub), by
    rw [← over.natural, ← change.natural, value.property]⟩
  identity value := Subtype.ext (Prod.ext (new.identity _) (total.identity _))
  compose value first next := Subtype.ext (Prod.ext (new.compose _ first next) (total.compose _ first next))
  congruent := by
    intro d e value first next same
    exact Subtype.ext (Prod.ext (new.congruent value.val.1 same) (total.congruent value.val.2 same))

def pullbackProjection (over : Map total old) (change : Map new old) : Map (over.pullback change) new where
  apply value := value.val.1
  natural _ _ := rfl

end Map

/-- The truth locus is a subpresheaf of the parameter presheaf. -/
structure Face (context : Presheaf.{u}) where
  holds : {d : Nat} → context.At d → Prop
  stable : ∀ {d e} {parameter : context.At d},
    holds parameter → (sub : CubeSub d e) → holds (context.restrict parameter sub)

def Face.pull {old : Presheaf.{u}} {new : Presheaf.{v}} (face : Face old) (change : Map new old) : Face new where
  holds parameter := face.holds (change.apply parameter)
  stable active sub := by
    rw [← change.natural]
    exact face.stable active sub

/-- The total presheaf of partial values lies over the truth locus.
    The forward map is defined over the same parameter. -/
structure Data (context : Presheaf.{u}) (face : Face context) where
  Base : Presheaf.{v}
  Part : Presheaf.{v}
  baseOver : Map Base context
  partOver : Map Part context
  supported : ∀ {d} (x : Part.At d), face.holds (partOver.apply x)
  forward : Map Part Base
  over : ∀ {d} (x : Part.At d), baseOver.apply (forward.apply x) = partOver.apply x

namespace Data

variable {context : Presheaf.{u}} {face : Face context} (data : Data.{u, v} context face)

def PartAt {d : Nat} (parameter : context.At d) :=
  {x : data.Part.At d // data.partOver.apply x = parameter}

/-- Retain the entire partial section, including at an unexposed root.
    Values are coherent under every further restriction. -/
structure Value {d : Nat} (parameter : context.At d) where
  base : data.Base.At d
  base_at : data.baseOver.apply base = parameter
  pieces : ∀ {e} (sub : CubeSub d e), face.holds (context.restrict parameter sub) → data.Part.At e
  natural : ∀ {e f} (sub : CubeSub d e) (next : CubeSub e f)
    (active : face.holds (context.restrict parameter sub))
    (compositeActive : face.holds (context.restrict parameter (sub.thenDo next))),
    data.Part.restrict (pieces sub active) next = pieces (sub.thenDo next) compositeActive
  congruent : ∀ {e} {sub next : CubeSub d e}, CubeEquivalent sub next →
    ∀ (active : face.holds (context.restrict parameter sub)) (after : face.holds (context.restrict parameter next)),
      pieces sub active = pieces next after
  agrees : ∀ {e} (sub : CubeSub d e) (active : face.holds (context.restrict parameter sub)),
    data.forward.apply (pieces sub active) = data.Base.restrict base sub

namespace Value

variable {data} {d e f : Nat} {parameter : context.At d}

@[ext] theorem ext_components {left right : data.Value parameter}
    (base : left.base = right.base)
    (pieces : ∀ {e} (sub : CubeSub d e) (active : face.holds (context.restrict parameter sub)),
      left.pieces sub active = right.pieces sub active) : left = right := by
  cases left with
  | mk first firstAt firstPieces firstNatural firstCongruent firstAgrees =>
    cases right with
    | mk second secondAt secondPieces secondNatural secondCongruent secondAgrees =>
      simp only [Value.mk.injEq]
      exact ⟨base, funext fun _ => funext fun sub => funext fun active => pieces sub active⟩

theorem heq_components {target : context.At d} {left : data.Value parameter} {right : data.Value target}
    (same : parameter = target) (base : left.base = right.base)
    (pieces : ∀ {e} (sub : CubeSub d e) (leftActive : face.holds (context.restrict parameter sub))
      (rightActive : face.holds (context.restrict target sub)),
      left.pieces sub leftActive = right.pieces sub rightActive) : HEq left right := by
  subst target
  exact heq_of_eq (ext_components base (fun sub active => pieces sub active active))

theorem pieces_congr (value : data.Value parameter) {first next : CubeSub d e}
    (same : first = next) (left : face.holds (context.restrict parameter first))
    (right : face.holds (context.restrict parameter next)) :
    value.pieces first left = value.pieces next right := by
  cases same
  rfl

theorem piece_at (value : data.Value parameter) (sub : CubeSub d e)
    (active : face.holds (context.restrict parameter sub)) :
    data.partOver.apply (value.pieces sub active) = context.restrict parameter sub := by
  rw [← data.over, value.agrees, ← data.baseOver.natural, value.base_at]

-- A reindexed value uses all arrows below the new parameter, not only its identity.
def restrict (value : data.Value parameter) (sub : CubeSub d e) :
    data.Value (context.restrict parameter sub) where
  base := data.Base.restrict value.base sub
  base_at := by rw [← data.baseOver.natural, value.base_at]
  pieces next active := value.pieces (sub.thenDo next) (context.compose parameter sub next ▸ active)
  natural next last active compositeActive := by
    have opened := context.compose parameter sub next ▸ active
    have afterLast := context.compose parameter (sub.thenDo next) last ▸ face.stable opened last
    exact (value.natural (sub.thenDo next) last opened afterLast).trans
      (value.pieces_congr (cube_compose sub next last) afterLast (context.compose _ _ _ ▸ compositeActive))
  congruent same _ _ := value.congruent (same.before sub) _ _
  agrees next active := by rw [value.agrees, data.Base.compose]

theorem restrict_identity (value : data.Value parameter) : HEq (value.restrict CubeSub.identity) value := by
  exact heq_components (context.identity parameter) (data.Base.identity _) (fun _ _ _ => rfl)

theorem restrict_compose (value : data.Value parameter) (sub : CubeSub d e) (next : CubeSub e f) :
    HEq ((value.restrict sub).restrict next) (value.restrict (sub.thenDo next)) := by
  exact heq_components (context.compose parameter sub next) (data.Base.compose _ _ _)
    (fun last _ _ => value.pieces_congr (cube_compose sub next last).symm _ _)

theorem restrict_congruent (value : data.Value parameter) {sub next : CubeSub d e}
    (same : CubeEquivalent sub next) : HEq (value.restrict sub) (value.restrict next) :=
  heq_components (context.congruent parameter same) (data.Base.congruent value.base same)
    (fun after _ _ => value.congruent (same.after after) _ _)

def openAt (value : data.Value parameter) (active : face.holds parameter) : data.PartAt parameter :=
  let opened : face.holds (context.restrict parameter CubeSub.identity) := by
    rw [context.identity]
    exact active
  ⟨value.pieces CubeSub.identity opened, (value.piece_at CubeSub.identity opened).trans (context.identity parameter)⟩

theorem openAt_restrict (value : data.Value parameter) (sub : CubeSub d e)
    (active : face.holds (context.restrict parameter sub)) :
    ((value.restrict sub).openAt active).val = value.pieces sub active :=
  value.pieces_congr (cube_right_identity sub) _ active

end Value

variable {d e f : Nat} {parameter : context.At d}

def fromPart (piece : data.PartAt parameter) : data.Value parameter where
  base := data.forward.apply piece.val
  base_at := (data.over piece.val).trans piece.property
  pieces sub _ := data.Part.restrict piece.val sub
  natural sub next _ _ := data.Part.compose piece.val sub next
  congruent same _ _ := data.Part.congruent piece.val same
  agrees sub _ := (data.forward.natural piece.val sub).symm

theorem fromPart_openAt (value : data.Value parameter) (active : face.holds parameter) :
    data.fromPart (value.openAt active) = value := by
  apply Value.ext_components
  · exact (value.agrees CubeSub.identity _).trans (data.Base.identity _)
  · exact fun sub visible => value.natural CubeSub.identity sub _ visible

theorem openAt_fromPart (piece : data.PartAt parameter) (active : face.holds parameter) :
    (data.fromPart piece).openAt active = piece :=
  Subtype.ext (data.Part.identity piece.val)

/-- At a full face the decoded type is the actual partial type.
    Everywhere else the decoded type retains the full partial section. -/
def ReadType (parameter : context.At d) (exposed : Bool) : Type v :=
  if exposed then data.PartAt parameter else data.Value parameter

def Value.readback {data : Data.{u, v} context face} (value : data.Value parameter) (exposed : Bool)
    (holds : exposed = true → face.holds parameter) : data.ReadType parameter exposed := by
  cases exposed
  · exact value
  · exact value.openAt (holds rfl)

def restore (exposed : Bool) (value : data.ReadType parameter exposed) : data.Value parameter := by
  cases exposed
  · exact value
  · exact data.fromPart value

theorem restore_readback (value : data.Value parameter) (exposed : Bool)
    (holds : exposed = true → face.holds parameter) :
    data.restore exposed (value.readback exposed holds) = value := by
  cases exposed
  · rfl
  · exact data.fromPart_openAt value (holds rfl)

theorem readback_restore (exposed : Bool) (value : data.ReadType parameter exposed)
    (holds : exposed = true → face.holds parameter) :
    (data.restore exposed value).readback exposed holds = value := by
  cases exposed
  · rfl
  · exact data.openAt_fromPart value (holds rfl)

def restrictRead (exposed : Bool) (value : data.ReadType parameter exposed) (sub : CubeSub d e)
    (targetExposed : Bool) (holds : targetExposed = true → face.holds (context.restrict parameter sub)) :
    data.ReadType (context.restrict parameter sub) targetExposed :=
  ((data.restore exposed value).restrict sub).readback targetExposed holds

theorem restrictRead_exposed (exposed : Bool) (value : data.ReadType parameter exposed)
    (sub : CubeSub d e) (holds : face.holds (context.restrict parameter sub)) :
    (data.restrictRead exposed value sub true (fun _ => holds) : data.PartAt (context.restrict parameter sub)).val =
      (data.restore exposed value).pieces sub holds :=
  (data.restore exposed value).openAt_restrict sub holds

theorem restrictRead_base (exposed : Bool) (value : data.ReadType parameter exposed)
    (sub : CubeSub d e) (targetExposed : Bool)
    (holds : targetExposed = true → face.holds (context.restrict parameter sub)) :
    (data.restore targetExposed (data.restrictRead exposed value sub targetExposed holds)).base =
      data.Base.restrict (data.restore exposed value).base sub := by
  unfold restrictRead
  rw [data.restore_readback]
  rfl

private theorem readback_heq {data : Data.{u, v} context face} {target : context.At d}
    {one : data.Value parameter} {two : data.Value target}
    (same : parameter = target) (values : HEq one two) (exposed : Bool)
    (left : exposed = true → face.holds parameter) (right : exposed = true → face.holds target) :
    HEq (one.readback exposed left) (two.readback exposed right) := by
  subst target
  cases values
  rfl

theorem restrictRead_identity (exposed : Bool) (value : data.ReadType parameter exposed)
    (holds : exposed = true → face.holds parameter)
    (restricted : exposed = true → face.holds (context.restrict parameter CubeSub.identity)) :
    HEq (data.restrictRead exposed value CubeSub.identity exposed restricted) value := by
  unfold restrictRead
  exact (readback_heq (context.identity parameter) (data.restore exposed value).restrict_identity exposed restricted holds).trans
    (heq_of_eq (data.readback_restore exposed value holds))

theorem restrictRead_compose (exposed : Bool) (value : data.ReadType parameter exposed)
    (sub : CubeSub d e) (next : CubeSub e f) (middleExposed finalExposed : Bool)
    (middle : middleExposed = true → face.holds (context.restrict parameter sub))
    (final : finalExposed = true → face.holds (context.restrict (context.restrict parameter sub) next))
    (composite : finalExposed = true → face.holds (context.restrict parameter (sub.thenDo next))) :
    HEq (data.restrictRead middleExposed (data.restrictRead exposed value sub middleExposed middle)
        next finalExposed final)
      (data.restrictRead exposed value (sub.thenDo next) finalExposed composite) := by
  simp only [restrictRead, data.restore_readback]
  exact readback_heq (context.compose parameter sub next)
    ((data.restore exposed value).restrict_compose sub next) finalExposed final composite

/-- Compatible values form a presheaf over the actual parameter presheaf. -/
def glued : Presheaf.{max u v} where
  At d := (parameter : context.At d) × data.Value parameter
  restrict value sub := ⟨context.restrict value.1 sub, value.2.restrict sub⟩
  identity value := Sigma.ext (context.identity value.1) value.2.restrict_identity
  compose value sub next := Sigma.ext (context.compose value.1 sub next) (value.2.restrict_compose sub next)
  congruent := by
    intro d e value first next same
    exact Sigma.ext (context.congruent value.1 same) (value.2.restrict_congruent same)

def unglue : Map data.glued data.Base where
  apply value := value.2.base
  natural _ _ := rfl

def contextMap : Map data.glued context where
  apply value := value.1
  natural _ _ := rfl

section BaseChange

variable {new : Presheaf.{w}} (change : Map new context)

/-- Pulling back the base and partial families preserves the forward map
    over the pulled-back truth locus. -/
def pull : Data new (face.pull change) where
  Base := data.baseOver.pullback change
  Part := data.partOver.pullback change
  baseOver := data.baseOver.pullbackProjection change
  partOver := data.partOver.pullbackProjection change
  supported value := by
    change face.holds (change.apply value.val.1)
    rw [← value.property]
    exact data.supported value.val.2
  forward :=
    ⟨fun value => ⟨(value.val.1, data.forward.apply value.val.2), (data.over _).trans value.property⟩,
      fun value sub => Subtype.ext (Prod.ext rfl (data.forward.natural value.val.2 sub))⟩
  over _ := rfl

variable {named : new.At d}

def pullValue (value : data.Value (change.apply named)) : (data.pull change).Value named where
  base := ⟨(named, value.base), value.base_at⟩
  base_at := rfl
  pieces sub active :=
    let visible : face.holds (context.restrict (change.apply named) sub) := change.natural named sub ▸ active
    ⟨(new.restrict named sub, value.pieces sub visible), (value.piece_at sub visible).trans (change.natural named sub)⟩
  natural sub next _ _ := Subtype.ext (Prod.ext (new.compose named sub next) (value.natural sub next _ _))
  congruent same _ _ := Subtype.ext (Prod.ext (new.congruent named same) (value.congruent same _ _))
  agrees sub _ := Subtype.ext (Prod.ext rfl (value.agrees sub _))

def forgetPullValue (value : (data.pull change).Value named) : data.Value (change.apply named) where
  base := value.base.val.2
  base_at := value.base.property.trans (congrArg change.apply value.base_at)
  pieces sub active :=
    let visible : (face.pull change).holds (new.restrict named sub) := by
      change face.holds (change.apply (new.restrict named sub))
      rw [← change.natural]
      exact active
    (value.pieces sub visible).val.2
  natural sub next _ _ := congrArg (fun entry => entry.val.2) (value.natural sub next _ _)
  congruent same _ _ := congrArg (fun entry => entry.val.2) (value.congruent same _ _)
  agrees sub _ := congrArg (fun entry => entry.val.2) (value.agrees sub _)

theorem forgetPullValue_pullValue (value : data.Value (change.apply named)) :
    data.forgetPullValue change (data.pullValue change value) = value := by
  apply Value.ext_components <;> intros <;> rfl

theorem pullValue_forgetPullValue (value : (data.pull change).Value named) :
    data.pullValue change (data.forgetPullValue change value) = value := by
  apply Value.ext_components
  · exact Subtype.ext (Prod.ext value.base_at.symm rfl)
  · intro e sub active
    exact Subtype.ext (Prod.ext (value.piece_at sub active).symm rfl)

theorem forgetPullValue_restrict (value : (data.pull change).Value named) (sub : CubeSub d e) :
    HEq ((data.forgetPullValue change value).restrict sub)
      (data.forgetPullValue change (value.restrict sub)) := by
  exact Value.heq_components (change.natural named sub) rfl (fun _ _ _ => rfl)

/-- The comparison with the ordinary presheaf pullback of Glue. -/
def pullComparison : Map (data.pull change).glued (data.contextMap.pullback change) where
  apply value := ⟨(value.1, ⟨change.apply value.1, data.forgetPullValue change value.2⟩), rfl⟩
  natural value sub := Subtype.ext (Prod.ext rfl
    (Sigma.ext (change.natural value.1 sub) (data.forgetPullValue_restrict change value.2 sub)))

def liftComparison (value : (data.contextMap.pullback change).At d) : (data.pull change).glued.At d :=
  ⟨value.val.1, data.pullValue change (value.property ▸ value.val.2.2)⟩

theorem compare_lift (value : (data.contextMap.pullback change).At d) :
    (data.pullComparison change).apply (data.liftComparison change value) = value := by
  rcases value with ⟨⟨named, actual, previous⟩, equality⟩
  change actual = change.apply named at equality
  subst actual
  apply Subtype.ext
  exact Prod.ext rfl (Sigma.ext rfl (heq_of_eq (data.forgetPullValue_pullValue change previous)))

theorem lift_compare (value : (data.pull change).glued.At d) :
    data.liftComparison change ((data.pullComparison change).apply value) = value :=
  Sigma.ext rfl (heq_of_eq (data.pullValue_forgetPullValue change value.2))

def pullComparisonInverse : Map (data.contextMap.pullback change) (data.pull change).glued where
  apply := data.liftComparison change
  natural value sub := by
    have compare :
        (data.pullComparison change).apply ((data.pull change).glued.restrict (data.liftComparison change value) sub) =
          (data.pullComparison change).apply (data.liftComparison change ((data.contextMap.pullback change).restrict value sub)) := by
      rw [← (data.pullComparison change).natural, data.compare_lift, data.compare_lift]
    exact ((data.lift_compare change _).symm.trans (congrArg (data.liftComparison change) compare)).trans
      (data.lift_compare change _)

end BaseChange

end Data

structure Face.Test {context : Presheaf.{u}} (face : Face context) where
  exposed : {d : Nat} → context.At d → Bool
  exposed_iff : ∀ {d} (parameter : context.At d), exposed parameter = true ↔ face.holds parameter

/-- The representable cube, with substitution already quotiented by
    free De Morgan equality. -/
def representable (root : Nat) : Presheaf where
  At d := Quot (@CubeEquivalent root d)
  restrict value sub := Quot.lift (fun map => Quot.mk _ (map.thenDo sub))
    (fun _ _ same => Quot.sound (same.after sub)) value
  identity value := by
    induction value using Quot.ind with
    | mk map => exact congrArg (Quot.mk _) (cube_right_identity map)
  compose value first next := by
    induction value using Quot.ind with
    | mk map => exact congrArg (Quot.mk _) (cube_compose map first next)
  congruent := by
    intro d e value first next same
    induction value using Quot.ind with
    | mk map => exact Quot.sound (same.before map)

private def representableTest (guard : Dimension root) {d : Nat} (value : (representable root).At d) : Bool :=
  Quot.lift (fun map => (guard.subst map).erase.holds [])
    (fun first next same => by
      simp only [Formula.holds, Dimension.erase_subst, eval_subst]
      exact congrArg guard.erase.eval (funext fun literal => cube_image_equal same literal _)) value

/-- Pull back the face formula in the representable and test truth at
    the generic cube. Both signed endpoints remain independent here. -/
def representableFace (guard : Dimension root) : Face (representable root) where
  holds value := representableTest guard value = true
  stable := by
    intro d e value active sub
    induction value using Quot.ind with
    | mk map =>
      change (guard.subst map).erase.holds [] = true at active
      change (guard.subst (map.thenDo sub)).erase.holds [] = true
      rw [← Dimension.subst_compose, Dimension.erase_subst, Formula.holds, eval_subst]
      exact CCHMGeometry.eval_monotone _ (fun _ impossible => Bool.noConfusion impossible) active

def representableFaceTest (guard : Dimension root) : (representableFace guard).Test where
  exposed := representableTest guard
  exposed_iff _ := Iff.rfl

namespace Data

variable {context : Presheaf.{u}} {face : Face context} (data : Data.{u, v} context face)

def DecodedAt (test : face.Test) (d : Nat) :=
  (parameter : context.At d) × data.ReadType parameter (test.exposed parameter)

def decodeAt (test : face.Test) (value : data.glued.At d) : data.DecodedAt test d :=
  ⟨value.1, value.2.readback _ (test.exposed_iff _).mp⟩

def restoreAt (test : face.Test) (value : data.DecodedAt test d) : data.glued.At d :=
  ⟨value.1, data.restore _ value.2⟩

theorem restoreAt_decodeAt (test : face.Test) (value : data.glued.At d) :
    data.restoreAt test (data.decodeAt test value) = value :=
  Sigma.ext rfl (heq_of_eq (data.restore_readback value.2 _ (test.exposed_iff _).mp))

theorem decodeAt_restoreAt (test : face.Test) (value : data.DecodedAt test d) :
    data.decodeAt test (data.restoreAt test value) = value :=
  Sigma.ext rfl (heq_of_eq (data.readback_restore _ value.2 (test.exposed_iff _).mp))

/-- Read-back is a presheaf, with the literal partial type on an exposed face. -/
def decoded (test : face.Test) : Presheaf.{max u v} where
  At := data.DecodedAt test
  restrict value sub := data.decodeAt test (data.glued.restrict (data.restoreAt test value) sub)
  identity value := by rw [data.glued.identity, data.decodeAt_restoreAt]
  compose value first next := by rw [data.restoreAt_decodeAt, data.glued.compose]
  congruent := by
    intro d e value first next same
    exact congrArg (data.decodeAt test) (data.glued.congruent (data.restoreAt test value) same)

def decode (test : face.Test) : Map data.glued (data.decoded test) where
  apply := data.decodeAt test
  natural value sub := by
    change data.decodeAt test (data.glued.restrict (data.restoreAt test (data.decodeAt test value)) sub) = _
    rw [data.restoreAt_decodeAt]

def encode (test : face.Test) : Map (data.decoded test) data.glued where
  apply := data.restoreAt test
  natural value sub := by
    change _ = data.restoreAt test (data.decodeAt test (data.glued.restrict (data.restoreAt test value) sub))
    rw [data.restoreAt_decodeAt]

end Data

namespace Examples

private def coordinate : Dimension 1 := .literal 0 true
private abbrev line := representable 1
private abbrev endpointFace := representableFace coordinate
private abbrev faceTest := representableFaceTest coordinate

private def bits : Presheaf where
  At d := {pair : line.At d × Bool // endpointFace.holds pair.1}
  restrict value sub := ⟨(line.restrict value.val.1 sub, value.val.2), endpointFace.stable value.property sub⟩
  identity value := Subtype.ext (Prod.ext (line.identity value.val.1) rfl)
  compose value first next := Subtype.ext (Prod.ext (line.compose value.val.1 first next) rfl)
  congruent := by
    intro d e value first next same
    exact Subtype.ext (Prod.ext (line.congruent value.val.1 same) rfl)

private def projectBit : Map bits line where
  apply value := value.val.1
  natural _ _ := rfl

private def exampleData : Data line endpointFace where
  Base := line
  Part := bits
  baseOver := ⟨fun value => value, fun _ _ => rfl⟩
  partOver := projectBit
  supported value := value.property
  forward := projectBit
  over _ := rfl

private def generic : line.At 1 := Quot.mk _ CubeSub.identity
private def rightEnd : CubeSub 1 0 := CubeSub.close true

private def bitSection (marker : Bool) : exampleData.Value generic where
  base := generic
  base_at := rfl
  pieces sub active := ⟨(line.restrict generic sub, marker), active⟩
  natural sub next _ _ := Subtype.ext (Prod.ext (line.compose generic sub next) rfl)
  congruent same _ _ := Subtype.ext (Prod.ext (line.congruent generic same) rfl)
  agrees _ _ := rfl

private def readAtRight (marker : Bool) : Bool :=
  let value := exampleData.restrictRead false (bitSection marker) rightEnd true (fun _ => rfl)
  value.val.val.2

#guard faceTest.exposed generic == false
#guard faceTest.exposed (line.restrict generic rightEnd) == true
#guard readAtRight false == false
#guard readAtRight true == true

/-- A proper-face section contains information that its total value does not. -/
theorem equal_base_distinct_sections :
    (bitSection false).base = (bitSection true).base ∧ bitSection false ≠ bitSection true := by
  refine ⟨rfl, fun same => ?_⟩
  have impossible := congrArg (fun value => (value.pieces rightEnd (by rfl)).val.2) same
  cases impossible

end Examples

end NatCubical.Glue.Sections
