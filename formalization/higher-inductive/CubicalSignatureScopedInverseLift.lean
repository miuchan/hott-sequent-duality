import CubicalSignatureBrownDiagramMatching

namespace NatCubical.Glue.Sections.SignatureScopedInverseLift

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape matchingMap matchingCone relativeMatching)
open BrownDenominators (UniformFillers)

universe u

variable {J : SortCategory.{u,u}} (shape : Shape J)

/-- A full forward-closed part of the original inverse diagram. Its
    matching maps are still the original matching maps. -/
structure Scope where
  holds : shape.Node → Prop
  closed : ∀ {a b}, shape.Edge a b → holds a → holds b

variable {shape} {X Y : Diagram.{u,u,u} J} (f : DiagramMap X Y) (S : Scope shape)

private abbrev atX (a : shape.Node) := X.carrier (shape.sort a)
private abbrev atY (a : shape.Node) := Y.carrier (shape.sort a)

structure Request (cof : Cofibrations) (d : Nat) where
  extent : Extent d
  allowed : cof.allows extent
  base : ∀ a, S.holds a → (atY (Y := Y) a).At d
  steps : ∀ {a b} (edge : shape.Edge a b) (ha : S.holds a) (hb : S.holds b),
    (Y.arrow (shape.arrow edge)).apply (base a ha) = base b hb
  wall : ∀ a, S.holds a → Partial (atX (X := X) a) extent
  over : ∀ a (ha : S.holds a), CubeLifting.OnCube (f.component (shape.sort a)) (base a ha) (wall a ha)
  wall_steps : ∀ {a b} (edge : shape.Edge a b) (ha : S.holds a) (hb : S.holds b) {e : Nat}
    (sub : CubeSub d e) (active : extent.holds sub),
    (X.arrow (shape.arrow edge)).apply ((wall a ha).value sub active) = (wall b hb).value sub active

variable {f S} {cof : Cofibrations} {d : Nat} (p : Request f S cof d)

structure Point (a : shape.Node) (ha : S.holds a) where
  value : (atX (X := X) a).At d
  over : (f.component (shape.sort a)).apply value = p.base a ha
  wall : ∀ {e} (sub : CubeSub d e) (active : p.extent.holds sub),
    (atX (X := X) a).restrict value sub = (p.wall a ha).value sub active

structure Table (rank : Nat) where
  point : ∀ a (ha : S.holds a), shape.rank a < rank → Point p a ha
  natural : ∀ {a b} (edge : shape.Edge a b) (ha : S.holds a) (hb : S.holds b)
    (here : shape.rank a < rank) (next : shape.rank b < rank),
    (X.arrow (shape.arrow edge)).apply (point a ha here).value = (point b hb next).value

section Extend

variable {p} {n : Nat} (prior : Table p n) {a : shape.Node} (ha : S.holds a) (ready : shape.rank a ≤ n)

include ready in
private theorem below {b : shape.Node} (edge : shape.Edge a b) : shape.rank b < n :=
  Nat.lt_of_lt_of_le (shape.descends edge) ready

private abbrev earlier {b : shape.Node} (edge : shape.Edge a b) := prior.point b (S.closed edge ha) (below ready edge)

private abbrev Target := (matchingMap shape f a).pullback (matchingCone shape Y a)

private def target : (Target (f := f) (a := a)).At d :=
  ⟨(p.base a ha, ⟨fun edge => (earlier prior ha ready edge).value,
    fun first next => prior.natural next (S.closed first ha) (S.closed (shape.compose first next) ha)
      (below ready first) (below ready (shape.compose first next))⟩),
    Subtype.ext (funext fun _ => funext fun edge => (earlier prior ha ready edge).over.trans (p.steps edge ha (S.closed edge ha)).symm)⟩

private theorem fits : CubeLifting.OnCube (relativeMatching shape f a) (target prior ha ready) (p.wall a ha) := by
  intro e sub active
  apply Subtype.ext
  refine Prod.ext (p.over a ha sub active) ?_
  apply Subtype.ext
  funext b edge
  exact (p.wall_steps edge ha (S.closed edge ha) sub active).trans ((earlier prior ha ready edge).wall sub active).symm

variable (localLift : UniformFillers (over := relativeMatching shape f a) cof)

private abbrev picked := localLift.lifts p.extent p.allowed (target prior ha ready) (p.wall a ha) (fits prior ha ready)

private def fresh : Point p a ha :=
  ⟨(picked prior ha ready localLift).value, congrArg (fun point => point.val.1) (picked prior ha ready localLift).over,
    (picked prior ha ready localLift).agrees⟩

private theorem fresh_branch {b : shape.Node} (edge : shape.Edge a b) :
    (X.arrow (shape.arrow edge)).apply (fresh prior ha ready localLift).value = (earlier prior ha ready edge).value :=
  congrArg (fun point => point.val.2.val edge) (picked prior ha ready localLift).over

end Extend

section Rank

variable {p} {n : Nat} (prior : Table p n)
  (lifts : ∀ a, n ≤ shape.rank a → UniformFillers (over := relativeMatching shape f a) cof)

private def nextPoint (a : shape.Node) (ha : S.holds a) (atA : shape.rank a < n+1) : Point p a ha :=
  if last : shape.rank a < n then prior.point a ha last
  else fresh prior ha (Nat.lt_succ_iff.mp atA) (lifts a (Nat.le_of_not_gt last))

private theorem next_old (a : shape.Node) (ha : S.holds a) (atA : shape.rank a < n+1) (old : shape.rank a < n) :
    nextPoint prior lifts a ha atA = prior.point a ha old := dite_eq_left old

private theorem next_new (a : shape.Node) (ha : S.holds a) (atA : shape.rank a < n+1) (new : ¬ shape.rank a < n) :
    nextPoint prior lifts a ha atA = fresh prior ha (Nat.lt_succ_iff.mp atA) (lifts a (Nat.le_of_not_gt new)) := dite_eq_right new

private def extend : Table p (n+1) where
  point := nextPoint prior lifts
  natural {a b} edge ha hb atA atB := by
    have oldB := below (Nat.lt_succ_iff.mp atA) edge
    change (X.arrow (shape.arrow edge)).apply (nextPoint prior lifts a ha atA).value = (nextPoint prior lifts b hb atB).value
    rw [next_old prior lifts b hb atB oldB]
    by_cases oldA : shape.rank a < n
    · rw [next_old prior lifts a ha atA oldA]
      exact prior.natural edge ha hb oldA oldB
    · rw [next_new prior lifts a ha atA oldA]
      exact fresh_branch prior ha (Nat.lt_succ_iff.mp atA) (lifts a (Nat.le_of_not_gt oldA)) edge

end Rank

variable {p} {cut : Nat} (initial : Table p cut)
  (lifts : ∀ a, cut ≤ shape.rank a → UniformFillers (over := relativeMatching shape f a) cof)

private abbrev atRank (n : Nat) (a : shape.Node) (later : cut+n ≤ shape.rank a) :=
  lifts a (Nat.le_trans (Nat.le_add_right cut n) later)

/-- Fill the whole scoped diagram by rank over the prescribed
    boundary coordinates. Each vertex uses its original local lift. -/
def solve : (extra : Nat) → Table p (cut+extra)
  | 0 => initial
  | n+1 => extend (solve n) (atRank lifts n)

theorem solve_kept (extra : Nat) (a : shape.Node) (ha : S.holds a) (hit : shape.rank a < cut) :
    (solve initial lifts extra).point a ha (Nat.lt_of_lt_of_le hit (Nat.le_add_right cut extra)) = initial.point a ha hit := by
  induction extra with
  | zero => rfl
  | succ n ih => exact (next_old (solve initial lifts n) (atRank lifts n) a ha
      (Nat.lt_of_lt_of_le hit (Nat.le_add_right cut (n+1))) (Nat.lt_of_lt_of_le hit (Nat.le_add_right cut n))).trans ih

section Comparison

variable {S' : Scope shape} {e : Nat} (q : Request f S' cof e) (sub : CubeSub d e)

/-- Compatibility can restrict the visible diagram and substitute an
    exterior cube at the same time. Both problems still use the same
    original matching map at each shared vertex. -/
structure Comparison where
  included : ∀ a, S'.holds a → S.holds a
  extent : p.extent.pull sub = q.extent
  base : ∀ a (ha : S'.holds a), (atY (Y := Y) a).restrict (p.base a (included a ha)) sub = q.base a ha
  wall : ∀ a (ha : S'.holds a), HEq ((p.wall a (included a ha)).pull sub) (q.wall a ha)

variable (cmp : Comparison (p := p) q sub)

private theorem fill_congr {A B : Presheaf.{u}} {over : Map A B} (uniform : UniformFillers (over := over) cof)
    {face nextFace : Extent e} {base nextBase : B.At e} {wall : Partial A face} {nextWall : Partial A nextFace}
    (faceEq : face = nextFace) (baseEq : base = nextBase) (wallEq : HEq wall nextWall)
    (allowed : cof.allows face) (nextAllowed : cof.allows nextFace)
    (onFace : CubeLifting.OnCube over base wall) (onNext : CubeLifting.OnCube over nextBase nextWall) :
    (uniform.lifts face allowed base wall onFace).value = (uniform.lifts nextFace nextAllowed nextBase nextWall onNext).value := by
  cases faceEq
  cases baseEq
  cases eq_of_heq wallEq
  rfl

private theorem fresh_compare {n : Nat} (previous : Table p n) (later : Table q n)
    (actual : ∀ a (ha : S'.holds a) (here : shape.rank a < n),
      (atX (X := X) a).restrict (previous.point a (cmp.included a ha) here).value sub = (later.point a ha here).value)
    (a : shape.Node) (ha : S'.holds a) (here : shape.rank a ≤ n)
    (uniform : UniformFillers (over := relativeMatching shape f a) cof) :
    (atX (X := X) a).restrict (fresh previous (cmp.included a ha) here uniform).value sub = (fresh later ha here uniform).value := by
  let oldTarget := target previous (cmp.included a ha) here
  let newTarget := target later ha here
  let oldWall := p.wall a (cmp.included a ha)
  let newWall := q.wall a ha
  let R := Target (f := f) (a := a)
  have baseEq : R.restrict oldTarget sub = newTarget :=
    Subtype.ext (Prod.ext (cmp.base a ha) (Subtype.ext (funext fun _ => funext fun edge =>
      actual _ (S'.closed edge ha) (below here edge))))
  have onOld : CubeLifting.OnCube (relativeMatching shape f a) oldTarget oldWall :=
    fits previous (cmp.included a ha) here
  have pulledOver : CubeLifting.OnCube (relativeMatching shape f a) (R.restrict oldTarget sub) (oldWall.pull sub) :=
    fun next active => (onOld (sub.thenDo next) active).trans (R.compose oldTarget sub next).symm
  exact (uniform.natural p.allowed oldTarget oldWall onOld sub pulledOver).trans
    (fill_congr uniform cmp.extent baseEq (cmp.wall a ha) _ q.allowed pulledOver (fits later ha here))

variable (nextInitial : Table q cut)
  (agreeInitial : ∀ a (ha : S'.holds a) (here : shape.rank a < cut),
    (atX (X := X) a).restrict (initial.point a (cmp.included a ha) here).value sub = (nextInitial.point a ha here).value)

include agreeInitial in
/-- Rank filling commutes with simultaneous restriction of the diagram
    and substitution of the cube whenever the prescribed boundary and
    profile do. No uniqueness of Kan fillers is assumed. -/
theorem solve_compare (extra : Nat) (a : shape.Node) (ha : S'.holds a) (here : shape.rank a < cut+extra) :
    (atX (X := X) a).restrict ((solve initial lifts extra).point a (cmp.included a ha) here).value sub =
      ((solve nextInitial lifts extra).point a ha here).value := by
  induction extra generalizing a with
  | zero => exact agreeInitial a ha here
  | succ n ih =>
    let first := solve initial lifts n
    let next := solve nextInitial lifts n
    change (atX (X := X) a).restrict (nextPoint first (atRank lifts n) a (cmp.included a ha) here).value sub =
      (nextPoint next (atRank lifts n) a ha here).value
    by_cases old : shape.rank a < cut+n
    · rw [next_old first (atRank lifts n) a (cmp.included a ha) here old,
        next_old next (atRank lifts n) a ha here old]
      exact ih a ha old
    · rw [next_new first (atRank lifts n) a (cmp.included a ha) here old,
        next_new next (atRank lifts n) a ha here old]
      exact fresh_compare q sub cmp first next ih a ha (Nat.lt_succ_iff.mp here)
        (atRank lifts n a (Nat.le_of_not_gt old))

end Comparison

end NatCubical.Glue.Sections.SignatureScopedInverseLift
