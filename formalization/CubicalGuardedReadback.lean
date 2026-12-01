import CubicalGeneratedGuardCanonical
import CubicalRelativeTypes

namespace NatCubical.Glue.Sections.GuardedReadback

open BoundSides (CubeSub Dimension)

universe u v w

/-- A partial value is checked at the same dependent parameter on
every actual generalized cube of its extent. -/
structure Anchored {family : Presheaf.{u}} {context : Presheaf.{v}}
    (over : Map family context) {d : Nat} (parameter : context.At d) (extent : Extent d)
    extends Partial family extent where
  atParameter : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub),
    over.apply (value sub active) = context.restrict parameter sub

namespace Anchored

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}

theorem value_congr {parameter : context.At d} {extent : Extent d} (part : Anchored over parameter extent)
    {first next : CubeSub d e} (same : first = next)
    (before : extent.holds first) (after : extent.holds next) :
    part.value first before = part.value next after := by
  subst next
  rfl

def map {target : Presheaf.{w}} {other : Presheaf.{z}} {targetOver : Map target other} {change : Map context other}
    (map : FamilyMap over targetOver change)
    {parameter : context.At d} {extent : Extent d} (part : Anchored over parameter extent) :
    Anchored targetOver (change.apply parameter) extent where
  value sub active := map.value.apply (part.value sub active)
  atParameter sub active := (map.over _).trans
    ((congrArg change.apply (part.atParameter sub active)).trans (change.natural parameter sub).symm)
  natural sub next before after :=
    (map.value.natural _ next).trans (congrArg map.value.apply (part.natural sub next before after))
  congruent same before after := congrArg map.value.apply (part.congruent same before after)

def union {parameter : context.At d} {first next : Extent d}
    (left : Anchored over parameter first) (right : Anchored over parameter next)
    (test : ∀ {e} (sub : CubeSub d e), Decidable (first.holds sub))
    (agrees : ∀ {e} (sub : CubeSub d e) (onFirst : first.holds sub) (onNext : next.holds sub),
      left.value sub onFirst = right.value sub onNext) :
    Anchored over parameter (first.union next) where
  value sub active :=
    letI := test sub
    if here : first.holds sub then left.value sub here else right.value sub (active.resolve_left here)
  atParameter sub active := by
    split
    · exact left.atParameter sub _
    · exact right.atParameter sub _
  natural sub further active after := by
    by_cases earlier : first.holds sub
    · rw [dite_eq_left earlier, dite_eq_left (first.stable earlier further)]
      exact left.natural sub further earlier _
    · rw [dite_eq_right earlier]
      by_cases later : first.holds (sub.thenDo further)
      · rw [dite_eq_left later]
        have persists := right.natural sub further (active.resolve_left earlier) (next.stable (active.resolve_left earlier) further)
        exact persists.trans (agrees _ later _).symm
      · rw [dite_eq_right later]
        exact right.natural sub further _ _
  congruent {e} {beforeMap afterMap} same before after := by
    by_cases active : first.holds beforeMap
    · rw [dite_eq_left active, dite_eq_left ((first.congruent same).mp active)]
      exact left.congruent same _ _
    · rw [dite_eq_right active, dite_eq_right (fun later => active ((first.congruent same).mpr later))]
      exact right.congruent same _ _

theorem union_left {parameter : context.At d} {first next : Extent d}
    (left : Anchored over parameter first) (right : Anchored over parameter next)
    (test) (agreement) (sub : CubeSub d e) (active : first.holds sub) :
    (left.union right test agreement).value sub (.inl active) = left.value sub active := by
  letI := test sub
  change (if here : first.holds sub then left.value sub here
    else right.value sub ((Or.inl active : (first.union next).holds sub).resolve_left here)) = _
  rw [dite_eq_left active]

theorem union_right {parameter : context.At d} {first next : Extent d}
    (left : Anchored over parameter first) (right : Anchored over parameter next)
    (test) (agreement) (sub : CubeSub d e) (active : next.holds sub) :
    (left.union right test agreement).value sub (.inr active) = right.value sub active := by
  letI := test sub
  change (if here : first.holds sub then left.value sub here
    else right.value sub active) = _
  split
  · exact agreement sub _ active
  · rfl

end Anchored

/-- Keep both the dormant shell and the entire guard-supported recipe
so a signed substitution can expose a new computation. -/
structure Neutral (shell : Presheaf.{w}) {family : Presheaf.{u}} {context : Presheaf.{v}}
    (over : Map family context) {d : Nat} (parameter : context.At d) where
  spine : shell.At d
  guard : GeneratedGuard d
  onGuard : Anchored over parameter guard.extent

namespace Neutral

variable {shell : Presheaf.{w}} {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
  {parameter : context.At d}

def test (guard : GeneratedGuard d) (sub : CubeSub d e) : Decidable (guard.extent.holds sub) :=
  decidable_of_iff (guard.check sub = true) (guard.check_iff sub)

def read (neutral : Neutral shell over parameter) (sub : CubeSub d e) :
    Sum (shell.At e) (family.At e) :=
  letI := test neutral.guard sub
  if active : neutral.guard.extent.holds sub then .inr (neutral.onGuard.value sub active)
  else .inl (shell.restrict neutral.spine sub)

theorem read_active (neutral : Neutral shell over parameter) (sub : CubeSub d e) (active : neutral.guard.extent.holds sub) :
    neutral.read sub = .inr (neutral.onGuard.value sub active) := by
  unfold read
  rw [dite_eq_left active]

theorem read_dormant (neutral : Neutral shell over parameter) (sub : CubeSub d e) (inactive : ¬neutral.guard.extent.holds sub) :
    neutral.read sub = .inl (shell.restrict neutral.spine sub) := by
  unfold read
  rw [dite_eq_right inactive]

/-- A canonical guard in the full mask has the same extent on every cube. -/
theorem canonical_extent (guard : GeneratedGuard d) :
    (guard.canonical .top).extent = guard.extent := by
  apply Extent.ext_holds
  intro e sub
  have prove (test : GeneratedGuard d) :
      (GeneratedGuard.maskedExtent .top test).holds sub ↔ test.extent.holds sub :=
    ⟨And.right, fun active => ⟨rfl, active⟩⟩
  rw [← prove, ← prove guard]
  rw [GeneratedGuard.canonical_sound]

private theorem afterPull (guard : GeneratedGuard d) (sub : CubeSub d e) (next : CubeSub e f) :
    ((guard.reindex sub).canonical .top).extent.holds next ↔ guard.extent.holds (sub.thenDo next) := by
  rw [canonical_extent, GeneratedGuard.extent_reindex]

def pull (neutral : Neutral shell over parameter) (sub : CubeSub d e) :
    Neutral shell over (context.restrict parameter sub) where
  spine := shell.restrict neutral.spine sub
  guard := (neutral.guard.reindex sub).canonical .top
  onGuard :=
    { value := fun next active => neutral.onGuard.value (sub.thenDo next) ((afterPull neutral.guard sub next).mp active)
      atParameter := fun next active => (neutral.onGuard.atParameter (sub.thenDo next)
        ((afterPull neutral.guard sub next).mp active)).trans (context.compose parameter sub next).symm
      natural := fun next last active after => by
        have prior := (afterPull neutral.guard sub next).mp active
        exact (neutral.onGuard.natural (sub.thenDo next) last prior (neutral.guard.extent.stable prior last)).trans
          (neutral.onGuard.value_congr (cube_compose sub next last) _ ((afterPull neutral.guard sub _).mp after))
      congruent := fun same active after => neutral.onGuard.congruent (same.before sub)
        ((afterPull neutral.guard sub _).mp active) ((afterPull neutral.guard sub _).mp after) }

theorem guard_pull (neutral : Neutral shell over parameter) (sub : CubeSub d e) (next : CubeSub e f) :
    (neutral.pull sub).guard.extent.holds next ↔ neutral.guard.extent.holds (sub.thenDo next) :=
  afterPull neutral.guard sub next

theorem onGuard_pull (neutral : Neutral shell over parameter) (sub : CubeSub d e) (next : CubeSub e f)
    (active : (neutral.pull sub).guard.extent.holds next) :
    (neutral.pull sub).onGuard.value next active =
      neutral.onGuard.value (sub.thenDo next) ((neutral.guard_pull sub next).mp active) := rfl

theorem read_pull (neutral : Neutral shell over parameter) (sub : CubeSub d e) (next : CubeSub e f) :
    (neutral.pull sub).read next = neutral.read (sub.thenDo next) := by
  have opened := afterPull neutral.guard sub next
  by_cases active : neutral.guard.extent.holds (sub.thenDo next)
  · rw [(neutral.pull sub).read_active next (opened.mpr active), neutral.read_active _ active]
    rfl
  · rw [(neutral.pull sub).read_dormant next (fun shows => active (opened.mp shows)), neutral.read_dormant _ active]
    exact congrArg Sum.inl (shell.compose neutral.spine sub next)

theorem read_restrict_active (neutral : Neutral shell over parameter) (sub : CubeSub d e) (next : CubeSub e f)
    (active : neutral.guard.extent.holds sub) :
    neutral.read (sub.thenDo next) = .inr (family.restrict (neutral.onGuard.value sub active) next) := by
  have after := neutral.guard.extent.stable active next
  rw [neutral.read_active _ after, neutral.onGuard.natural sub next active after]

def map {nextShell : Presheaf.{x}} {target : Presheaf.{y}} {other : Presheaf.{z}}
    {targetOver : Map target other} {change : Map context other}
    (neutral : Neutral shell over parameter) (frame : Map shell nextShell) (value : FamilyMap over targetOver change) :
    Neutral nextShell targetOver (change.apply parameter) where
  spine := frame.apply neutral.spine
  guard := neutral.guard
  onGuard := neutral.onGuard.map value

theorem read_map {nextShell : Presheaf.{x}} {target : Presheaf.{y}} {other : Presheaf.{z}}
    {targetOver : Map target other} {change : Map context other}
    (neutral : Neutral shell over parameter) (frame : Map shell nextShell) (value : FamilyMap over targetOver change)
    (sub : CubeSub d e) :
    (neutral.map frame value).read sub = (neutral.read sub).map frame.apply value.value.apply := by
  by_cases active : neutral.guard.extent.holds sub
  · rw [(neutral.map frame value).read_active sub active, neutral.read_active sub active]
    rfl
  · rw [(neutral.map frame value).read_dormant sub active, neutral.read_dormant sub active]
    exact congrArg Sum.inl (frame.natural neutral.spine sub)

end Neutral
end NatCubical.Glue.Sections.GuardedReadback
