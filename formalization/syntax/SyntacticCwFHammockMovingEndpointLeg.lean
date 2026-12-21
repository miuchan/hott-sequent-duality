import SyntacticCwFHammockFixedShapes

namespace SyntacticCwF.Hammock.MovingEndpointLeg

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open FixedShapes (Square)

universe u

variable {C H : SortCategory.{u,u}} (M : Marking C) (tip : Functor H C) (Y : C.Obj)
local infixr:70 " ≫ " => C.thenDo

/-- A diagram with a marked moving tip, followed by one specified signed
    arrow into the fixed final endpoint of the extended diagram. -/
structure Object (direction : Direction) where
  old : H.Obj
  leg : Edge M direction (tip.obj old) Y

variable {M tip Y} {direction : Direction}

/-- The genuine commuting ladder for the added leg. The old move
    can move the middle vertex while the new endpoint stays fixed. -/
structure Move (first next : Object M tip Y direction) where
  old : H.Hom first.old next.old
  square : Square M (tip.map old) (C.id Y) first.leg next.leg

namespace Move

theorem ext {first next : Object M tip Y direction} {a b : Move first next}
    (same : a.old = b.old) : a = b := by
  cases a
  cases b
  cases same
  rfl

def identity (old : Object M tip Y direction) : Move old old where
  old := H.id old.old
  square := by
    rw [tip.map_id]
    cases direction with
    | forward => exact (C.id_then old.leg).trans (C.then_id old.leg).symm
    | backward => exact (C.id_then old.leg.val).trans (C.then_id old.leg.val).symm

def thenDo {first next last : Object M tip Y direction} (a : Move first next) (b : Move next last) :
    Move first last where
  old := H.thenDo a.old b.old
  square := by
    rw [tip.map_comp]
    cases direction with
    | forward =>
      exact (C.assoc _ _ _).trans ((congrArg (tip.map a.old ≫ ·)
        (b.square.trans (C.then_id next.leg))).trans a.square)
    | backward =>
      exact b.square.trans ((congrArg (· ≫ tip.map b.old)
        (a.square.symm.trans (C.id_then next.leg.val)).symm).trans (C.assoc _ _ _))

end Move

variable (M tip Y)

/-- The exact signed suffix category. Vertical moves change the old
    and preserve the attached leg by its original square. -/
def category (direction : Direction) : SortCategory.{u,u} where
  Obj := Object M tip Y direction
  Hom := Move
  id := Move.identity
  thenDo := Move.thenDo
  id_then f := Move.ext (H.id_then f.old)
  then_id f := Move.ext (H.then_id f.old)
  assoc f g h := Move.ext (H.assoc f.old g.old h.old)

def forget (direction : Direction) : Functor (category M tip Y direction) H where
  obj := Object.old
  map := Move.old
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Forward

variable {M tip Y}

/-- An unmarked forward leg is contravariant in its moving start:
    reindex by composing the exact old tip arrow on the left. -/
def pull {A : H.Obj} (target : Object M tip Y .forward) (base : H.Hom A target.old) :
    Object M tip Y .forward :=
  ⟨A, tip.map base ≫ target.leg⟩

def compare {A : H.Obj} (target : Object M tip Y .forward) (base : H.Hom A target.old) :
    Move (pull target base) target :=
  ⟨base, (C.then_id _).symm⟩

theorem pull_id (target : Object M tip Y .forward) : pull target (H.id target.old) = target := by
  have leg := (congrArg (· ≫ target.leg) (tip.map_id target.old)).trans (C.id_then target.leg)
  cases target
  exact congrArg (Object.mk _) leg

theorem pull_comp (target : Object M tip Y .forward) {A B : H.Obj} (first : H.Hom A B)
    (next : H.Hom B target.old) :
    pull target (H.thenDo first next) = pull (pull target next) first := by
  exact congrArg (Object.mk _)
    ((congrArg (· ≫ target.leg) (tip.map_comp first next)).trans (C.assoc _ _ _))

/-- The original ladder factors uniquely over any specified factor of
    its vertical old arrow. This is a Cartesian lift of the original leg. -/
def lift {source target : Object M tip Y .forward} {A : H.Obj}
    (base : H.Hom A target.old) (move : Move source target) (initial : H.Hom source.old A)
    (factors : H.thenDo initial base = move.old) : Move source (pull target base) where
  old := initial
  square :=
    (C.assoc (tip.map initial) (tip.map base) target.leg).symm.trans
      ((congrArg (· ≫ target.leg) ((tip.map_comp initial base).symm.trans (congrArg tip.map factors))).trans move.square)

theorem lift_factors {source target : Object M tip Y .forward} {A : H.Obj}
    (base : H.Hom A target.old) (move : Move source target) (initial : H.Hom source.old A)
    (factors : H.thenDo initial base = move.old) :
    (lift base move initial factors).thenDo (compare target base) = move :=
  Move.ext factors

theorem lift_unique {source target : Object M tip Y .forward} {A : H.Obj}
    (base : H.Hom A target.old) (move : Move source target) (initial : H.Hom source.old A)
    (factors : H.thenDo initial base = move.old) (other : Move source (pull target base))
    (over : other.old = initial) : other = lift base move initial factors :=
  Move.ext over

end Forward

namespace Backward

variable {M tip Y}
variable (marked : ∀ {A B} (f : H.Hom A B), M.weak (tip.map f))

/-- A marked backward leg is covariant in its moving target:
    reindex by composing the exact old tip arrow on the right. -/
def push {B : H.Obj} (source : Object M tip Y .backward) (base : H.Hom source.old B) :
    Object M tip Y .backward :=
  ⟨B, ⟨source.leg.val ≫ tip.map base, M.compose source.leg.property (marked base)⟩⟩

def compare {B : H.Obj} (source : Object M tip Y .backward) (base : H.Hom source.old B) :
    Move source (push marked source base) :=
  ⟨base, C.id_then _⟩

theorem push_id (source : Object M tip Y .backward) : push marked source (H.id source.old) = source := by
  have leg := (congrArg (source.leg.val ≫ ·) (tip.map_id source.old)).trans (C.then_id source.leg.val)
  cases source
  exact congrArg (Object.mk _) (Subtype.ext leg)

theorem push_comp (source : Object M tip Y .backward) {A B : H.Obj}
    (first : H.Hom source.old A) (next : H.Hom A B) :
    push marked source (H.thenDo first next) = push marked (push marked source first) next :=
  congrArg (Object.mk _) (Subtype.ext
    ((congrArg (source.leg.val ≫ ·) (tip.map_comp first next)).trans (C.assoc _ _ _).symm))

/-- The factorization norm for the added backward leg, with the
    original marked leg and commuting square rather than an up-to-homotopy map. -/
def lift {source target : Object M tip Y .backward} {B : H.Obj} (base : H.Hom source.old B)
    (move : Move source target) (final : H.Hom B target.old)
    (factors : H.thenDo base final = move.old) :
    Move (push marked source base) target where
  old := final
  square := move.square.trans ((congrArg (source.leg.val ≫ ·)
    ((congrArg tip.map factors).symm.trans (tip.map_comp base final))).trans (C.assoc _ _ _).symm)

theorem lift_factors {source target : Object M tip Y .backward} {B : H.Obj}
    (base : H.Hom source.old B) (move : Move source target) (final : H.Hom B target.old)
    (factors : H.thenDo base final = move.old) :
    (compare marked source base).thenDo (lift marked base move final factors) = move :=
  Move.ext factors

theorem lift_unique {source target : Object M tip Y .backward} {B : H.Obj}
    (base : H.Hom source.old B) (move : Move source target) (final : H.Hom B target.old)
    (factors : H.thenDo base final = move.old) (other : Move (push marked source base) target)
    (over : other.old = final) : other = lift marked base move final factors :=
  Move.ext over

end Backward
end SyntacticCwF.Hammock.MovingEndpointLeg
