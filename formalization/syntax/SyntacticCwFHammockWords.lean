import CubicalSignatureAdaptiveRoofLocalization

namespace SyntacticCwF.Hammock

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u v w z

/-- The wide subcategory used for backward horizontal arrows and for
    vertical arrows of a hammock. -/
structure Marking (C : SortCategory.{u,v}) where
  weak : ∀ {X Y : C.Obj}, C.Hom X Y → Prop
  identity : ∀ X, weak (C.id X)
  compose : ∀ {X Y Z} {f : C.Hom X Y} {g : C.Hom Y Z}, weak f → weak g → weak (C.thenDo f g)

inductive Direction
  | forward
  | backward
  deriving DecidableEq

variable {C : SortCategory.{u,v}} (M : Marking C)

def Edge (direction : Direction) (X Y : C.Obj) : Type v :=
  match direction with
  | .forward => C.Hom X Y
  | .backward => { f : C.Hom Y X // M.weak f }

namespace Edge

variable {X Y Z V : C.Obj}

def identity (direction : Direction) (X : C.Obj) : Edge M direction X X :=
  match direction with
  | .forward => C.id X
  | .backward => ⟨C.id X, M.identity X⟩

def join : ∀ {direction}, Edge M direction X Y → Edge M direction Y Z → Edge M direction X Z
  | .forward => C.thenDo
  | .backward => fun f g => ⟨C.thenDo g.val f.val, M.compose g.property f.property⟩

theorem identity_join {direction} (f : Edge M direction X Y) :
    join M (identity M direction X) f = f := by
  cases direction
  · exact C.id_then f
  · exact Subtype.ext (C.then_id f.val)

theorem join_identity {direction} (f : Edge M direction X Y) :
    join M f (identity M direction Y) = f := by
  cases direction
  · exact C.then_id f
  · exact Subtype.ext (C.id_then f.val)

theorem join_assoc {direction} (f : Edge M direction X Y) (g : Edge M direction Y Z)
    (h : Edge M direction Z V) :
    join M (join M f g) h = join M f (join M g h) := by
  cases direction
  · exact C.assoc f g h
  · exact Subtype.ext (C.assoc h.val g.val f.val).symm

section Map

variable {D : SortCategory.{w,z}} (N : Marking D) (F : Functor C D)
  (preserves : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))

def map : ∀ {direction}, Edge M direction X Y → Edge N direction (F.obj X) (F.obj Y)
  | .forward => F.map
  | .backward => fun f => ⟨F.map f.val, preserves f.val f.property⟩

theorem map_identity (direction) (X : C.Obj) :
    map M N F preserves (identity M direction X) = identity N direction (F.obj X) := by
  cases direction
  · exact F.map_id X
  · exact Subtype.ext (F.map_id X)

theorem map_join {direction} (f : Edge M direction X Y) (g : Edge M direction Y Z) :
    map M N F preserves (join M f g) = join N (map M N F preserves f) (map M N F preserves g) := by
  cases direction
  · exact F.map_comp f g
  · exact Subtype.ext (F.map_comp g.val f.val)

end Map
end Edge

/-- A finite composable word of horizontal columns, retaining each
    intermediate object and the direction of each arrow. -/
inductive Word : C.Obj → C.Obj → Type (max u v) where
  | nil (X : C.Obj) : Word X X
  | cons {X Y Z} (direction : Direction) (arrow : Edge M direction X Y) (tail : Word Y Z) : Word X Z

namespace Word

variable {M} {X Y Z V : C.Obj}

def length : ∀ {X Y : C.Obj}, Word M X Y → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ _ tail => tail.length + 1

def append : ∀ {X Y Z : C.Obj}, Word M X Y → Word M Y Z → Word M X Z
  | _, _, _, .nil _, next => next
  | _, _, _, .cons direction arrow tail, next => .cons direction arrow (tail.append next)

@[simp] theorem append_nil (word : Word M X Y) : word.append (.nil Y) = word := by
  induction word with
  | nil => rfl
  | cons direction arrow tail ih => exact congrArg (Word.cons direction arrow) ih

theorem append_assoc (first : Word M X Y) (next : Word M Y Z) (last : Word M Z V) :
    (first.append next).append last = first.append (next.append last) := by
  induction first with
  | nil => rfl
  | cons direction arrow tail ih => exact congrArg (Word.cons direction arrow) (ih next)

/-- The two reductions of a horizontal hammock word, at any position. -/
inductive Step : {X Y : C.Obj} → Word M X Y → Word M X Y → Prop where
  | drop {X Y : C.Obj} (direction : Direction) (tail : Word M X Y) :
      Step (.cons direction (Edge.identity M direction X) tail) tail
  | fuse {X Y Z V : C.Obj} {direction : Direction} (f : Edge M direction X Y) (g : Edge M direction Y Z) (tail : Word M Z V) :
      Step (.cons direction f (.cons direction g tail)) (.cons direction (Edge.join M f g) tail)
  | inside {X Y Z : C.Obj} {direction : Direction} (f : Edge M direction X Y) {first next : Word M Y Z} :
      Step first next → Step (.cons direction f first) (.cons direction f next)

theorem Step.decreases {first next : Word M X Y} (step : Step first next) : next.length < first.length := by
  induction step with
  | drop => exact Nat.lt_succ_self _
  | fuse => exact Nat.lt_succ_self _
  | inside _ _ smaller => exact Nat.succ_lt_succ smaller

theorem Step.append_right {first next : Word M X Y} (step : Step first next) (last : Word M Y Z) :
    Step (first.append last) (next.append last) := by
  induction step with
  | drop direction tail => exact .drop direction (tail.append last)
  | fuse f g tail => exact .fuse f g (tail.append last)
  | inside f _ ih => exact .inside f (ih last)

theorem Step.append_left (first : Word M X Y) {next last : Word M Y Z} (step : Step next last) :
    Step (first.append next) (first.append last) := by
  induction first with
  | nil => exact step
  | cons _ f _ ih => exact .inside f (ih step)

section Map

variable {D : SortCategory.{w,z}} (N : Marking D) (F : Functor C D)
  (preserves : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))

def map : ∀ {X Y : C.Obj}, Word M X Y → Word N (F.obj X) (F.obj Y)
  | _, _, .nil X => .nil (F.obj X)
  | _, _, .cons direction arrow tail => .cons direction (Edge.map M N F preserves arrow) (map tail)

theorem map_append (first : Word M X Y) (next : Word M Y Z) :
    (first.append next).map N F preserves = (first.map N F preserves).append (next.map N F preserves) := by
  induction first with
  | nil => rfl
  | cons direction arrow tail ih => exact congrArg (Word.cons direction (Edge.map M N F preserves arrow)) (ih next)

theorem Step.map {first next : Word M X Y} (step : Step first next) :
    Step (first.map N F preserves) (next.map N F preserves) := by
  induction step with
  | drop direction tail =>
    change Step (.cons direction (Edge.map M N F preserves (Edge.identity M direction _)) (tail.map N F preserves))
      (tail.map N F preserves)
    rw [Edge.map_identity]
    exact .drop _ _
  | fuse f g tail =>
    change Step (.cons _ (Edge.map M N F preserves f) (.cons _ (Edge.map M N F preserves g) (tail.map N F preserves)))
      (.cons _ (Edge.map M N F preserves (Edge.join M f g)) (tail.map N F preserves))
    rw [Edge.map_join]
    exact .fuse _ _ _
  | inside f _ ih => exact .inside (Edge.map M N F preserves f) ih

end Map

end Word
end SyntacticCwF.Hammock
