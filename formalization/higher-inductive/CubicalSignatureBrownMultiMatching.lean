import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMultiMatching

open BoundSides (CubeSub)
open BrownDenominators

universe m

section Products

variable {I : Type m} {A B : I → Presheaf.{m}}

def product (A : I → Presheaf.{m}) : Presheaf.{m} where
  At d := ∀ slot, (A slot).At d
  restrict value change slot := (A slot).restrict (value slot) change
  identity value := funext fun slot => (A slot).identity (value slot)
  compose value first next := funext fun slot => (A slot).compose (value slot) first next
  congruent := by
    intro d e value first next same
    exact funext fun slot => (A slot).congruent (value slot) same

def productMap (f : ∀ slot, Map (A slot) (B slot)) : Map (product A) (product B) where
  apply value slot := (f slot).apply (value slot)
  natural value change := funext fun slot => (f slot).natural (value slot) change

private def coordinate (slot : I) : Map (product A) (A slot) :=
  ⟨fun value => value slot, fun _ _ => rfl⟩

variable {cof : Cofibrations} {f : ∀ slot, Map (A slot) (B slot)}

/-- Filling takes place at the same prescribed face and substitution
in every input, for an arbitrary small family of earlier indices. -/
def uniformProduct (fill : ∀ slot, UniformFillers (over := f slot) cof) :
    UniformFillers (over := productMap f) cof where
  lifts extent allowed base boundary overCube := by
    let witnesses (slot : I) := (fill slot).lifts extent allowed (base slot)
      (CubeLifting.mapPartial (coordinate slot) boundary)
      (fun move visible => congrFun (overCube move visible) slot)
    exact ⟨fun slot => (witnesses slot).value, funext fun slot => (witnesses slot).over,
      fun move visible => funext fun slot => (witnesses slot).agrees move visible⟩
  natural allowed base boundary overCube change nextOver := by
    apply funext
    intro slot
    exact (fill slot).natural allowed (base slot) (CubeLifting.mapPartial (coordinate slot) boundary)
      (fun move visible => congrFun (overCube move visible) slot)
      change (fun move visible => congrFun (nextOver move visible) slot)

end Products

section Matching

variable {J : SortCategory.{m,m}} {X Y : Diagram.{m,m,m} J} (f : DiagramMap X Y)
  {sort : J.Obj} {I : Type m} (earlier : I → J.Obj) (arrows : ∀ slot, J.Hom sort (earlier slot))

def tuple (X : Diagram.{m,m,m} J) :
    Map (X.carrier sort) (product fun slot => X.carrier (earlier slot)) where
  apply value slot := (X.arrow (arrows slot)).apply value
  natural value change := funext fun slot => (X.arrow (arrows slot)).natural value change

abbrev indexMap := productMap (fun slot => f.component (earlier slot))

/-- A total value lies over a tuple of earlier values. Commutativity
is obtained from the existing typed projections of the diagram. -/
def relativeMatching :
    Map (X.carrier sort) ((indexMap f earlier).pullback (tuple earlier arrows Y)) where
  apply value := ⟨((f.component sort).apply value, (tuple earlier arrows X).apply value),
    funext fun slot => (f.commutes (arrows slot) value).symm⟩
  natural value change := Subtype.ext (Prod.ext ((f.component sort).natural value change)
    ((tuple earlier arrows X).natural value change))

theorem relativeMatching_factor :
    (relativeMatching f earlier arrows).thenMap ((indexMap f earlier).pullbackProjection (tuple earlier arrows Y)) =
      f.component sort := Map.equal_of_apply_eq fun {_} _ => rfl

def matchingUniform (matching : UniformFillers (over := relativeMatching f earlier arrows) Cofibrations.original)
    (indices : ∀ slot, UniformFillers (over := f.component (earlier slot)) Cofibrations.original) :
    UniformFillers (over := f.component sort) Cofibrations.original :=
  relativeMatching_factor f earlier arrows ▸ matching.compose ((uniformProduct indices).pullback (tuple earlier arrows Y))

end Matching

section Schedules

variable {J : SortCategory.{m,m}} {X Y : Diagram.{m,m,m} J} (f : DiagramMap X Y)
  (Base : J.Obj → Prop) (Slots : J.Obj → Type m) (earlier : ∀ sort, Slots sort → J.Obj)
  (arrows : ∀ sort slot, J.Hom sort (earlier sort slot))

/-- The dependency tree may have arbitrary small branching. Every
branch is justified inductively by a base or matching certificate. -/
inductive Schedule : J.Obj → Type m
  | base (sort : J.Obj) : Base sort → Schedule sort
  | dependent (sort : J.Obj) : (∀ slot, Schedule (earlier sort slot)) → Schedule sort

def Schedule.fill
    (base : ∀ sort, Base sort → UniformFillers (over := f.component sort) Cofibrations.original)
    (matching : ∀ sort, UniformFillers (over := relativeMatching f (earlier sort) (arrows sort)) Cofibrations.original) :
    ∀ {sort}, Schedule Base Slots earlier sort → UniformFillers (over := f.component sort) Cofibrations.original
  | _, .base sort accepted => base sort accepted
  | _, .dependent sort previous => matchingUniform f (earlier sort) (arrows sort) (matching sort)
    (fun slot => Schedule.fill base matching (previous slot))

def Schedule.leftLeg
    (base : ∀ sort, Base sort → UniformFillers (over := f.component sort) Cofibrations.original)
    (matching : ∀ sort, UniformFillers (over := relativeMatching f (earlier sort) (arrows sort)) Cofibrations.original)
    (schedule : ∀ sort, Schedule Base Slots earlier sort) : LeftLeg Cofibrations.original f :=
  fun sort => (Schedule.fill f Base Slots earlier arrows base matching (schedule sort)).lifts

end Schedules

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMultiMatching
