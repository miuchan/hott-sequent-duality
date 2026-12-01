import CubicalRelativeTypes

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe w u v

namespace DependentSum

variable {context : Presheaf.{w}} {firstFamily : Presheaf.{u}} {secondFamily : Presheaf.{v}}
  {first : Map firstFamily context} {second : Map secondFamily firstFamily}

def projectsFirst (first : Map firstFamily context) (second : Map secondFamily firstFamily) :
    FamilyMap (second.thenMap first) first (Map.identityMap context) :=
  ⟨second, fun _ => rfl⟩

def firstBox (box : Box (second.thenMap first) d) : Box first d :=
  (projectsFirst first second).mapBox box

/-- Use the entire selected first projection filler as the index line of
the second projection, leaving its actual cap and whole side in place. -/
def secondBox (firstKan : Kan Cofibrations.original first)
    (box : Box (second.thenMap first) d) (allowed : Cofibrations.original.allows box.extent) :
    Box second d where
  parameter := firstKan.cchmFilling.fill (firstBox box) allowed
  extent := box.extent
  cap := box.cap
  side := box.side
  capAt := (firstKan.cchmFilling.lower (firstBox box) allowed).symm
  sideAt sub active := (firstKan.cchmFilling.onSide (firstBox box) allowed sub active).symm
  lower := box.lower

theorem secondBox_pull (firstKan : Kan Cofibrations.original first)
    (box : Box (second.thenMap first) d) (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) :
    (secondBox firstKan box allowed).pull sub =
      secondBox firstKan (box.pull sub) (Cofibrations.original.pull allowed sub) := by
  apply Box.ext_components
  · exact (firstKan.cchmFilling.natural (firstBox box) allowed sub).trans
      (firstKan.cchmFilling.fill_equal ((projectsFirst first second).mapBox_pull box sub)
        (Cofibrations.original.pull allowed sub) (Cofibrations.original.pull allowed sub))
  · rfl
  · rfl
  · intros; rfl

/-- Chosen CCHM composition for the composite of two actual dependent
projections. The second call is made on the first fill, not its endpoint. -/
def composedKan (firstKan : Kan Cofibrations.original first)
    (secondKan : Kan Cofibrations.original second) :
    Kan Cofibrations.original (second.thenMap first) where
  compose box allowed := secondKan.compose (secondBox firstKan box allowed) allowed
  atUpper box allowed := by
    have firstCoordinate := (secondKan.atUpper (secondBox firstKan box allowed) allowed).trans
      (firstKan.cchmFilling.upper (firstBox box) allowed)
    exact (congrArg first.apply firstCoordinate).trans (firstKan.atUpper (firstBox box) allowed)
  natural box allowed sub := (secondKan.natural (secondBox firstKan box allowed) allowed sub).trans
    (secondKan.compose_equal (secondBox_pull firstKan box allowed sub) _ _)
  full box allowed active := secondKan.full (secondBox firstKan box allowed) allowed active

theorem projectsFirst_preserves (firstKan : Kan Cofibrations.original first)
    (secondKan : Kan Cofibrations.original second) :
    (projectsFirst first second).Preserves (composedKan firstKan secondKan) firstKan := by
  intro d box allowed
  exact (secondKan.atUpper (secondBox firstKan box allowed) allowed).trans
    (firstKan.cchmFilling.upper (firstBox box) allowed)

end DependentSum

namespace Displayed

variable {context : Presheaf.{w}} (first : Displayed.{w,u} context)
  (second : Displayed.{max w u,v} first.total)

private theorem pair_heq {d : Nat} {parameter next : context.At d}
    {left : first.fibre parameter} {right : first.fibre next}
    {value : second.fibre ⟨parameter, left⟩} {after : second.fibre ⟨next, right⟩}
    (same : parameter = next) (heads : HEq left right) (tails : HEq value after) :
    HEq (⟨left, value⟩ : Sigma fun head : first.fibre parameter => second.fibre ⟨parameter, head⟩)
      (⟨right, after⟩ : Sigma fun head : first.fibre next => second.fibre ⟨next, head⟩) := by
  subst next
  cases heads
  cases tails
  rfl

/-- The dependent sum has the actual paired fibre, with restriction of
the second component over the restricted first component. -/
def sigma : Displayed.{w,max u v} context where
  fibre parameter := Sigma fun head : first.fibre parameter => second.fibre ⟨parameter, head⟩
  restrict value sub := ⟨first.restrict value.1 sub, second.restrict value.2 sub⟩
  identity {_d parameter} value :=
    pair_heq first second (context.identity parameter) (first.identity value.1) (second.identity value.2)
  compose {_d _e _f parameter} value firstMap nextMap :=
    pair_heq first second (context.compose parameter firstMap nextMap)
      (first.compose value.1 firstMap nextMap) (second.compose value.2 firstMap nextMap)
  congruent {_d _e parameter} value _ _ same :=
    pair_heq first second (context.congruent parameter same)
      (first.congruent value.1 same) (second.congruent value.2 same)

def sigmaNested :
    FamilyMap (first.sigma second).projection (second.projection.thenMap first.projection)
      (Map.identityMap context) where
  value :=
    { apply := fun value => ⟨⟨value.1, value.2.1⟩, value.2.2⟩
      natural _ _ := rfl }
  over _ := rfl

def sigmaNestedLift : (first.sigmaNested second).Lift where
  lift parameter value equation := ⟨value.1.1, ⟨value.1.2, value.2⟩⟩
  lift_parameter _ _ equation := equation
  lift_value _ _ _ := rfl
  ext _ same := by
    exact congrArg (fun value : second.total.At _ => (⟨value.1.1, ⟨value.1.2, value.2⟩⟩ :
      (first.sigma second).total.At _)) same

def sigmaKan (firstKan : Kan Cofibrations.original first.projection)
    (secondKan : Kan Cofibrations.original second.projection) :
    Kan Cofibrations.original (first.sigma second).projection :=
  (first.sigmaNestedLift second).liftKan (DependentSum.composedKan firstKan secondKan)

theorem sigmaKan_nested (firstKan : Kan Cofibrations.original first.projection)
    (secondKan : Kan Cofibrations.original second.projection)
    (box : Box (first.sigma second).projection d) (allowed : Cofibrations.original.allows box.extent) :
    (first.sigmaNested second).value.apply ((first.sigmaKan second firstKan secondKan).compose box allowed) =
      secondKan.compose (DependentSum.secondBox firstKan ((first.sigmaNested second).mapBox box) allowed) allowed :=
  (first.sigmaNestedLift second).liftKan_preserves (DependentSum.composedKan firstKan secondKan) box allowed

theorem sigmaKan_first (firstKan : Kan Cofibrations.original first.projection)
    (secondKan : Kan Cofibrations.original second.projection)
    (box : Box (first.sigma second).projection d) (allowed : Cofibrations.original.allows box.extent) :
    let value := (first.sigmaKan second firstKan secondKan).compose box allowed
    (⟨value.1, value.2.1⟩ : first.total.At d) =
      firstKan.compose (DependentSum.firstBox ((first.sigmaNested second).mapBox box)) allowed := by
  exact (congrArg second.projection.apply (sigmaKan_nested first second firstKan secondKan box allowed)).trans
    (DependentSum.projectsFirst_preserves firstKan secondKan ((first.sigmaNested second).mapBox box) allowed)

end Displayed

end NatCubical.Glue.Sections
