import CubicalPresheafSigmaKan
import CubicalPresheafLineEquivalence

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe x y u v r s t

namespace DependentSum

variable {new : Presheaf.{x}} {old : Presheaf.{y}}
  {newFirst : Presheaf.{u}} {oldFirst : Presheaf.{v}}
  {newSecond : Presheaf.{r}} {oldSecond : Presheaf.{s}}
  {newFirstOver : Map newFirst new} {oldFirstOver : Map oldFirst old}
  {newSecondOver : Map newSecond newFirst} {oldSecondOver : Map oldSecond oldFirst}
  {change : Map new old}
  (firstMap : FamilyMap newFirstOver oldFirstOver change)
  (secondMap : FamilyMap newSecondOver oldSecondOver firstMap.value)

/-- A map of dependent pairs takes the same whole upper member as the
second comparison, and its outer parameter lies over the external map. -/
def changeFamily :
    FamilyMap (newSecondOver.thenMap newFirstOver) (oldSecondOver.thenMap oldFirstOver) change where
  value := secondMap.value
  over value := (congrArg oldFirstOver.apply (secondMap.over value)).trans (firstMap.over _)

theorem change_firstBox (box : Box (newSecondOver.thenMap newFirstOver) d) :
    firstMap.mapBox (firstBox box) = firstBox ((changeFamily firstMap secondMap).mapBox box) := by
  refine Box.ext_components rfl rfl (secondMap.over box.cap).symm ?_
  intro e sub before after
  exact (secondMap.over (box.side.value sub before)).symm

theorem change_secondBox
    {newFirstKan : Kan Cofibrations.original newFirstOver} {oldFirstKan : Kan Cofibrations.original oldFirstOver}
    (firstPreserves : firstMap.Preserves newFirstKan oldFirstKan)
    (box : Box (newSecondOver.thenMap newFirstOver) d) (allowed : Cofibrations.original.allows box.extent) :
    secondMap.mapBox (secondBox newFirstKan box allowed) =
      secondBox oldFirstKan ((changeFamily firstMap secondMap).mapBox box) allowed := by
  apply Box.ext_components
  · exact (FamilyMap.Preserves.filling firstMap firstPreserves (fun n => Extent.newest_allowed n false)
      (firstBox box) allowed).trans
      (oldFirstKan.cchmFilling.fill_equal (change_firstBox firstMap secondMap box) allowed allowed)
  · rfl
  · rfl
  · intros; rfl

theorem change_preserves
    {newFirstKan : Kan Cofibrations.original newFirstOver} {oldFirstKan : Kan Cofibrations.original oldFirstOver}
    {newSecondKan : Kan Cofibrations.original newSecondOver} {oldSecondKan : Kan Cofibrations.original oldSecondOver}
    (firstPreserves : firstMap.Preserves newFirstKan oldFirstKan)
    (secondPreserves : secondMap.Preserves newSecondKan oldSecondKan) :
    (changeFamily firstMap secondMap).Preserves (composedKan newFirstKan newSecondKan)
      (composedKan oldFirstKan oldSecondKan) := by
  intro d box allowed
  exact (secondPreserves (secondBox newFirstKan box allowed) allowed).trans
    (oldSecondKan.compose_equal (change_secondBox firstMap secondMap firstPreserves box allowed) _ _)

/-- A composite of two pullback squares again has the literal pointwise
lifting property for the total member. -/
def changeLift (firstLift : firstMap.Lift) (secondLift : secondMap.Lift) :
    (changeFamily firstMap secondMap).Lift where
  lift parameter value same :=
    secondLift.lift (firstLift.lift parameter (oldSecondOver.apply value) same) value
      (firstLift.lift_value parameter (oldSecondOver.apply value) same).symm
  lift_parameter parameter value same := by
    change newFirstOver.apply (newSecondOver.apply _) = parameter
    exact (congrArg newFirstOver.apply (secondLift.lift_parameter _ _ _)).trans
      (firstLift.lift_parameter parameter (oldSecondOver.apply value) same)
  lift_value parameter value same := secondLift.lift_value _ value _
  ext sameParameter sameValue := by
    apply secondLift.ext _ sameValue
    apply firstLift.ext sameParameter
    exact ((secondMap.over _).symm.trans (congrArg oldSecondOver.apply sameValue)).trans (secondMap.over _)

theorem change_liftKan
    {newFirstKan : Kan Cofibrations.original newFirstOver} {oldFirstKan : Kan Cofibrations.original oldFirstOver}
    {newSecondKan : Kan Cofibrations.original newSecondOver} {oldSecondKan : Kan Cofibrations.original oldSecondOver}
    (firstLift : firstMap.Lift) (secondLift : secondMap.Lift)
    (firstPreserves : firstMap.Preserves newFirstKan oldFirstKan)
    (secondPreserves : secondMap.Preserves newSecondKan oldSecondKan) :
    composedKan newFirstKan newSecondKan =
      (changeLift firstMap secondMap firstLift secondLift).liftKan (composedKan oldFirstKan oldSecondKan) :=
  (changeLift firstMap secondMap firstLift secondLift).liftKan_unique (composedKan oldFirstKan oldSecondKan)
    (composedKan newFirstKan newSecondKan) (change_preserves firstMap secondMap firstPreserves secondPreserves)

end DependentSum

namespace Displayed

variable {context : Presheaf.{x}} {new : Presheaf.{y}}
  (first : Displayed.{x,u} context) (second : Displayed.{max x u,v} first.total) (change : Map new context)

/-- Both the first displayed family and the second family indexed by its
total space are pulled back along the prescribed parameter map. -/
abbrev reindexedSigma :=
  (first.reindex change).sigma (second.reindex (first.reindexFamilyMap change).value)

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

theorem reindexedSigma_restrict {parameter : new.At d}
    (value : (first.reindexedSigma second change).fibre parameter) (sub : CubeSub d e) :
    HEq ((first.reindexedSigma second change).restrict value sub) ((first.sigma second).restrict value sub) :=
  pair_heq first second (change.natural parameter sub).symm
    (first.reindex_restrict_heq change value.1 sub)
    (second.reindex_restrict_heq (first.reindexFamilyMap change).value value.2 sub)

theorem sigma_reindex :
    first.reindexedSigma second change = (first.sigma second).reindex change := by
  apply ext_fields (left := first.reindexedSigma second change) (right := (first.sigma second).reindex change)
    (fun _ => rfl)
  intro d e parameter value next same sub
  cases same
  exact (reindexedSigma_restrict first second change value sub).trans
    ((first.sigma second).reindex_restrict_heq change value sub).symm

def reindexedSigmaMap :
    FamilyMap (first.reindexedSigma second change).projection (first.sigma second).projection change where
  value :=
    { apply := fun value => ⟨change.apply value.1, value.2⟩
      natural value sub :=
        Sigma.ext (change.natural value.1 sub) (reindexedSigma_restrict first second change value.2 sub).symm }
  over _ := rfl

private theorem transport_heq {A B : Type t} (same : A = B) (value : A) :
    HEq (cast same value) value := by
  cases same
  rfl

private theorem pair_second {A : Type x} {B : A → Type t} {left right : Sigma B}
    (same : left = right) : HEq left.2 right.2 := by
  cases same
  rfl

/-- Recover a reindexed pair from the new parameter and its old pair.
Both components are carried by the same dependent fibre equality. -/
def reindexedSigmaLift : (first.reindexedSigmaMap second change).Lift where
  lift parameter value same :=
    ⟨parameter, cast (congrArg (first.sigma second).fibre same) value.2⟩
  lift_parameter _ _ _ := rfl
  lift_value parameter value same := by
    change (⟨change.apply parameter, cast (congrArg (first.sigma second).fibre same) value.2⟩ :
      (first.sigma second).total.At _) = value
    exact Sigma.ext same.symm (transport_heq _ _)
  ext := by
    intro d left right parameters values
    have fields := pair_second (B := fun parameter : context.At d => (first.sigma second).fibre parameter) values
    exact Sigma.ext parameters fields

theorem reindexedSigmaMap_nested (box : Box (first.reindexedSigma second change).projection d) :
    (first.sigmaNested second).mapBox ((first.reindexedSigmaMap second change).mapBox box) =
      (DependentSum.changeFamily (first.reindexFamilyMap change)
        (second.reindexFamilyMap (first.reindexFamilyMap change).value)).mapBox
        (((first.reindex change).sigmaNested (second.reindex (first.reindexFamilyMap change).value)).mapBox box) := by
  apply Box.ext_components rfl rfl rfl
  intros
  rfl

end Displayed

namespace Fibrant

variable {context : Presheaf.{x}} {new : Presheaf.{y}}
  (first : Fibrant.{x,u} context) (second : Fibrant.{max x u,v} first.family.total) (change : Map new context)

/-- The displayed sum with the chosen two-stage composition. -/
def sigma : Fibrant.{x,max u v} context where
  family := first.family.sigma second.family
  kan := first.family.sigmaKan second.family first.kan second.kan

abbrev reindexedSigma :=
  (first.reindex change).sigma (second.reindex (first.family.reindexFamilyMap change).value)

theorem reindexedSigma_preserves :
    (first.family.reindexedSigmaMap second.family change).Preserves
      (first.reindexedSigma second change).kan (first.sigma second).kan := by
  intro d box allowed
  let firstMap := first.family.reindexFamilyMap change
  let secondMap := second.family.reindexFamilyMap firstMap.value
  let changeMap := DependentSum.changeFamily firstMap secondMap
  let oldNested := first.family.sigmaNested second.family
  let newNested := (first.reindex change).family.sigmaNested (second.reindex firstMap.value).family
  let oldKan := DependentSum.composedKan first.kan second.kan
  let newKan := DependentSum.composedKan (first.reindex change).kan (second.reindex firstMap.value).kan
  let map := first.family.reindexedSigmaMap second.family change
  have newChosen := ((first.reindex change).family.sigmaNestedLift (second.reindex firstMap.value).family).liftKan_preserves
    newKan box allowed
  have oldChosen := (first.family.sigmaNestedLift second.family).liftKan_preserves
    oldKan (map.mapBox box) allowed
  have rawChosen := DependentSum.change_preserves firstMap secondMap (first.reindex_preserves change)
    (second.reindex_preserves firstMap.value) (newNested.mapBox box) allowed
  have nestedSame :
      oldNested.value.apply (map.value.apply ((first.reindexedSigma second change).kan.compose box allowed)) =
        oldNested.value.apply ((first.sigma second).kan.compose (map.mapBox box) allowed) :=
    (congrArg changeMap.value.apply newChosen).trans (rawChosen.trans
      ((oldKan.compose_equal (first.family.reindexedSigmaMap_nested second.family change box).symm allowed allowed).trans
        oldChosen.symm))
  exact congrArg (fun value : second.family.total.At d =>
    (⟨value.1.1, ⟨value.1.2, value.2⟩⟩ : (first.sigma second).family.total.At d)) nestedSame

theorem reindexedSigma_liftKan :
    (first.reindexedSigma second change).kan =
      (first.family.reindexedSigmaLift second.family change).liftKan (first.sigma second).kan :=
  (first.family.reindexedSigmaLift second.family change).liftKan_unique (first.sigma second).kan
    (first.reindexedSigma second change).kan (first.reindexedSigma_preserves second change)

/-- Pullback along any parameter map commutes with forming the fibrant sum.
The equality includes the actual chosen composition on every open box. -/
theorem sigma_reindex :
    first.reindexedSigma second change = (first.sigma second).reindex change := by
  let original := first.sigma second
  refine original.equal_over (left := original.reindex change) (right := first.reindexedSigma second change)
    (first.family.sigma_reindex second.family change).symm
    (original.family.reindexFamilyMap change) (first.family.reindexedSigmaMap second.family change)
    ?_ (original.family.reindexLift change) (original.reindex_preserves change)
    (first.reindexedSigma_preserves second change) |>.symm
  intro d parameter left right same
  exact Sigma.ext rfl same

end Fibrant

end NatCubical.Glue.Sections
