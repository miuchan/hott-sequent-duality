import CubicalSignatureNativeUniverseRoofs

namespace NatCubical.Glue.Sections.SignatureNativePointedRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback HypercoverSystem Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality
  (Initial centerCocycle centerRefinement nerveContraction)

universe u

noncomputable section

/-- A model of a native universe and one point in that universe, over a fixed external base. -/
structure Model (B : Context.{u}) where
  family : SignatureNativeUniverseRoofs.Model B
  point : Map B family.family.total
  sectionAt : ∀ {d} (parameter : B.At d), family.family.projection.apply (point.apply parameter) = parameter

variable {B : Context.{u}} {source middle target : Model B}

/-- The actual fibre map preserves the actual named point by equality. -/
structure Arrow (source target : Model B) where
  value : SignatureNativeUniverseRoofs.Arrow source.family target.family
  point_eq : source.point.thenMap value.value = target.point

namespace Arrow

theorem ext {a b : Arrow source target} (same : a.value = b.value) : a = b := by
  cases a
  cases b
  cases same
  rfl

def id (model : Model B) : Arrow model model :=
  ⟨FamilyMap.identityFamily model.family.family.projection, rfl⟩

def thenMap (first : Arrow source middle) (next : Arrow middle target) : Arrow source target :=
  ⟨first.value.thenFamily next.value,
    (congrArg (fun point => point.thenMap next.value.value) first.point_eq).trans next.point_eq⟩

end Arrow

def category (B : Context.{u}) : SortCategory where
  Obj := Model B
  Hom := Arrow
  id := Arrow.id
  thenDo := Arrow.thenMap
  id_then _ := Arrow.ext (FamilyMap.equal_of_value_eq fun _ => rfl)
  then_id _ := Arrow.ext (FamilyMap.equal_of_value_eq fun _ => rfl)
  assoc _ _ _ := Arrow.ext (FamilyMap.equal_of_value_eq fun _ => rfl)

/-- A strict pointed map is marked precisely when its underlying map has uniform original-face lifts. -/
def Marked (arrow : Arrow source target) : Prop :=
  SignatureNativeUniverseRoofs.Marked arrow.value

abbrev Roof (source target : Model B) := Cocycle (D := category B) Marked source target

abbrev Refinement {source target : Model B} (before after : Roof source target) :=
  Cocycle.Refinement (D := category B) Marked before after

def roofs (source target : Model B) : SortCategory := Cocycle.category (D := category B) Marked source target

section UnitFamily

private def unitDisplay (B : Context.{u}) : Displayed.{u+1,u} B where
  fibre _ := PUnit.{u+1}
  restrict _ _ := PUnit.unit
  identity value := by cases value; rfl
  compose _ _ _ := HEq.rfl
  congruent := by intros; exact HEq.rfl

/-- A small presentation of the identity projection over the actual external base. -/
def unitFamily (B : Context.{u}) : SignatureNativeUniverseRoofs.Model B where
  family := unitDisplay B
  kan := {
    compose box _ := ⟨box.upper, PUnit.unit⟩
    atUpper _ _ := rfl
    natural box _ sub := Sigma.ext (Box.end_restrict box.parameter sub true) HEq.rfl
    full box _ active := by
      have base := box.sideAt CubeSub.identity active
      rw [cube_lift_identity, B.identity] at base
      exact Sigma.ext (congrArg (fun name => B.restrict name (CubeSub.close true)) base.symm)
        (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _)) }

def unit (B : Context.{u}) : Model B where
  family := unitFamily B
  point := ⟨fun parameter => ⟨parameter, PUnit.unit⟩, fun _ _ => rfl⟩
  sectionAt _ := rfl

private theorem unit_point {d : Nat} (point : (unitFamily B).family.total.At d) : (unit B).point.apply point.1 = point :=
  Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))

def Model.pointArrow (model : Model B) : SignatureNativeUniverseRoofs.Arrow (unitFamily B) model.family :=
  ⟨(unitFamily B).family.projection.thenMap model.point, fun point => model.sectionAt point.1⟩

theorem Arrow.pointArrow_then (arrow : Arrow source target) : source.pointArrow.thenFamily arrow.value = target.pointArrow :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun name => name.apply point.1) arrow.point_eq

def fromUnit (model : Model B) : Arrow (unit B) model := ⟨model.pointArrow, rfl⟩

theorem fromUnit_unique (model : Model B) (other : Arrow (unit B) model) : other = fromUnit model := by
  apply Arrow.ext
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg other.value.value.apply (unit_point point)).symm.trans
    (congrArg (fun name => name.apply point.1) other.point_eq)

/-- There is precisely one strict pointed map from the identity family. -/
def initial (B : Context.{u}) : Initial (D := category B) (unit B) :=
  ⟨fromUnit, fromUnit_unique⟩

end UnitFamily

section PointedPullbacks

variable (a : Arrow source target) (b : Arrow middle target)

/-- The two actual named points determine the unique point of the original
    unpointed pullback. The strict lifted cone is characterized by that point. -/
def liftPullback (original : Pullback (D := SignatureNativeUniverseRoofs.category B) a.value b.value) :
    Pullback (D := category B) a b := by
  let check : source.pointArrow.thenFamily a.value = middle.pointArrow.thenFamily b.value :=
    a.pointArrow_then.trans b.pointArrow_then.symm
  let chosen := original.lift source.pointArrow middle.pointArrow check
  let apex : Model B := ⟨original.apex, (unit B).point.thenMap chosen.value, fun point => chosen.over ((unit B).point.apply point)⟩
  let left : Arrow apex source := ⟨original.left,
    congrArg (fun arrow : SignatureNativeUniverseRoofs.Arrow (unitFamily B) source.family => (unit B).point.thenMap arrow.value)
      (original.lift_left source.pointArrow middle.pointArrow check)⟩
  let right : Arrow apex middle := ⟨original.right,
    congrArg (fun arrow : SignatureNativeUniverseRoofs.Arrow (unitFamily B) middle.family => (unit B).point.thenMap arrow.value)
      (original.lift_right source.pointArrow middle.pointArrow check)⟩
  let lift {probe : Model B} (p : Arrow probe source) (q : Arrow probe middle)
      (same : p.thenMap a = q.thenMap b) : Arrow probe apex := by
    let underlying := congrArg Arrow.value same
    let whole := original.lift p.value q.value underlying
    have toLeft : (probe.pointArrow.thenFamily whole).thenFamily original.left = source.pointArrow :=
      (congrArg probe.pointArrow.thenFamily (original.lift_left p.value q.value underlying)).trans p.pointArrow_then
    have toRight : (probe.pointArrow.thenFamily whole).thenFamily original.right = middle.pointArrow :=
      (congrArg probe.pointArrow.thenFamily (original.lift_right p.value q.value underlying)).trans q.pointArrow_then
    let unique := original.unique source.pointArrow middle.pointArrow check (probe.pointArrow.thenFamily whole) toLeft toRight
    exact ⟨whole, congrArg
      (fun arrow : SignatureNativeUniverseRoofs.Arrow (unitFamily B) original.apex => (unit B).point.thenMap arrow.value) unique⟩
  exact ⟨apex, left, right, Arrow.ext original.square, lift,
    fun p q same => Arrow.ext (original.lift_left p.value q.value (congrArg Arrow.value same)),
    fun p q same => Arrow.ext (original.lift_right p.value q.value (congrArg Arrow.value same)),
    fun p q same other left right => Arrow.ext (original.unique p.value q.value (congrArg Arrow.value same)
      other.value (congrArg Arrow.value left) (congrArg Arrow.value right))⟩

def chosenPullback (uniform : UniformFillers (over := b.value.value) Cofibrations.original) :
    Pullback (D := category B) a b :=
  liftPullback a b (SignatureNativeUniverseRoofs.chosenPullback a.value b.value uniform)

theorem chosenPullback_marked (uniform : UniformFillers (over := b.value.value) Cofibrations.original) :
    Marked (chosenPullback a b uniform).left :=
  ⟨SignatureNativeUniverseRoofs.pullbackUniform a.value b.value uniform⟩

end PointedPullbacks

namespace Marked

theorem identity (model : Model B) : Marked (Arrow.id model) :=
  SignatureNativeUniverseRoofs.Marked.identity model.family

theorem thenMap {a : Arrow source middle} {b : Arrow middle target} (first : Marked a) (next : Marked b) :
    Marked (a.thenMap b) :=
  SignatureNativeUniverseRoofs.Marked.thenMap first next

theorem ofInverse {arrow : Arrow source target} (inverse : Inverse (E := category B) arrow) : Marked arrow :=
  SignatureNativeUniverseRoofs.Marked.ofInverse
    ⟨inverse.inv.value, congrArg Arrow.value inverse.forward_inv, congrArg Arrow.value inverse.inv_forward⟩

end Marked

/-- Original-face markings admit the exact pointed pullbacks required by the actual roof category. -/
def hypercovers (B : Context.{u}) : HypercoverSystem (D := category B) Marked where
  identities := Marked.identity
  composition := Marked.thenMap
  isomorphisms found := found.elim Marked.ofInverse
  baseChange a b covered :=
    let witness := Classical.choice covered
    ⟨chosenPullback a b witness, chosenPullback_marked a b witness⟩

def components (B : Context.{u}) : SortCategory := SignatureHypercoverLocalization.category (hypercovers B)

def includeGraphs (B : Context.{u}) : Functor (category B) (components B) :=
  SignatureHypercoverLocalization.includeGraphs (hypercovers B)

/-- The actual pointed roof nerve out of the identity family contracts at the graph of its unique map. -/
def initialRoofContraction (target : Model B) :=
  nerveContraction (initial B) Marked (Marked.identity (unit B)) target

end
end NatCubical.Glue.Sections.SignatureNativePointedRoofs
