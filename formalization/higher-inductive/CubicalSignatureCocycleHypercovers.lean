import CubicalSignatureOperationalHypercovers
import CubicalSignatureGuardedCarrierReflection

namespace NatCubical.Glue.Sections.SignatureCocycleHypercovers

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem Pullback)
open RoofLocalization (Functor)
open GuardedCarrierReflection (mapInverse)

universe u v

noncomputable section

variable {D : SortCategory.{u,v}} (W : ∀ {A B : D.Obj}, D.Hom A B → Prop) {X Y : D.Obj}

/-- Keep the actual apex and the actual arrow of each strict refinement. -/
def apexFunctor (X Y : D.Obj) : Functor (Cocycle.category W X Y) D where
  obj roof := roof.apex
  map arrow := arrow.value
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Mark a strict refinement by the inherited mark on its apex map. -/
abbrev marked {R T : Cocycle W X Y} (arrow : Cocycle.Refinement W R T) := W arrow.value

variable (system : HypercoverSystem (D := D) W)
  {R T U : Cocycle W X Y} (first : Cocycle.Refinement W R U) (next : Cocycle.Refinement W T U)
  (covered : marked W next)

private abbrev pulled := (system.baseChange first.value next.value covered).val

private def common : Cocycle W X Y :=
  ⟨(pulled W system first next covered).apex, D.thenDo (pulled W system first next covered).left R.left,
    D.thenDo (pulled W system first next covered).left R.right,
    system.composition (system.baseChange first.value next.value covered).property R.cover⟩

private theorem endpoint {A : D.Obj} (r : D.Hom R.apex A) (t : D.Hom T.apex A) (u : D.Hom U.apex A)
    (readsFirst : D.thenDo first.value u = r) (readsNext : D.thenDo next.value u = t) :
    D.thenDo (pulled W system first next covered).right t = D.thenDo (pulled W system first next covered).left r := by
  let q := pulled W system first next covered
  exact (congrArg (D.thenDo q.right) readsNext.symm).trans
    ((D.assoc _ _ _).symm.trans ((congrArg (fun map => D.thenDo map u) q.square.symm).trans
      ((D.assoc _ _ _).trans (congrArg (D.thenDo q.left) readsFirst))))

private def toFirst : Cocycle.Refinement W (common W system first next covered) R :=
  ⟨(pulled W system first next covered).left, rfl, rfl⟩

private def toNext : Cocycle.Refinement W (common W system first next covered) T :=
  ⟨(pulled W system first next covered).right,
    endpoint W system first next covered R.left T.left U.left first.left next.left,
    endpoint W system first next covered R.right T.right U.right first.right next.right⟩

private def lift {V : Cocycle W X Y} (p : Cocycle.Refinement W V R) (q : Cocycle.Refinement W V T)
    (agrees : (Cocycle.category W X Y).thenDo p first = (Cocycle.category W X Y).thenDo q next) :
    Cocycle.Refinement W V (common W system first next covered) := by
  let shell := pulled W system first next covered
  let square := congrArg Cocycle.Refinement.value agrees
  let leg := shell.lift p.value q.value square
  refine ⟨leg, ?_, ?_⟩
  · exact (D.assoc _ _ _).symm.trans
      ((congrArg (fun map => D.thenDo map R.left) (shell.lift_left p.value q.value square)).trans p.left)
  · exact (D.assoc _ _ _).symm.trans
      ((congrArg (fun map => D.thenDo map R.right) (shell.lift_left p.value q.value square)).trans p.right)

/-- Pull back strict refinements while keeping both original marked roof legs
    and the full universal property. -/
def pullback : Pullback (D := Cocycle.category W X Y) first next where
  apex := common W system first next covered
  left := toFirst W system first next covered
  right := toNext W system first next covered
  square := Cocycle.Refinement.ext _ (pulled W system first next covered).square
  lift := lift W system first next covered
  lift_left p q agrees := Cocycle.Refinement.ext _
    ((pulled W system first next covered).lift_left p.value q.value (congrArg Cocycle.Refinement.value agrees))
  lift_right p q agrees := Cocycle.Refinement.ext _
    ((pulled W system first next covered).lift_right p.value q.value (congrArg Cocycle.Refinement.value agrees))
  unique p q agrees other left right := Cocycle.Refinement.ext _
    ((pulled W system first next covered).unique p.value q.value (congrArg Cocycle.Refinement.value agrees) other.value
      (congrArg Cocycle.Refinement.value left) (congrArg Cocycle.Refinement.value right))

theorem pullback_marked : marked W (pullback W system first next covered).left :=
  (system.baseChange first.value next.value covered).property

/-- Roof categories inherit the hypercover calculus on refinements whose
    actual apex maps are marked. -/
def hypercovers (X Y : D.Obj) : HypercoverSystem (D := Cocycle.category W X Y) (marked W) where
  identities R := system.identities R.apex
  composition before after := system.composition before after
  isomorphisms := fun ⟨inverse⟩ => system.isomorphisms ⟨mapInverse (apexFunctor W X Y) inverse⟩
  baseChange first next covered :=
    ⟨pullback W system first next covered, pullback_marked W system first next covered⟩

end
end NatCubical.Glue.Sections.SignatureCocycleHypercovers
