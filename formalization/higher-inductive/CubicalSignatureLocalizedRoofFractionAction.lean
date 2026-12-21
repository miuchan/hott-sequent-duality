import CubicalSignatureLocalizedRoofWordDescent

namespace NatCubical.Glue.Sections.SignatureLocalizedRoofFractionAction

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open SignatureLocalizedRoofRefinements (originalAmbient)
open SignatureLocalizedRoofWordDescent (Roof postcompose postcompose_reads read_equal)

universe u v x y

noncomputable section

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}} (present : Functor S C)
  (marked : ∀ {X Y}, C.Hom X Y → Prop) (system : HypercoverSystem marked)
  (weak : ∀ {X Y}, S.Hom X Y → Prop)
  (agrees : ∀ {X Y} (a : S.Hom X Y), marked (present.map a) ↔ weak a)

private abbrev source := Localization.category (D := S) weak

variable
  (read : ∀ {X Y : S.Obj}, Roof present marked X Y → (source weak).Hom X Y)
  (refine : ∀ {X Y : S.Obj} {first next : Roof present marked X Y},
    Cocycle.Refinement marked first next → read first = read next)

include system agrees refine in
/-- To test the forward roof action on a strict source arrow, it
    suffices to test the two strict legs of any roof representing it in
    the original marked localization. The left leg is cancelled using
    its actual designated inverse. -/
theorem from_fraction {X Y Z : S.Obj} (before : Roof present marked X Y)
    (arrow : S.Hom Y Z) (factor : Cocycle weak Y Z)
    (reads : (Localization.includeMaps weak).map arrow = Localization.fraction weak factor)
    (onLeft : ∀ {A : S.Obj} (r : Roof present marked A factor.apex),
      read (postcompose present marked r factor.left) =
        (source weak).thenDo (read r) ((Localization.includeMaps weak).map factor.left))
    (onRight : ∀ {A : S.Obj} (r : Roof present marked A factor.apex),
      read (postcompose present marked r factor.right) =
        (source weak).thenDo (read r) ((Localization.includeMaps weak).map factor.right)) :
    read (postcompose present marked before arrow) =
      (source weak).thenDo (read before) ((Localization.includeMaps weak).map arrow) := by
  let ambient := Localization.category (D := C) marked
  let L := source weak
  let image := originalAmbient present marked weak agrees
  let q := Localization.includeMaps weak
  let p := Localization.includeMaps marked
  let denom := Localization.inverts weak factor.left factor.cover
  let mapped := mapInverse image denom
  let front := ambient.thenDo (Localization.fraction marked before) mapped.inv
  obtain ⟨prior, exactPrior⟩ : ∃ r : Roof present marked X factor.apex, Localization.fraction marked r = front :=
    Localization.fraction_surjective marked system front
  have left_ambient : Localization.fraction marked (postcompose present marked prior factor.left) =
      Localization.fraction marked before :=
    (postcompose_reads present marked prior factor.left).trans
      ((congrArg (fun f => ambient.thenDo f (p.map (present.map factor.left))) exactPrior).trans
        ((ambient.assoc _ _ _).trans
          ((congrArg (ambient.thenDo (Localization.fraction marked before)) mapped.inv_forward).trans
            (ambient.then_id _))))
  have right_map : ambient.thenDo mapped.inv (p.map (present.map factor.right)) = p.map (present.map arrow) :=
    (image.map_comp denom.inv (q.map factor.right)).symm.trans (congrArg image.map reads.symm)
  have right_ambient : Localization.fraction marked (postcompose present marked prior factor.right) =
      Localization.fraction marked (postcompose present marked before arrow) :=
    (postcompose_reads present marked prior factor.right).trans
      ((congrArg (fun f => ambient.thenDo f (p.map (present.map factor.right))) exactPrior).trans
        ((ambient.assoc _ _ _).trans
          ((congrArg (ambient.thenDo (Localization.fraction marked before)) right_map).trans
            (postcompose_reads present marked before arrow).symm)))
  have comparison : read prior = L.thenDo (read before) denom.inv := by
    apply Inverse.cancel_right denom
    exact (onLeft prior).symm.trans
      ((read_equal present marked system weak read refine left_ambient).trans
        ((L.assoc _ _ _).trans ((congrArg (L.thenDo (read before)) denom.inv_forward).trans
          (L.then_id _))).symm)
  exact (read_equal present marked system weak read refine right_ambient).symm.trans
    ((onRight prior).trans ((congrArg (fun f => L.thenDo f (q.map factor.right)) comparison).trans
      ((L.assoc _ _ _).trans (congrArg (L.thenDo (read before)) reads.symm))))

end
end NatCubical.Glue.Sections.SignatureLocalizedRoofFractionAction
