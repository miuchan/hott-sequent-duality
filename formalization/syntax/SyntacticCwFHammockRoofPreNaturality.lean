import SyntacticCwFHammockRoofPostNaturality
import CubicalSignatureSimplicialHomotopyCategory

namespace SyntacticCwF.Hammock.RoofWords

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialHomotopyCategory.Homotopy (postcompose)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) (W : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  {X X' Y : C.Obj} (covers : HypercoverSystem W) (f : C.Hom X X') (covered : W f)

/-- Append an actual marked map to the denominator and retain the
    original apex, right leg, and refinement values. -/
def extendSource : Functor (Cocycle.category W X Y) (Cocycle.category W X' Y) where
  obj r := ⟨r.apex, C.thenDo r.left f, r.right, covers.composition r.cover covered⟩
  map m := ⟨m.value, (C.assoc _ _ _).symm.trans (congrArg (fun x => C.thenDo x f) m.left), m.right⟩
  map_id _ := Cocycle.Refinement.ext W rfl
  map_comp _ _ := Cocycle.Refinement.ext W rfl

variable (oldMarked : ∀ {first next : Cocycle W X Y} (move : Cocycle.Refinement W first next), M.weak move.value)
  (newMarked : ∀ {first next : Cocycle W X' Y} (move : Cocycle.Refinement W first next), M.weak move.value)
  (denominatorMarked : ∀ {A B} (f : C.Hom A B), W f → M.weak f)

/-- Changing the source of the original roof agrees in every degree
    with precomposing its actual hammock by the backwards marked leg. -/
theorem toHammock_extendSource :
    (Simplicial.nerveMap (extendSource W covers f covered)).thenMap (toHammock M W newMarked denominatorMarked) =
      (toHammock M W oldMarked denominatorMarked).thenMap (prePoint M Y (backward M f (denominatorMarked f covered))) := by
  apply Simplicial.Map.ext
  intro n roof
  let middle := apexColumn M W oldMarked roof
  let right : Edge (Column.marking M n) .forward middle (Column.constant M n Y) := rightLeg M W oldMarked roof
  let head : Edge (Column.marking M n) .backward (Column.constant M n X) middle :=
    ⟨leftLeg M W oldMarked roof, leftLeg_marked M W oldMarked denominatorMarked roof⟩
  let leading := backwardWord M n f (denominatorMarked f covered)
  let original := word M W oldMarked denominatorMarked roof
  let new := word M W newMarked denominatorMarked (Nerve.map (extendSource W covers f covered) roof)
  have fused : Word.Step (leading.append original) new :=
    .fuse (M := Column.marking M n) (direction := .backward)
      ⟨Column.constantHom M n f, Column.constant_marked M n (denominatorMarked f covered)⟩ head
      (.cons .forward right (Word.nil (M := Column.marking M n) (Column.constant M n Y)))
  exact (Word.reduce_eq_of_steps (.single fused)).symm.trans (Word.reduce_append leading original).symm

section Iso

variable {C : SortCategory.{u,u}} (M : Marking C) {X Y : C.Obj}
  (f : C.Hom X Y) (marked : M.weak f) (iso : Inverse f)

/-- At an actual isomorphism, the backwards hammock is homotopic to
    its strict inverse as a forward hammock. -/
noncomputable def backwardIsoForward : Simplicial.Homotopy (backward M f marked) (forward M iso.inv) := by
  let moved := postcompose (backwardForward M f marked) (postPoint M Y (forward M iso.inv))
  have starts : (composePoints M (backward M f marked) (forward M f)).thenMap (postPoint M Y (forward M iso.inv)) =
      backward M f marked := by
    apply Simplicial.Map.ext
    intro n point
    cases point
    let back := (backward M f marked).apply (n := n) PUnit.unit
    let step := (forward M f).apply (n := n) PUnit.unit
    let inverse := (forward M iso.inv).apply (n := n) PUnit.unit
    let order := degree M n
    have unitReads : order.thenDo step inverse = order.id X :=
      (forward_comp M f iso.inv).trans
        ((congrArg (fun a => (forward M a).apply (n := n) PUnit.unit) iso.forward_inv).trans
          (congrArg (fun m => m.apply (n := n) PUnit.unit) (forward_id M X)))
    exact (order.assoc back step inverse).trans ((congrArg (order.thenDo back) unitReads).trans (order.then_id back))
  have finishes : (unit M Y).thenMap (postPoint M Y (forward M iso.inv)) = forward M iso.inv :=
    Simplicial.Map.ext fun p => (degree M _).id_then ((forward M iso.inv).apply p)
  have lower : Simplicial.Homotopy (backward M f marked)
      ((unit M Y).thenMap (postPoint M Y (forward M iso.inv))) :=
    Eq.mp (congrArg (fun m => Simplicial.Homotopy m _) starts) moved
  exact Eq.mp (congrArg (Simplicial.Homotopy (backward M f marked)) finishes) lower

end Iso
end SyntacticCwF.Hammock.RoofWords
