import CubicalSignatureNativeFixedFunctionalRoofProfiles
import CubicalSignatureMarkedOnlyNerves
import SyntacticCwFHammockRoofNaturality

namespace NatCubical.Glue.Sections.SignatureNativeFixedFunctionalMarkedRoofs

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection
open OperationalHypercovers (Cocycle)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeFixedFunctionalRoofProfiles
open SignatureNativeFixedSpanHammockEntrance (originalMarks widen widenInverse)
open SignatureNativeFixedSpanMappingPaths (allWeak)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock
open SyntacticCwF.Hammock.FunctionalReplacementComma (inclusion)

universe u p
noncomputable section

private def all {C : SortCategory.{u,u}} : Marking C where
  weak _ := True
  identity _ := trivial
  compose _ _ := trivial

private abbrev zero := Nerve.ordinal 0

private abbrev widenRows {J : SortCategory.{p,p}} {C : SortCategory.{u+1,u+1}} (M N : Marking C)
    (keeps : ∀ {a b} (f : C.Hom a b), M.weak f → N.weak f) :=
  SignatureMarkedDiagramRows.map J M N (Nerve.identity C) keeps

private def zeroComparison {C : SortCategory.{u+1,u+1}} (M N : Marking C)
    (keeps : ∀ {a b} (f : C.Hom a b), M.weak f → N.weak f)
    (up : Inverse (nativeRealization.nerveFunctor.map (widenRows (J := zero) M N keeps))) :
    Inverse (nativeRealization.nerveFunctor.map (SignatureMarkedOnlyNerves.map M N (Nerve.identity C) keeps)) := by
  let R := nativeRealization.nerveFunctor
  let top := widenRows (J := zero) M N keeps
  let bottom := SignatureMarkedOnlyNerves.map M N (Nerve.identity C) keeps
  have square := (R.map_comp top (SignatureMarkedOnlyNerves.readZero N)).symm.trans
    ((congrArg R.map (SignatureMarkedOnlyNerves.readZero_map M N (F := Nerve.identity C) keeps)).trans
      (R.map_comp (SignatureMarkedOnlyNerves.readZero M) bottom))
  let inverse (U : Marking C) := nativeRealization.strictInverse
    (Simplicial.nerveMap (SignatureMarkedOnlyNerves.readZero U))
    (Simplicial.nerveMap (SignatureMarkedOnlyNerves.nameZero U))
    (congrArg Simplicial.nerveMap (SignatureMarkedOnlyNerves.read_name_zero U))
    (congrArg Simplicial.nerveMap (SignatureMarkedOnlyNerves.name_read_zero U))
  exact InvertibleSquare.bottom square (inverse M) (inverse N) up

variable {A : Context.{u}} {ends : Bool → Model A} (X Y : ReedySpan ends)

private abbrev V := roofMarks X Y
private abbrev W := originalMarks (profileEnds X Y)

private def profileView {J : SortCategory.{p,p}} :=
  SignatureMarkedDiagramRows.map J (V X Y) (W X Y) (viewFunctor X Y)
    (fun move marked => viewMove_marked X Y move marked)

private def allView {J : SortCategory.{p,p}} :=
  SignatureMarkedDiagramRows.map J (all (C := roofs X Y)) (allWeak (profileEnds X Y)) (viewFunctor X Y)
    (fun _ _ => trivial)

private def profileInverse {J : SortCategory.{p,p}} :
    Inverse (nativeRealization.nerveFunctor.map (profileView (J := J) X Y)) :=
  SignatureMarkedDiagramRows.realizedInverse J (V X Y) (W X Y)
    (fun move marked => viewMove_marked X Y move marked) (fun move marked => installMove_marked X Y move marked)
    (originalUnit X Y) (originalUnit_marked X Y) (nestedUnit X Y) (nestedUnit_marked X Y)

private def allInverse {J : SortCategory.{p,p}} :
    Inverse (nativeRealization.nerveFunctor.map (allView (J := J) X Y)) :=
  SignatureMarkedDiagramRows.realizedInverse J (all (C := roofs X Y)) (allWeak (profileEnds X Y))
    (fun _ _ => trivial) (fun _ _ => trivial)
    (originalUnit X Y) (fun _ => trivial) (nestedUnit X Y) (fun _ => trivial)

private def allRowsInverse (n : Nat) :
    Inverse (nativeRealization.nerveFunctor.map (widenRows (J := Nerve.ordinal n)
      (W X Y) (allWeak (profileEnds X Y)) (fun _ _ => trivial))) := by
  let E := profileEnds X Y
  let Property := fun M : Marking (nested X Y) =>
    ∀ (keeps : ∀ {a b} (f : (nested X Y).Hom a b), (W X Y).weak f → M.weak f),
      Inverse (nativeRealization.nerveFunctor.map (widenRows (J := Nerve.ordinal n) (W X Y) M keeps))
  have saturated : Property (SaturatedRoofs.marking (W X Y)) := fun _ =>
    SignatureNativeFixedSpanClassificationSaturation.rowInverse E n
  exact (Eq.mp (congrArg Property (SignatureNativeFixedSpanClassificationSaturation.saturated_eq E)) saturated)
    (fun _ _ => trivial)

/-- At every horizontal width, the original marked refinements of
    actual functional roofs give the same realized row as unrestricted
    strict refinements. The square uses the unchanged roof diagrams. -/
def functionalRowInverse (n : Nat) :
    Inverse (nativeRealization.nerveFunctor.map
      (widenRows (J := Nerve.ordinal n) (V X Y) (all (C := roofs X Y)) (fun _ _ => trivial))) := by
  let R := nativeRealization.nerveFunctor
  let top := widenRows (J := Nerve.ordinal n) (V X Y) (all (C := roofs X Y)) (fun _ _ => trivial)
  let bottom := widenRows (J := Nerve.ordinal n) (W X Y) (allWeak (profileEnds X Y)) (fun _ _ => trivial)
  let left := profileView (J := Nerve.ordinal n) X Y
  let right := allView (J := Nerve.ordinal n) X Y
  have same : top.comp right = left.comp bottom := rfl
  have square := (R.map_comp top right).symm.trans
    ((congrArg R.map same).trans (R.map_comp left bottom))
  exact InvertibleSquare.top square (profileInverse X Y) (allInverse X Y) (allRowsInverse X Y n)

abbrev marked := SignatureMarkedOnlyNerves.category (V X Y)

/-- Forget only the proof that a functional refinement carries the
    original relative mark. -/
def forget : Functor (marked X Y) (roofs X Y) where
  obj := id
  map := Subtype.val
  map_id _ := rfl
  map_comp _ _ := rfl

private def unmark : Functor (SignatureMarkedOnlyNerves.category (all (C := roofs X Y))) (roofs X Y) where
  obj := id
  map := Subtype.val
  map_id _ := rfl
  map_comp _ _ := rfl

private def markAll : Functor (roofs X Y) (SignatureMarkedOnlyNerves.category (all (C := roofs X Y))) where
  obj := id
  map f := ⟨f, trivial⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The actual originally marked functional-refinement nerve computes
    the full functional roof nerve after Kan realization. -/
def forgetInverse : Inverse (nativeRealization.nerveFunctor.map (forget X Y)) := by
  let first := SignatureMarkedOnlyNerves.map (V X Y) (all (C := roofs X Y)) (Nerve.identity _) (fun _ _ => trivial)
  let inv := zeroComparison (V X Y) (all (C := roofs X Y)) (fun _ _ => trivial) (functionalRowInverse X Y 0)
  let remove := nativeRealization.strictInverse (Simplicial.nerveMap (unmark X Y)) (Simplicial.nerveMap (markAll X Y))
    (by rfl) (by rfl)
  have same : (Simplicial.nerveMap first).thenMap (Simplicial.nerveMap (unmark X Y)) =
      Simplicial.nerveMap (forget X Y) := rfl
  change Inverse (nativeRealization.functor.map (Simplicial.nerveMap (forget X Y)))
  rw [← same]
  exact nativeRealization.composed inv remove

abbrev original := Cocycle.category (originalMarks ends).weak X Y
private abbrev weak := Cocycle.category (allWeak ends).weak X Y

/-- Retain the original apex and both original legs of the functional
    roof, forgetting only its extra joint Kan and refinement data. -/
def toOriginal : Functor (marked X Y) (original X Y) where
  obj roof := ⟨roof.val.apex, roof.val.left, roof.val.right, roof.property.1⟩
  map move := ⟨move.val.value, move.val.left, move.val.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev toWeak : Functor (roofs X Y) (weak X Y) := inclusion _

private def replacement : Functor (weak X Y) (roofs X Y) :=
  SignatureNativeFixedFunctionalRoofReplacement.replace X Y

private def weakUnit : Transformation (Nerve.identity (weak X Y)) ((replacement X Y).comp (toWeak X Y)) :=
  SignatureNativeFixedFunctionalRoofReplacement.unit X Y

private def fullUnit : Transformation (Nerve.identity (roofs X Y)) ((toWeak X Y).comp (replacement X Y)) where
  component roof := (weakUnit X Y).component roof.val
  natural move := (weakUnit X Y).natural move

private def toWeakInverse : Inverse (nativeRealization.nerveFunctor.map (toWeak X Y)) :=
  let eval := nativeRealization
  let R := eval.nerveFunctor
  ⟨R.map (replacement X Y),
    (R.map_comp (toWeak X Y) (replacement X Y)).symm.trans
      ((eval.nerveZigzag (.step (Nerve.transformationHomotopy (fullUnit X Y)))).symm.trans (R.map_id _)),
    (R.map_comp (replacement X Y) (toWeak X Y)).symm.trans
      ((eval.nerveZigzag (.step (Nerve.transformationHomotopy (weakUnit X Y)))).symm.trans (R.map_id _))⟩

/-- Actual originally marked refinements on functional roofs suffice
    to compute the entire original strict roof nerve. -/
def toOriginalInverse : Inverse (nativeRealization.nerveFunctor.map (toOriginal X Y)) := by
  let R := nativeRealization.nerveFunctor
  have same : (toOriginal X Y).comp (widen ends X Y) = (forget X Y).comp (toWeak X Y) := rfl
  have square := (R.map_comp (toOriginal X Y) (widen ends X Y)).symm.trans
    ((congrArg R.map same).trans (R.map_comp (forget X Y) (toWeak X Y)))
  exact InvertibleSquare.top square (forgetInverse X Y) (widenInverse ends X Y) (toWeakInverse X Y)

end
end NatCubical.Glue.Sections.SignatureNativeFixedFunctionalMarkedRoofs
