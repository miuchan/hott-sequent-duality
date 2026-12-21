import CubicalSignatureNativePrefixSliceTestHomotopies

namespace NatCubical.Glue.Sections.SignatureNativePrefixCompatibleTestArity

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixTestArities (Tests DisplayFibration)
open SignatureNativePrefixSliceTestHomotopies (Laws overMap pullMap pull_weak)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u x y

noncomputable section

/-- The needed ambient axioms are right properness and literal
    base change of relative fibrations, along with two-out-of-three. -/
structure RightProper (test : Tests.{u}) where
  compose : ∀ {A B C : Context.{u}} (f : Map A B) (g : Map B C),
    test.weak f → test.weak g → test.weak (f.thenMap g)
  cancelRight : ∀ {A B C : Context.{u}} (f : Map A B) (g : Map B C),
    test.weak g → test.weak (f.thenMap g) → test.weak f
  baseFib : ∀ {A B D : Context.{u}} (f : Map A D) (g : Map B D),
    test.relative f → test.relative (f.pullbackProjection g)
  baseWeak : ∀ {A B D : Context.{u}} (f : Map A D) (g : Map B D),
    test.relative f → test.weak g → test.weak (f.pullbackForget g)

variable {test : Tests.{u}} (homotopy : Laws test) (laws : RightProper test)

include homotopy in
private theorem iso_weak {A B : Context.{u}} (iso : Iso A B) : test.weak iso.forward := by
  have undo : iso.forward.thenMap iso.backward = Map.identityMap A :=
    Map.equal_of_apply_eq iso.backward_forward
  have redo : iso.backward.thenMap iso.forward = Map.identityMap B :=
    Map.equal_of_apply_eq iso.forward_backward
  exact homotopy.inverseWeak iso.forward iso.backward (undo.symm ▸ homotopy.identity A) (redo.symm ▸ homotopy.identity B)

section Cospan

variable {L R D L' R' D' : Context.{u}} (left : Map L D) (right : Map R D)
  (leftNext : Map L' D') (rightNext : Map R' D')
  (moveL : Map L L') (moveR : Map R R') (moveD : Map D D')
  (leftNatural : left.thenMap moveD = moveL.thenMap leftNext)
  (rightNatural : right.thenMap moveD = moveR.thenMap rightNext)

include leftNatural rightNatural in
/-- Actual comparison of strict compatible pairs in the original
    presheaves, retaining both operands. -/
def comparison : Map (right.pullback left) (rightNext.pullback leftNext) where
  apply point := ⟨(moveL.apply point.val.1, moveR.apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) rightNatural).symm.trans
      ((congrArg moveD.apply point.property).trans (congrArg (fun map => map.apply point.val.1) leftNatural))⟩
  natural point sub := Subtype.ext (Prod.ext (moveL.natural point.val.1 sub) (moveR.natural point.val.2 sub))

private abbrev checkedRight := rightNext.pullbackProjection moveD
private abbrev checkedRightForget := rightNext.pullbackForget moveD

include rightNatural in
private def relativeMove : overMap right (checkedRight rightNext moveD) where
  val := ⟨fun r => ⟨(right.apply r, moveR.apply r), congrArg (fun map => map.apply r) rightNatural.symm⟩,
    fun r sub => Subtype.ext (Prod.ext (right.natural r sub) (moveR.natural r sub))⟩
  property := rfl

private abbrev middle := rightNext.pullback (left.thenMap moveD)

private def reassociate :
    Iso ((checkedRight rightNext moveD).pullback left) (middle left rightNext moveD) where
  forward := ⟨fun point => ⟨(point.val.1, point.val.2.val.2),
    point.val.2.property.trans (congrArg moveD.apply point.property)⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point => ⟨(point.val.1, ⟨(left.apply point.val.1, point.val.2), point.property⟩), rfl⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (left.natural point.val.1 sub) rfl)))⟩
  backward_forward point := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext point.property.symm rfl)))
  forward_backward _ := rfl

include leftNatural in
private def changeLeftMap :
    Iso (middle left rightNext moveD) ((rightNext.pullbackProjection leftNext).pullback moveL) where
  forward := ⟨fun point => ⟨(point.val.1, ⟨(moveL.apply point.val.1, point.val.2),
      point.property.trans (congrArg (fun map => map.apply point.val.1) leftNatural)⟩), rfl⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (moveL.natural point.val.1 sub) rfl)))⟩
  backward := ⟨fun point => ⟨(point.val.1, point.val.2.val.2), point.val.2.property.trans
      ((congrArg leftNext.apply point.property).trans (congrArg (fun map => map.apply point.val.1) leftNatural).symm)⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext point.property.symm rfl)))

include homotopy laws leftNatural rightNatural in
/-- A literal compatibility pullback with one right fibration leg
    computes the homotopical comparison. The relative middle map is
    pulled back over its fixed slice by the genuine homotopy inverse. -/
theorem comparison_weak_right
    (oldFib : test.relative right) (newFib : test.relative rightNext)
    (weakL : test.weak moveL) (weakR : test.weak moveR) (weakD : test.weak moveD) :
    test.weak (comparison left right leftNext rightNext moveL moveR moveD leftNatural rightNatural) := by
  let checked := relativeMove right rightNext moveR moveD rightNatural
  have weakRight : test.weak checked.val :=
    laws.cancelRight checked.val (checkedRightForget rightNext moveD) (laws.baseWeak rightNext moveD newFib weakD) weakR
  let first := pullMap left checked
  have atOld := pull_weak homotopy checked oldFib (laws.baseFib rightNext moveD newFib) weakRight left
  let flat := reassociate left rightNext moveD
  let liftLeft := changeLeftMap left leftNext rightNext moveL moveD leftNatural
  let last := (rightNext.pullbackProjection leftNext).pullbackForget moveL
  have atLast := laws.baseWeak (rightNext.pullbackProjection leftNext) moveL
    (laws.baseFib rightNext leftNext newFib) weakL
  have factored : comparison left right leftNext rightNext moveL moveR moveD leftNatural rightNatural =
      ((first.thenMap flat.forward).thenMap liftLeft.forward).thenMap last :=
    Map.equal_of_apply_eq fun _ => Subtype.ext rfl
  exact factored.symm ▸ laws.compose _ last
    (laws.compose _ liftLeft.forward (laws.compose first flat.forward atOld (iso_weak homotopy flat))
      (iso_weak homotopy liftLeft)) atLast

private def swap {L R D : Context.{u}} (left : Map L D) (right : Map R D) :
    Iso (right.pullback left) (left.pullback right) where
  forward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

include homotopy laws leftNatural rightNatural in
theorem comparison_weak_left
    (oldFib : test.relative left) (newFib : test.relative leftNext)
    (weakL : test.weak moveL) (weakR : test.weak moveR) (weakD : test.weak moveD) :
    test.weak (comparison left right leftNext rightNext moveL moveR moveD leftNatural rightNatural) := by
  let oldSwap := swap left right
  let newSwap := swap leftNext rightNext
  let swapped := comparison right left rightNext leftNext moveR moveL moveD rightNatural leftNatural
  have same : comparison left right leftNext rightNext moveL moveR moveD leftNatural rightNatural =
      (oldSwap.forward.thenMap swapped).thenMap newSwap.backward :=
    Map.equal_of_apply_eq fun _ => Subtype.ext rfl
  exact same.symm ▸ laws.compose _ newSwap.backward
    (laws.compose oldSwap.forward swapped (iso_weak homotopy oldSwap)
      (comparison_weak_right homotopy laws right left rightNext leftNext moveR moveL moveD rightNatural leftNatural
        oldFib newFib weakR weakL weakD)) (iso_weak homotopy newSwap.symm)

end Cospan

section Shapes

open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {X Y : C.Obj} (f : C.Hom X Y) {L R D : Shape P} (left : Morphism L D) (right : Morphism R D)

include homotopy laws in
/-- Discharge the actual compatible syntax rule whenever at least one
    of its retained legs is a test fibration at both reached models. -/
theorem shape_compatible_weak (leg : DisplayFibration test left ∨ DisplayFibration test right)
    (weakL : test.weak (L.change f)) (weakR : test.weak (R.change f)) (weakD : test.weak (D.change f)) :
    test.weak ((pullback left right).change f) := by
  cases leg with
  | inl leftFib =>
    exact comparison_weak_left homotopy laws (left.map X) (right.map X) (left.map Y) (right.map Y)
      (L.change f) (R.change f) (D.change f) (left.natural f) (right.natural f) (leftFib X) (leftFib Y) weakL weakR weakD
  | inr rightFib =>
    exact comparison_weak_right homotopy laws (left.map X) (right.map X) (left.map Y) (right.map Y)
      (L.change f) (R.change f) (D.change f) (left.natural f) (right.natural f) (rightFib X) (rightFib Y) weakL weakR weakD

end Shapes
end
end NatCubical.Glue.Sections.SignatureNativePrefixCompatibleTestArity
