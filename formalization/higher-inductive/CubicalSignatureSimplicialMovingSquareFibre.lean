import CubicalSignatureSimplicialStrictFibreRectification
import CubicalSignatureSimplicialFibrePointTransport

namespace NatCubical.Glue.Sections.SignatureSimplicialMovingSquareFibre

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHomotopyCategory.Homotopy (postcompose)
open SignatureSimplicialDependentSections (left)
open SignatureSimplicialNamedHomotopyFibre (boundary completed fibre fibreKan pathFactor projection)
open SignatureSimplicialHornCompletion (factorizes left_injective left_lifts right_kan)
open SignatureSimplicialKanHomotopyCategory (complete completeMap completeMap_reads unit)
open SignatureSimplicialStrictFibreRectification (strictCap strictCap_reads originalFactor)

universe u
noncomputable section

variable {X Y X' Y' : Simplicial.{u}} (f : Simplicial.Map X Y) (g : Simplicial.Map X' Y')
  {s₀ s₁ : Simplicial.Map X X'} {t₀ t₁ : Simplicial.Map Y Y'}
  (square₀ : s₀.thenMap g = f.thenMap t₀) (square₁ : s₁.thenMap g = f.thenMap t₁)
  (alongSource : Simplicial.Homotopy s₀ s₁) (alongBase : Simplicial.Homotopy t₀ t₁)
  (agrees : ∀ {n : Nat} (x : X.grade n) (time : OrdinalMap n 1),
    g.apply (alongSource.value x time) = alongBase.value (f.apply x) time)

private def onBaseUnit :
    Simplicial.Homotopy ((unit Y).thenMap (completeMap t₀)) ((unit Y).thenMap (completeMap t₁)) where
  value x time := (unit Y').apply (alongBase.value x time)
  zero x := (congrArg (unit Y').apply (alongBase.zero x)).trans
    (congrArg (fun k => k.apply x) (completeMap_reads t₀).symm)
  one x := (congrArg (unit Y').apply (alongBase.one x)).trans
    (congrArg (fun k => k.apply x) (completeMap_reads t₁).symm)
  natural a x time := (postcompose alongBase (unit Y')).natural a x time

private def overCompletedBase :=
  SignatureSimplicialCompletionCylinder.extendRelative (K := complete Y')
    (unit Y) (left_injective (Simplicial.point Y)) (completeMap t₀) (completeMap t₁) (onBaseUnit alongBase)
    (fun S lifts => SignatureSimplicialHornProductReduction.boundaryProduct
      SignatureSimplicialHornGridAttachment.basicProducts 1 S lifts)
    (fun test good => left_lifts (Simplicial.point Y) test (Classical.choice good))

private abbrev strict₀ := strictCap f g s₀ t₀ square₀
private abbrev strict₁ := strictCap f g s₁ t₁ square₁

private def factorBaseMotion :
    Simplicial.Homotopy ((strict₀ f g square₀).total.thenMap (projection g))
      ((strict₁ f g square₁).total.thenMap (projection g)) where
  value w time := (overCompletedBase alongBase).homotopy.value ((projection f).apply w) time
  zero w := ((overCompletedBase alongBase).homotopy.zero ((projection f).apply w)).trans
    (congrArg (fun k => k.apply w) (strict₀ f g square₀).over.symm)
  one w := ((overCompletedBase alongBase).homotopy.one ((projection f).apply w)).trans
    (congrArg (fun k => k.apply w) (strict₁ f g square₁).over.symm)
  natural a w time :=
    (congrArg (fun v => (overCompletedBase alongBase).homotopy.value v (a.comp time))
      ((projection f).natural a w)).trans
      ((overCompletedBase alongBase).homotopy.natural a ((projection f).apply w) time)

private def originalCapMotion :
    Simplicial.Homotopy ((pathFactor f).thenMap (strict₀ f g square₀).total)
      ((pathFactor f).thenMap (strict₁ f g square₁).total) where
  value x time := (pathFactor g).apply (alongSource.value x time)
  zero x := (congrArg (pathFactor g).apply (alongSource.zero x)).trans
    (congrArg (fun k => k.apply x) (strictCap_reads f g s₀ t₀ square₀).symm)
  one x := (congrArg (pathFactor g).apply (alongSource.one x)).trans
    (congrArg (fun k => k.apply x) (strictCap_reads f g s₁ t₁ square₁).symm)
  natural a x time := (postcompose alongSource (pathFactor g)).natural a x time

include agrees in
private theorem cap_over {n : Nat} (x : X.grade n) (time : OrdinalMap n 1) :
    (projection g).apply ((originalCapMotion f g square₀ square₁ alongSource).value x time) =
      (factorBaseMotion f g square₀ square₁ alongBase).value ((pathFactor f).apply x) time := by
  change (projection g).apply ((pathFactor g).apply (alongSource.value x time)) =
    (overCompletedBase alongBase).homotopy.value ((projection f).apply ((pathFactor f).apply x)) time
  exact (congrArg (fun m => m.apply (alongSource.value x time)) (factorizes (completed g))).trans
    ((congrArg (unit Y').apply (agrees x time)).trans
      (((overCompletedBase alongBase).reads (f.apply x) time).symm.trans
        (congrArg (fun y => (overCompletedBase alongBase).homotopy.value y time)
          (congrArg (fun m => m.apply x) (factorizes (completed f)).symm))))

private def factorMotion :=
  SignatureSimplicialRelativeFibreCylinder.extend (pathFactor f) (left_injective (completed f)) (projection g)
    (strict₀ f g square₀).total (strict₁ f g square₁).total (factorBaseMotion f g square₀ square₁ alongBase)
    (originalCapMotion f g square₀ square₁ alongSource) (cap_over f g square₀ square₁ alongSource alongBase agrees)
    (fun test good => left_lifts (completed f) test (Classical.choice good)) (right_kan (completed g))

variable (point : Simplicial.Map Simplicial.Point Y)
  {q₀ q₁ : Simplicial.Map Simplicial.Point Y'} (name₀ : point.thenMap t₀ = q₀) (name₁ : point.thenMap t₁ = q₁)
  (pointMotion : Simplicial.Homotopy q₀ q₁)
  (pointReads : ∀ {n : Nat} (time : OrdinalMap n 1), alongBase.value (point.apply PUnit.unit) time = pointMotion.value PUnit.unit time)

private abbrev atStrict₀ := (strict₀ f g square₀).onFibre point q₀ name₀
private abbrev atStrict₁ := (strict₁ f g square₁).onFibre point q₁ name₁

private def onFibreMotion :
    Simplicial.Homotopy ((atStrict₀ f g square₀ point name₀).thenMap (left (projection g) (boundary q₀)))
      ((atStrict₁ f g square₁ point name₁).thenMap (left (projection g) (boundary q₁))) where
  value x time := (factorMotion f g square₀ square₁ alongSource alongBase agrees).motion.value x.val.1 time
  zero x := (factorMotion f g square₀ square₁ alongSource alongBase agrees).motion.zero x.val.1
  one x := (factorMotion f g square₀ square₁ alongSource alongBase agrees).motion.one x.val.1
  natural a x time := (factorMotion f g square₀ square₁ alongSource alongBase agrees).motion.natural a x.val.1 time

include pointReads in
private theorem onFibreMotion_over {n : Nat} (x : (fibre f point).grade n) (time : OrdinalMap n 1) :
    (projection g).apply ((onFibreMotion f g square₀ square₁ alongSource alongBase agrees point name₀ name₁).value x time) =
      (unit Y').apply (pointMotion.value PUnit.unit time) := by
  have original : (projection f).apply x.val.1 = (unit Y).apply (point.apply PUnit.unit) := by
    have fixed : x.val.2 = PUnit.unit := by cases x.val.2; rfl
    exact x.property.trans (congrArg (boundary point).apply fixed)
  exact ((factorMotion f g square₀ square₁ alongSource alongBase agrees).over x.val.1 time).trans
    ((congrArg (fun y => (overCompletedBase alongBase).homotopy.value y time) original).trans
      (((overCompletedBase alongBase).reads (point.apply PUnit.unit) time).trans
        (congrArg (unit Y').apply (pointReads time))))

/-- Transport the first comparison along the exact motion of the
    boundary point. The result is homotopic, inside the final named
    fibre, to the comparison for the second strict square. The square
    homotopy keeps the entire original cap and commutes with projection. -/
def compare :
    Simplicial.Homotopy
      (((originalFactor f g s₀ t₀ square₀).onFibre point q₀ name₀).thenMap
        (SignatureSimplicialFibrePointTransport.transport (postcompose pointMotion (unit Y')) (right_kan (completed g))))
      ((originalFactor f g s₁ t₁ square₁).onFibre point q₁ name₁) := by
  let move := SignatureSimplicialFibrePointTransport.transport (postcompose pointMotion (unit Y')) (right_kan (completed g))
  let strictComparison := SignatureSimplicialFibrePointTransport.compares (postcompose pointMotion (unit Y'))
    (atStrict₀ f g square₀ point name₀) (atStrict₁ f g square₁ point name₁)
    (onFibreMotion f g square₀ square₁ alongSource alongBase agrees point name₀ name₁)
    (onFibreMotion_over f g square₀ square₁ alongSource alongBase agrees point name₀ name₁ pointMotion pointReads)
    (right_kan (completed g))
  let lift₀ := SignatureSimplicialStrictFibreRectification.comparison f g s₀ t₀ square₀ point q₀ name₀
  let lift₁ := SignatureSimplicialStrictFibreRectification.comparison f g s₁ t₁ square₁ point q₁ name₁
  exact Classical.choice (SignatureSimplicialKanFibrationInversion.zigzagHasHomotopy (K := ⟨_, ⟨fibreKan g q₁⟩⟩)
    (.trans (.backward (postcompose lift₀ move)) (.trans (.forward strictComparison) (.forward lift₁))))

end
end NatCubical.Glue.Sections.SignatureSimplicialMovingSquareFibre
