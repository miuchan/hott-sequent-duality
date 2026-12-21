import CubicalNativeFlatten
import CubicalSpliceReduction

namespace NatCubical.SimpleFunctions

open BoundSides (Expr Profile Typed)

private def variableCode (index : Fin n) (d : Nat) : OpenNativeCode n d :=
  ⟨.var index, .var index⟩

/-- A splice is derivable from the native input and fusion rules. The proof
    retains the chosen order of the actual ordinary arguments. -/
theorem spliceNative_simpleEq (chart : Profile d) (outerCode : Expr (n+1) d) (outerTyped : Typed outerCode)
    (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (innerCode : Expr m d) (innerTyped : Typed innerCode) (inner : Fin m → Term Γ d .nat)
    (selected : outer slot = .natOp innerCode innerTyped inner) :
    SimpleEq chart (.natOp outerCode outerTyped outer)
      (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner) := by
  let args := spliceArgs outer slot inner
  let children (i : Fin (n+1)) : OpenNativeCode (n+m) d :=
    ⟨spliceEnvironment slot innerCode i, spliceEnvironment_typed slot innerTyped i⟩
  have child (i : Fin (n+1)) : SimpleEq chart (outer i) ((children i).applyTo args) := by
    by_cases isSlot : i = slot
    · subst i
      rw [selected]
      let innerInputs := fun j : Fin m => variableCode (spliceInnerIndex slot j) d
      have reslot : children slot = OpenNativeCode.instantiate innerCode innerTyped innerInputs :=
        OpenNativeCode.ext_code (spliceEnvironment_here slot innerCode)
      rw [reslot]
      have compared (j : Fin m) : SimpleEq chart (inner j) ((innerInputs j).applyTo args) := by
        have input := SimpleEq.input (chart := chart) (spliceInnerIndex slot j) args
        change SimpleEq chart ((innerInputs j).applyTo args) (spliceArgs outer slot inner (spliceInnerIndex slot j)) at input
        rw [spliceArgs_inner] at input
        exact input.symm
      exact (SimpleEq.natArgs innerCode innerTyped compared).trans
        (SimpleEq.fusion ⟨innerCode, innerTyped⟩ innerInputs args)
    · let index := spliceOuterIndex m slot i isSlot
      have reslot : children i = variableCode index d :=
        OpenNativeCode.ext_code (spliceEnvironment_other slot i innerCode isSlot)
      rw [reslot]
      have input := SimpleEq.input (chart := chart) index args
      change SimpleEq chart ((variableCode index d).applyTo args) (spliceArgs outer slot inner index) at input
      rw [spliceArgs_outer outer slot inner i isSlot] at input
      exact input.symm
  exact (SimpleEq.natArgs outerCode outerTyped child).trans
    (SimpleEq.fusion ⟨outerCode, outerTyped⟩ children args)

theorem SpliceStep.simpleEq (chart : Profile d) {left right : Term Γ d A} (step : SpliceStep left right) :
    SimpleEq chart left right := by
  induction step with
  | splice outerCode outerTyped outer slot innerCode innerTyped inner selected =>
    exact spliceNative_simpleEq chart outerCode outerTyped outer slot innerCode innerTyped inner selected
  | lam _ ih => exact .lam (ih chart)
  | appFun _ ih => exact .app (ih chart) (.refl _)
  | appArg _ ih => exact .app (.refl _) (ih chart)
  | natArg code typed i _ ih => exact SimpleEq.natArg code typed _ i (ih chart)

theorem SpliceStep.checkOpenNativeEqn {left right : Term (List.replicate v .nat) d .nat}
    (step : SpliceStep left right) (chart : Profile d) : checkOpenNativeEqn chart left right = true :=
  (checkOpenNativeEqn_iff_simpleEq chart left right).mpr (step.simpleEq chart)

theorem SpliceMixedStep.simpleEq (chart : Profile d) {left right : Term Γ d A}
    (step : SpliceMixedStep left right) : SimpleEq chart left right := by
  cases step with
  | mixed step => exact MixedSteps.simpleEq chart (ReductionPath.single step)
  | splice step => exact step.simpleEq chart

abbrev SpliceMixedSteps {Γ : List Ty} {d : Nat} {A : Ty} : Term Γ d A → Term Γ d A → Prop :=
  ReductionPath SpliceMixedStep

theorem SpliceMixedSteps.simpleEq (chart : Profile d) {left right : Term Γ d A}
    (path : SpliceMixedSteps left right) : SimpleEq chart left right := by
  induction path with
  | refl => exact .refl _
  | more step _ ih => exact (step.simpleEq chart).trans ih

theorem SpliceMixedSteps.checkOpenNativeEqn {left right : Term (List.replicate v .nat) d .nat}
    (path : SpliceMixedSteps left right) (chart : Profile d) : checkOpenNativeEqn chart left right = true :=
  (checkOpenNativeEqn_iff_simpleEq chart left right).mpr (path.simpleEq chart)

/-- The normal forms of directed peaks are convertible, and at an open Nat
    boundary this comparison is checked by the executable decision procedure. -/
theorem SpliceMixedSteps.checkOpenPeak {source left right : Term (List.replicate v .nat) d .nat}
    (toLeft : SpliceMixedSteps source left) (toRight : SpliceMixedSteps source right) (chart : Profile d) :
    SimpleFunctions.checkOpenNativeEqn chart left right = true :=
  (checkOpenNativeEqn_iff_simpleEq chart left right).mpr ((toLeft.simpleEq chart).symm.trans (toRight.simpleEq chart))

end NatCubical.SimpleFunctions
