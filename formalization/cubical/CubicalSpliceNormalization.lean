import CubicalSpliceConversion

namespace NatCubical.SimpleFunctions

open BoundSides (Expr Typed)

abbrev SpliceMixedReduct (term : Term Γ d A) :=
  { result : Term Γ d A // SpliceMixedStep term result }

theorem SpliceMixedStep.lam {left right : Term (A :: Γ) d B} (step : SpliceMixedStep left right) :
    SpliceMixedStep (.lam left) (.lam right) := by
  cases step with
  | mixed primitive => cases primitive with
    | beta betaStep => exact .mixed (.beta (.lam betaStep))
    | native nativeStep => exact .mixed (.native (.lam nativeStep))
  | splice spliceStep => exact .splice (.lam spliceStep)

theorem SpliceMixedStep.appFun {left right : Term Γ d (.arrow A B)}
    (step : SpliceMixedStep left right) (argument : Term Γ d A) : SpliceMixedStep (.app left argument) (.app right argument) := by
  cases step with
  | mixed primitive => cases primitive with
    | beta betaStep => exact .mixed (.beta (.appFun betaStep))
    | native nativeStep => exact .mixed (.native (.appFun nativeStep))
  | splice spliceStep => exact .splice (.appFun spliceStep)

theorem SpliceMixedStep.appArg {left right : Term Γ d A} (step : SpliceMixedStep left right)
    (function : Term Γ d (.arrow A B)) : SpliceMixedStep (.app function left) (.app function right) := by
  cases step with
  | mixed primitive => cases primitive with
    | beta betaStep => exact .mixed (.beta (.appArg betaStep))
    | native nativeStep => exact .mixed (.native (.appArg nativeStep))
  | splice spliceStep => exact .splice (.appArg spliceStep)

theorem SpliceMixedStep.natArg (code : Expr n d) (typed : Typed code)
    (args : Fin n → Term Γ d .nat) (i : Fin n) {result : Term Γ d .nat}
    (step : SpliceMixedStep (args i) result) :
    SpliceMixedStep (.natOp code typed args) (.natOp code typed (updateNatArg args i result)) := by
  cases step with
  | mixed primitive => cases primitive with
    | beta betaStep => exact .mixed (.beta (.natArg code typed i betaStep))
    | native nativeStep => exact .mixed (.native (.natArg code typed i nativeStep))
  | splice spliceStep => exact .splice (.natArg code typed i spliceStep)

private def spliceAt (code : Expr (n+1) d) (typed : Typed code) (args : Fin (n+1) → Term Γ d .nat)
    (i : Fin (n+1)) : Option (SpliceMixedReduct (.natOp code typed args)) :=
  match selected : args i with
  | .natOp inner innerTyped inputs =>
    some ⟨spliceNative code typed args i inner innerTyped inputs,
      .splice (.splice code typed args i inner innerTyped inputs selected)⟩
  | .var _ => none
  | .app _ _ => none

private def trySplice : {n : Nat} → (code : Expr n d) → (typed : Typed code) →
    (args : Fin n → Term Γ d .nat) → (i : Fin n) → Option (SpliceMixedReduct (.natOp code typed args))
  | 0, _, _, _, i => Fin.elim0 i
  | _+1, code, typed, args, i => spliceAt code typed args i

private def searchNativeInput (code : Expr n d) (typed : Typed code) (args : Fin n → Term Γ d .nat)
    (search : ∀ i, Option (SpliceMixedReduct (args i))) (i : Fin n) :
    Option (SpliceMixedReduct (.natOp code typed args)) :=
  (trySplice code typed args i).orElse fun _ => (search i).map fun found =>
    ⟨.natOp code typed (updateNatArg args i found.val), .natArg code typed args i found.property⟩

/-- Search the head and then each actual subterm. A native operation tries
    payload preparation, followed by the possible splice or inner step in
    each argument position. -/
def nextSpliceMixed : (term : Term Γ d A) → Option (SpliceMixedReduct term)
  | .var _ => none
  | .lam body => (nextSpliceMixed body).map fun found => ⟨.lam found.val, found.property.lam⟩
  | .app (.lam body) argument => some ⟨beta body argument, .mixed (.beta (.head body argument))⟩
  | .app function argument =>
    ((nextSpliceMixed function).map fun found => ⟨.app found.val argument, found.property.appFun argument⟩).orElse
      fun _ => (nextSpliceMixed argument).map fun found => ⟨.app function found.val, found.property.appArg function⟩
  | .natOp code typed args =>
    if same : code = BoundSides.prepareUniform code then
      (List.finRange _).findSome? (searchNativeInput code typed args (fun i => nextSpliceMixed (args i)))
    else
      some ⟨.natOp (BoundSides.prepareUniform code) (BoundSides.prepareUniform_sound code typed []).typed.right args,
        .mixed (.native (.payload code typed args same))⟩

private theorem isSome_orElse_left {α : Type u} {a : Option α} (b : Unit → Option α) (someA : a.isSome = true) :
    (a.orElse b).isSome = true := by
  cases a <;> simp_all

private theorem isSome_orElse_right {α : Type u} (a : Option α) {b : Unit → Option α} (someB : (b ()).isSome = true) :
    (a.orElse b).isSome = true := by
  cases a with
  | none => exact someB
  | some _ => rfl

private theorem checkAppFun {function : Term Γ d (.arrow A B)} (argument : Term Γ d A)
    (found : (nextSpliceMixed function).isSome = true) : (nextSpliceMixed (.app function argument)).isSome = true := by
  cases function with
  | var _ => simp [nextSpliceMixed] at found
  | lam _ => rfl
  | app f a =>
    rw [nextSpliceMixed]
    · exact isSome_orElse_left _ (by simpa only [Option.isSome_map] using found)
    · intro body impossible
      cases impossible

private theorem checkAppArg (function : Term Γ d (.arrow A B)) {argument : Term Γ d A}
    (found : (nextSpliceMixed argument).isSome = true) : (nextSpliceMixed (.app function argument)).isSome = true := by
  cases function with
  | var _ => simpa [nextSpliceMixed, Option.orElse] using found
  | lam _ => rfl
  | app f a =>
    rw [nextSpliceMixed]
    · exact isSome_orElse_right _ (by simpa only [Option.isSome_map] using found)
    · intro body impossible
      cases impossible

private theorem checkNatArg (code : Expr n d) (typed : Typed code) (args : Fin n → Term Γ d .nat) (i : Fin n)
    (found : (nextSpliceMixed (args i)).isSome = true) : (nextSpliceMixed (.natOp code typed args)).isSome = true := by
  rw [nextSpliceMixed]
  split
  · apply List.findSome?_isSome_iff.mpr
    refine ⟨i, List.mem_finRange i, ?_⟩
    exact isSome_orElse_right _ (by simpa only [Option.isSome_map] using found)
  · rfl

private theorem checkSplice (code : Expr (n+1) d) (typed : Typed code) (args : Fin (n+1) → Term Γ d .nat)
    (i : Fin (n+1)) (inner : Expr m d) (innerTyped : Typed inner) (inputs : Fin m → Term Γ d .nat)
    (selected : args i = .natOp inner innerTyped inputs) :
    (nextSpliceMixed (.natOp code typed args)).isSome = true := by
  rw [nextSpliceMixed]
  split
  · apply List.findSome?_isSome_iff.mpr
    refine ⟨i, List.mem_finRange i, ?_⟩
    apply isSome_orElse_left
    change (spliceAt code typed args i).isSome = true
    unfold spliceAt
    split
    · rfl
    all_goals
      rename_i impossible
      rw [selected] at impossible
      cases impossible
  · rfl

theorem nextSpliceMixed_isSome_of_step {left right : Term Γ d A} (move : SpliceMixedStep left right) :
    (nextSpliceMixed left).isSome = true := by
  cases move with
  | mixed primitive => cases primitive with
    | beta step =>
      induction step with
      | head _ _ => rfl
      | lam _ ih => simpa only [nextSpliceMixed, Option.isSome_map] using ih
      | appFun _ ih => exact checkAppFun _ ih
      | appArg _ ih => exact checkAppArg _ ih
      | natArg code typed i _ ih => exact checkNatArg code typed _ i ih
    | native step =>
      induction step with
      | payload code typed args changes => simp [nextSpliceMixed, changes]
      | lam _ ih => simpa only [nextSpliceMixed, Option.isSome_map] using ih
      | appFun _ ih => exact checkAppFun _ ih
      | appArg _ ih => exact checkAppArg _ ih
      | natArg code typed i _ ih => exact checkNatArg code typed _ i ih
  | splice step =>
    induction step with
    | splice code typed args i inner innerTyped inputs selected =>
      exact checkSplice code typed args i inner innerTyped inputs selected
    | lam _ ih => simpa only [nextSpliceMixed, Option.isSome_map] using ih
    | appFun _ ih => exact checkAppFun _ ih
    | appArg _ ih => exact checkAppArg _ ih
    | natArg code typed i _ ih => exact checkNatArg code typed _ i ih

structure SpliceMixedNormalization (term : Term Γ d A) where
  result : Term Γ d A
  reached : SpliceMixedSteps term result
  normal : ∀ right, ¬ SpliceMixedStep result right

def normalizeSpliceMixed (term : Term Γ d A) : SpliceMixedNormalization term :=
  match search : nextSpliceMixed term with
  | none => ⟨term, .refl term, by
      intro right move
      simpa [search] using nextSpliceMixed_isSome_of_step move⟩
  | some found =>
    let rest := normalizeSpliceMixed found.val
    ⟨rest.result, .more found.property rest.reached, rest.normal⟩
termination_by spliceMeasure term
decreasing_by exact found.property.measure_decreases

theorem SpliceMixedSteps.normalForms_simpleEq (chart : BoundSides.Profile d) {source left right : Term Γ d A}
    (toLeft : SpliceMixedSteps source left) (toRight : SpliceMixedSteps source right) :
    SimpleEq chart (normalizeSpliceMixed left).result (normalizeSpliceMixed right).result :=
  (SpliceMixedSteps.simpleEq chart (toLeft.trans (normalizeSpliceMixed left).reached)).symm.trans
    (SpliceMixedSteps.simpleEq chart (toRight.trans (normalizeSpliceMixed right).reached))

theorem SpliceMixedSteps.checkNormalForms (chart : BoundSides.Profile d)
    {source left right : Term (List.replicate v .nat) d .nat}
    (toLeft : SpliceMixedSteps source left) (toRight : SpliceMixedSteps source right) :
    SimpleFunctions.checkOpenNativeEqn chart (normalizeSpliceMixed left).result (normalizeSpliceMixed right).result = true :=
  (checkOpenNativeEqn_iff_simpleEq chart _ _).mpr (toLeft.normalForms_simpleEq chart toRight)

private def succTerm (argument : Term Γ d .nat) : Term Γ d .nat :=
  .natOp (.succ (.var (0 : Fin 1))) (.succ (.var 0)) (fun _ => argument)

private def spliceExample : Term [.nat] 1 .nat :=
  .app (.lam (.natOp (.pred (.succ (.var (0 : Fin 1)))) (.pred (.succ (.var 0)))
    (fun _ => succTerm (.var .here)))) (.var .here)

#guard nativeWrappers (normalizeSpliceMixed spliceExample).result == 1
#guard nativeWeight (normalizeSpliceMixed spliceExample).result == 0
#guard checkOpenNativeEqn (v := 1) [] (normalizeSpliceMixed spliceExample).result (succTerm (.var .here))

end NatCubical.SimpleFunctions
