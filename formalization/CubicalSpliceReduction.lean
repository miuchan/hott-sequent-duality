import CubicalMixedReduction

namespace NatCubical.SimpleFunctions

/-- The input family after replacing the selected slot by the inner
    family. Its order is outer prefix, inner positions, outer suffix. -/
def spliceArgs {α : Type u} (outer : Fin (n+1) → α) (slot : Fin (n+1)) (inner : Fin m → α)
    (index : Fin (n+m)) : α :=
  if before : index.val < slot.val then
    outer ⟨index.val, by have limit := slot.isLt; omega⟩
  else if inside : index.val < slot.val + m then
    inner ⟨index.val - slot.val, by omega⟩
  else
    outer ⟨index.val - m + 1, by have limit := index.isLt; omega⟩

def spliceInnerIndex (slot : Fin (n+1)) (index : Fin m) : Fin (n+m) :=
  ⟨slot.val + index.val, by have first := slot.isLt; have second := index.isLt; omega⟩

def spliceOuterIndex (m : Nat) (slot index : Fin (n+1)) (other : index ≠ slot) : Fin (n+m) :=
  if before : index.val < slot.val then
    ⟨index.val, by have limit := slot.isLt; omega⟩
  else
    ⟨index.val + m - 1, by
      have limit := index.isLt
      have diff : index.val ≠ slot.val := fun eq => other (Fin.ext eq)
      have slotLimit := slot.isLt
      omega⟩

theorem spliceArgs_inner {α : Type u} (outer : Fin (n+1) → α)
    (slot : Fin (n+1)) (inner : Fin m → α) (index : Fin m) :
    spliceArgs outer slot inner (spliceInnerIndex slot index) = inner index := by
  have lower : ¬(spliceInnerIndex slot index).val < slot.val := by
    change ¬slot.val + index.val < slot.val
    omega
  have upper : (spliceInnerIndex slot index).val < slot.val + m := by
    change slot.val + index.val < slot.val + m
    have bound := index.isLt
    omega
  simp only [spliceArgs, lower, upper, dite_false, dite_true]
  apply congrArg inner
  apply Fin.ext
  simp [spliceInnerIndex]

theorem spliceArgs_outer {α : Type u} (outer : Fin (n+1) → α)
    (slot : Fin (n+1)) (inner : Fin m → α) (index : Fin (n+1)) (other : index ≠ slot) :
    spliceArgs outer slot inner (spliceOuterIndex m slot index other) = outer index := by
  unfold spliceOuterIndex
  split
  · rename_i before
    simp only [spliceArgs, before, dite_true]
  · rename_i notBefore
    have diff : index.val ≠ slot.val := fun eq => other (Fin.ext eq)
    have after : slot.val < index.val := by omega
    have notPrefix : ¬index.val + m - 1 < slot.val := by omega
    have notInside : ¬index.val + m - 1 < slot.val + m := by omega
    simp only [spliceArgs, notPrefix, notInside, dite_false]
    apply congrArg outer
    apply Fin.ext
    dsimp only
    omega

/-- The simultaneous native substitution sends the selected old
    variable to the inner code and each other variable to its new slot. -/
def spliceEnvironment (slot : Fin (n+1)) (inner : BoundSides.Expr m d) :
    Fin (n+1) → BoundSides.Expr (n+m) d :=
  fun index =>
    if selected : index = slot then
      BoundSides.replace (fun j => .var (spliceInnerIndex slot j)) inner
    else
      .var (spliceOuterIndex m slot index selected)

theorem spliceEnvironment_here (slot : Fin (n+1)) (inner : BoundSides.Expr m d) :
    spliceEnvironment slot inner slot =
      BoundSides.replace (fun j => .var (spliceInnerIndex slot j)) inner := by
  simp [spliceEnvironment]

theorem spliceEnvironment_other (slot index : Fin (n+1)) (inner : BoundSides.Expr m d)
    (other : index ≠ slot) :
    spliceEnvironment slot inner index = .var (spliceOuterIndex m slot index other) := by
  simp [spliceEnvironment, other]

theorem spliceEnvironment_typed (slot : Fin (n+1)) {inner : BoundSides.Expr m d}
    (typed : BoundSides.Typed inner) (index : Fin (n+1)) :
    BoundSides.Typed (spliceEnvironment slot inner index) := by
  by_cases selected : index = slot
  · subst index
    rw [spliceEnvironment_here]
    exact typed.replaceTerms _ (fun j => .var (spliceInnerIndex slot j))
  · rw [spliceEnvironment_other _ _ _ selected]
    exact .var _

def spliceNative (outerCode : BoundSides.Expr (n+1) d) (outerTyped : BoundSides.Typed outerCode)
    (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (innerCode : BoundSides.Expr m d) (innerTyped : BoundSides.Typed innerCode)
    (inner : Fin m → Term Γ d .nat) : Term Γ d .nat :=
  .natOp (BoundSides.replace (spliceEnvironment slot innerCode) outerCode)
    (outerTyped.replaceTerms _ (spliceEnvironment_typed slot innerTyped))
    (spliceArgs outer slot inner)

/-- Splice one actual native argument into the enclosing native
    operation. Each other argument occurs once and in its original order. -/
inductive SpliceStep : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | splice (outerCode : BoundSides.Expr (n+1) d) (outerTyped : BoundSides.Typed outerCode)
      (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
      (innerCode : BoundSides.Expr m d) (innerTyped : BoundSides.Typed innerCode)
      (inner : Fin m → Term Γ d .nat)
      (selected : outer slot = .natOp innerCode innerTyped inner) :
      SpliceStep (.natOp outerCode outerTyped outer)
        (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner)
  | lam {left right : Term (A :: Γ) d B} :
      SpliceStep left right → SpliceStep (.lam left) (.lam right)
  | appFun {left right : Term Γ d (.arrow A B)} {argument : Term Γ d A} :
      SpliceStep left right → SpliceStep (.app left argument) (.app right argument)
  | appArg {function : Term Γ d (.arrow A B)} {left right : Term Γ d A} :
      SpliceStep left right → SpliceStep (.app function left) (.app function right)
  | natArg (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
      {args : Fin n → Term Γ d .nat} (index : Fin n) {result : Term Γ d .nat} :
      SpliceStep (args index) result →
      SpliceStep (.natOp code typed args) (.natOp code typed (updateNatArg args index result))

def splicePrefix {α : Type u} (outer : Fin (n+1) → α) (slot : Fin (n+1)) (index : Fin slot.val) : α :=
  outer ⟨index.val, by have a := index.isLt; have b := slot.isLt; omega⟩

def spliceSuffix {α : Type u} (outer : Fin (n+1) → α) (slot : Fin (n+1))
    (index : Fin (n-slot.val)) : α :=
  outer ⟨slot.val + 1 + index.val, by have limit := index.isLt; omega⟩

private theorem ofFn_split {α : Type u} {a b total : Nat} (sized : a + b = total)
    (values : Fin total → α) :
    List.ofFn values =
      (List.ofFn fun i : Fin a => values ⟨i.val, by have h := i.isLt; omega⟩) ++
      (List.ofFn fun i : Fin b => values ⟨a + i.val, by have h := i.isLt; omega⟩) := by
  subst total
  rw [List.ofFn_add]
  rfl

/-- Splicing preserves the exact list of untouched argument positions. -/
theorem spliceArgs_order {α : Type u} (outer : Fin (n+1) → α)
    (slot : Fin (n+1)) (inner : Fin m → α) :
    List.ofFn (spliceArgs outer slot inner) =
      List.ofFn (splicePrefix outer slot) ++ List.ofFn inner ++ List.ofFn (spliceSuffix outer slot) := by
  let suffix := n - slot.val
  have bound := slot.isLt
  have sized : slot.val + (m + suffix) = n + m := by dsimp [suffix]; omega
  let tail (j : Fin (m + suffix)) :=
    spliceArgs outer slot inner ⟨slot.val + j.val, by have limit := j.isLt; omega⟩
  have beforeEq : (fun i : Fin slot.val => spliceArgs outer slot inner
      ⟨i.val, by have limit := i.isLt; omega⟩) = splicePrefix outer slot := by
    funext i
    have present := i.isLt
    simp [spliceArgs, splicePrefix, present]
  have inside : (fun i : Fin m => tail ⟨i.val, by have limit := i.isLt; omega⟩) = inner := by
    funext i
    exact spliceArgs_inner outer slot inner i
  have outside : (fun i : Fin suffix => tail ⟨m + i.val, by have limit := i.isLt; omega⟩) =
      spliceSuffix outer slot := by
    funext i
    have noPrefix : ¬slot.val + (m + i.val) < slot.val := by omega
    have noMiddle : ¬slot.val + (m + i.val) < slot.val + m := by omega
    simp only [tail, spliceArgs, spliceSuffix]
    simp only [noPrefix, noMiddle, dite_false]
    apply congrArg outer
    apply Fin.ext
    dsimp only
    omega
  calc
    List.ofFn (spliceArgs outer slot inner) = List.ofFn (splicePrefix outer slot) ++ List.ofFn tail := by
      rw [ofFn_split sized, beforeEq]
    _ = _ := by rw [ofFn_split (a := m) (b := suffix) rfl tail, inside, outside, List.append_assoc]

private theorem originalArgs_order {α : Type u} (outer : Fin (n+1) → α) (slot : Fin (n+1)) :
    List.ofFn outer = List.ofFn (splicePrefix outer slot) ++ [outer slot] ++ List.ofFn (spliceSuffix outer slot) := by
  let suffix := n - slot.val
  have bound := slot.isLt
  have sized : slot.val + (1 + suffix) = n + 1 := by dsimp [suffix]; omega
  let tail (j : Fin (1 + suffix)) :=
    outer ⟨slot.val + j.val, by have limit := j.isLt; omega⟩
  have singleton : (List.ofFn fun i : Fin 1 => tail ⟨i.val, by have limit := i.isLt; omega⟩) =
      [outer slot] := by
    simp [List.ofFn_succ, tail]
  have outside : (fun i : Fin suffix => tail ⟨1 + i.val, by have limit := i.isLt; omega⟩) =
      spliceSuffix outer slot := by
    funext i
    simp only [tail, spliceSuffix, Nat.add_assoc]
  calc
    List.ofFn outer = List.ofFn (splicePrefix outer slot) ++ List.ofFn tail :=
      ofFn_split sized outer
    _ = _ := by rw [ofFn_split (a := 1) (b := suffix) rfl tail, singleton, outside, List.append_assoc]

theorem spliceArgs_map {α : Type u} {β : Type v} (f : α → β)
    (outer : Fin (n+1) → α) (slot : Fin (n+1)) (inner : Fin m → α) :
    (fun j => f (spliceArgs outer slot inner j)) =
      spliceArgs (fun j => f (outer j)) slot (fun j => f (inner j)) := by
  funext j
  unfold spliceArgs
  split
  · rfl
  · split <;> rfl

theorem spliceArgs_sum {α : Type u} (weight : α → Nat)
    (outer : Fin (n+1) → α) (slot : Fin (n+1)) (inner : Fin m → α) :
    (List.ofFn (fun i => weight (spliceArgs outer slot inner i))).sum + weight (outer slot) =
      (List.ofFn (fun i => weight (outer i))).sum + (List.ofFn (fun i => weight (inner i))).sum := by
  rw [spliceArgs_map weight, spliceArgs_order, originalArgs_order (fun i => weight (outer i)) slot]
  simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem closedNat_eq_code {a b : ClosedNat d} (same : a.code = b.code) : a = b := by
  cases a
  cases b
  cases same
  rfl

/-- The two substitutions used by a splice compute the same actual
    native code as evaluating the old argument first. -/
theorem spliceNative_denote (outerCode : BoundSides.Expr (n+1) d) (outerTyped : BoundSides.Typed outerCode)
    (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (innerCode : BoundSides.Expr m d) (innerTyped : BoundSides.Typed innerCode)
    (inner : Fin m → Term Γ d .nat) (selected : outer slot = .natOp innerCode innerTyped inner)
    (values : Valuation Γ d) :
    (Term.natOp outerCode outerTyped outer).denote values =
      (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner).denote values := by
  apply closedNat_eq_code
  let after (j : Fin (n+m)) := ((spliceArgs outer slot inner j).denote values).code
  change BoundSides.replace (fun i => ((outer i).denote values).code) outerCode =
    BoundSides.replace after (BoundSides.replace (spliceEnvironment slot innerCode) outerCode)
  rw [BoundSides.replace_compose]
  apply congrArg (fun env => BoundSides.replace env outerCode)
  funext i
  by_cases chosen : i = slot
  · subst i
    rw [selected, spliceEnvironment_here, BoundSides.replace_compose]
    change BoundSides.replace (fun j => ((inner j).denote values).code) innerCode =
      BoundSides.replace (fun j => after (spliceInnerIndex slot j)) innerCode
    apply congrArg (fun env => BoundSides.replace env innerCode)
    funext j
    dsimp only [after]
    rw [spliceArgs_inner]
  · rw [spliceEnvironment_other _ _ _ chosen]
    change ((outer i).denote values).code = after (spliceOuterIndex m slot i chosen)
    dsimp only [after]
    rw [spliceArgs_outer]

theorem SpliceStep.denote_eq {left right : Term Γ d A} (move : SpliceStep left right) :
    ∀ values : Valuation Γ d, left.denote values = right.denote values := by
  induction move with
  | splice outerCode outerTyped outer slot innerCode innerTyped inner selected =>
    exact spliceNative_denote outerCode outerTyped outer slot innerCode innerTyped inner selected
  | lam _ ih =>
    intro values
    funext argument
    exact ih (values.extend argument)
  | appFun _ ih =>
    intro values
    simp only [Term.denote, ih values]
  | appArg _ ih =>
    intro values
    simp only [Term.denote, ih values]
  | @natArg n dimensions context code typed arguments index result _ ih =>
    intro values
    have same : (fun i => (arguments i).denote values) =
        (fun i => (updateNatArg arguments index result i).denote values) := by
      funext i
      by_cases selected : i = index
      · subst i
        simpa [updateNatArg] using ih values
      · simp [updateNatArg, selected]
    simp only [Term.denote]
    rw [same]

/-- Erasing payloads isolates ordinary beta cost. Splicing flattens an
    associative sum of argument costs and preserves that measure. -/
theorem SpliceStep.erased_cost_eq {left right : Term Γ d A} (move : SpliceStep left right) :
    BetaCostEq left.erasePayloads right.erasePayloads := by
  induction move with
  | @splice n d Γ m outerCode outerTyped outer slot innerCode innerTyped inner selected =>
    let erasedOuter := fun i => (outer i).erasePayloads
    let erasedInner := fun i => (inner i).erasePayloads
    have chosen : erasedOuter slot = .natOp (BoundSides.Expr.zero : BoundSides.Expr m d)
        .zero erasedInner := congrArg Term.erasePayloads selected
    change BetaCostEq (.natOp (BoundSides.Expr.zero : BoundSides.Expr (n+1) d) .zero erasedOuter)
      (.natOp (BoundSides.Expr.zero : BoundSides.Expr (n+m) d) .zero
        (fun i => (spliceArgs outer slot inner i).erasePayloads))
    rw [spliceArgs_map Term.erasePayloads]
    exact BetaCostEq.natOp_splice chosen (fun weight =>
      spliceArgs_sum weight erasedOuter slot erasedInner)
  | lam moved ih => exact .lam ih
  | appFun moved ih => exact .app ih (.refl _)
  | appArg moved ih => exact .app (.refl _) ih
  | @natArg n d Γ code typed args index result moved ih =>
    change BetaCostEq (.natOp (BoundSides.Expr.zero : BoundSides.Expr n d) .zero
        (fun i => (args i).erasePayloads))
      (.natOp (BoundSides.Expr.zero : BoundSides.Expr n d) .zero
        (fun i => (updateNatArg args index result i).erasePayloads))
    apply BetaCostEq.natOp
    intro i
    by_cases selected : i = index
    · subst i
      simpa [updateNatArg] using ih
    · simp [updateNatArg, selected]
      exact .refl _

private theorem sum_update (values : Fin (n+1) → Nat) (slot : Fin (n+1)) (value : Nat) :
    (List.ofFn (fun i => if i = slot then value else values i)).sum + values slot =
      (List.ofFn values).sum + value := by
  let changed (i : Fin (n+1)) := if i = slot then value else values i
  have first : splicePrefix changed slot = splicePrefix values slot := by
    funext i
    let index : Fin (n+1) := ⟨i.val, by have a := i.isLt; have b := slot.isLt; omega⟩
    have different : index ≠ slot := by
      intro same
      have eq := congrArg Fin.val same
      change i.val = slot.val at eq
      have bound := i.isLt
      omega
    change changed index = values index
    simp [changed, different]
  have last : spliceSuffix changed slot = spliceSuffix values slot := by
    funext i
    let index : Fin (n+1) := ⟨slot.val + 1 + i.val, by have bound := i.isLt; omega⟩
    have different : index ≠ slot := by
      intro same
      have eq := congrArg Fin.val same
      change slot.val + 1 + i.val = slot.val at eq
      omega
    change changed index = values index
    simp [changed, different]
  have middle : changed slot = value := by simp [changed]
  change (List.ofFn changed).sum + values slot = (List.ofFn values).sum + value
  rw [originalArgs_order changed slot, originalArgs_order values slot, first, last, middle]
  simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem sum_arguments_update (weight : Term Γ d .nat → Nat)
    (args : Fin n → Term Γ d .nat) (slot : Fin n) (value : Term Γ d .nat) :
    (List.ofFn (fun i => weight (updateNatArg args slot value i))).sum + weight (args slot) =
      (List.ofFn (fun i => weight (args i))).sum + weight value := by
  cases n with
  | zero => exact Fin.elim0 slot
  | succ n =>
    have updated : (fun i => weight (updateNatArg args slot value i)) =
        (fun i => if i = slot then weight value else weight (args i)) := by
      funext i
      by_cases selected : i = slot <;> simp [updateNatArg, selected]
    rw [updated]
    exact sum_update (fun i => weight (args i)) slot (weight value)

/-- Count native syntax nodes in all ordinary subterms. -/
def nativeWrappers : Term Γ d A → Nat
  | .var _ => 0
  | .lam body => nativeWrappers body
  | .app f a => nativeWrappers f + nativeWrappers a
  | .natOp _ _ args => 1 + (List.ofFn (fun i => nativeWrappers (args i))).sum

theorem SpliceStep.wrapper_count {left right : Term Γ d A} (move : SpliceStep left right) :
    nativeWrappers right + 1 = nativeWrappers left := by
  induction move with
  | splice outerCode outerTyped outer slot innerCode innerTyped inner selected =>
    have count := spliceArgs_sum nativeWrappers outer slot inner
    rw [selected] at count
    change (List.ofFn (fun i => nativeWrappers (spliceArgs outer slot inner i))).sum +
      (1 + (List.ofFn (fun i => nativeWrappers (inner i))).sum) =
      (List.ofFn (fun i => nativeWrappers (outer i))).sum +
        (List.ofFn (fun i => nativeWrappers (inner i))).sum at count
    change 1 + (List.ofFn (fun i => nativeWrappers (spliceArgs outer slot inner i))).sum + 1 =
      1 + (List.ofFn (fun i => nativeWrappers (outer i))).sum
    omega
  | lam move ih => exact ih
  | appFun move ih => simp only [nativeWrappers]; omega
  | appArg move ih => simp only [nativeWrappers]; omega
  | @natArg n d Γ code typed args index result move ih =>
    simp only [nativeWrappers]
    have cost := sum_arguments_update nativeWrappers args index result
    omega

theorem NativeStep.wrapper_count {left right : Term Γ d A} (move : NativeStep left right) :
    nativeWrappers right = nativeWrappers left := by
  induction move with
  | payload => rfl
  | lam _ ih => exact ih
  | appFun _ ih => exact congrArg (· + _) ih
  | appArg _ ih => exact congrArg (_ + ·) ih
  | @natArg n d Γ code typed args index result move ih =>
    simp only [nativeWrappers]
    have cost := sum_arguments_update nativeWrappers args index result
    omega

/-- Ordinary beta, genuine payload preparation, or native splicing. -/
inductive SpliceMixedStep : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | mixed : MixedStep left right → SpliceMixedStep left right
  | splice : SpliceStep left right → SpliceMixedStep left right

def spliceMeasure (term : Term Γ d A) : Nat × (Nat × Nat) :=
  (betaMeasure term.erasePayloads, nativeWrappers term, nativeWeight term)

theorem SpliceMixedStep.measure_decreases {left right : Term Γ d A} (move : SpliceMixedStep left right) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (spliceMeasure right) (spliceMeasure left) := by
  apply Prod.lex_def.mpr
  cases move with
  | mixed move =>
    cases move with
    | beta ordinary => exact .inl ((ordinary.mapPayload (fun _ _ => ⟨.zero, .zero⟩)).measure_decreases)
    | native prepare =>
      exact .inr ⟨congrArg betaMeasure prepare.erased_eq.symm,
        Prod.lex_def.mpr (.inr ⟨prepare.wrapper_count, prepare.weight_decreases⟩)⟩
  | splice splice =>
    have fewer : nativeWrappers right < nativeWrappers left := by
      have count := splice.wrapper_count
      omega
    exact .inr ⟨splice.erased_cost_eq.measure_eq.symm, Prod.lex_def.mpr (.inl fewer)⟩

/-- Every interleaving of the three typed rules terminates. -/
theorem spliceMixedStep_wellFounded (Γ : List Ty) (d : Nat) (A : Ty) :
    WellFounded (fun reduct term : Term Γ d A => SpliceMixedStep term reduct) :=
  Subrelation.wf (fun step => step.measure_decreases)
    (InvImage.wf spliceMeasure (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)

end NatCubical.SimpleFunctions
