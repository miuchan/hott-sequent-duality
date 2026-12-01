import CubicalDependentConfluence

namespace NatCubical.DependentVectors

open BoundSides (CubeSub Eqn Expr ObservationReady Profile Typed)
open SimpleFunctions (ChartImage Environment OpenNativeCode RelatedValuationsWith SimpleEq SymbolicValuation Var
  natVar natVarIndex reflectedNat reifyOpenNat reifyOpenNat_reflected reifyOpenNat_simpleEq singleChart)

structure ObservedIndex (chart : Profile d) (index : NatIndex (List.replicate v .nat) d) where
  result : OpenNativeCode v d
  ready : ObservationReady result.code
  converted : SimpleEq chart index result.term
  evaluated : Eqn chart (index.evalSymbolic (reflectedNat v d)).code result.code

/-- Observe a checked index after both ordinary normalization and native
    chart preparation. The witness uses the original Nat variables. -/
def observeIndex (chart : Profile d) (index : NatIndex (List.replicate v .nat) d) : ObservedIndex chart index := by
  let initial := reifyOpenNat index
  have source := BoundSides.chartValue_sound chart initial.typed
  let result : OpenNativeCode v d := ⟨_, source.typed.right⟩
  refine ⟨result, (BoundSides.chartPreparedValue_ready chart initial.typed).observe chart,
    (reifyOpenNat_simpleEq chart index).trans (.payload source (fun i => .var (natVar i))), ?_⟩
  rw [← reifyOpenNat_reflected index]
  exact source

private theorem codeZero_simpleEq (chart : Profile d) :
    SimpleEq chart ((⟨.zero, .zero⟩ : OpenNativeCode v d).term) natZero := by
  let outer : OpenNativeCode 0 d := ⟨.zero, .zero⟩
  let children : Fin 0 → OpenNativeCode v d := Fin.elim0
  let args : Fin v → NatIndex (List.replicate v .nat) d := fun i => .var (natVar i)
  have noArgs : (fun i => (children i).applyTo args) =
    (Fin.elim0 : Fin 0 → NatIndex (List.replicate v .nat) d) := by
    funext index
    exact Fin.elim0 index
  have shape := SimpleEq.fusion (chart := chart) outer children args
  rw [noArgs] at shape
  exact shape.symm

private theorem codeSucc_simpleEq (chart : Profile d) (child : OpenNativeCode v d) :
    SimpleEq chart ((⟨.succ child.code, .succ child.typed⟩ : OpenNativeCode v d).term) (natSucc child.term) :=
  (SimpleEq.fusion (chart := chart) (⟨.succ (.var 0), .succ (.var 0)⟩ : OpenNativeCode 1 d)
    (fun _ => child) (fun i => .var (natVar i))).symm

theorem ObservedIndex.zero_iff {chart : Profile d} {index : NatIndex (List.replicate v .nat) d}
    (observed : ObservedIndex chart index) (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) :
    observed.result.code = .zero ↔ SimpleEq chart index natZero := by
  constructor
  · intro exposesZero
    have code : observed.result = (⟨.zero, .zero⟩ : OpenNativeCode v d) := OpenNativeCode.ext_code exposesZero
    have result := observed.converted
    rw [code] at result
    exact result.trans (codeZero_simpleEq chart)
  · intro eq
    have native := SimpleEq.reifyOpenNat_eqn eq
    rw [reifyOpenNat_reflected index, reifyOpenNat_reflected natZero] at native
    have known := observed.evaluated.symm.trans native
    exact observed.ready.zero_of_readNat_zero (fun numbers => known.readNat valid numbers)

theorem ObservedIndex.succ_iff {chart : Profile d} {index : NatIndex (List.replicate v .nat) d}
    (observed : ObservedIndex chart index) (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) :
    (∃ child, observed.result.code = .succ child) ↔ ∃ previous, SimpleEq chart index (natSucc previous) := by
  constructor
  · rintro ⟨child, exposesSucc⟩
    have hasType : Typed (.succ child) := exposesSucc ▸ observed.result.typed
    let previous : OpenNativeCode v d := ⟨child, hasType.unSucc⟩
    have code : observed.result = ⟨.succ previous.code, .succ previous.typed⟩ := OpenNativeCode.ext_code exposesSucc
    have result := observed.converted
    rw [code] at result
    exact ⟨previous.term, result.trans (codeSucc_simpleEq chart previous)⟩
  · rintro ⟨previous, eq⟩
    have native := SimpleEq.reifyOpenNat_eqn eq
    rw [reifyOpenNat_reflected index, reifyOpenNat_reflected (natSucc previous)] at native
    have literals := (observed.evaluated.symm.trans native).readNat valid (fun _ => 0)
    have positive : 0 < BoundSides.readNat (fun _ => 0) observed.result.code := by
      rw [literals]
      exact Nat.zero_lt_succ _
    obtain ⟨child, head, _⟩ := observed.ready.succ_of_positive positive
    exact ⟨child, head⟩

/-- Constructor activation is stable along an admissible cube change.
    The code returned by observation can itself change on the new chart. -/
theorem ObservedIndex.zero_reindex {chart : Profile d} {index : NatIndex (List.replicate v .nat) d}
    (observed : ObservedIndex chart index) (unfolds : observed.result.code = .zero)
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub chart target)
    (targetValid : CCHMGeometry.Consistent (BoundSides.signed target)) :
    (observeIndex target (index.reindex sub)).result.code = .zero := by
  have sourceValid := BoundSides.pullCube_coverage_consistent_origin sub forced targetValid
  have reindexed := ((observed.zero_iff sourceValid).mp unfolds).reindex sub forced
  rw [natZero_reindex sub] at reindexed
  exact ((observeIndex target (index.reindex sub)).zero_iff targetValid).mpr reindexed

theorem ObservedIndex.succ_reindex {chart : Profile d} {index : NatIndex (List.replicate v .nat) d}
    (observed : ObservedIndex chart index) (unfolds : ∃ child, observed.result.code = .succ child)
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub chart target)
    (targetValid : CCHMGeometry.Consistent (BoundSides.signed target)) :
    ∃ child, (observeIndex target (index.reindex sub)).result.code = .succ child := by
  have sourceValid := BoundSides.pullCube_coverage_consistent_origin sub forced targetValid
  obtain ⟨previous, proof⟩ := (observed.succ_iff sourceValid).mp unfolds
  apply ((observeIndex target (index.reindex sub)).succ_iff targetValid).mpr
  exact ⟨previous.reindex sub, proof.reindex sub forced⟩

private theorem ObservedIndex.numeric {chart : Profile d} {index : NatIndex (List.replicate v .nat) d}
    (observed : ObservedIndex chart index) (valid : CCHMGeometry.Consistent (BoundSides.signed chart))
    (numbers : Fin v → Nat) : BoundSides.readNat numbers observed.result.code =
      BoundSides.readNat numbers (index.evalSymbolic (reflectedNat v d)).code :=
  (observed.evaluated.readNat valid numbers).symm

theorem ObservedIndex.zero_chart_iff {chart next : Profile d} {index : NatIndex (List.replicate v .nat) d}
    (first : ObservedIndex chart index) (second : ObservedIndex next index)
    (validFirst : CCHMGeometry.Consistent (BoundSides.signed chart))
    (validSecond : CCHMGeometry.Consistent (BoundSides.signed next)) :
    first.result.code = .zero ↔ second.result.code = .zero := by
  have sameEnv (numbers : Fin v → Nat) : BoundSides.readNat numbers first.result.code =
      BoundSides.readNat numbers second.result.code :=
    (first.numeric validFirst numbers).trans (second.numeric validSecond numbers).symm
  constructor
  · intro eq
    apply second.ready.zero_of_readNat_zero
    intro numbers
    rw [← sameEnv numbers, eq]
    rfl
  · intro eq
    apply first.ready.zero_of_readNat_zero
    intro numbers
    rw [sameEnv numbers, eq]
    rfl

theorem ObservedIndex.succ_chart_iff {chart next : Profile d} {index : NatIndex (List.replicate v .nat) d}
    (first : ObservedIndex chart index) (second : ObservedIndex next index)
    (validFirst : CCHMGeometry.Consistent (BoundSides.signed chart))
    (validSecond : CCHMGeometry.Consistent (BoundSides.signed next)) :
    (∃ child, first.result.code = .succ child) ↔ (∃ child, second.result.code = .succ child) := by
  have same : BoundSides.readNat (fun _ => 0) first.result.code =
      BoundSides.readNat (fun _ => 0) second.result.code :=
    (first.numeric validFirst _).trans (second.numeric validSecond _).symm
  constructor
  · rintro ⟨child, eq⟩
    have positive : 0 < BoundSides.readNat (fun _ => 0) second.result.code := by
      rw [← same, eq]
      exact Nat.zero_lt_succ _
    obtain ⟨child, head, _⟩ := second.ready.succ_of_positive positive
    exact ⟨child, head⟩
  · rintro ⟨child, eq⟩
    have positive : 0 < BoundSides.readNat (fun _ => 0) first.result.code := by
      rw [same, eq]
      exact Nat.zero_lt_succ _
    obtain ⟨child, head, _⟩ := first.ready.succ_of_positive positive
    exact ⟨child, head⟩

structure IndexPresentation (chart : Profile d) (code : OpenNativeCode v d) where
  index : NatIndex (List.replicate v .nat) d
  converts : SimpleEq chart code.term index

/-- Expose the entire constructor prefix rather than asking whether the
    original index happens to have the required syntactic constructor. -/
def exposeIndex (chart : Profile d) : (code : Expr v d) → (typed : Typed code) → IndexPresentation chart ⟨code, typed⟩
  | .zero, _ => ⟨natZero, codeZero_simpleEq chart⟩
  | .succ child, typed =>
    let rest := exposeIndex chart child typed.unSucc
    ⟨natSucc rest.index, (codeSucc_simpleEq chart ⟨child, typed.unSucc⟩).trans
      (.natArgs _ _ (fun _ => rest.converts))⟩
  | .var name, typed => ⟨(⟨.var name, typed⟩ : OpenNativeCode v d).term, .refl _⟩
  | .pred child, typed => ⟨(⟨.pred child, typed⟩ : OpenNativeCode v d).term, .refl _⟩
  | .box cap side, typed => ⟨(⟨.box cap side, typed⟩ : OpenNativeCode v d).term, .refl _⟩

/-- A chart-guided computation changes the presentation of the index by
    a source equation and normalizes the term at that actual family. -/
structure ChartReplica (chart : Profile d) (length : NatIndex Γ d) (value : Term Γ d (.base .nat)) where
  presented : NatIndex Γ d
  converts : SimpleEq chart length presented
  computed : ContextNormalization (Term.replicate presented value)

def ChartReplica.checked {chart : Profile d} {length : NatIndex Γ d} {value : Term Γ d (.base .nat)}
    (replica : ChartReplica chart length value) : ConvertedTerm chart (.vec length) :=
  ⟨.vec replica.presented, replica.computed.result, .vec replica.converts.symm⟩

def normalizeReplicaOn (chart : Profile d) (length : NatIndex (List.replicate v .nat) d)
    (value : Term (List.replicate v .nat) d (.base .nat)) : ChartReplica chart length value :=
  let observed := observeIndex chart length
  let exposed := exposeIndex chart observed.result.code observed.result.typed
  ⟨exposed.index, observed.converted.trans exposed.converts, normalizeContext (.replicate exposed.index value)⟩

private theorem noArrowVariable (count : Nat) : Var (List.replicate count .nat) (.arrow A B) → False := by
  induction count with
  | zero =>
    intro name
    cases name
  | succ _ ih =>
    intro name
    cases name with
    | there old => exact ih old

private theorem natVarIndex_natVar (index : Fin v) : natVarIndex (natVar index) = index := by
  induction v with
  | zero => exact Fin.elim0 index
  | succ n ih =>
    refine Fin.cases rfl (fun i => ?_) index
    change (natVarIndex (natVar i)).succ = i.succ
    rw [ih]

private def nativeArguments (args : Fin v → NatIndex Γ d) : Environment (List.replicate v .nat) Γ d :=
  fun {type} => match type with
  | .nat => fun name => args (natVarIndex name)
  | .arrow _ _ => fun name => (noArrowVariable v name).elim

private theorem code_applyTo_subst (code : OpenNativeCode v d) (args : Fin v → NatIndex Γ d) :
    code.term.subst (nativeArguments args) = code.applyTo args := by
  change SimpleFunctions.Term.natOp code.code code.typed (fun i => nativeArguments args (natVar i)) = _
  apply congrArg (SimpleFunctions.Term.natOp code.code code.typed)
  funext index
  change args (natVarIndex (natVar index)) = args index
  rw [natVarIndex_natVar]

/-- A certified presentation can be used at an arbitrary ambient ordinary
    context. The arguments of the code are preserved as actual terms, while
    its native constructor prefix is exposed in the requested chart. -/
def normalizeReplicaFromCode (chart : Profile d) {length : NatIndex Γ d} (value : Term Γ d (.base .nat))
    (code : OpenNativeCode v d) (args : Fin v → NatIndex Γ d)
    (presentation : SimpleEq chart length (code.applyTo args)) : ChartReplica chart length value := by
  have observed := BoundSides.chartValue_sound chart code.typed
  let presentedCode : OpenNativeCode v d := ⟨_, observed.typed.right⟩
  let exposed := exposeIndex chart presentedCode.code presentedCode.typed
  let rebuilt := exposed.index.subst (nativeArguments args)
  have rebuilds : SimpleEq chart (presentedCode.applyTo args) rebuilt := by
    have transported := exposed.converts.subst (nativeArguments args)
    rw [code_applyTo_subst] at transported
    exact transported
  exact ⟨rebuilt, presentation.trans ((SimpleEq.payload observed args).trans rebuilds),
    normalizeContext (.replicate rebuilt value)⟩

private theorem constVector_heq {n m : Nat} (same : n = m) (value : A) :
    HEq (fun _ : Fin n => value) (fun _ : Fin m => value) := by
  cases same
  rfl

/-- The result of chart-guided evaluation, transported to the original
    requested family, computes the same vector as the source operation. -/
theorem ChartReplica.eval_eq {chart : Profile d} {length : NatIndex Γ d} {value : Term Γ d (.base .nat)}
    (replica : ChartReplica chart length value) (valid : CCHMGeometry.Consistent (BoundSides.signed chart))
    (numbers : Fin w → Nat) (values : SymbolicValuation w d Γ)
    (stable : RelatedValuationsWith (singleChart d) chart values values) :
    replica.checked.eval valid numbers values stable = (Term.replicate length value).eval numbers values := by
  have beforeAfter := contextSteps_eval_eq replica.computed.reached numbers values
  have native := replica.converts.evalSymbolic_soundWith (fun _ member => member) stable
  have lengths : indexValue numbers values length = indexValue numbers values replica.presented := native.readNat valid numbers
  apply eq_of_heq
  unfold ConvertedTerm.eval ChartReplica.checked
  change HEq (cast _ (replica.computed.result.eval numbers values))
    ((Term.replicate length value).eval numbers values)
  exact (cast_heq _ _).trans ((heq_of_eq beforeAfter.symm).trans (constVector_heq lengths.symm _))

section Examples

private def openContext : List SimpleFunctions.Ty := List.replicate 1 .nat
private def n : NatIndex openContext 1 := .var .here
private def fill : Term openContext 1 (.base .nat) := .base n

private def successorCode : Expr 1 1 :=
  .box (.succ (.var 0)) (.cons [(0, true)] (.succ (.var 0)) .empty)

private theorem successorTyped : Typed successorCode :=
  BoundSides.Typed.singletonBox [(0, true)] (.succ (.var 0)) (.succ (.var 0))
    (.succ (.var 0)) (.succ (.var 0)) (.refl (.succ (.var 0)))

private def boxedSuccessor : NatIndex openContext 1 := .natOp successorCode successorTyped (fun _ => n)

private def visibleElements : Term Γ d type → Nat
  | .cons _ tail => 1 + visibleElements tail
  | _ => 0

-- The head constructor is obtained from the native box, although the
-- input length is not written as a syntactic successor.
#guard visibleElements (normalizeReplicaOn (v := 1) [(0, true)] boxedSuccessor fill).computed.result == 1

private def fullyComputedZero : NatIndex openContext 1 :=
  .natOp (.pred (.succ (.var (0 : Fin 1)))) (.pred (.succ (.var 0))) (fun _ => natZero)

private def isEmptyVector : Term Γ d type → Bool
  | .nilOf _ _ => true
  | _ => false

#guard isEmptyVector (normalizeReplicaOn (v := 1) [] fullyComputedZero fill).computed.result

private def applyFreeFunction : NatIndex [.arrow .nat .nat, .nat] 1 :=
  .app (.var .here) (.var (.there .here))

private def openSuccessor : OpenNativeCode 1 1 := ⟨.succ (.var 0), .succ (.var 0)⟩

-- A supplied native presentation supports actual arguments from a larger
-- context, including applications of an ordinary function hypothesis.
#guard visibleElements (normalizeReplicaFromCode [] (.base applyFreeFunction) openSuccessor
  (fun _ => applyFreeFunction) (.refl (openSuccessor.applyTo (fun _ => applyFreeFunction)))).computed.result == 1

end Examples

end NatCubical.DependentVectors
