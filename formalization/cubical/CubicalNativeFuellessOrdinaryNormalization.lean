import CubicalNativeFiniteOrdinaryNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.FuellessOrdinaryNormalization

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver certify)
open FormationCertificates (OrdinaryHead)
open NativeCutProof (OrdinaryBeta EndpointSkeletonOrder endpointSkeletonRank ordinaryPackedRoots)
open NativeCutProof.NatNormalization
open NativeJudgement (CompatibleStep)
open FiniteOrdinaryNormalization (Execution selectRoot selectLambda)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

private abbrev Lower (next first : NativeCutProof scope) : Prop :=
  EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank

private theorem lower_wf : WellFounded (Lower (scope := scope)) :=
  InvImage.wf endpointSkeletonRank (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf

private theorem lexTrans {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
    (left : ∀ {x y z}, r x y → r y z → r x z)
    (right : ∀ {x y z}, s x y → s y z → s x z)
    {x y z : X × Y} (first : Prod.Lex r s x y) (next : Prod.Lex r s y z) : Prod.Lex r s x z := by
  cases first with
  | left _ _ edge =>
    cases next with
    | left _ _ after => exact .left _ _ (left edge after)
    | right _ _ => exact .left _ _ edge
  | right _ edge =>
    cases next with
    | left _ _ after => exact .left _ _ after
    | right _ after => exact .right _ (right edge after)

private theorem lower_trans {first current next : NativeCutProof scope}
    (nextLt : Lower next current) (currentLt : Lower current first) : Lower next first := by
  have two : ∀ {x y z : Nat × Nat}, Prod.Lex Nat.lt Nat.lt x y →
      Prod.Lex Nat.lt Nat.lt y z → Prod.Lex Nat.lt Nat.lt x z := by
    intro x y z first next
    exact lexTrans (r := Nat.lt) (s := Nat.lt) Nat.lt_trans Nat.lt_trans first next
  have three : ∀ {x y z : (Nat × Nat) × Nat}, Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt x y →
      Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt y z → Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt x z := by
    intro x y z first next
    exact lexTrans (r := Prod.Lex Nat.lt Nat.lt) (s := Nat.lt) two Nat.lt_trans first next
  exact lexTrans (r := Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt) (s := Nat.lt) three Nat.lt_trans nextLt currentLt

private theorem trace_then_lower {first current next : NativeCutProof scope}
    (trace : ReductionPath Integrated.Exact first current) (strict : Lower next current) : Lower next first := by
  induction trace with
  | refl => exact strict
  | more step _ follow => exact lower_trans (follow strict) (Integrated.exact_rank step)

private theorem trace_eq_or_lower {first next : NativeCutProof scope}
    (trace : ReductionPath Integrated.Exact first next) : next = first ∨ Lower next first := by
  induction trace with
  | refl => exact .inl rfl
  | more step _ ih =>
    rcases ih with rfl | follow
    · exact .inr (Integrated.exact_rank step)
    · exact .inr (lower_trans follow (Integrated.exact_rank step))

private theorem trace_lower {first next : NativeCutProof scope} (trace : ReductionPath Integrated.Exact first next)
    (positive : first ≠ next) : Lower next first :=
  (trace_eq_or_lower trace).resolve_left (Ne.symm positive)

private theorem tree_lower {child whole : NativeCutProof scope}
    (proper : sizeOf child.proof.tree < sizeOf whole.proof.tree) : Lower child whole :=
  .left _ _ (.left _ _ (.left _ _ proper))

section Subterms

variable {domain : Small c} {family : Small domain.family.total}
  {left : Section domain} {right : Section (family.reindex left.member)}
  (tail : Derivation domain.family.total family)
  (lhs : NativeJudgement true scope left) (rhs : NativeJudgement true scope right)

private theorem pairLeft_lower : Lower (pack lhs) (pack (.pair tail lhs rhs)) := by
  apply tree_lower
  change sizeOf lhs.tree < sizeOf (NativeJudgement.RuleTree.node .pair [lhs.tree, rhs.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

private theorem pairRight_lower : Lower (pack rhs) (pack (.pair tail lhs rhs)) := by
  apply tree_lower
  change sizeOf rhs.tree < sizeOf (NativeJudgement.RuleTree.node .pair [lhs.tree, rhs.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

variable {function : Section (domain.pi family)} (fn : NativeJudgement true scope function)

private theorem applyFn_lower : Lower (pack fn) (pack (.apply tail fn lhs)) := by
  apply tree_lower
  change sizeOf fn.tree < sizeOf (NativeJudgement.RuleTree.node .apply [fn.tree, lhs.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

private theorem applyArg_lower : Lower (pack lhs) (pack (.apply tail fn lhs)) := by
  apply tree_lower
  change sizeOf lhs.tree < sizeOf (NativeJudgement.RuleTree.node .apply [fn.tree, lhs.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

variable {sum : Section (domain.sigma family)} (operand : NativeJudgement true scope sum)

private theorem first_lower (head : Derivation c domain) :
    Lower (pack operand) (pack (.first head operand)) := by
  apply tree_lower
  change sizeOf operand.tree < sizeOf (NativeJudgement.RuleTree.node .first [operand.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

private theorem second_lower : Lower (pack operand) (pack (.second tail operand)) := by
  apply tree_lower
  change sizeOf operand.tree < sizeOf (NativeJudgement.RuleTree.node .second [operand.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

end Subterms

private theorem convert_lower {B : Small c} (form : Derivation c B) (iso : FibrantIso A B)
    (body : NativeJudgement true scope a) : Lower (pack body) (pack (.convert form iso body)) :=
  .left _ _ (.right _ (Nat.lt_succ_self _))

private theorem cuts_lower {old : Presheaf.{0}} {m : Nat} {source : Telescope old m} {B : Small old}
    {b : Section B} {change : Map c old} (code : MixedSubstitution.Code c source change)
    (body : NativeJudgement true source b) :
    Lower (pack (Execution.cuts (.substitute (newScope := scope) rfl code body)).reduct)
      (pack (.substitute (newScope := scope) rfl code body)) := by
  apply trace_lower (Execution.cuts (.substitute (newScope := scope) rfl code body)).exactTrace
  intro same
  have counts := congrArg (fun proof : NativeCutProof scope => proof.proof.explicitCuts) same
  change body.explicitCuts + 1 = (body.normalizeCuts.eliminateAlong scope change).allowCuts.explicitCuts at counts
  rw [NativeJudgement.allowCuts_count] at counts
  omega

variable {names : Names} (forms : Resolver names)

private theorem beta_lower {first next : NativeCutProof scope} (beta : OrdinaryBeta first next) : Lower next first :=
  tree_lower beta.treeSize_lt

private theorem selectedLambda_lower {proof : NativeJudgement true scope a} (exposed : OrdinaryHead proof)
    {result : Execution proof} (found : selectLambda forms exposed = some result) :
    Lower (pack result.reduct) (pack proof) := by
  cases exposed with
  | first _ _ _ _ => contradiction
  | second _ _ _ => contradiction
  | lambda head selected body arg =>
    simp only [selectLambda, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨actual, _, declared, _, found⟩ := found
    split at found
    · contradiction
    · rename_i matched _
      have read := Option.some.inj found
      subst result
      rw [(Execution.ofBeta _).property]
      apply beta_lower
      subst selected
      exact .lambda head body arg (MixedSubstitution.Code.factor _ _)

private theorem orElse_missing {X : Type u} (value : Option X) :
    value.orElse (fun _ => none) = value := by
  cases value <;> rfl

private theorem selectedApplication_lower {domain : Small c} {family : Small domain.family.total}
    (selected : Derivation domain.family.total family) {function : Section (domain.pi family)} {arg : Section domain}
    (fn : NativeJudgement true scope function) (value : NativeJudgement true scope arg)
    {result : Execution (.apply selected fn value)} (found : selectRoot forms (.apply selected fn value) = some result) :
    Lower (pack result.reduct) (pack (.apply selected fn value)) := by
  simp only [selectRoot, FiniteSigmaNormalization.selectRoot, AutomaticSigma.expose,
    Option.bind_none, Option.map_none, orElse_missing, Option.bind_eq_some_iff] at found
  obtain ⟨exposed, _, selected⟩ := found
  exact selectedLambda_lower forms exposed selected

private def bindObserved {X : Type u} {Y : Type v} (read : Option X)
    (use : (item : X) → read = some item → Option Y) : Option Y :=
  match read with
  | none => none
  | some item => use item rfl

private theorem bindObserved_some {X : Type u} {Y : Type v} {read : Option X}
    {use : (item : X) → read = some item → Option Y} {item : X} (found : read = some item) :
    bindObserved read use = use item found := by
  cases found
  rfl

private def body (source : NativeCutProof scope)
    (recurse : (child : NativeCutProof scope) → Lower child source → Option (Execution child.proof)) :
    Option (Execution source.proof) :=
  match source with
  | ⟨_, _, .supplied form value⟩ => some (Execution.reflexive (.supplied form value))
  | ⟨_, _, .variable _ index⟩ => some (Execution.reflexive (.variable scope index))
  | ⟨_, _, .lambda head body⟩ => some (Execution.reflexive (.lambda head body))
  | ⟨_, _, .pair tail lhs rhs⟩ => do
    let left ← recurse (pack lhs) (pairLeft_lower tail lhs rhs)
    let right ← recurse (pack rhs) (pairRight_lower tail lhs rhs)
    let first := left.under (fun left => .pair tail left rhs) (CompatibleStep.pairLeft tail rhs)
    let next := right.under (.pair tail left.reduct) (CompatibleStep.pairRight tail left.reduct)
    return first.thenDo next
  | ⟨_, _, .apply selected fn arg⟩ => do
    let function ← recurse (pack fn) (applyFn_lower selected arg fn)
    let operand ← recurse (pack arg) (applyArg_lower selected arg fn)
    let first := function.under (fun atFn => .apply selected atFn arg) (CompatibleStep.applyFn selected arg)
    let next := operand.under (.apply selected function.reduct) (CompatibleStep.applyArg selected function.reduct)
    bindObserved (selectRoot forms (.apply selected function.reduct operand.reduct)) fun beta found =>
      let operands := first.thenDo next
      have decreases := trace_then_lower operands.exactTrace
        (selectedApplication_lower forms selected function.reduct operand.reduct found)
      (recurse (pack beta.reduct) decreases).map fun continuation => (operands.thenDo beta).thenDo continuation
  | ⟨_, _, .first head operand⟩ => do
    let inside ← recurse (pack operand) (first_lower operand head)
    let result ← selectRoot forms (.first head inside.reduct)
    return (inside.under (.first head) (CompatibleStep.first head)).thenDo result
  | ⟨_, _, .second tail operand⟩ => do
    let inside ← recurse (pack operand) (second_lower tail operand)
    let result ← selectRoot forms (.second tail inside.reduct)
    return (inside.under (.second tail) (CompatibleStep.second tail)).thenDo result
  | ⟨_, _, .substitute rfl code operand⟩ => do
    let structural := Execution.cuts (.substitute (newScope := scope) rfl code operand)
    let next ← recurse (pack structural.reduct) (cuts_lower code operand)
    return structural.thenDo next
  | ⟨_, _, .convert form iso operand⟩ =>
    (recurse (pack operand) (convert_lower form iso operand)).map fun inside =>
      inside.under (.convert form iso) (CompatibleStep.convert form iso)
  | _ => none

/-- Run the same mixed evaluator without a fuel parameter. Every recursive
    call either descends to a proper native operand or follows a strict step
    of the existing exact relation. -/
def execute (source : NativeCutProof scope) : Option (Execution source.proof) :=
  lower_wf.fix (C := fun before => Option (Execution before.proof)) (body forms) source

private theorem execute_eq (source : NativeCutProof scope) :
    execute forms source = body forms source (fun child _ => execute forms child) := by
  unfold execute
  rw [WellFounded.fix_eq]

section Equations

variable {domain : Small c} {family : Small domain.family.total}
  {left : Section domain} {right : Section (family.reindex left.member)}
  (tail : Derivation domain.family.total family)
  (lhs : NativeJudgement true scope left) (rhs : NativeJudgement true scope right)

private theorem execute_pair : execute forms (pack (.pair tail lhs rhs)) = (do
    let left ← execute forms (pack lhs)
    let right ← execute forms (pack rhs)
    let first := left.under (fun left => .pair tail left rhs) (CompatibleStep.pairLeft tail rhs)
    let next := right.under (.pair tail left.reduct) (CompatibleStep.pairRight tail left.reduct)
    return first.thenDo next) := by
  rw [execute_eq]
  rfl

variable {function : Section (domain.pi family)} (fn : NativeJudgement true scope function)

private theorem execute_apply : execute forms (pack (.apply tail fn lhs)) = (do
    let function ← execute forms (pack fn)
    let operand ← execute forms (pack lhs)
    let first := function.under (fun atFn => .apply tail atFn lhs) (CompatibleStep.applyFn tail lhs)
    let next := operand.under (.apply tail function.reduct) (CompatibleStep.applyArg tail function.reduct)
    bindObserved (selectRoot forms (.apply tail function.reduct operand.reduct)) fun beta _ =>
      (execute forms (pack beta.reduct)).map fun continuation => ((first.thenDo next).thenDo beta).thenDo continuation) := by
  rw [execute_eq]
  rfl

variable {sum : Section (domain.sigma family)} (operand : NativeJudgement true scope sum)

private theorem execute_first (head : Derivation c domain) : execute forms (pack (.first head operand)) = (do
    let inside ← execute forms (pack operand)
    let result ← selectRoot forms (.first head inside.reduct)
    return (inside.under (.first head) (CompatibleStep.first head)).thenDo result) := by
  rw [execute_eq]
  rfl

private theorem execute_second : execute forms (pack (.second tail operand)) = (do
    let inside ← execute forms (pack operand)
    let result ← selectRoot forms (.second tail inside.reduct)
    return (inside.under (.second tail) (CompatibleStep.second tail)).thenDo result) := by
  rw [execute_eq]
  rfl

end Equations

private theorem execute_substitute {old : Presheaf.{0}} {m : Nat} {source : Telescope old m} {B : Small old}
    {b : Section B} {change : Map c old} (code : MixedSubstitution.Code c source change)
    (operand : NativeJudgement true source b) :
    execute forms (pack (.substitute (newScope := scope) rfl code operand)) = (do
      let structural := Execution.cuts (.substitute (newScope := scope) rfl code operand)
      let next ← execute forms (pack structural.reduct)
      return structural.thenDo next) := by
  rw [execute_eq]
  rfl

private theorem execute_convert {B : Small c} (form : Derivation c B) (iso : FibrantIso A B)
    (operand : NativeJudgement true scope a) :
    execute forms (pack (.convert form iso operand)) =
      (execute forms (pack operand)).map fun inside => inside.under (.convert form iso) (CompatibleStep.convert form iso) := by
  rw [execute_eq]
  rfl

set_option allowUnsafeReducibility true in
attribute [local reducible] pack

/-- Every successful bounded run is reproduced literally, including its
    selected proof. The recursive driver introduces no additional choice. -/
theorem agrees (fuel : Nat) {proof : NativeJudgement true scope a} {result : Execution proof}
    (found : FiniteOrdinaryNormalization.execute forms fuel proof = some result) :
    execute forms (pack proof) = some result := by
  induction fuel generalizing c n scope A a with
  | zero => contradiction
  | succ fuel ih =>
    cases proof with
    | supplied _ _ => rw [execute_eq]; exact found
    | «variable» _ _ => rw [execute_eq]; exact found
    | lambda _ _ => rw [execute_eq]; exact found
    | pair tail lhs rhs =>
      simp only [FiniteOrdinaryNormalization.execute, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at found
      obtain ⟨left, leftFound, right, rightFound, same⟩ := found
      rw [execute_pair forms tail lhs rhs, ih (proof := lhs) leftFound]
      rw [ih (proof := rhs) rightFound]
      exact congrArg some same
    | apply selected fn arg =>
      simp only [FiniteOrdinaryNormalization.execute, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at found
      obtain ⟨function, fnFound, operand, argFound, beta, betaFound, continuation, nextFound, same⟩ := found
      rw [execute_apply forms selected arg fn, ih (proof := fn) fnFound]
      rw [ih (proof := arg) argFound]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [bindObserved_some betaFound, ih (proof := beta.reduct) nextFound]
      exact congrArg some same
    | first head operand =>
      simp only [FiniteOrdinaryNormalization.execute, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at found
      obtain ⟨inside, insideFound, root, rootFound, same⟩ := found
      rw [execute_first forms operand head, ih (proof := operand) insideFound]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [rootFound]
      exact congrArg some same
    | second tail operand =>
      simp only [FiniteOrdinaryNormalization.execute, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at found
      obtain ⟨inside, insideFound, root, rootFound, same⟩ := found
      rw [execute_second forms tail operand, ih (proof := operand) insideFound]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [rootFound]
      exact congrArg some same
    | substitute enabled code operand =>
      cases enabled
      simp only [FiniteOrdinaryNormalization.execute, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at found
      obtain ⟨next, nextFound, same⟩ := found
      rw [execute_substitute forms code operand]
      dsimp only
      rw [ih nextFound]
      exact congrArg some same
    | convert form iso operand =>
      simp only [FiniteOrdinaryNormalization.execute, Option.map_eq_some_iff] at found
      obtain ⟨inside, insideFound, same⟩ := found
      rw [execute_convert forms form iso operand, ih (proof := operand) insideFound]
      exact congrArg some same
    | _ => contradiction

theorem execute_complete (complete : forms.Complete) {fuel : Nat} {proof : NativeJudgement true scope a}
    {target : NativeCutProof scope} (plan : FiniteOrdinaryNormalization.Plan names fuel proof target) :
    ∃ result, execute forms (pack proof) = some result ∧ pack result.reduct = target := by
  obtain ⟨result, found, same⟩ := FiniteOrdinaryNormalization.execute_complete forms complete plan
  exact ⟨result, agrees forms fuel found, same⟩

/-- Validate the actual computed output with an independently supplied
    native terminal checker. A successful result gives the exact trace. -/
def runTerminal (recognize : FiniteOrdinaryNormalization.TerminalReader scope) (source : NativeCutProof scope) :
    Option (Integrated.Result source) := do
  let computed ← execute forms source
  match recognize (pack computed.reduct) with
  | none => none
  | some terminal => some ⟨pack computed.reduct, computed.exactTrace, terminal.down, computed.reads⟩

theorem runTerminal_complete (complete : forms.Complete)
    (recognize : FiniteOrdinaryNormalization.TerminalReader scope)
    {fuel : Nat} {source target : NativeCutProof scope}
    (plan : FiniteOrdinaryNormalization.Plan names fuel source.proof target)
    (terminal : (recognize target).isSome = true) :
    ∃ result, runTerminal forms recognize source = some result ∧ result.last = target := by
  obtain ⟨computed, found, same⟩ := execute_complete forms complete plan
  have ready : (recognize (pack computed.reduct)).isSome = true := same.symm ▸ terminal
  obtain ⟨witness, stopped⟩ := Option.isSome_iff_exists.mp ready
  have actual : execute forms source = some computed := by
    cases source
    exact found
  let final : Integrated.Result source := ⟨pack computed.reduct, computed.exactTrace, witness.down, computed.reads⟩
  refine ⟨final, ?_, same⟩
  unfold runTerminal
  rw [actual]
  change (match recognize (pack computed.reduct) with
    | none => none
    | some verified => some (⟨pack computed.reduct, computed.exactTrace, verified.down, computed.reads⟩ : Integrated.Result source)) = some final
  rw [stopped]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.FuellessOrdinaryNormalization
