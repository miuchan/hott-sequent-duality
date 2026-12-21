import CubicalNativeFuellessOrdinaryNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ScopedOrdinaryNormalization

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate certify)
open FormationCertificates (OrdinaryHead)
open NativeCutProof (OrdinaryBeta EndpointSkeletonOrder endpointSkeletonRank lambdaCut)
open NativeCutProof.NatNormalization
open NativeJudgement (CompatibleStep)
open FiniteOrdinaryNormalization (Execution selectRoot selectLambda)
open SimpleFunctions (ReductionPath)

section Execution

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

private structure State where
  context : Presheaf.{0}
  count : Nat
  scope : Telescope context count
  native : NativeCutProof scope

private noncomputable def State.rank (state : State) := state.native.endpointSkeletonRank

private abbrev state (proof : NativeJudgement true scope a) : State :=
  ⟨c, n, scope, pack proof⟩

private abbrev Lower (next first : State) : Prop :=
  EndpointSkeletonOrder next.rank first.rank

private theorem lower_wf : WellFounded Lower :=
  InvImage.wf State.rank (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf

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

private theorem lower_trans {first current next : State}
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

private theorem trace_then_lower {first current : NativeCutProof scope} {next : State}
    (trace : ReductionPath Integrated.Exact first current) (strict : Lower next (state current.proof)) : Lower next (state first.proof) := by
  induction trace with
  | refl => exact strict
  | more step _ follow => exact lower_trans (follow strict) (Integrated.exact_rank step)

private theorem trace_eq_or_lower {first next : NativeCutProof scope}
    (trace : ReductionPath Integrated.Exact first next) : next = first ∨ Lower (state next.proof) (state first.proof) := by
  induction trace with
  | refl => exact .inl rfl
  | more step _ ih =>
    rcases ih with rfl | follow
    · exact .inr (Integrated.exact_rank step)
    · exact .inr (lower_trans follow (Integrated.exact_rank step))

private theorem trace_lower {first next : NativeCutProof scope} (trace : ReductionPath Integrated.Exact first next)
    (positive : first ≠ next) : Lower (state next.proof) (state first.proof) :=
  (trace_eq_or_lower trace).resolve_left (Ne.symm positive)

private theorem tree_lower {child whole : State}
    (proper : sizeOf child.native.proof.tree < sizeOf whole.native.proof.tree) : Lower child whole :=
  .left _ _ (.left _ _ (.left _ _ proper))

section Subterms

variable {domain : Small c} {family : Small domain.family.total}
  {left : Section domain} {right : Section (family.reindex left.member)}
  (tail : Derivation domain.family.total family)
  (lhs : NativeJudgement true scope left) (rhs : NativeJudgement true scope right)

private theorem pairLeft_lower : Lower (state lhs) (state (.pair tail lhs rhs)) := by
  apply tree_lower
  change sizeOf lhs.tree < sizeOf (NativeJudgement.RuleTree.node .pair [lhs.tree, rhs.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

private theorem pairRight_lower : Lower (state rhs) (state (.pair tail lhs rhs)) := by
  apply tree_lower
  change sizeOf rhs.tree < sizeOf (NativeJudgement.RuleTree.node .pair [lhs.tree, rhs.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

variable {function : Section (domain.pi family)} (fn : NativeJudgement true scope function)

private theorem applyFn_lower : Lower (state fn) (state (.apply tail fn lhs)) := by
  apply tree_lower
  change sizeOf fn.tree < sizeOf (NativeJudgement.RuleTree.node .apply [fn.tree, lhs.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

private theorem applyArg_lower : Lower (state lhs) (state (.apply tail fn lhs)) := by
  apply tree_lower
  change sizeOf lhs.tree < sizeOf (NativeJudgement.RuleTree.node .apply [fn.tree, lhs.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

variable {sum : Section (domain.sigma family)} (operand : NativeJudgement true scope sum)

private theorem first_lower (head : Derivation c domain) :
    Lower (state operand) (state (.first head operand)) := by
  apply tree_lower
  change sizeOf operand.tree < sizeOf (NativeJudgement.RuleTree.node .first [operand.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

private theorem second_lower : Lower (state operand) (state (.second tail operand)) := by
  apply tree_lower
  change sizeOf operand.tree < sizeOf (NativeJudgement.RuleTree.node .second [operand.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

end Subterms

private theorem convert_lower {B : Small c} (form : Derivation c B) (iso : FibrantIso A B)
    (body : NativeJudgement true scope a) : Lower (state body) (state (.convert form iso body)) :=
  .left _ _ (.right _ (Nat.lt_succ_self _))

private theorem cuts_lower {old : Presheaf.{0}} {m : Nat} {source : Telescope old m} {B : Small old}
    {b : Section B} {change : Map c old} (code : MixedSubstitution.Code c source change)
    (body : NativeJudgement true source b) :
    Lower (state (Execution.cuts (.substitute (newScope := scope) rfl code body)).reduct)
      (state (.substitute (newScope := scope) rfl code body)) := by
  apply trace_lower (Execution.cuts (.substitute (newScope := scope) rfl code body)).exactTrace
  intro same
  have counts := congrArg (fun proof : NativeCutProof scope => proof.proof.explicitCuts) same
  change body.explicitCuts + 1 = (body.normalizeCuts.eliminateAlong scope change).allowCuts.explicitCuts at counts
  rw [NativeJudgement.allowCuts_count] at counts
  omega

variable {names : Names} (forms : Resolver names)

private theorem beta_lower {first next : NativeCutProof scope} (beta : OrdinaryBeta first next) :
    Lower ⟨c, n, scope, next⟩ ⟨c, n, scope, first⟩ :=
  tree_lower beta.treeSize_lt

private theorem selectedLambda_lower {proof : NativeJudgement true scope a} (exposed : OrdinaryHead proof)
    {result : Execution proof} (found : selectLambda forms exposed = some result) :
    Lower (state result.reduct) (state proof) := by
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
      change Lower ⟨_, _, _, pack (Execution.ofBeta _).val.reduct⟩ _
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
    Lower (state result.reduct) (state (.apply selected fn value)) := by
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

private theorem lambda_lower {domain : Small c} {family : Small domain.family.total}
    {value : Section family} (formed : Derivation c domain) (proof : NativeJudgement true (.term scope domain) value) :
    Lower (state proof) (state (.lambda formed proof)) := by
  apply tree_lower
  change sizeOf proof.tree < sizeOf (NativeJudgement.RuleTree.node .lambda [proof.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

private theorem path_lower {family : DependentPaths.Ambient c} {value : Section family}
    (proof : NativeJudgement true scope.dimension value) :
    Lower (state proof) (state (.path proof)) := by
  apply tree_lower
  change sizeOf proof.tree < sizeOf (NativeJudgement.RuleTree.node .path [proof.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

private theorem pathBody_lower {family : DependentPaths.Ambient c} {value : Section family}
    {ends : DependentPaths.Endpoints family} (boundary : ∀ side, NativeJudgement true scope (ends side))
    (proof : NativeJudgement true scope.dimension value) (fit : DependentPaths.BoundaryMatches value ends) :
    Lower (state proof) (state (.pathAt boundary proof fit)) := by
  apply tree_lower
  change sizeOf proof.tree <
    sizeOf (NativeJudgement.RuleTree.node .pathAt [(boundary false).tree, (boundary true).tree, proof.tree])
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

variable {d : Presheaf.{0}} {m : Nat} {grown : Telescope d m} {B : Small d} {b : Section B}

def underScope {proof : NativeJudgement true scope a} (run : Execution proof)
    (wrap : NativeJudgement true scope a → NativeJudgement true grown b)
    (lift : ∀ {x y}, CompatibleStep Integrated.searchRoots x y → CompatibleStep Integrated.searchRoots (wrap x) (wrap y)) :
    Execution (wrap proof) :=
  ⟨wrap run.reduct, run.trace.lift wrap (fun edge => .single (lift edge))⟩

private def body (source : State)
    (recurse : (child : State) → Lower child source → Option (Execution child.native.proof)) :
    Option (Execution source.native.proof) :=
  match source with
  | ⟨_, _, _, ⟨_, _, .supplied form value⟩⟩ => some (Execution.reflexive (.supplied form value))
  | ⟨_, _, scope, ⟨_, _, .variable _ index⟩⟩ => some (Execution.reflexive (.variable scope index))
  | ⟨_, _, _, ⟨_, _, .lambda head proof⟩⟩ =>
    (recurse (state proof) (lambda_lower head proof)).map fun run =>
      underScope run (.lambda head) (CompatibleStep.lambda head)
  | ⟨_, _, _, ⟨_, _, .path proof⟩⟩ =>
    (recurse (state proof) (path_lower proof)).map fun run =>
      underScope run NativeJudgement.path CompatibleStep.path
  | ⟨_, _, _, ⟨_, _, .pathAt boundary proof fit⟩⟩ =>
    (recurse (state proof) (pathBody_lower boundary proof fit)).map fun run =>
      underScope run (fun next => .pathAt boundary next fit) (CompatibleStep.pathBody boundary fit)
  | ⟨_, _, _, ⟨_, _, .pair tail lhs rhs⟩⟩ => do
    let left ← recurse (state lhs) (pairLeft_lower tail lhs rhs)
    let right ← recurse (state rhs) (pairRight_lower tail lhs rhs)
    let first := left.under (fun left => .pair tail left rhs) (CompatibleStep.pairLeft tail rhs)
    let next := right.under (.pair tail left.reduct) (CompatibleStep.pairRight tail left.reduct)
    return first.thenDo next
  | ⟨_, _, _, ⟨_, _, .apply selected fn arg⟩⟩ => do
    let function ← recurse (state fn) (applyFn_lower selected arg fn)
    let operand ← recurse (state arg) (applyArg_lower selected arg fn)
    let first := function.under (fun atFn => .apply selected atFn arg) (CompatibleStep.applyFn selected arg)
    let next := operand.under (.apply selected function.reduct) (CompatibleStep.applyArg selected function.reduct)
    bindObserved (selectRoot forms (.apply selected function.reduct operand.reduct)) fun beta found =>
      let operands := first.thenDo next
      have decreases := trace_then_lower operands.exactTrace
        (selectedApplication_lower forms selected function.reduct operand.reduct found)
      (recurse (state beta.reduct) decreases).map fun continuation => (operands.thenDo beta).thenDo continuation
  | ⟨_, _, _, ⟨_, _, .first head operand⟩⟩ => do
    let inside ← recurse (state operand) (first_lower operand head)
    let result ← selectRoot forms (.first head inside.reduct)
    return (inside.under (.first head) (CompatibleStep.first head)).thenDo result
  | ⟨_, _, _, ⟨_, _, .second tail operand⟩⟩ => do
    let inside ← recurse (state operand) (second_lower tail operand)
    let result ← selectRoot forms (.second tail inside.reduct)
    return (inside.under (.second tail) (CompatibleStep.second tail)).thenDo result
  | ⟨_, _, scope, ⟨_, _, .substitute rfl code operand⟩⟩ => do
    let structural := Execution.cuts (.substitute (newScope := scope) rfl code operand)
    let next ← recurse (state structural.reduct) (cuts_lower code operand)
    return structural.thenDo next
  | ⟨_, _, _, ⟨_, _, .convert form iso operand⟩⟩ =>
    (recurse (state operand) (convert_lower form iso operand)).map fun inside =>
      inside.under (.convert form iso) (CompatibleStep.convert form iso)
  | _ => none

private def executeState (source : State) : Option (Execution source.native.proof) :=
  lower_wf.fix (C := fun before => Option (Execution before.native.proof)) (body forms) source

/-- Evaluate the mixed ordinary fragment at its written scope, including proper
    bodies of lambda and path abstractions. All successful reductions retain
    the exact inferred member and its formation. -/
def execute (source : NativeCutProof scope) : Option (Execution source.proof) :=
  executeState forms ⟨c, n, scope, source⟩

private theorem executeState_eq (source : State) :
    executeState forms source = body forms source (fun child _ => executeState forms child) := by
  unfold executeState
  rw [WellFounded.fix_eq]

private theorem execute_eq (source : NativeCutProof scope) :
    execute forms source = body forms ⟨c, n, scope, source⟩ (fun child _ => executeState forms child) :=
  executeState_eq forms ⟨c, n, scope, source⟩

/-- At a lambda the computed reduct abstracts the computed reduct of its
    actual dependent premise. -/
theorem execute_lambda {domain : Small c} {family : Small domain.family.total} {value : Section family}
    (formed : Derivation c domain) (premise : NativeJudgement true (.term scope domain) value) :
    execute forms (pack (.lambda formed premise)) =
      (execute forms (pack premise)).map fun result =>
        underScope result (.lambda formed) (CompatibleStep.lambda formed) := by
  rw [execute_eq]
  rfl

/-- At an interval binder normalize the body at the actual dimension
    extension of the original scope. -/
theorem execute_path {family : DependentPaths.Ambient c} {value : Section family}
    (premise : NativeJudgement true scope.dimension value) :
    execute forms (pack (.path premise)) =
      (execute forms (pack premise)).map fun result =>
        underScope result NativeJudgement.path CompatibleStep.path := by
  rw [execute_eq]
  rfl

/-- The dependent body can reduce while the literal declared endpoint
    certificates and their boundary-fit proof are retained. -/
theorem execute_pathAt {family : DependentPaths.Ambient c} {value : Section family}
    {ends : DependentPaths.Endpoints family} (boundary : ∀ side, NativeJudgement true scope (ends side))
    (premise : NativeJudgement true scope.dimension value) (fit : DependentPaths.BoundaryMatches value ends) :
    execute forms (pack (.pathAt boundary premise fit)) =
      (execute forms (pack premise)).map fun result =>
        underScope result (fun next => .pathAt boundary next fit) (CompatibleStep.pathBody boundary fit) := by
  rw [execute_eq]
  rfl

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

def closeLambda {domain : Small c} (formed : Derivation c domain)
    (body : NativeCutProof (.term scope domain)) : NativeCutProof scope :=
  pack (.lambda formed body.proof)

def closePath (body : NativeCutProof scope.dimension) : NativeCutProof scope :=
  pack (.path body.proof)

end Execution

/-- Independent evaluation plans at their actual scopes. Ordinary
    computation uses the selected typed principal rules, and abstraction
    requires a plan for the dependent body in its extended scope. -/
inductive Plan (names : Names) :
    {ctx : Presheaf.{0}} → {depth : Nat} → {localScope : Telescope ctx depth} → {A : Small ctx} → {a : Section A} → NativeJudgement true localScope a → NativeCutProof localScope → Prop where
  | supplied {ctx : Presheaf.{0}} {depth : Nat} {localScope : Telescope ctx depth} {A : Small ctx} (form : Derivation ctx A) (value : Section A) :
      Plan names (localScope := localScope) (.supplied form value) (pack (.supplied form value))
  | variable {ctx : Presheaf.{0}} {depth : Nat} {localScope : Telescope ctx depth} (index : Fin depth) :
      Plan names (localScope := localScope) (.variable localScope index) (pack (.variable localScope index))
  | lambda {ctx : Presheaf.{0}} {depth : Nat} {localScope : Telescope ctx depth}
      {A : Small ctx} {B : Small A.family.total} {body : Section B}
      (head : Derivation ctx A) {premise : NativeJudgement true (.term localScope A) body}
      {normal : NativeCutProof (.term localScope A)} (child : Plan names premise normal) :
      Plan names (localScope := localScope) (.lambda head premise) (closeLambda head normal)
  | path {ctx : Presheaf.{0}} {depth : Nat} {localScope : Telescope ctx depth}
      {family : DependentPaths.Ambient ctx} {value : Section family}
      {premise : NativeJudgement true localScope.dimension value} {normal : NativeCutProof localScope.dimension}
      (child : Plan names premise normal) :
      Plan names (localScope := localScope) (.path premise) (closePath normal)
  | pathAt {ctx : Presheaf.{0}} {depth : Nat} {localScope : Telescope ctx depth} {family : DependentPaths.Ambient ctx} {value : Section family}
      {ends : DependentPaths.Endpoints family} (boundary : ∀ side, NativeJudgement true localScope (ends side))
      {premise normal : NativeJudgement true localScope.dimension value} (fit : DependentPaths.BoundaryMatches value ends)
      (child : Plan names premise (pack normal)) :
      Plan names (localScope := localScope) (.pathAt boundary premise fit) (pack (.pathAt boundary normal fit))
  | pair {ctx : Presheaf.{0}} {depth : Nat} {localScope : Telescope ctx depth} {A : Small ctx} {B : Small A.family.total} {a : Section A} {b : Section (B.reindex a.member)}
      (tail : Derivation A.family.total B)
      {left leftNormal : NativeJudgement true localScope a} {right rightNormal : NativeJudgement true localScope b}
      (lhs : Plan names left (pack leftNormal)) (rhs : Plan names right (pack rightNormal)) :
      Plan names (localScope := localScope) (.pair tail left right) (pack (.pair tail leftNormal rightNormal))
  | apply {ctx : Presheaf.{0}} {depth : Nat} {localScope : Telescope ctx depth} {A : Small ctx} {B : Small A.family.total} {f : Section (A.pi B)} {arg : Section A}
      {body : Section B} {fn : NativeJudgement true localScope f} {value : NativeJudgement true localScope arg}
      (head : Derivation ctx A) (selected : Derivation A.family.total B)
      (premise : NativeJudgement false (.term localScope A) body) (operand : NativeJudgement false localScope arg)
      (function : Plan names fn (pack (.lambda head premise.allowCuts)))
      (argument : Plan names value (pack operand.allowCuts))
      (namedHead : Certificate names head) (namedSelected : Certificate names selected)
      (argumentFormation : operand.formation = head) (bodyFormation : premise.formation = selected)
      {target : NativeCutProof localScope}
      (continued : Plan names (lambdaCut premise (MixedSubstitution.Code.factor (.term localScope A) arg.member)).proof target) :
      Plan names (localScope := localScope) (.apply selected fn value) target
  | first {ctx : Presheaf.{0}} {depth : Nat} {localScope : Telescope ctx depth} {A : Small ctx} {B : Small A.family.total} {left : Section A}
      {right : Section (B.reindex left.member)} {value : Section (A.sigma B)}
      (head : Derivation ctx A) (tail : Derivation A.family.total B) {operand : NativeJudgement true localScope value}
      (lhs : NativeJudgement false localScope left) (rhs : NativeJudgement false localScope right)
      (child : Plan names operand (pack (.pair tail lhs.allowCuts rhs.allowCuts)))
      (domainNamed : Certificate names head) (familyNamed : Certificate names (.given B))
      (matched : lhs.formation = head) :
      Plan names (localScope := localScope) (.first head operand) (pack lhs.allowCuts)
  | second {ctx : Presheaf.{0}} {depth : Nat} {localScope : Telescope ctx depth} {A : Small ctx} {B : Small A.family.total} {left : Section A}
      {right : Section (B.reindex left.member)} {value : Section (A.sigma B)}
      (tail : Derivation A.family.total B) {operand : NativeJudgement true localScope value}
      (lhs : NativeJudgement false localScope left) (rhs : NativeJudgement false localScope right)
      (child : Plan names operand (pack (.pair tail lhs.allowCuts rhs.allowCuts)))
      (domainNamed : Certificate names (.given A)) (tailNamed : Certificate names tail)
      (fibreNamed : Certificate names (.pull tail left.member)) (matched : rhs.formation = .pull tail left.member) :
      Plan names (localScope := localScope) (.second tail operand) (pack rhs.allowCuts)
  | substitute {ctx : Presheaf.{0}} {depth : Nat} {localScope : Telescope ctx depth} {old : Presheaf.{0}} {m : Nat} {source : Telescope old m}
      {A : Small old} {a : Section A} {change : Map ctx old}
      (code : MixedSubstitution.Code ctx source change) (child : NativeJudgement true source a)
      {target : NativeCutProof localScope}
      (continued : Plan names (Execution.cuts (.substitute (newScope := localScope) rfl code child)).reduct target) :
      Plan names (localScope := localScope) (.substitute rfl code child) target
  | convert {ctx : Presheaf.{0}} {depth : Nat} {localScope : Telescope ctx depth} {A B : Small ctx} {a : Section A}
      (form : Derivation ctx B) (iso : FibrantIso A B) {body result : NativeJudgement true localScope a}
      (child : Plan names body (pack result)) :
      Plan names (localScope := localScope) (.convert form iso body) (pack (.convert form iso result))


variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
variable {names : Names} (forms : Resolver names)

set_option allowUnsafeReducibility true in
attribute [local reducible] pack

private theorem retag_run {before after output : NativeCutProof scope}
    (same : before = after)
    (runs : ∃ result, execute forms after = some result ∧ pack result.reduct = output) :
    ∃ result, execute forms before = some result ∧ pack result.reduct = output := by
  cases same
  exact runs

theorem execute_complete (complete : forms.Complete) {first : NativeJudgement true scope a}
    {target : NativeCutProof scope} (plan : Plan names first target) :
    ∃ result, execute forms (pack first) = some result ∧ pack result.reduct = target := by
  induction plan with
  | supplied form value =>
    rw [execute_eq]
    exact ⟨_, rfl, rfl⟩
  | «variable» index =>
    rw [execute_eq]
    exact ⟨_, rfl, rfl⟩
  | lambda head _ ready =>
    obtain ⟨child, read, same⟩ := ready
    rw [execute_lambda, read]
    exact ⟨_, rfl, congrArg (closeLambda head) same⟩
  | path _ ready =>
    obtain ⟨child, read, same⟩ := ready
    rw [execute_path, read]
    exact ⟨_, rfl, congrArg closePath same⟩
  | pathAt boundary fit _ ready =>
    obtain ⟨child, read, same⟩ := ready
    have proofSame := eq_of_heq (NativeCutProof.mk.inj same).2.2
    rw [execute_pathAt, read]
    exact ⟨_, rfl, by simp only [underScope, proofSame]⟩
  | pair tail _ _ left right =>
    obtain ⟨leftRun, leftFound, leftSame⟩ := left
    obtain ⟨rightRun, rightFound, rightSame⟩ := right
    have leftSame := eq_of_heq (NativeCutProof.mk.inj leftSame).2.2
    have rightSame := eq_of_heq (NativeCutProof.mk.inj rightSame).2.2
    rw [execute_pair, leftFound, rightFound]
    exact ⟨_, rfl, by simp only [Execution.thenDo, Execution.under, leftSame, rightSame]⟩
  | @apply context count scope domain family f arg body fn value head selected premise operand _ _ namedHead namedSelected argAt bodyAt target _ fnReady argReady bodyReady =>
    obtain ⟨normalizedFn, fnFound, fnSame⟩ := fnReady
    obtain ⟨normalizedArg, argFound, argSame⟩ := argReady
    have eqFunction : f = DependentPiSigma.lambda body := eq_of_heq (NativeCutProof.mk.inj fnSame).2.1
    subst f
    have fnProof : normalizedFn.reduct = .lambda head premise.allowCuts := eq_of_heq (NativeCutProof.mk.inj fnSame).2.2
    have argProof : normalizedArg.reduct = operand.allowCuts := eq_of_heq (NativeCutProof.mk.inj argSame).2.2
    have selectedBeta : ∃ beta, selectRoot forms (.apply selected normalizedFn.reduct normalizedArg.reduct) = some beta ∧
        pack beta.reduct = lambdaCut premise (MixedSubstitution.Code.factor (.term scope domain) arg.member) := by
      rw [fnProof, argProof]
      exact FiniteOrdinaryNormalization.lambda_selected forms complete head selected premise operand namedHead namedSelected argAt bodyAt
    obtain ⟨beta, found, same⟩ := selectedBeta
    obtain ⟨last, lastFound, lastSame⟩ := retag_run forms same bodyReady
    rw [execute_apply, fnFound, argFound]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [bindObserved_some found, lastFound]
    exact ⟨_, rfl, lastSame⟩
  | @first context count scope domain family left right value head tail operand lhs rhs _ domainNamed familyNamed matched ready =>
    obtain ⟨inside, innerFound, innerSame⟩ := ready
    have sameValue : value = pairTerm left right := eq_of_heq (NativeCutProof.mk.inj innerSame).2.1
    subst value
    have samePair : inside.reduct = .pair tail lhs.allowCuts rhs.allowCuts :=
      eq_of_heq (NativeCutProof.mk.inj innerSame).2.2
    have selected : ∃ branch, selectRoot forms (.first head inside.reduct) = some branch ∧
        pack branch.reduct = pack lhs.allowCuts := by
      rw [samePair]
      exact FiniteOrdinaryNormalization.first_selected forms tail lhs rhs complete head domainNamed familyNamed matched
    obtain ⟨beta, found, same⟩ := selected
    rw [execute_first, innerFound]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [found]
    exact ⟨_, rfl, same⟩
  | @second context count scope domain family left right value tail operand lhs rhs _ domainNamed tailNamed fibreNamed matched ready =>
    obtain ⟨inside, innerFound, innerSame⟩ := ready
    have sameValue : value = pairTerm left right := eq_of_heq (NativeCutProof.mk.inj innerSame).2.1
    subst value
    have samePair : inside.reduct = .pair tail lhs.allowCuts rhs.allowCuts :=
      eq_of_heq (NativeCutProof.mk.inj innerSame).2.2
    have selected : ∃ branch, selectRoot forms (.second tail inside.reduct) = some branch ∧
        pack branch.reduct = pack rhs.allowCuts := by
      rw [samePair]
      exact FiniteOrdinaryNormalization.second_selected forms tail lhs rhs complete domainNamed tailNamed fibreNamed matched
    obtain ⟨beta, found, same⟩ := selected
    rw [execute_second, innerFound]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [found]
    exact ⟨_, rfl, same⟩
  | substitute code child _ ready =>
    obtain ⟨last, found, same⟩ := ready
    rw [execute_substitute]
    dsimp only
    rw [found]
    exact ⟨_, rfl, same⟩
  | convert form iso _ ready =>
    obtain ⟨inside, found, same⟩ := ready
    have same := eq_of_heq (NativeCutProof.mk.inj same).2.2
    rw [execute_convert, found]
    exact ⟨_, rfl, by simp only [Execution.under, same]⟩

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
    {source target : NativeCutProof scope}
    (plan : Plan names source.proof target)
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

/-- Normalize a projection of a dependent pair under a real term binder.
    The resulting lambda contains the original bound variable at its written
    slot and type. -/
theorem execute_lambda_first (complete : forms.Complete) {domain : Small c}
    (formed : Derivation c domain) (index : Fin (n + 1))
    {family : Small (variableType (.term scope domain) index).family.total}
    (tail : Derivation _ family)
    {value : Section (family.reindex (variableSection (.term scope domain) index).member)}
    (valueForm : Derivation _ (family.reindex (variableSection (.term scope domain) index).member))
    (headNamed : Certificate names (variableFormation (.term scope domain) index))
    (familyNamed : Certificate names (.given family)) :
    ∃ result, execute forms (pack (.lambda formed
        (.first (variableFormation (.term scope domain) index)
          (.pair tail (.variable (.term scope domain) index) (.supplied valueForm value))))) = some result ∧
      pack result.reduct = pack (.lambda formed (.variable (.term scope domain) index)) := by
  let head : NativeJudgement false (.term scope domain) (variableSection (.term scope domain) index) :=
    .variable _ index
  let next : NativeJudgement false (.term scope domain) value := .supplied valueForm value
  have lhs : Plan names head.allowCuts (pack head.allowCuts) := .variable index
  have rhs : Plan names next.allowCuts (pack next.allowCuts) := .supplied valueForm value
  let localForm := variableFormation (.term scope domain) index
  let projected := NativeJudgement.first localForm (.pair tail head.allowCuts next.allowCuts)
  have bodyPlan : Plan names projected (pack head.allowCuts) :=
    .first localForm tail head next (.pair tail lhs rhs) headNamed familyNamed rfl
  change ∃ result, execute forms (pack (.lambda formed projected)) = some result ∧
    pack result.reduct = closeLambda formed (pack head.allowCuts)
  exact execute_complete forms complete (Plan.lambda (localScope := scope) formed bodyPlan)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ScopedOrdinaryNormalization
