import CubicalNativeScopedGlueElimination
import CubicalNativeScopedNatElimination

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ScopedMixedEvaluation

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver)
open ResidualSigmaKeys (Atoms AtomReader)
open NativeCutProof (EndpointSkeletonOrder endpointSkeletonRank ordinaryPackedRoots)
open NativeCutProof.NatNormalization
open NativeJudgement (CompatibleStep Rule RuleTree)
open ScopedOrdinaryNormalization (underScope)
open ScopedPathApplication (Selected PositionLookup)
open FiniteOrdinaryNormalization (Execution)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
variable {names : Names} {atoms : Atoms} (forms : Resolver names) (resolve : AtomReader atoms)

/-- Geometric inputs are looked up at the actual current telescope,
    including term, dimension and face extensions. -/
structure Queries (atoms : Atoms) where
  positions : ∀ {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n), PositionLookup scope
  naturals : ScopedNatElimination.Registry atoms

variable (queries : Queries atoms)

private def chooseOrdinary (source : NativeCutProof scope) : Option (Selected source) :=
  (AutomaticOrdinaryCuts.readReceipt forms source).map fun receipt =>
    ⟨receipt.target, Integrated.includes_sigma_trace
      ((ordinaryPackedRoots.compatible receipt.beta receipt.beta.preserves_inferredMember).weakenRoots
        (larger := RebuiltSigmaProjection.traceRoots) Or.inr)⟩

/-- Give the registered Nat rule priority over the ordinary application
    used to encode that recursor. Read Path and Glue at their original
    checked formation and operand. -/
def principal (source : NativeCutProof scope) : Option (Selected source) :=
  (ScopedNatElimination.findUnderCuts forms resolve queries.naturals source.proof).orElse fun _ =>
    (ScopedPathApplication.find forms (queries.positions scope) source).orElse fun _ =>
      (ScopedGlueElimination.find forms source).orElse fun _ => chooseOrdinary forms source

private structure State where
  context : Presheaf.{0}
  count : Nat
  scope : Telescope context count
  native : NativeCutProof scope

private abbrev state (proof : NativeJudgement true scope a) : State :=
  ⟨c, n, scope, pack proof⟩

private noncomputable def State.rank (state : State) := state.native.endpointSkeletonRank

private abbrev Lower (next first : State) : Prop :=
  Relation.TransGen EndpointSkeletonOrder next.rank first.rank

private theorem lower_wf : WellFounded Lower :=
  InvImage.wf State.rank
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf.transGen

private abbrev Recurse (original : State) :=
  (child : State) → Lower child original → Option (Execution child.native.proof)

private theorem afterExact {first next : NativeCutProof scope} (edge : Integrated.Exact first next) :
    Lower (state next.proof) (state first.proof) :=
  .single (Integrated.exact_rank edge)

private theorem traceLower {first middle : NativeCutProof scope} {next : State}
    (trace : ReductionPath Integrated.Exact first middle) (strict : Lower next (state middle.proof)) :
    Lower next (state first.proof) := by
  induction trace with
  | refl => exact strict
  | more edge _ tail => exact (tail strict).trans (afterExact edge)

private theorem trace_stays_or_lowers {first next : NativeCutProof scope}
    (trace : ReductionPath Integrated.Exact first next) : next = first ∨ Lower (state next.proof) (state first.proof) := by
  induction trace with
  | refl => exact .inl rfl
  | more edge _ tail =>
    rcases tail with rfl | shorter
    · exact .inr (afterExact edge)
    · exact .inr (shorter.trans (afterExact edge))

private theorem subterm {child original : State} (rule : Rule) (children : List RuleTree)
    (shape : original.native.proof.tree = .node rule children) (belongs : child.native.proof.tree ∈ children) :
    Lower child original := by
  refine .single (.left _ _ (.left _ _ (.left _ _ ?_)))
  change sizeOf child.native.proof.tree < sizeOf original.native.proof.tree
  have smaller := List.sizeOf_lt_of_mem belongs
  rw [shape, RuleTree.node.sizeOf_spec]
  omega

private theorem conversion_lower {B : Small c} (form : Derivation c B) (iso : FibrantIso A B)
    (proof : NativeJudgement true scope a) : Lower (state proof) (state (.convert form iso proof)) :=
  .single (.left _ _ (.right _ (Nat.lt_succ_self _)))

private theorem cut_lower {old : Presheaf.{0}} {m : Nat} {earlier : Telescope old m}
    {B : Small old} {value : Section B} {change : Map c old} (code : MixedSubstitution.Code c earlier change)
    (proof : NativeJudgement true earlier value) :
    Lower (state (Execution.cuts (.substitute (newScope := scope) rfl code proof)).reduct)
      (state (.substitute (newScope := scope) rfl code proof)) := by
  apply (trace_stays_or_lowers (Execution.cuts (.substitute (newScope := scope) rfl code proof)).exactTrace).resolve_left
  intro same
  have counts := congrArg (fun proof : NativeCutProof scope => proof.proof.explicitCuts) same
  change (proof.normalizeCuts.eliminateAlong scope change).allowCuts.explicitCuts = proof.explicitCuts + 1 at counts
  rw [NativeJudgement.allowCuts_count] at counts
  omega

private def follow {proof : NativeJudgement true scope a} (before : Execution proof)
    (picked : Selected (pack before.reduct)) (recurse : Recurse (state proof)) : Option (Execution proof) :=
  let step := picked.execution
  have exactStep : Integrated.Exact (pack before.reduct) (pack step.reduct) :=
    picked.execution_reads.symm ▸ picked.step
  let decreases := traceLower before.exactTrace (afterExact exactStep)
  (recurse (state step.reduct) decreases).map ((before.thenDo step).thenDo ·)

private def finishElimination {proof : NativeJudgement true scope a} (before : Execution proof)
    (recurse : Recurse (state proof)) : Option (Execution proof) :=
  (principal forms resolve queries (pack before.reduct)).bind fun chosen => follow before chosen recurse

private theorem replace_here {I : Type} [DecidableEq I] {P : I → Type u}
    (table : (i : I) → P i) (i : I) (entry : P i) :
    NativeCutProof.replacePremise table i entry i = entry := by
  unfold NativeCutProof.replacePremise
  rw [dite_eq_left (Eq.refl i)]

private theorem replace_same {I : Type} [DecidableEq I] {P : I → Type u}
    (table : (i : I) → P i) (i : I) : NativeCutProof.replacePremise table i (table i) = table := by
  funext j
  by_cases same : j = i
  · subst j
    rw [NativeCutProof.replacePremise, dite_eq_left rfl]
  · rw [NativeCutProof.replacePremise, dite_eq_right same]

/-- Lift the whole evaluated endpoint into the actual declared boundary,
    keeping the other endpoint and the body literally fixed. -/
def atEndpoint {ambient : DependentPaths.Ambient c} {value : Section ambient}
    {ends : DependentPaths.Endpoints ambient} (table : ∀ side, NativeJudgement true scope (ends side))
    (side : Bool) (body : NativeJudgement true scope.dimension value) (fits : DependentPaths.BoundaryMatches value ends)
    {original : NativeJudgement true scope (ends side)} (same : original = table side) (run : Execution original) :
    Execution (.pathAt table body fits) := by
  let put := fun entry => NativeJudgement.pathAt (NativeCutProof.replacePremise table side entry) body fits
  let lift : ∀ {left right}, CompatibleStep Integrated.searchRoots left right →
      CompatibleStep Integrated.searchRoots (put left) (put right) := by
    intro left right edge
    apply CompatibleStep.pathEndpoint body fits side
    · simpa only [replace_here] using edge
    · intro j different
      simp only [NativeCutProof.replacePremise, dite_eq_right different]
  refine ⟨put run.reduct, ?_⟩
  have under := (run.under put lift).trace
  have starts : put original = .pathAt table body fits := by
    unfold put
    rw [same, replace_same]
  exact starts ▸ under

/-- The two endpoints and the dimension body use three actual native
    premises. No endpoint is coerced to the other's dependent fibre. -/
def pathBoundary {ambient : DependentPaths.Ambient c} {value : Section ambient}
    {ends : DependentPaths.Endpoints ambient} (boundary : ∀ side, NativeJudgement true scope (ends side))
    (body : NativeJudgement true scope.dimension value) (fits : DependentPaths.BoundaryMatches value ends)
    (lower : Execution (boundary false)) (upper : Execution (boundary true)) (inside : Execution body) :
    Execution (.pathAt boundary body fits) :=
  let first := atEndpoint boundary false body fits rfl lower
  let lowerTable := NativeCutProof.replacePremise boundary false lower.reduct
  let second := atEndpoint lowerTable true body fits rfl upper
  let both := NativeCutProof.replacePremise lowerTable true upper.reduct
  let third := underScope inside (fun next => .pathAt both next fits) (CompatibleStep.pathBody both fits)
  (first.thenDo second).thenDo third

private def visit (source : State) (recurse : Recurse source) : Option (Execution source.native.proof) :=
  match source with
  | ⟨_, _, _, ⟨_, _, .supplied formed term⟩⟩ => some (Execution.reflexive (.supplied formed term))
  | ⟨_, _, site, ⟨_, _, .variable _ index⟩⟩ => some (Execution.reflexive (.variable site index))
  | ⟨_, _, _, ⟨_, _, .lambda formed body⟩⟩ => do
    let proof ← recurse (state body) (subterm .lambda [body.tree] rfl (by simp [pack]))
    return underScope proof (.lambda formed) (CompatibleStep.lambda formed)
  | ⟨_, _, _, ⟨_, _, .path body⟩⟩ => do
    let proof ← recurse (state body) (subterm .path [body.tree] rfl (by simp [pack]))
    return underScope proof NativeJudgement.path CompatibleStep.path
  | ⟨_, _, _, ⟨_, _, .pathAt ends body fits⟩⟩ => do
    let children := [(ends false).tree, (ends true).tree, body.tree]
    let lower ← recurse (state (ends false)) (subterm .pathAt children rfl (by simp [children, pack]))
    let upper ← recurse (state (ends true)) (subterm .pathAt children rfl (by simp [children, pack]))
    let bodyRun ← recurse (state body) (subterm .pathAt children rfl (by simp [children, pack]))
    return pathBoundary ends body fits lower upper bodyRun
  | ⟨_, _, _, ⟨_, _, .pair formed left right⟩⟩ => do
    let first ← recurse (state left) (subterm .pair [left.tree, right.tree] rfl (by simp [pack]))
    let next ← recurse (state right) (subterm .pair [left.tree, right.tree] rfl (by simp [pack]))
    return (first.under (fun proof => .pair formed proof right) (CompatibleStep.pairLeft formed right)).thenDo
      (next.under (.pair formed first.reduct) (CompatibleStep.pairRight formed first.reduct))
  | ⟨_, _, _, ⟨_, _, .glue formed base part fits⟩⟩ => do
    let first ← recurse (state base) (subterm .glue [base.tree, part.tree] rfl (by simp [pack]))
    let next ← recurse (state part) (subterm .glue [base.tree, part.tree] rfl (by simp [pack]))
    return (first.under (fun proof => .glue formed proof part fits) (CompatibleStep.glueBase formed part fits)).thenDo
      (underScope next (fun proof => .glue formed first.reduct proof fits) (CompatibleStep.gluePart formed first.reduct fits))
  | ⟨_, _, _, ⟨_, _, .russell meaning code body⟩⟩ => do
    let first ← recurse (state code) (subterm .russell [code.tree, body.tree] rfl (by simp [pack]))
    let next ← recurse (state body) (subterm .russell [code.tree, body.tree] rfl (by simp [pack]))
    return (first.under (fun proof => .russell meaning proof body) (CompatibleStep.russellCode meaning body)).thenDo
      (next.under (.russell meaning first.reduct) (CompatibleStep.russellValue meaning first.reduct))
  | ⟨_, _, _, ⟨_, _, .apply formed fn arg⟩⟩ => do
    let first ← recurse (state fn) (subterm .apply [fn.tree, arg.tree] rfl (by simp [pack]))
    let next ← recurse (state arg) (subterm .apply [fn.tree, arg.tree] rfl (by simp [pack]))
    let frame := (first.under (fun proof => .apply formed proof arg) (CompatibleStep.applyFn formed arg)).thenDo
      (next.under (.apply formed first.reduct) (CompatibleStep.applyArg formed first.reduct))
    finishElimination forms resolve queries frame recurse
  | ⟨_, _, _, ⟨_, _, .first formed proof⟩⟩ => do
    let inside ← recurse (state proof) (subterm .first [proof.tree] rfl (by simp [pack]))
    finishElimination forms resolve queries (inside.under (.first formed) (CompatibleStep.first formed)) recurse
  | ⟨_, _, _, ⟨_, _, .second formed proof⟩⟩ => do
    let inside ← recurse (state proof) (subterm .second [proof.tree] rfl (by simp [pack]))
    finishElimination forms resolve queries (inside.under (.second formed) (CompatibleStep.second formed)) recurse
  | ⟨_, _, _, ⟨_, _, .pathApply formed line proof position⟩⟩ => do
    let inside ← recurse (state proof) (subterm .pathApply [proof.tree] rfl (by simp [pack]))
    finishElimination forms resolve queries (inside.under (fun proof => .pathApply formed line proof position)
      (CompatibleStep.pathApply formed line position)) recurse
  | ⟨_, _, _, ⟨_, _, .unglue formed proof⟩⟩ => do
    let inside ← recurse (state proof) (subterm .unglue [proof.tree] rfl (by simp [pack]))
    finishElimination forms resolve queries (inside.under (.unglue formed) (CompatibleStep.unglue formed)) recurse
  | ⟨_, _, target, ⟨_, _, .substitute rfl code proof⟩⟩ => do
    let cuts := Execution.cuts (.substitute (newScope := target) rfl code proof)
    let next ← recurse (state cuts.reduct) (cut_lower code proof)
    return cuts.thenDo next
  | ⟨_, _, _, ⟨_, _, .convert form iso proof⟩⟩ => do
    let inside ← recurse (state proof) (conversion_lower form iso proof)
    return inside.under (.convert form iso) (CompatibleStep.convert form iso)
  | _ => none

private def seek (source : State) (recurse : Recurse source) : Option (Execution source.native.proof) :=
  match source with
  | ⟨_, _, _, ⟨_, _, proof⟩⟩ =>
    match principal forms resolve queries (pack proof) with
    | some picked => follow (Execution.reflexive proof) picked recurse
    | none => visit forms resolve queries (state proof) recurse

private def runState (source : State) : Option (Execution source.native.proof) :=
  lower_wf.fix (C := fun before => Option (Execution before.native.proof)) (seek forms resolve queries) source

/-- One scoped evaluator for the structural fragment and its registered
    ordinary, Path, Glue and Nat choices. It requires no fuel bound. -/
def execute (proof : NativeCutProof scope) : Option (Execution proof.proof) :=
  runState forms resolve queries ⟨c, n, scope, proof⟩

private theorem runState_eq (source : State) :
    runState forms resolve queries source =
      seek forms resolve queries source (fun child _ => runState forms resolve queries child) := by
  unfold runState
  rw [WellFounded.fix_eq]

set_option allowUnsafeReducibility true in
attribute [local reducible] pack Execution.reflexive Execution.under

private theorem execute_visit (proof : NativeJudgement true scope a)
    (absent : principal forms resolve queries (pack proof) = none) :
    execute forms resolve queries (pack proof) =
      visit forms resolve queries (state proof) (fun child _ => runState forms resolve queries child) := by
  change runState forms resolve queries (state proof) = _
  rw [runState_eq]
  unfold seek
  dsimp only
  rw [absent]

/-- A selected rule restarts the same evaluator at its literal typed
    reduct. Each family can lead to any other registered family. -/
theorem execute_principal (proof : NativeJudgement true scope a) {picked : Selected (pack proof)}
    (chosen : principal forms resolve queries (pack proof) = some picked) :
    execute forms resolve queries (pack proof) =
      (execute forms resolve queries (pack picked.execution.reduct)).map (picked.execution.thenDo ·) := by
  change runState forms resolve queries (state proof) = _
  rw [runState_eq]
  unfold seek
  dsimp only
  rw [chosen]
  rfl

private theorem execute_supplied (form : Derivation c A) (term : Section A) :
    execute forms resolve queries (pack (.supplied (scope := scope) form term)) =
      some (Execution.reflexive (.supplied form term)) := by
  rw [execute_visit _ _ _ _ rfl]
  rfl

private theorem execute_variable (index : Fin n) :
    execute forms resolve queries (pack (.variable scope index)) =
      some (Execution.reflexive (.variable scope index)) := by
  rw [execute_visit _ _ _ _ rfl]
  rfl

theorem execute_lambda {domain : Small c} {family : Small domain.family.total} {term : Section family}
    (formed : Derivation c domain) (body : NativeJudgement true (.term scope domain) term) :
    execute forms resolve queries (pack (.lambda formed body)) =
      (execute forms resolve queries (pack body)).map fun result =>
        underScope result (.lambda formed) (CompatibleStep.lambda formed) := by
  rw [execute_visit _ _ _ _ rfl]
  change (do
    let result ← execute forms resolve queries (pack body)
    return underScope result (.lambda formed) (CompatibleStep.lambda formed)) = _
  cases execute forms resolve queries (pack body) <;> rfl

theorem execute_path {family : DependentPaths.Ambient c} {term : Section family}
    (body : NativeJudgement true scope.dimension term) :
    execute forms resolve queries (pack (.path body)) =
      (execute forms resolve queries (pack body)).map fun result =>
        underScope result NativeJudgement.path CompatibleStep.path := by
  rw [execute_visit _ _ _ _ rfl]
  change (do
    let result ← execute forms resolve queries (pack body)
    return underScope result NativeJudgement.path CompatibleStep.path) = _
  cases execute forms resolve queries (pack body) <;> rfl

theorem execute_pathAt {ambient : DependentPaths.Ambient c} {value : Section ambient}
    {ends : DependentPaths.Endpoints ambient} (boundary : ∀ side, NativeJudgement true scope (ends side))
    (body : NativeJudgement true scope.dimension value) (fits : DependentPaths.BoundaryMatches value ends) :
    execute forms resolve queries (pack (.pathAt boundary body fits)) = (do
      let lower ← execute forms resolve queries (pack (boundary false))
      let upper ← execute forms resolve queries (pack (boundary true))
      let interior ← execute forms resolve queries (pack body)
      return pathBoundary boundary body fits lower upper interior) := by
  rw [execute_visit _ _ _ _ rfl]
  rfl

theorem execute_glue (formed : DependentGlue.Formation c)
    {base : Section formed.input.base} {part : Section formed.input.part}
    (baseProof : NativeJudgement true scope base) (partProof : NativeJudgement true (.face scope formed.input.face) part)
    (fits : DependentGlue.Compatible formed.input base part) :
    execute forms resolve queries (pack (.glue formed baseProof partProof fits)) = (do
      let first ← execute forms resolve queries (pack baseProof)
      let next ← execute forms resolve queries (pack partProof)
      return (first.under (fun proof => .glue formed proof partProof fits) (CompatibleStep.glueBase formed partProof fits)).thenDo
        (underScope next (fun proof => .glue formed first.reduct proof fits) (CompatibleStep.gluePart formed first.reduct fits))) := by
  rw [execute_visit _ _ _ _ rfl]
  rfl

theorem execute_pathApply_after {old : Presheaf.{0}} {family : Small old} (formed : Derivation old family)
    (line : PathLine c family.family.projection) {value : Section (line.fibrant family.kan)}
    (operand : NativeJudgement true scope value) (position : Map c DependentPaths.Interval)
    (absent : principal forms resolve queries (pack (.pathApply formed line operand position)) = none)
    {inside : Execution operand} (evaluated : execute forms resolve queries (pack operand) = some inside)
    {picked : Selected (pack (.pathApply formed line inside.reduct position))}
    (chosen : principal forms resolve queries (pack (.pathApply formed line inside.reduct position)) = some picked)
    {next : Execution picked.execution.reduct}
    (continued : execute forms resolve queries (pack picked.execution.reduct) = some next) :
    execute forms resolve queries (pack (.pathApply formed line operand position)) = some
      (((inside.under (fun proof => .pathApply formed line proof position)
        (CompatibleStep.pathApply formed line position)).thenDo picked.execution).thenDo next) := by
  rw [execute_visit _ _ _ _ absent]
  change (do
    let child ← execute forms resolve queries (pack operand)
    finishElimination forms resolve queries (child.under (fun proof => .pathApply formed line proof position)
      (CompatibleStep.pathApply formed line position)) (fun child _ => runState forms resolve queries child)) = _
  rw [evaluated]
  change finishElimination forms resolve queries
    (inside.under (fun proof => .pathApply formed line proof position) (CompatibleStep.pathApply formed line position))
    (fun child _ => runState forms resolve queries child) = _
  unfold finishElimination
  rw [chosen]
  change ((execute forms resolve queries (pack picked.execution.reduct)).map _) = _
  rw [continued]
  rfl

theorem execute_unglue_after (formed : DependentGlue.Formation c)
    {term : Section formed.type} (operand : NativeJudgement true scope term)
    (absent : principal forms resolve queries (pack (.unglue formed operand)) = none)
    {inside : Execution operand} (evaluated : execute forms resolve queries (pack operand) = some inside)
    {picked : Selected (pack (.unglue formed inside.reduct))}
    (chosen : principal forms resolve queries (pack (.unglue formed inside.reduct)) = some picked)
    {next : Execution picked.execution.reduct}
    (continued : execute forms resolve queries (pack picked.execution.reduct) = some next) :
    execute forms resolve queries (pack (.unglue formed operand)) = some
      (((inside.under (.unglue formed) (CompatibleStep.unglue formed)).thenDo picked.execution).thenDo next) := by
  rw [execute_visit _ _ _ _ absent]
  change (do
    let child ← execute forms resolve queries (pack operand)
    finishElimination forms resolve queries (child.under (.unglue formed) (CompatibleStep.unglue formed))
      (fun child _ => runState forms resolve queries child)) = _
  rw [evaluated]
  change finishElimination forms resolve queries (inside.under (.unglue formed) (CompatibleStep.unglue formed))
    (fun child _ => runState forms resolve queries child) = _
  unfold finishElimination
  rw [chosen]
  change ((execute forms resolve queries (pack picked.execution.reduct)).map _) = _
  rw [continued]
  rfl

theorem execute_pair {domain : Small c} {family : Small domain.family.total}
    {left : Section domain} {right : Section (family.reindex left.member)}
    (formed : Derivation _ family) (lhs : NativeJudgement true scope left) (rhs : NativeJudgement true scope right) :
    execute forms resolve queries (pack (.pair formed lhs rhs)) = (do
      let first ← execute forms resolve queries (pack lhs)
      let next ← execute forms resolve queries (pack rhs)
      return (first.under (fun proof => .pair formed proof rhs) (CompatibleStep.pairLeft formed rhs)).thenDo
        (next.under (.pair formed first.reduct) (CompatibleStep.pairRight formed first.reduct))) := by
  rw [execute_visit _ _ _ _ rfl]
  rfl

theorem execute_convert {B : Small c} (formed : Derivation c B) (iso : FibrantIso A B)
    (proof : NativeJudgement true scope a) :
    execute forms resolve queries (pack (.convert formed iso proof)) =
      (execute forms resolve queries (pack proof)).map fun result =>
        result.under (.convert formed iso) (CompatibleStep.convert formed iso) := by
  rw [execute_visit _ _ _ _ rfl]
  change (do
    let result ← execute forms resolve queries (pack proof)
    return result.under (.convert formed iso) (CompatibleStep.convert formed iso)) = _
  cases execute forms resolve queries (pack proof) <;> rfl

theorem execute_cut {old : Presheaf.{0}} {m : Nat} {earlier : Telescope old m}
    {B : Small old} {value : Section B} {change : Map c old} (code : MixedSubstitution.Code c earlier change)
    (proof : NativeJudgement true earlier value)
    (absent : principal forms resolve queries (pack (.substitute (newScope := scope) rfl code proof)) = none) :
    let cut := Execution.cuts (.substitute (newScope := scope) rfl code proof)
    execute forms resolve queries (pack (.substitute (newScope := scope) rfl code proof)) =
      (execute forms resolve queries (pack cut.reduct)).map (cut.thenDo ·) := by
  dsimp only
  rw [execute_visit _ _ _ _ absent]
  change (do
    let result ← execute forms resolve queries (pack (Execution.cuts (.substitute (newScope := scope) rfl code proof)).reduct)
    return (Execution.cuts (.substitute (newScope := scope) rfl code proof)).thenDo result) = _
  cases execute forms resolve queries (pack (Execution.cuts (.substitute (newScope := scope) rfl code proof)).reduct) <;> rfl

/-- Finite mixed plans follow the selected native rules and the exact
    dependent proof frames. They can start another family after any
    principal step and do not mention the evaluator or its rank. -/
inductive Plan (forms : Resolver names) (resolve : AtomReader atoms) (queries : Queries atoms) :
    {ctx : Presheaf.{0}} → {depth : Nat} → {site : Telescope ctx depth} →
    {type : Small ctx} → {term : Section type} →
    (proof : NativeJudgement true site term) → Execution proof → Prop where
  | supplied {ctx : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth} {type : Small ctx}
      (formed : Derivation ctx type) (term : Section type) :
      Plan forms resolve queries (.supplied (scope := site) formed term) (Execution.reflexive (.supplied formed term))
  | variable {ctx : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth} (index : Fin depth) :
      Plan forms resolve queries (.variable site index) (Execution.reflexive (.variable site index))
  | chosen {ctx : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth} {type : Small ctx}
      {term : Section type} {proof : NativeJudgement true site term} (picked : Selected (pack proof))
      (selection : principal forms resolve queries (pack proof) = some picked)
      {next : Execution picked.execution.reduct} (continued : Plan forms resolve queries picked.execution.reduct next) :
      Plan forms resolve queries proof (picked.execution.thenDo next)
  | lambda {ctx : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth}
      {domain : Small ctx} {family : Small domain.family.total} {term : Section family}
      (formed : Derivation ctx domain) {body : NativeJudgement true (.term site domain) term}
      {run : Execution body} (inside : Plan forms resolve queries body run) :
      Plan forms resolve queries (.lambda formed body) (underScope run (.lambda formed) (CompatibleStep.lambda formed))
  | path {ctx : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth}
      {ambient : DependentPaths.Ambient ctx} {value : Section ambient}
      {body : NativeJudgement true site.dimension value} {run : Execution body}
      (inside : Plan forms resolve queries body run) :
      Plan forms resolve queries (.path body) (underScope run NativeJudgement.path CompatibleStep.path)
  | pathAt {ctx : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth}
      {ambient : DependentPaths.Ambient ctx} {value : Section ambient} {ends : DependentPaths.Endpoints ambient}
      (boundary : ∀ side, NativeJudgement true site (ends side))
      (body : NativeJudgement true site.dimension value) (fits : DependentPaths.BoundaryMatches value ends)
      {lower : Execution (boundary false)} {upper : Execution (boundary true)} {interior : Execution body}
      (leftPlan : Plan forms resolve queries (boundary false) lower)
      (rightPlan : Plan forms resolve queries (boundary true) upper)
      (bodyPlan : Plan forms resolve queries body interior) :
      Plan forms resolve queries (.pathAt boundary body fits) (pathBoundary boundary body fits lower upper interior)
  | pair {ctx : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth}
      {domain : Small ctx} {family : Small domain.family.total}
      {left : Section domain} {right : Section (family.reindex left.member)}
      (formed : Derivation _ family) {lhs : NativeJudgement true site left} {rhs : NativeJudgement true site right}
      {first : Execution lhs} {next : Execution rhs}
      (leftPlan : Plan forms resolve queries lhs first) (rightPlan : Plan forms resolve queries rhs next) :
      Plan forms resolve queries (.pair formed lhs rhs)
        ((first.under (fun proof => .pair formed proof rhs) (CompatibleStep.pairLeft formed rhs)).thenDo
          (next.under (.pair formed first.reduct) (CompatibleStep.pairRight formed first.reduct)))
  | glue {ctx : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth}
      (formed : DependentGlue.Formation ctx)
      {base : Section formed.input.base} {part : Section formed.input.part}
      {baseProof : NativeJudgement true site base} {partProof : NativeJudgement true (.face site formed.input.face) part}
      (fits : DependentGlue.Compatible formed.input base part) {first : Execution baseProof} {next : Execution partProof}
      (basePlan : Plan forms resolve queries baseProof first) (partPlan : Plan forms resolve queries partProof next) :
      Plan forms resolve queries (.glue formed baseProof partProof fits)
        ((first.under (fun proof => .glue formed proof partProof fits) (CompatibleStep.glueBase formed partProof fits)).thenDo
          (underScope next (fun proof => .glue formed first.reduct proof fits) (CompatibleStep.gluePart formed first.reduct fits)))
  | convert {ctx : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth}
      {before after : Small ctx} {term : Section before} (formed : Derivation ctx after) (iso : FibrantIso before after)
      {proof : NativeJudgement true site term} {run : Execution proof} (inside : Plan forms resolve queries proof run) :
      Plan forms resolve queries (.convert formed iso proof)
        (run.under (.convert formed iso) (CompatibleStep.convert formed iso))
  | cut {old ctx : Presheaf.{0}} {m depth : Nat} {earlier : Telescope old m} {site : Telescope ctx depth}
      {type : Small old} {term : Section type} {change : Map ctx old} (code : MixedSubstitution.Code ctx earlier change)
      (proof : NativeJudgement true earlier term)
      (absent : principal forms resolve queries (pack (.substitute (newScope := site) rfl code proof)) = none)
      {run : Execution (Execution.cuts (.substitute (newScope := site) rfl code proof)).reduct}
      (inside : Plan forms resolve queries (Execution.cuts (.substitute (newScope := site) rfl code proof)).reduct run) :
      Plan forms resolve queries (.substitute (newScope := site) rfl code proof)
        ((Execution.cuts (.substitute (newScope := site) rfl code proof)).thenDo run)
  | pathApplyAfter {ctx old : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth} {family : Small old}
      (formed : Derivation old family) (line : PathLine ctx family.family.projection)
      {value : Section (line.fibrant family.kan)} (operand : NativeJudgement true site value)
      (position : Map ctx DependentPaths.Interval)
      (absent : principal forms resolve queries (pack (.pathApply formed line operand position)) = none)
      {inside : Execution operand} (operandPlan : Plan forms resolve queries operand inside)
      {picked : Selected (pack (.pathApply formed line inside.reduct position))}
      (chosen : principal forms resolve queries (pack (.pathApply formed line inside.reduct position)) = some picked)
      {next : Execution picked.execution.reduct} (continued : Plan forms resolve queries picked.execution.reduct next) :
      Plan forms resolve queries (.pathApply formed line operand position)
        (((inside.under (fun proof => .pathApply formed line proof position)
          (CompatibleStep.pathApply formed line position)).thenDo picked.execution).thenDo next)
  | unglueAfter {ctx : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth}
      (formed : DependentGlue.Formation ctx) {term : Section formed.type} (operand : NativeJudgement true site term)
      (absent : principal forms resolve queries (pack (.unglue formed operand)) = none)
      {inside : Execution operand} (operandPlan : Plan forms resolve queries operand inside)
      {picked : Selected (pack (.unglue formed inside.reduct))}
      (chosen : principal forms resolve queries (pack (.unglue formed inside.reduct)) = some picked)
      {next : Execution picked.execution.reduct} (continued : Plan forms resolve queries picked.execution.reduct next) :
      Plan forms resolve queries (.unglue formed operand)
        (((inside.under (.unglue formed) (CompatibleStep.unglue formed)).thenDo picked.execution).thenDo next)

theorem execute_complete {proof : NativeJudgement true scope a} {run : Execution proof}
    (covered : Plan forms resolve queries proof run) :
    execute forms resolve queries (pack proof) = some run := by
  induction covered with
  | supplied form term => exact execute_supplied forms resolve queries form term
  | «variable» index => exact execute_variable forms resolve queries index
  | chosen _ selected _ rest => rw [execute_principal _ _ _ _ selected, rest]; rfl
  | lambda _ _ inside => rw [execute_lambda, inside]; rfl
  | path _ inside => rw [execute_path, inside]; rfl
  | pathAt _ _ _ _ _ _ lower upper body => rw [execute_pathAt, lower, upper, body]; rfl
  | pair _ _ _ left right => rw [execute_pair, left, right]; rfl
  | glue _ _ _ _ left right => rw [execute_glue, left, right]; rfl
  | convert _ _ _ inside => rw [execute_convert, inside]; rfl
  | cut _ _ absent _ inside => rw [execute_cut _ _ _ _ _ absent, inside]; rfl
  | pathApplyAfter formed line operand position absent _ chosen _ inside continued =>
    exact execute_pathApply_after forms resolve queries formed line operand position absent inside chosen continued
  | unglueAfter formed operand absent _ chosen _ inside continued =>
    exact execute_unglue_after forms resolve queries formed operand absent inside chosen continued

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ScopedMixedEvaluation
