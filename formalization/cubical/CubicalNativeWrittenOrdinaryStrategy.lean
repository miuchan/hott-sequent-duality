import CubicalNativeAutomaticOrdinaryCuts
import CubicalNativeIntegratedNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.WrittenOrdinaryStrategy

open AutomaticOrdinaryCuts (Receipt CutPlan readReceipt)
open NativeCutProof (OrdinaryBeta Step ContextualComputation ordinaryPackedRoots ordinarySpecializationReplayPackedRoots)
open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionPath)
open GeneratedFormation (Names Resolver Certificate)
open WrittenNat (Recognizer)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open RecursiveSystemTerms (pack)
open NativeCutProof.NatNormalization

noncomputable section
set_option maxHeartbeats 2400000

/-- The original mixed cuts, ordered from the innermost scope outward.
    Each linked telescope is the actual source or target of the written cut. -/
inductive Chain : {c next : Presheaf.{0}} → {n k : Nat} → Telescope c n → Telescope next k → Type 1 where
  | done {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n) : Chain scope scope
  | cons {next : Presheaf.{0}} {k : Nat} {target : Telescope next k}
      (ctx : SubstitutionContext) (outer : Chain ctx.target target) : Chain ctx.source target

namespace Chain

variable {c next last : Presheaf.{0}} {n k l : Nat}
  {source : Telescope c n} {target : Telescope next k} {final : Telescope last l}

def append : {c next last : Presheaf.{0}} → {n k l : Nat} →
    {source : Telescope c n} → {target : Telescope next k} → {final : Telescope last l} →
      Chain source target → Chain target final → Chain source final
  | _, _, _, _, _, _, _, _, _, .done _, next => next
  | _, _, _, _, _, _, _, _, _, .cons ctx rest, next => .cons ctx (append rest next)
termination_by structural _ _ _ _ _ _ _ _ _ leading _ => leading

def wrap : {c next : Presheaf.{0}} → {n k : Nat} → {source : Telescope c n} → {target : Telescope next k} →
    Chain source target → NativeCutProof source → NativeCutProof target
  | _, _, _, _, _, _, .done _, proof => proof
  | _, _, _, _, _, _, .cons ctx outer, proof => wrap outer (proof.underSubstitution ctx.target ctx.geometry.code)
termination_by structural _ _ _ _ _ _ chain _ => chain

theorem wrap_append (first : Chain source target) (next : Chain target final) (proof : NativeCutProof source) :
    (first.append next).wrap proof = next.wrap (first.wrap proof) := by
  induction first with
  | done => rfl
  | cons ctx outer ih => exact ih next (proof.underSubstitution ctx.target ctx.geometry.code)

/-- Specialize each cut in the original order, retaining the native
    conversions chosen by each actual specialization. -/
def specialize : {c next : Presheaf.{0}} → {n k : Nat} → {source : Telescope c n} → {target : Telescope next k} →
    Chain source target → NativeCutProof source → NativeCutProof target
  | _, _, _, _, _, _, .done _, proof => proof
  | _, _, _, _, _, _, .cons ctx outer, proof => specialize outer (proof.structuralSpecialization ctx.target ctx.geometry.map)
termination_by structural _ _ _ _ _ _ chain _ => chain

private theorem structural_under (ctx : SubstitutionContext) {first next : NativeCutProof ctx.source}
    (step : Step first next) : Step (first.underSubstitution ctx.target ctx.geometry.code)
      (next.underSubstitution ctx.target ctx.geometry.code) := by
  cases step with
  | atProof step => exact .atProof (.underCut ctx.geometry.code step)

private theorem contextual_under (ctx : SubstitutionContext) {roots : NativeJudgement.RootRelation}
    {first next : NativeCutProof ctx.source} (step : ContextualComputation roots first next) :
    ContextualComputation roots (first.underSubstitution ctx.target ctx.geometry.code)
      (next.underSubstitution ctx.target ctx.geometry.code) :=
  step.imp (structural_under ctx) (fun move => move.underSubstitution ctx.target ctx.geometry.code)

theorem structural_step (chain : Chain source target) {first next : NativeCutProof source}
    (move : Step first next) : Step (chain.wrap first) (chain.wrap next) := by
  induction chain with
  | done => exact move
  | cons ctx outer ih => exact ih (structural_under ctx move)

theorem compatible_step (chain : Chain source target) {roots : NativeJudgement.RootRelation}
    {first next : NativeCutProof source} (move : NativeCutProof.Compatible roots first next) :
    NativeCutProof.Compatible roots (chain.wrap first) (chain.wrap next) := by
  induction chain with
  | done => exact move
  | cons ctx outer ih => exact ih (move.underSubstitution ctx.target ctx.geometry.code)

theorem wrap_noHead (chain : Chain source target) (proof : NativeCutProof source)
    (pending : NativeCutProof.NatNormalization.principalHead proof.proof = false) :
    NativeCutProof.NatNormalization.principalHead (chain.wrap proof).proof = false := by
  induction chain with
  | done => exact pending
  | cons ctx outer ih => exact ih (proof.underSubstitution ctx.target ctx.geometry.code) rfl

theorem structural_path (chain : Chain source target) {first next : NativeCutProof source}
    (moves : ReductionPath Step first next) : ReductionPath Step (chain.wrap first) (chain.wrap next) := by
  induction chain with
  | done => exact moves
  | cons ctx outer ih =>
    exact ih (moves.lift (fun proof => proof.underSubstitution ctx.target ctx.geometry.code)
      (fun move => .single (structural_under ctx move)))

theorem contextual_path (chain : Chain source target) {roots : NativeJudgement.RootRelation}
    {first next : NativeCutProof source} (moves : ReductionPath (ContextualComputation roots) first next) :
    ReductionPath (ContextualComputation roots) (chain.wrap first) (chain.wrap next) := by
  induction chain with
  | done => exact moves
  | cons ctx outer ih =>
    exact ih (moves.lift (fun proof => proof.underSubstitution ctx.target ctx.geometry.code)
      (fun move => .single (contextual_under ctx move)))

/-- Contract the innermost real cut, under all remaining cuts, then
    keep contracting in that same order. -/
theorem specialize_path (chain : Chain source target) (proof : NativeCutProof source) :
    ReductionPath Step (chain.wrap proof) (chain.specialize proof) := by
  induction chain with
  | done => exact .refl _
  | cons ctx outer ih =>
    exact (outer.structural_path (proof.structuralSpecialization_reaches ctx.target ctx.geometry.code)).trans
      (ih (proof.structuralSpecialization ctx.target ctx.geometry.map))

theorem wrap_reads (chain : Chain source target) {first next : NativeCutProof source}
    (same : first.inferredMember = next.inferredMember) : (chain.wrap first).inferredMember = (chain.wrap next).inferredMember := by
  induction chain with
  | done => exact same
  | cons ctx outer ih =>
    apply ih
    exact congrArg (fun inferred => inferred.onPullback ctx.geometry.map) same

theorem specialize_reads (chain : Chain source target) (proof : NativeCutProof source) :
    (chain.wrap proof).inferredMember = (chain.specialize proof).inferredMember := by
  induction chain with
  | done => rfl
  | cons ctx outer ih =>
    exact (outer.wrap_reads ((NativeCutProof.underSubstitution_inferred_exact proof ctx.target ctx.geometry.code).trans
      (proof.structuralSpecialization_inferred ctx.target ctx.geometry.map).symm)).trans
      (ih (proof.structuralSpecialization ctx.target ctx.geometry.map))

end Chain

abbrev replayRoots := ordinaryPackedRoots.align.union ordinarySpecializationReplayPackedRoots.align

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}

/-- A found redex keeps its actual innermost compiled proof and the
    entire unresolved written cut chain to the requested scope. -/
structure Plan (scope : Telescope c n) where
  base : Presheaf.{0}
  count : Nat
  scopeAtRoot : Telescope base count
  original : NativeCutProof scopeAtRoot
  chosen : Receipt original
  cuts : Chain scopeAtRoot scope

namespace Plan

def source (plan : Plan scope) : NativeCutProof scope := plan.cuts.wrap plan.original

def reduct (plan : Plan scope) : NativeCutProof scope := plan.cuts.specialize plan.chosen.target

def push (ctx : SubstitutionContext) (plan : Plan ctx.source) : Plan ctx.target :=
  { plan with cuts := plan.cuts.append (.cons ctx (.done ctx.target)) }

theorem push_source (ctx : SubstitutionContext) (plan : Plan ctx.source) :
    (plan.push ctx).source = plan.source.underSubstitution ctx.target ctx.geometry.code :=
  plan.cuts.wrap_append (.cons ctx (.done ctx.target)) plan.original

theorem reads (plan : Plan scope) : plan.source.inferredMember = plan.reduct.inferredMember :=
  (plan.cuts.wrap_reads plan.chosen.beta.preserves_inferredMember).trans (plan.cuts.specialize_reads plan.chosen.target)

/-- The original ordinary beta moves inside every still-written mixed
    cut before any of those cuts is specialized. -/
theorem ordinaryFirst (plan : Plan scope) : ReductionPath (ContextualComputation ordinaryPackedRoots.align)
    plan.source plan.reduct := by
  have beta := ordinaryPackedRoots.compatible plan.chosen.beta plan.chosen.beta.preserves_inferredMember
  exact (plan.cuts.contextual_path (.single (.inr beta))).trans
    ((plan.cuts.specialize_path plan.chosen.target).lift id (fun step => .single (.inl step)))

/-- The innermost mixed cut contracts first, then the conservative
    specialization replay runs under all outer cuts. Successive native
    specialization reaches the same staged reduct. -/
theorem structuralFirst (plan : Plan scope) :
    ReductionPath (ContextualComputation replayRoots) plan.source plan.reduct := by
  obtain ⟨base, count, root, original, receipt, chain⟩ := plan
  cases chain with
  | done =>
    have beta := ordinaryPackedRoots.compatible receipt.beta receipt.beta.preserves_inferredMember
    exact .single (.inr (beta.weakenRoots (larger := replayRoots) Or.inl))
  | cons ctx outer =>
    let inner : CutPlan ctx := ⟨original, receipt⟩
    change ReductionPath (ContextualComputation replayRoots) (outer.wrap inner.source) (outer.specialize inner.reduct)
    exact (outer.contextual_path inner.structural_schedule).trans
      ((outer.specialize_path inner.reduct).lift id (fun step => .single (.inl step)))

/-- The first two chosen steps and remaining structural path of a
    nonempty chain. The replay starts at the actual converted residual. -/
structure ReplayStage (plan : Plan scope) where
  afterInnerCut : NativeCutProof scope
  afterReplay : NativeCutProof scope
  cutStep : Step plan.source afterInnerCut
  notLiteral : NativeCutProof.NatNormalization.principalHead afterInnerCut.proof = false
  replayStep : NativeCutProof.Compatible replayRoots afterInnerCut afterReplay
  finish : ReductionPath Step afterReplay plan.reduct

/-- Construct the next eligible inherited ordinary step at its exact
    reached native proof while keeping the outer cut constructors. -/
def replayStage (plan : Plan scope) : Option (ReplayStage plan) := by
  obtain ⟨base, count, root, original, receipt, chain⟩ := plan
  cases chain with
  | done => exact none
  | cons ctx outer =>
    let inner : CutPlan ctx := ⟨original, receipt⟩
    let replay := ordinarySpecializationReplayPackedRoots.compatible inner.replay inner.replay.preserves_inferredMember
    exact some ⟨outer.wrap inner.afterCut, outer.wrap inner.reduct, outer.structural_step inner.originalCut,
      outer.wrap_noHead inner.afterCut inner.afterCut_noHead,
      outer.compatible_step (replay.weakenRoots (larger := replayRoots) Or.inr),
      outer.specialize_path inner.reduct⟩

theorem ReplayStage.path {plan : Plan scope} (stage : ReplayStage plan) :
    ReductionPath (ContextualComputation replayRoots) plan.source plan.reduct :=
  .more (.inl stage.cutStep) (.more (.inr stage.replayStep)
    (stage.finish.lift id (fun step => .single (.inl step))))


end Plan

variable {names : Names} (resolve : Resolver names) (host : Host) (recognizer : Recognizer)

private def atRoot (original : NativeCutProof scope) : Option (Plan scope) :=
  (readReceipt resolve original).map fun chosen => ⟨_, _, scope, original, chosen, .done scope⟩

/-- Search through all literal mixed cuts before testing the compiled
    native head. The branch at the base runs the standard compiler. -/
def readPlan :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
      {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Option (Plan scope)
  | _, _, _, decls, _, goal, .raw term =>
    (NativeTerms.compile host recognizer (.raw (decls := decls) (goal := goal) term)).bind (atRoot resolve)
  | _, _, _, _, _, _, .original term => (NativeTerms.compile host recognizer (.original term)).bind (atRoot resolve)
  | _, _, _, _, _, _, @Written.cut _ ctx _ body =>
    (readPlan body).map (Plan.push ctx)
termination_by structural _ _ _ _ _ _ term => term

theorem compiles {goal : Goal c mode} (term : Written scope decls goal) {plan : Plan scope}
    (found : readPlan resolve host recognizer term = some plan) :
    NativeTerms.compile host recognizer term = some plan.source := by
  induction term with
  | raw term =>
    simp only [readPlan, atRoot, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
    obtain ⟨original, read, chosen, _, rfl⟩ := found
    exact read
  | original term =>
    simp only [readPlan, atRoot, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
    obtain ⟨original, read, chosen, _, rfl⟩ := found
    exact read
  | cut ctx body ih =>
    change ((readPlan resolve host recognizer body).map (Plan.push ctx)) = some plan at found
    obtain ⟨previous, reads, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [NativeTerms.compile, ih reads, Option.map_some, Plan.push_source]
/-- An outer cut changes the target and retains the same success or
    pending decision at the innermost checked source. -/
theorem pending_cut (ctx : SubstitutionContext) {goal : Goal ctx.old mode}
    (body : Written ctx.source ctx.sourceDecls goal) :
    readPlan resolve host recognizer (.cut ctx body) = none ↔ readPlan resolve host recognizer body = none := by
  change (readPlan resolve host recognizer body).map (Plan.push ctx) = none ↔ _
  exact Option.map_eq_none_iff

/-- These cases state registrations on the actual checked formation
    premises. The caller provides neither a proof-head exposure nor a
    proof of search success. Any number of written cuts may follow. -/
inductive Registered (host : Host) (recognizer : Recognizer) (names : Names) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {_decls : VariableDeclarations scope} →
      Written scope _decls .synth → Prop
  | lambda {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Small c} {family : Small domain.family.total}
      {head : Derivation c domain} {tail : Derivation domain.family.total family}
      {type : Source (.russell .formation) n scope.dimensionCount}
      {body : Source .check (n + 1) scope.dimensionCount} {arg : Source .check n scope.dimensionCount}
      {inside : SurfaceAt (.term scope domain) tail} {argument : SurfaceAt scope head}
      (formed : Derives host recognizer (_decls := decls) type (.russell .formation)
        ⟨⟨domain.pi family, .pi head tail⟩, none⟩)
      (bodyAt : Derives host recognizer (_decls := decls.termExtension head) body (.check ⟨⟨_, tail⟩, none⟩) inside)
      (argAt : Derives host recognizer (_decls := decls) arg (.check ⟨⟨_, head⟩, none⟩) argument)
      (domainNamed : Certificate names head) (tailNamed : Certificate names tail) :
      Registered host recognizer names (.raw (.apply (.ascribe type (.lambda body)) arg) : Written scope decls .synth)
  | first {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Small c} {family : Small domain.family.total}
      {head : Derivation c domain} {tail : Derivation domain.family.total family}
      {type : Source (.russell .formation) n scope.dimensionCount} {lhs rhs : Source .check n scope.dimensionCount}
      {left : SurfaceAt scope head} {right : SurfaceAt scope (.pull tail left.member.member)}
      (formed : Derives host recognizer (_decls := decls) type (.russell .formation)
        ⟨⟨domain.sigma family, .sigma head tail⟩, none⟩)
      (leftAt : Derives host recognizer (_decls := decls) lhs (.check ⟨⟨_, head⟩, none⟩) left)
      (rightAt : Derives host recognizer (_decls := decls) rhs
        (.check ⟨⟨_, .pull tail left.member.member⟩, none⟩) right)
      (domainNamed : Certificate names head) (familyNamed : Certificate names (.given family)) :
      Registered host recognizer names (.raw (.first (.ascribe type (.pair lhs rhs))) : Written scope decls .synth)
  | second {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Small c} {family : Small domain.family.total}
      {head : Derivation c domain} {tail : Derivation domain.family.total family}
      {type : Source (.russell .formation) n scope.dimensionCount} {lhs rhs : Source .check n scope.dimensionCount}
      {left : SurfaceAt scope head} {right : SurfaceAt scope (.pull tail left.member.member)}
      (formed : Derives host recognizer (_decls := decls) type (.russell .formation)
        ⟨⟨domain.sigma family, .sigma head tail⟩, none⟩)
      (leftAt : Derives host recognizer (_decls := decls) lhs (.check ⟨⟨_, head⟩, none⟩) left)
      (rightAt : Derives host recognizer (_decls := decls) rhs
        (.check ⟨⟨_, .pull tail left.member.member⟩, none⟩) right)
      (domainNamed : Certificate names (.given domain)) (tailNamed : Certificate names tail)
      (fibreNamed : Certificate names (.pull tail left.member.member)) :
      Registered host recognizer names (.raw (.second (.ascribe type (.pair lhs rhs))) : Written scope decls .synth)
  | cut {ctx : SubstitutionContext} {body : Written ctx.source ctx.sourceDecls .synth}
      (previous : Registered host recognizer names body) :
      Registered host recognizer names (.cut ctx body)

private theorem raw_available {term : Source .synth n scope.dimensionCount}
    {proof : NativeCutProof scope}
    (compiled : NativeTerms.compile host recognizer (.raw (decls := decls) (goal := .synth) term) = some proof)
    (found : ∃ receipt, readReceipt resolve proof = some receipt) :
    ∃ plan, readPlan resolve host recognizer (.raw (decls := decls) (goal := .synth) term) = some plan := by
  obtain ⟨receipt, actual⟩ := found
  exact ⟨⟨_, _, scope, proof, receipt, .done scope⟩, by
    simp only [readPlan, compiled, atRoot, actual, Option.bind_some, Option.map_some]⟩

theorem registered_available (complete : resolve.Complete) {term : Written scope decls .synth}
    (registered : Registered host recognizer names term) : ∃ plan, readPlan resolve host recognizer term = some plan := by
  induction registered with
  | lambda formed bodyAt argAt domainNamed tailNamed =>
    exact raw_available resolve host recognizer
      (AutomaticOrdinary.compile_lambda_application _ _ _ _ host recognizer _ _ _ formed bodyAt argAt)
      (AutomaticOrdinaryCuts.lambda_receipt resolve complete _ _ _ _ domainNamed tailNamed
        (SurfaceAt.formation _) (SurfaceAt.formation _))
  | first formed leftAt rightAt domainNamed familyNamed =>
    exact raw_available resolve host recognizer
      (AutomaticSigma.compile_first_projection _ _ _ _ host recognizer _ _ _ formed leftAt rightAt)
      (AutomaticOrdinaryCuts.first_receipt resolve complete _ _ _ _ domainNamed familyNamed (SurfaceAt.formation _))
  | second formed leftAt rightAt domainNamed tailNamed fibreNamed =>
    exact raw_available resolve host recognizer
      (AutomaticSigma.compile_second_projection _ _ _ _ host recognizer _ _ _ formed leftAt rightAt)
      (AutomaticOrdinaryCuts.second_receipt resolve complete _ _ _ domainNamed tailNamed fibreNamed (SurfaceAt.formation _))
  | @cut ctx body _ ih =>
    obtain ⟨previous, actual⟩ := ih
    exact ⟨previous.push ctx, congrArg (Option.map (Plan.push ctx)) actual⟩

/-- Reading a plan exposes both reductions on the very proof produced
    by the unified written compiler, with identical whole readback. -/
theorem checked_schedules {term : Written scope decls .synth} {plan : Plan scope}
    (found : readPlan resolve host recognizer term = some plan) :
    NativeTerms.compile host recognizer term = some plan.source ∧
      ReductionPath (ContextualComputation ordinaryPackedRoots.align) plan.source plan.reduct ∧
      ReductionPath (ContextualComputation replayRoots) plan.source plan.reduct ∧
      plan.source.inferredMember = plan.reduct.inferredMember :=
  ⟨compiles resolve host recognizer term found, plan.ordinaryFirst, plan.structuralFirst, plan.reads⟩

/-- Availability on a genuinely checked registered source yields actual
    normalization paths even when the source contains nested written cuts. -/
theorem registered_schedules (complete : resolve.Complete) {term : Written scope decls .synth}
    (registered : Registered host recognizer names term) :
    ∃ plan, readPlan resolve host recognizer term = some plan ∧ NativeTerms.compile host recognizer term = some plan.source ∧
      ReductionPath (ContextualComputation ordinaryPackedRoots.align) plan.source plan.reduct ∧
      ReductionPath (ContextualComputation replayRoots) plan.source plan.reduct ∧
      plan.source.inferredMember = plan.reduct.inferredMember := by
  obtain ⟨plan, reads⟩ := registered_available resolve host recognizer complete registered
  exact ⟨plan, reads, checked_schedules resolve host recognizer reads⟩

private theorem replayRoots_integrated : replayRoots.Subset Rebuilt.exactRoots := by
  intro c n scope A a before after entry
  rcases entry with ordinary | specialized
  · exact .inl (.inl (.inl (.inl (.inr ordinary))))
  · exact .inr (.inl (.inr specialized))

/-- Ordinary beta and its conservative specialization repair are
    already rules of the integrated exact relation. -/
theorem replay_in_integrated {first next : NativeCutProof scope}
    (move : ContextualComputation replayRoots first next) : Integrated.Exact first next := by
  rcases move with cut | computation
  · exact .inl (.inl (.inl cut))
  · exact .inl (.inl (.inr (computation.weakenRoots replayRoots_integrated)))

namespace Plan

/-- The actual automatic ordinary schedule supplies a prefix of the
    common exact normalization relation. -/
theorem integratedPrefix (plan : Plan scope) : ReductionPath Integrated.Exact plan.source plan.reduct :=
  plan.structuralFirst.lift id (fun move => .single (replay_in_integrated move))

/-- Any integrated continuation at the verified residual retains its
    full terminal proof and reads the actual original compiled member. -/
def continueExact (plan : Plan scope) (suffix : Integrated.Result plan.reduct) : Integrated.Result plan.source :=
  Integrated.Result.prepend plan.integratedPrefix suffix

theorem continueExact_reads (plan : Plan scope) (suffix : Integrated.Result plan.reduct) :
    suffix.last.inferredMember = plan.source.inferredMember :=
  (plan.continueExact suffix).reads

end Plan

namespace Chain

/-- A fresh cut payload is a literal interpreted parameter map. This
    table records only the original written cuts, with their exact names. -/
inductive RegisteredMaps (names : Names) :
    {c next : Presheaf.{0}} → {n k : Nat} → {source : Telescope c n} → {target : Telescope next k} →
      Chain source target → Type 1
  | done {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} : RegisteredMaps names (.done scope)
  | cons {next : Presheaf.{0}} {k : Nat} {target : Telescope next k}
      {ctx : SubstitutionContext} {outer : Chain ctx.target target}
      (name : GeneratedFormation.Located names (.pull ctx.geometry.map))
      (rest : RegisteredMaps names outer) : RegisteredMaps names (.cons ctx outer)

variable {c next : Presheaf.{0}} {n k : Nat} {source : Telescope c n} {target : Telescope next k}
  {names : Names} {chain : Chain source target}

/-- Extend one source certificate by naming just the actual map at
    each written cut. No new names are needed for generated Π/Σ nodes. -/
def registerWrapped (proof : NativeCutProof source) (base : Certificate names proof.proof.formation)
    (maps : RegisteredMaps names chain) : Certificate names (chain.wrap proof).proof.formation := by
  induction maps with
  | done => exact base
  | @cons _ _ _ ctx outer name rest ih =>
    exact ih (proof.underSubstitution ctx.target ctx.geometry.code) (.pull base name)

private def PullEvidence (names : Names) :
    {c : Presheaf.{0}} → {type : Small c} → FormationCompiler.Derivation c type → Prop
  | _, _, .pull form change =>
    Nonempty (Certificate names form) ∧ Nonempty (GeneratedFormation.Located names (.pull change))
  | _, _, _ => True

private theorem pullEvidence {form : FormationCompiler.Derivation c type}
    (certificate : Certificate names form) : PullEvidence names form := by
  cases certificate
  case pull => exact ⟨⟨by assumption⟩, ⟨by assumption⟩⟩
  all_goals exact True.intro

private theorem pull_registered {old new : Presheaf.{0}} {family : Small old}
    (form : FormationCompiler.Derivation old family) (change : Map new old) :
    Nonempty (Certificate names (.pull form change)) ↔
      Nonempty (Certificate names form) ∧ Nonempty (GeneratedFormation.Located names (.pull change)) :=
  ⟨fun ⟨entry⟩ => pullEvidence entry, fun ⟨⟨before⟩, ⟨found⟩⟩ => ⟨.pull before found⟩⟩

private def FirstMapEvidence (names : Names) :
    {c next : Presheaf.{0}} → {n k : Nat} → {source : Telescope c n} → {target : Telescope next k} →
      Chain source target → Prop
  | _, _, _, _, _, _, .cons ctx _ => Nonempty (GeneratedFormation.Located names (.pull ctx.geometry.map))
  | _, _, _, _, _, _, .done _ => True

theorem RegisteredMaps.firstMap (maps : RegisteredMaps names chain) : FirstMapEvidence names chain := by
  cases maps
  · exact True.intro
  · exact ⟨by assumption⟩

/-- These are exactly the registrations required to certify the
    compiler's literal nested cut formation. -/
theorem wrapped_registered (proof : NativeCutProof source) :
    Nonempty (Certificate names (chain.wrap proof).proof.formation) ↔
      Nonempty (Certificate names proof.proof.formation) ∧ Nonempty (RegisteredMaps names chain) := by
  constructor
  · intro certified
    induction chain with
    | done => exact ⟨certified, ⟨.done⟩⟩
    | cons ctx outer ih =>
      have parts := ih (proof.underSubstitution ctx.target ctx.geometry.code) certified
      obtain ⟨before, ⟨name⟩⟩ := (pull_registered proof.proof.formation ctx.geometry.map).mp parts.1
      obtain ⟨maps⟩ := parts.2
      exact ⟨before, ⟨.cons name maps⟩⟩
  · rintro ⟨⟨base⟩, ⟨maps⟩⟩
    exact ⟨registerWrapped proof base maps⟩

end Chain

/-- Even a fresh cut accepted by the native compiler requires a
    canonical registration for its interpreted map if a formation
    descriptor is requested at its resulting whole proof. -/
theorem compiled_cut_registered {names : Names} (host : Host) (recognizer : Recognizer)
    (ctx : SubstitutionContext) {goal : Goal ctx.old mode} {body : Written ctx.source ctx.sourceDecls goal}
    {first : NativeCutProof ctx.source} {next : NativeCutProof ctx.target}
    (compiled : NativeTerms.compile host recognizer body = some first)
    (compiledCut : NativeTerms.compile host recognizer (.cut ctx body) = some next) :
    Nonempty (Certificate names next.proof.formation) ↔
      Nonempty (Certificate names first.proof.formation) ∧
        Nonempty (GeneratedFormation.Located names (.pull ctx.geometry.map)) := by
  rw [NativeTerms.compile, compiled, Option.map_some] at compiledCut
  cases Option.some.inj compiledCut
  have exact := Chain.wrapped_registered (chain := .cons ctx (.done ctx.target)) (names := names) first
  refine exact.trans ?_
  constructor
  · rintro ⟨prior, ⟨maps⟩⟩
    exact ⟨prior, maps.firstMap⟩
  · rintro ⟨prior, ⟨found⟩⟩
    exact ⟨prior, ⟨.cons found .done⟩⟩


private theorem certify_named_iff {names : Names} (resolve : Resolver names) (complete : resolve.Complete)
    {c : Presheaf.{0}} {family : Small c} (form : FormationCompiler.Derivation c family) :
    (GeneratedFormation.certify resolve form).isSome = true ↔ Nonempty (Certificate names form) :=
  ⟨fun accepted => by
    obtain ⟨entry, _⟩ := Option.isSome_iff_exists.mp accepted
    exact ⟨entry⟩, fun ⟨entry⟩ => GeneratedFormation.certify_complete resolve complete entry⟩

/-- Under a complete canonical resolver this is also the exact
    executable certificate test at the actual compiled cut. -/
theorem compiled_cut_certify_iff {names : Names} (resolve : Resolver names) (complete : resolve.Complete)
    (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    {goal : Goal ctx.old mode} {body : Written ctx.source ctx.sourceDecls goal}
    {first : NativeCutProof ctx.source} {next : NativeCutProof ctx.target}
    (compiled : NativeTerms.compile host recognizer body = some first)
    (compiledCut : NativeTerms.compile host recognizer (.cut ctx body) = some next) :
    (GeneratedFormation.certify resolve next.proof.formation).isSome = true ↔
      (GeneratedFormation.certify resolve first.proof.formation).isSome = true ∧
        (resolve (.pull ctx.geometry.map)).isSome = true := by
  have key : (resolve (.pull ctx.geometry.map)).isSome = true ↔
      Nonempty (GeneratedFormation.Located names (.pull ctx.geometry.map)) :=
    ⟨fun accepted => by
      obtain ⟨entry, _⟩ := Option.isSome_iff_exists.mp accepted
      exact ⟨entry⟩, complete _⟩
  rw [certify_named_iff resolve complete, certify_named_iff resolve complete, key]
  exact compiled_cut_registered host recognizer ctx compiled compiledCut

/-- Expose the verified ordinary prefix to the one common compiler and
    integrated continuation, preserving the exact chosen compiled proof. -/
noncomputable def readPrefix {goal : Goal c mode} (written : Written scope decls goal) :
    Option (NativeTerms.CompiledPrefix host recognizer written) :=
  match found : readPlan resolve host recognizer written with
  | none => none
  | some chosen => some ⟨chosen.source, chosen.reduct,
      compiles resolve host recognizer written found, chosen.integratedPrefix⟩

theorem readPrefix_plan {goal : Goal c mode} {written : Written scope decls goal} {plan : Plan scope}
    (found : readPlan resolve host recognizer written = some plan) :
    ∃ packet, readPrefix resolve host recognizer written = some packet ∧
      packet.source = plan.source ∧ packet.reduct = plan.reduct := by
  unfold readPrefix
  split
  · rename_i impossible
    rw [found] at impossible
    contradiction
  · rename_i got exactFound
    have same : got = plan := Option.some.inj (exactFound.symm.trans found)
    subst got
    exact ⟨_, rfl, rfl, rfl⟩

theorem registered_prefix (complete : resolve.Complete) {written : Written scope decls .synth}
    (registered : Registered host recognizer names written) :
    (readPrefix resolve host recognizer written).isSome := by
  obtain ⟨plan, found⟩ := registered_available resolve host recognizer complete registered
  obtain ⟨_, chosen, _, _⟩ := readPrefix_plan resolve host recognizer found
  rw [chosen]
  rfl

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.WrittenOrdinaryStrategy
