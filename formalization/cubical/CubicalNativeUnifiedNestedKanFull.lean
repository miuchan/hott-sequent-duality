import CubicalNativeUnifiedMixedKanFull

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NestedKanFull

open BoundSides (Dimension)
open CutBoundary (FullWall)
open ExtendedHeadDecision (GuardBasis KanHead)
open FormationCompiler (Comparison)
open Lexical (SubstitutionContext substitutionComparisonThen substitutionSectionThen)
open NativeCutProof (Compatible LiteralNativeUnitalCut literalNativeUnitalCutPackedRoots ofReading)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 800000

/-- The index records the actual composite substitution context.
Each constructor retains the written cut and the typed geometry
from which that composite is built. -/
inductive Chain : SubstitutionContext → Type 1
  | single (ctx : SubstitutionContext) : Chain ctx
  | append {ctx : SubstitutionContext} (prior : Chain ctx) {new : Presheaf.{0}} {k : Nat}
      (target : Telescope new k) (targetDecls : VariableDeclarations target)
      {written : LexicalSubstitution ctx.m ctx.target.dimensionCount k target.dimensionCount}
      (geometry : LexicalSubstitution.Geometry ctx.target target written) :
      Chain (ctx.thenDo target targetDecls geometry)

namespace Chain

variable {ctx : SubstitutionContext}

/-- Use the literal chain of source cuts, not its composite spelling. -/
def applyWritten : {ctx : SubstitutionContext} → Chain ctx → Written ctx.source ctx.sourceDecls .synth →
    Written ctx.target ctx.targetDecls .synth
  | _, .single ctx, body => .cut (goal := .synth) ctx body
  | _, .append (ctx := prior) chain target targetDecls geometry, body =>
    .cut (goal := .synth) (prior.next target targetDecls geometry) (applyWritten chain body)

def applyNative : {ctx : SubstitutionContext} → Chain ctx → NativeCutProof ctx.source → NativeCutProof ctx.target
  | _, .single ctx, body => body.underSubstitution ctx.target ctx.geometry.code
  | _, .append chain target _ geometry, body => (applyNative chain body).underSubstitution target geometry.code

theorem compiles (chain : Chain ctx) (host : Host) (recognizer : Recognizer)
    (body : Written ctx.source ctx.sourceDecls .synth) :
    NativeTerms.compile host recognizer (chain.applyWritten body) =
      (NativeTerms.compile host recognizer body).map chain.applyNative := by
  induction chain with
  | single => rfl
  | append prior target targetDecls geometry ih =>
    have lifted := congrArg (Option.map (fun proof : NativeCutProof _ => proof.underSubstitution target geometry.code))
      (ih body)
    simpa only [applyWritten, NativeTerms.compile, Option.map_map, Function.comp_def, applyNative, SubstitutionContext.next, SubstitutionContext.thenDo] using lifted

theorem tree (chain : Chain ctx) (body : NativeCutProof ctx.source) :
    (chain.applyNative body).proof.tree = body.proof.tree := by
  induction chain with
  | single => rfl
  | append prior target targetDecls geometry ih => exact ih body

/-- This forward fusion uses the old native compatible unital-cut
rule at each actual nested cut. The resulting formation comparison
is only unital; exact literal observations are restored below. -/
theorem fuses (chain : Chain ctx) (body : NativeCutProof ctx.source) :
    ReductionPath (Compatible literalNativeUnitalCutPackedRoots.align) (chain.applyNative body)
      (body.underSubstitution ctx.target ctx.geometry.code) := by
  induction chain with
  | single ctx => exact .refl _
  | @append prior chain new k target targetDecls written geometry ih =>
    refine ((ih body).lift (fun proof => proof.underSubstitution target geometry.code)
      (fun step => .single (step.underSubstitution target geometry.code))).trans ?_
    exact .single (LiteralNativeUnitalCut.fuse prior.target body prior.geometry.code geometry.code).compatible

/-- Cartesian projection of the literal nested type directly to the
original chosen family. -/
def projection : {ctx : SubstitutionContext} → (chain : Chain ctx) → (body : NativeCutProof ctx.source) →
    Comparison (chain.applyNative body).type body.type ctx.geometry.map
  | _, .single ctx, body => Comparison.canonical body.type ctx.geometry.map
  | _, .append chain _ _ geometry, body =>
    substitutionComparisonThen (projection chain body) (Comparison.canonical (applyNative chain body).type geometry.map)

theorem member_compares (chain : Chain ctx) (body : NativeCutProof ctx.source) :
    Section.Compares (chain.projection body) body.member (chain.applyNative body).member := by
  induction chain with
  | single ctx => exact Section.recover_compares _ _
  | append prior target targetDecls geometry ih =>
    exact substitutionSectionThen (ih body) (Section.recover_compares _ _)

/-- The chosen complete comparison from the composite pull back to the
literal nested type, over the identity of the final context. -/
def restoreFrame (chain : Chain ctx) (body : NativeCutProof ctx.source) :
    Comparison (body.type.reindex ctx.geometry.map) (chain.applyNative body).type (Map.identityMap ctx.new) :=
  (chain.projection body).compareAlong (Comparison.canonical body.type ctx.geometry.map)

theorem restore_member (chain : Chain ctx) (body : NativeCutProof ctx.source) :
    convert (chain.restoreFrame body).identityIso (body.member.pull ctx.geometry.map) =
      (chain.applyNative body).member := by
  have compares : Section.Compares (chain.restoreFrame body) (chain.applyNative body).member
      (body.member.pull ctx.geometry.map) := Comparison.compareAlong_sections (change := Map.identityMap ctx.new)
    (chain.projection body) (Comparison.canonical body.type ctx.geometry.map) (chain.member_compares body)
    (Section.recover_compares (Comparison.canonical body.type ctx.geometry.map) body.member)
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  exact ((chain.restoreFrame body).identityIso_forward ((body.member.pull ctx.geometry.map).member.apply site)).trans
    (compares site)

def retag (chain : Chain ctx) (body : NativeCutProof ctx.source)
    {member : Section (body.type.reindex ctx.geometry.map)}
    (actual : NativeJudgement true ctx.target member) : NativeCutProof ctx.target :=
  pack (.convert (chain.applyNative body).proof.formation (chain.restoreFrame body).identityIso actual)

def signed : {ctx : SubstitutionContext} → Chain ctx → Dimension ctx.source.dimensionCount →
    Dimension ctx.target.dimensionCount
  | _, .single ctx, expression => expression.subst ctx.written.dimension
  | _, .append (written := written) chain _ _ _, expression => (signed chain expression).subst written.dimension

theorem signed_composite (chain : Chain ctx) (expression : Dimension ctx.source.dimensionCount) :
    chain.signed expression = expression.subst ctx.written.dimension := by
  induction chain with
  | single => rfl
  | @append prior chain new k target targetDecls written geometry ih =>
    change (chain.signed expression).subst written.dimension =
      expression.subst (prior.written.dimension.thenDo written.dimension)
    exact (congrArg (fun value => value.subst written.dimension) (ih expression)).trans
      (Dimension.subst_compose expression prior.written.dimension written.dimension)

theorem moved_guard_signed (chain : Chain ctx) (expression : Dimension ctx.source.dimensionCount) :
    MixedKanFull.movedGuard ctx expression = WrittenFace.ofScoped ctx.target (chain.signed expression) :=
  congrArg (WrittenFace.ofScoped ctx.target) (chain.signed_composite expression).symm

end Chain

section Wall

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer} {width : Nat}
  {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
  {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → Dimension ctx.source.dimensionCount}
  {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}

def written (chain : Chain ctx) (family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1))
    (cap : Source .synth ctx.n ctx.source.dimensionCount) (guards : Fin width → Dimension ctx.source.dimensionCount)
    (walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)) :
    Written ctx.target ctx.targetDecls .synth :=
  chain.applyWritten (.raw (.compose family cap guards walls))

def compiled (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    NativeCutProof ctx.target :=
  chain.applyNative (MixedKanFull.original ctx head)

theorem compiles (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    NativeTerms.compile host recognizer (written chain family cap guards walls) = some (compiled chain head) := by
  have originalReads := (run_iff host recognizer (.compose family cap guards walls) .synth head.reading).mpr head.accepts
  rw [written, Chain.compiles]
  simp only [NativeTerms.compile, originalReads, NativeTerms.termReading, Option.bind_some, Option.map_some,
    compiled, MixedKanFull.original]

/-- The reduct is the actual selected original whole wall, cut along
the composite signed route, then retagged to the *literal nested*
formation. The retag has the chosen Cartesian comparison. -/
def wallReduct (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) : NativeCutProof ctx.target :=
  chain.retag (MixedKanFull.original ctx head) (MixedKanFull.wallReduct ctx head index full).proof

theorem wallReduct_reads (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
    (compiled chain head).inferredMember = (wallReduct chain head index full).inferredMember := by
  let body := MixedKanFull.original ctx head
  have equal := InferredMember.mk.inj (MixedKanFull.compiledCut_reads ctx head index full)
  have member : body.member.pull ctx.geometry.map = (MixedKanFull.wallReduct ctx head index full).member :=
    eq_of_heq equal.2.1
  have retagged := (chain.restore_member body).symm.trans
    (congrArg (convert (chain.restoreFrame body).identityIso) member)
  exact congrArg (fun value => InferredMember.mk _ value (chain.applyNative body).proof.formation) retagged

theorem fuses (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    ReductionPath (Compatible literalNativeUnitalCutPackedRoots.align) (compiled chain head) (MixedKanFull.compiledCut ctx head) :=
  chain.fuses (MixedKanFull.original ctx head)

theorem fuses_then_wall (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
    ReductionPath (fun first next => Compatible literalNativeUnitalCutPackedRoots.align first next ∨ MixedKanFull.Root first next)
      (compiled chain head) (MixedKanFull.wallReduct ctx head index full) :=
  ((fuses chain head).lift id (fun step => ReductionPath.single (.inl step))).trans
    (.single (.inr (.compiled ctx head index full)))

def pushed (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    NativeCutProof ctx.target :=
  NativeCutProof.ofReading (compiled chain head).normalReading

theorem reaches_pushed (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    ReductionPath NativeCutProof.Step (compiled chain head) (pushed chain head) :=
  (compiled chain head).reaches_normalReading

private theorem exact_steps {c : Presheaf.{0}} {n : Nat} {target : Telescope c n}
    {first next : NativeCutProof target} (path : ReductionPath NativeCutProof.Step first next) :
    first.inferredMember = next.inferredMember := by
  induction path with
  | refl => rfl
  | more move tail agrees =>
    exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl move)).trans agrees

theorem pushed_reads (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
    (pushed chain head).inferredMember = (wallReduct chain head index full).inferredMember :=
  (exact_steps (reaches_pushed chain head)).symm.trans (wallReduct_reads chain head index full)

private theorem pushed_tree (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    (pushed chain head).proof.tree = (compiled chain head).proof.tree := by
  let checked := compiled chain head
  change (ofReading checked.normalReading).proof.tree = checked.proof.tree
  rw [NativeCutProof.ofReading_normalReading checked]
  change checked.proof.normalizeCuts.allowCuts.tree = checked.proof.tree
  rw [← checked.proof.normalizeCuts.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate,
    NativeJudgement.normalizeCuts_tree]

private theorem wallReduct_decreases (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
    sizeOf (wallReduct chain head index full).proof.tree < sizeOf (compiled chain head).proof.tree := by
  let selected := MixedKanFull.Root.compiled ctx head index full
  have shorter := (MixedKanFull.roots.compatible selected selected.reads).decreases_tree MixedKanFull.decreasesTree
  change sizeOf (MixedKanFull.wallReduct ctx head index full).proof.tree <
    sizeOf (chain.applyNative (MixedKanFull.original ctx head)).proof.tree
  rw [chain.tree]
  exact shorter

end Wall

/-- Contract a newly full row of an actual chain of compiled cuts,
retaining the whole literal nested inferred formation. -/
inductive Root : {c : Presheaf.{0}} → {n : Nat} → {target : Telescope c n} →
    NativeCutProof target → NativeCutProof target → Prop
  | contract {ctx : SubstitutionContext} (chain : Chain ctx) {host : Host} {recognizer : Recognizer} {width : Nat}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
      {cap : Source .synth ctx.n ctx.source.dimensionCount}
      {guards : Fin width → Dimension ctx.source.dimensionCount}
      {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
      (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
      Root (compiled chain head) (wallReduct chain head index full)
  | pushed {ctx : SubstitutionContext} (chain : Chain ctx) {host : Host} {recognizer : Recognizer} {width : Nat}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
      {cap : Source .synth ctx.n ctx.source.dimensionCount}
      {guards : Fin width → Dimension ctx.source.dimensionCount}
      {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
      (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
      Root (NestedKanFull.pushed chain head) (wallReduct chain head index full)

theorem Root.reads {c : Presheaf.{0}} {n : Nat} {target : Telescope c n} {first next : NativeCutProof target}
    (move : Root first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | contract chain head index full => exact wallReduct_reads chain head index full
  | pushed chain head index full => exact pushed_reads chain head index full

def roots : NativeCutProof.PackedRoots := ⟨Root⟩

theorem decreasesTree : roots.align.DecreasesTree := by
  apply roots.align_decreasesTree
  intro c n target left right rule
  change Root left right at rule
  cases rule with
  | contract chain head index full => exact wallReduct_decreases chain head index full
  | pushed chain head index full =>
    rw [pushed_tree]
    exact wallReduct_decreases chain head index full

theorem Root.replays {c : Presheaf.{0}} {n : Nat} {target : Telescope c n} {first next : NativeCutProof target}
    (move : Root first next) : NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital move.reads)

theorem Root.kan_tree {c : Presheaf.{0}} {n : Nat} {target : Telescope c n} {first next : NativeCutProof target}
    (move : Root first next) :
    ∃ premises, first.proof.tree = .node .kan premises := by
  cases move with
  | contract chain head index full =>
    rw [compiled, chain.tree]
    exact ⟨_, rfl⟩
  | pushed chain head index full =>
    rw [pushed_tree, compiled, chain.tree]
    exact ⟨_, rfl⟩

def mixedKanHead {c : Presheaf.{0}} {n : Nat} {target : Telescope c n}
    (proof : NativeCutProof target) : Bool :=
  match proof.proof.tree with
  | .node .kan _ => true
  | _ => false

theorem Root.mixedKanHead {c : Presheaf.{0}} {n : Nat} {target : Telescope c n} {first next : NativeCutProof target}
    (move : Root first next) : mixedKanHead first = true := by
  obtain ⟨_, shape⟩ := move.kan_tree
  change (match first.proof.tree with | .node .kan _ => true | _ => false) = true
  rw [shape]

section Parser

/-- A certified actual source shape with all of its successive cuts.
The terminal raw node retains the original checked Kan premises. -/
inductive Parsed (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1
  | kan {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {family : Source (.russell .formation) n (scope.dimensionCount + 1)}
      {cap : Source .synth n scope.dimensionCount} {guards : Fin width → Dimension scope.dimensionCount}
      {walls : Fin width → Source .synth n (scope.dimensionCount + 1)}
      (head : KanHead host recognizer decls family cap guards walls) :
      Parsed host recognizer (Written.raw (.compose family cap guards walls) : Written scope decls .synth)
  | cut (ctx : SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
      {written : Written ctx.source ctx.sourceDecls goal} (prior : Parsed host recognizer written) :
      Parsed host recognizer (.cut ctx written)

private noncomputable def parseRaw (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} :
    {mode : Judgement} → (goal : Goal c mode) → (source : Source mode n scope.dimensionCount) →
      Option (Parsed host recognizer (Written.raw source : Written scope decls goal))
  | _, .synth, .compose family cap guards walls =>
    (KanHead.check host recognizer decls family cap guards walls).map Parsed.kan
  | _, _, _ => none

/-- Decode the actual Unified written source, through any number of
literal mixed cuts, using only the original Kan head checker at the
raw root. -/
noncomputable def parse (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) →
      Option (Parsed host recognizer written)
  | _, _, _, _, _, goal, .raw source => parseRaw host recognizer goal source
  | _, _, _, _, _, _, .original _ => none
  | _, _, _, _, _, _, @Written.cut _ ctx _ body => (parse host recognizer body).map (Parsed.cut ctx)
termination_by structural _ _ _ _ _ _ written => written

theorem Parsed.accepted {host : Host} {recognizer : Recognizer} {c : Presheaf.{0}} {n : Nat}
    {scope : Telescope c n} {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode}
    {written : Written scope decls goal} (parsed : Parsed host recognizer written) :
    ∃ output, Written.Checks host recognizer written output := by
  induction parsed with
  | kan head => exact ⟨_, .raw head.accepts⟩
  | cut ctx prior ih =>
    obtain ⟨entry, checked⟩ := ih
    exact ⟨_, .cut checked⟩

theorem parse_of_chain {ctx : SubstitutionContext} (chain : Chain ctx) {host : Host} {recognizer : Recognizer}
    {width : Nat} {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    (parse host recognizer (written chain family cap guards walls)).isSome = true := by
  induction chain with
  | single ctx =>
    simp only [written, Chain.applyWritten, parse, parseRaw, KanHead.check_complete head, Option.map_some]
    rfl
  | @append priorCtx prior new k target targetDecls nextWritten geometry ih =>
    obtain ⟨found, reads⟩ := Option.isSome_iff_exists.mp (ih head)
    let next := priorCtx.next target targetDecls geometry
    exact Option.isSome_iff_exists.mpr
      ⟨Parsed.cut next found, congrArg (Option.map (Parsed.cut next)) reads⟩

end Parser

section Decision

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer} {width : Nat}
  {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
  {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → Dimension ctx.source.dimensionCount}
  {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}

noncomputable def check (host : Host) (recognizer : Recognizer) (_chain : Chain ctx)
    (family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1))
    (cap : Source .synth ctx.n ctx.source.dimensionCount) (guards : Fin width → Dimension ctx.source.dimensionCount)
    (walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)) (basis : GuardBasis ctx.target) :
    Option (MixedKanFull.Packet host recognizer ctx family cap guards walls) :=
  MixedKanFull.check host recognizer ctx family cap guards walls basis

def selectedReduct (chain : Chain ctx) (packet : MixedKanFull.Packet host recognizer ctx family cap guards walls) :
    Option {next // Root (compiled chain packet.checked) next} :=
  match packet.decision with
  | .full index full => some ⟨_, .contract chain packet.checked index full⟩
  | .none _ => none

def selectedPushedReduct (chain : Chain ctx) (packet : MixedKanFull.Packet host recognizer ctx family cap guards walls) :
    Option {next // Root (pushed chain packet.checked) next} :=
  match packet.decision with
  | .full index full => some ⟨_, .pushed chain packet.checked index full⟩
  | .none _ => none

theorem selectedReduct_iff (chain : Chain ctx) (packet : MixedKanFull.Packet host recognizer ctx family cap guards walls) :
    (selectedReduct chain packet).isSome = true ↔ ∃ index, FullWall (MixedKanFull.movedGuard ctx (guards index)) := by
  unfold selectedReduct
  split
  · rename_i index full chosen
    exact ⟨fun _ => ⟨index, full⟩, fun _ => rfl⟩
  · rename_i absent chosen
    exact ⟨fun impossible => by contradiction, fun ⟨index, full⟩ => (absent index full).elim⟩

end Decision

namespace SuccessiveFullness

open ExtendedHeadDecision (generatedGuard)

private def empty : Telescope PresheafNat.terminal 0 := .empty PresheafNat.terminal
private def middle := empty.dimension
private def first : SubstitutionContext := SubstitutionContext.singleDimension (VariableDeclarations.default middle) .top
private def inner := LexicalSubstitution.Geometry.singleDimension empty .top

def joined : SubstitutionContext := first.thenDo empty (VariableDeclarations.default empty) inner

def chain : Chain joined := .append (.single first) empty (VariableDeclarations.default empty) inner

def expression : Dimension joined.source.dimensionCount := .meet (.literal ⟨0, by decide⟩ true) (.literal ⟨1, by decide⟩ true)

private def baseGuard := GuardQuotient.sameContext FiniteGenerators.terminal.interval.interval
  (generatedGuard joined.source expression)

private def intermediateGuard := GuardQuotient.sameContext FiniteGenerators.terminal.interval
  (MixedKanFull.movedGuard first expression)

private def finalBasis : GuardBasis joined.target := .finite FiniteGenerators.terminal

theorem not_full_initially : ¬ FullWall (generatedGuard joined.source expression) := by
  intro full
  have founded := baseGuard.test_exact.mpr full
  have tested : baseGuard.test = false := rfl
  rw [tested] at founded
  contradiction

theorem not_full_after_first : ¬ FullWall (MixedKanFull.movedGuard first expression) := by
  intro full
  have founded := intermediateGuard.test_exact.mpr full
  have tested : intermediateGuard.test = false := rfl
  rw [tested] at founded
  contradiction

theorem full_after_both : FullWall (MixedKanFull.movedGuard joined expression) :=
  ((finalBasis.quotient (expression.subst joined.written.dimension)).test_exact).mp rfl

def selectedAfterBoth : Bool :=
  match MixedKanFull.decide joined (fun _ : Fin 1 => expression) finalBasis with
  | .full _ _ => true
  | .none _ => false

theorem selects_after_both : selectedAfterBoth = true := rfl

end SuccessiveFullness

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NestedKanFull
