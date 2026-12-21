import CubicalNativeWrittenKanRegistrations
import CubicalNativeWrittenNatRegistration
import CubicalNativeContextualNatReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.MovedRegistrationTransport

open BoundSides (Dimension)
open CutBoundary (FullWall)
open ExtendedHeadDecision (KanHead)
open Lexical (SubstitutionContext)
open NativeCutProof (ofReading Step)
open NativeCutProof.NatNormalization
open NestedKanFull (Chain)
open ResidualReceiptCatalogue (ScopedProof)
open ScopedKanSelection (Head Hit)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

variable {c new : Presheaf.{0}} {n k : Nat} {scope : Telescope c n} {target : Telescope new k}
  {change : Map new c}

/-- The literal outer cut with its checked code normalizes to the
    native structural specialization. -/
theorem normal_underSubstitution (first : NativeCutProof scope) (target : Telescope new k)
    (code : MixedSubstitution.Code new scope change) :
    ofReading (first.underSubstitution target code).normalReading = first.structuralSpecialization target change := by
  rw [NativeCutProof.ofReading_normalReading]
  rfl

/-- Earlier structural cut elimination has no effect on the exact
    native proof obtained by specializing the next cut. -/
theorem specialize_normalized (first : NativeCutProof scope) (target : Telescope new k) (change : Map new c) :
    (ofReading first.normalReading).structuralSpecialization target change =
      first.structuralSpecialization target change := by
  rw [NativeCutProof.ofReading_normalReading]
  change pack ((first.proof.normalizeCuts.allowCuts.normalizeCuts.eliminateAlong target change).allowCuts) =
    pack ((first.proof.normalizeCuts.eliminateAlong target change).allowCuts)
  rw [NativeJudgement.normalizeCuts_allowCuts]

theorem same_normalReading {first next : NativeCutProof scope} (trace : ReductionPath Step first next) :
    first.normalReading = next.normalReading := by
  induction trace with
  | refl => rfl
  | more step _ tail => exact step.preserves_normalReading.trans tail

/-- Compare actual partial structural executions, not just fully
    normalized operands. No equality of their starting proof trees is
    assumed. -/
theorem specialize_after_steps {first next : NativeCutProof scope} (trace : ReductionPath Step first next)
    (target : Telescope new k) (change : Map new c) :
    next.structuralSpecialization target change = first.structuralSpecialization target change :=
  (specialize_normalized next target change).symm.trans
    ((congrArg (fun reading => (ofReading reading).structuralSpecialization target change)
      (same_normalReading trace).symm).trans (specialize_normalized first target change))

section Kan

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer} {width : Nat}
  {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
  {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → Dimension ctx.source.dimensionCount}
  {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
  (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
  (target : Telescope new k) (decls : VariableDeclarations target)
  {written : LexicalSubstitution ctx.m ctx.target.dimensionCount k target.dimensionCount}
  (geometry : LexicalSubstitution.Geometry ctx.target target written)

/-- Transfer the original head proof through the next literal cut,
    allowing any structural cut steps already performed on the prefix. -/
theorem kan_append_after_steps {residual : NativeCutProof ctx.target}
    (spent : ReductionPath Step (NestedKanFull.compiled chain head) residual) :
    residual.structuralSpecialization target geometry.map =
      NestedKanFull.pushed (.append chain target decls geometry) head := by
  rw [specialize_after_steps spent]
  change (NestedKanFull.compiled chain head).structuralSpecialization target geometry.map =
    ofReading ((NestedKanFull.compiled chain head).underSubstitution target geometry.code).normalReading
  exact (normal_underSubstitution (NestedKanFull.compiled chain head) target geometry.code).symm

theorem kan_append (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (target : Telescope new k) (decls : VariableDeclarations target)
    {written : LexicalSubstitution ctx.m ctx.target.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry ctx.target target written) :
    (NestedKanFull.pushed chain head).structuralSpecialization target geometry.map =
      NestedKanFull.pushed (.append chain target decls geometry) head :=
  kan_append_after_steps chain head target decls geometry (NestedKanFull.reaches_pushed chain head)

/-- Reattach the original checked wall table to the actual later
    structurally specialized residual. -/
def kanHeadAfterSteps {residual : NativeCutProof ctx.target}
    (spent : ReductionPath Step (NestedKanFull.compiled chain head) residual) :
    Head (ScopedProof.ofProof (residual.structuralSpecialization target geometry.map)) :=
  (kan_append_after_steps chain head target decls geometry spent).symm ▸
    (.pushed (.append chain target decls geometry) head)

/-- Run the original selected wall at the new native residual. The
    scope and stored guard table come from the literal appended cut. -/
def selectKanAfterSteps {residual : NativeCutProof ctx.target}
    (spent : ReductionPath Step (NestedKanFull.compiled chain head) residual)
    (basis : FiniteGenerators new) :
    Option (Hit (ScopedProof.ofProof (residual.structuralSpecialization target geometry.map))) :=
  (kanHeadAfterSteps chain head target decls geometry spent).selectMixed basis

private theorem mixedFull_retag {target : Telescope new k} {first next : NativeCutProof target}
    (same : first = next) (known : Head (ScopedProof.ofProof first)) :
    ((same ▸ known : Head (ScopedProof.ofProof next))).MixedFull ↔ known.MixedFull := by
  cases same
  rfl

theorem selectKanAfterSteps_iff {residual : NativeCutProof ctx.target}
    (spent : ReductionPath Step (NestedKanFull.compiled chain head) residual) (basis : FiniteGenerators new) :
    (selectKanAfterSteps chain head target decls geometry spent basis).isSome = true ↔
      ∃ row, FullWall (MixedKanFull.movedGuard (ctx.thenDo target decls geometry) (guards row)) := by
  have availability := Head.selectMixed_iff (kanHeadAfterSteps chain head target decls geometry spent) basis
  exact availability.trans (mixedFull_retag (kan_append_after_steps chain head target decls geometry spent).symm
    (.pushed (.append chain target decls geometry) head))

/-- Lift the exact selected reply to the native proof just before its
    outer checked cut is discharged. The structural part preserves the
    actual inferred formation, and the final step comes from the
    original rule at its selected row. -/
theorem kanTraceAfterCut {residual : NativeCutProof ctx.target}
    (hit : Hit (ScopedProof.ofProof (residual.structuralSpecialization target geometry.map))) :
    ReductionPath Integrated.Exact (residual.underSubstitution target geometry.code) hit.target :=
  ((residual.structuralSpecialization_reaches target geometry.code).lift id
    (fun step => .single (.inl (.inl (.inl step))))).trans (.single hit.exact)

/-- A new full wall can become available at the next target even
    when none of the original rows was full at the preceding scope.
    The resulting directed trace starts at the actual later cut of a
    possibly partially reduced residual. -/
theorem kan_late {residual : NativeCutProof ctx.target}
    (spent : ReductionPath Step (NestedKanFull.compiled chain head) residual)
    (earlierBasis : FiniteGenerators ctx.new) (laterBasis : FiniteGenerators new)
    (pending : ∀ row, ¬ FullWall (MixedKanFull.movedGuard ctx (guards row)))
    (active : ∃ row, FullWall (MixedKanFull.movedGuard (ctx.thenDo target decls geometry) (guards row))) :
    (Head.pushed chain head).selectMixed earlierBasis = none ∧
      ∃ hit, selectKanAfterSteps chain head target decls geometry spent laterBasis = some hit ∧
        ReductionPath Integrated.Exact (residual.underSubstitution target geometry.code) hit.target := by
  constructor
  · apply (Head.selectMixed_none_iff _ _).mpr
    rintro ⟨row, full⟩
    exact pending row full
  · obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp
      ((selectKanAfterSteps_iff chain head target decls geometry spent laterBasis).mpr active)
    exact ⟨result, found, kanTraceAfterCut target geometry result⟩

end Kan

/-- Specialize a registered head itself, including raw registrations.
    The new head is indexed by the actual native specialization and
    continues to carry its original wall-table provenance. -/
def nextHead {site : ScopedProof} (previous : Head site) (target : Telescope new k)
    (decls : VariableDeclarations target)
    {written : LexicalSubstitution site.count site.scope.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry site.scope target written) :
    Head (ScopedProof.ofProof (site.proof.structuralSpecialization target geometry.map)) := by
  cases previous with
  | @raw old count width source sourceDecls host recognizer family cap guards walls checked =>
    let ctx : SubstitutionContext := ⟨source, target, written, geometry, sourceDecls, decls⟩
    let known : Head (ScopedProof.ofProof (NestedKanFull.pushed (.single ctx) checked)) :=
      .pushed (.single ctx) checked
    have same : NestedKanFull.pushed (.single ctx) checked =
        (ofReading checked.reading).structuralSpecialization target geometry.map :=
      normal_underSubstitution (ofReading checked.reading) target geometry.code
    exact same ▸ known
  | pushed chain checked =>
    exact kanHeadAfterSteps chain checked target decls geometry (NestedKanFull.reaches_pushed chain checked)

section Nat

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
  (plan : NatCutHeads.RecursorCut host recognizer ctx)
  (target : Telescope new k) (decls : VariableDeclarations target)
  {written : LexicalSubstitution ctx.m ctx.target.dimensionCount k target.dimensionCount}
  (geometry : LexicalSubstitution.Geometry ctx.target target written)

theorem nat_append_after_steps {residual : NativeCutProof ctx.target}
    (spent : ReductionPath Step plan.compiled residual) :
    residual.structuralSpecialization target geometry.map =
      ContextualNatReplay.pushed (WrittenNatRegistration.append plan target decls geometry) := by
  rw [specialize_after_steps spent]
  change plan.compiled.structuralSpecialization target geometry.map =
    ofReading ((WrittenNatRegistration.append plan target decls geometry).compiled.normalReading)
  rw [WrittenNatRegistration.append_compiled]
  exact (normal_underSubstitution plan.compiled target geometry.code).symm

/-- The same final-scope Nat choice applies when the machine has
    already performed any structural steps on its earlier compiled
    source. The result uses the original selected method root. -/
def selectedNatAfterSteps {residual : NativeCutProof ctx.target} (spent : ReductionPath Step plan.compiled residual)
    (choice : WrittenNatRegistration.Active (WrittenNatRegistration.append plan target decls geometry)) :
    {next : NativeCutProof target // ContextualNatReplay.Exact
      (residual.structuralSpecialization target geometry.map) next} := by
  refine ⟨choice.ranked.val, ?_⟩
  rw [nat_append_after_steps plan target decls geometry spent]
  let move := ContextualNatReplay.Root.afterCut (WrittenNatRegistration.append plan target decls geometry) choice.ranked.property
  exact (ContextualNatReplay.roots.compatible move move.reads).weakenRoots Or.inr

def selectNatAfterSteps {residual : NativeCutProof ctx.target} (spent : ReductionPath Step plan.compiled residual)
    (basis : FiniteGenerators new) :
    Option {next : NativeCutProof target // ContextualNatReplay.Exact
      (residual.structuralSpecialization target geometry.map) next} :=
  (WrittenNatRegistration.choose (WrittenNatRegistration.append plan target decls geometry) basis).map
    (selectedNatAfterSteps plan target decls geometry spent)

theorem selectNatAfterSteps_iff {residual : NativeCutProof ctx.target} (spent : ReductionPath Step plan.compiled residual)
    (basis : FiniteGenerators new) :
    (selectNatAfterSteps plan target decls geometry spent basis).isSome = true ↔
      UniformNatHead.ConstructorCase (WrittenNatRegistration.append plan target decls geometry).moved := by
  rw [selectNatAfterSteps, Option.isSome_map]
  exact WrittenNatRegistration.choose_iff (WrittenNatRegistration.append plan target decls geometry) basis

theorem selectedNatAfterSteps_replays {residual : NativeCutProof ctx.target} (spent : ReductionPath Step plan.compiled residual)
    (choice : WrittenNatRegistration.Active (WrittenNatRegistration.append plan target decls geometry)) :
    NativeCutProof.SymmetricConversion Integrated.Exact
      (residual.structuralSpecialization target geometry.map)
      (selectedNatAfterSteps plan target decls geometry spent choice).val :=
  ContextualNatReplay.exact_replays (selectedNatAfterSteps plan target decls geometry spent choice).property

end Nat

section TwoDimensions

open NestedKanFull.SuccessiveFullness (expression not_full_after_first full_after_both)

private def baseScope : Telescope PresheafNat.terminal 0 :=
  .empty PresheafNat.terminal

private def firstDimension : SubstitutionContext :=
  SubstitutionContext.singleDimension (VariableDeclarations.default baseScope.dimension) .top

private def outerDimension := LexicalSubstitution.Geometry.singleDimension baseScope .top

/-- On the genuine checked single-wall Kan head with guard the meet
    of two dimensions, the first upper cut leaves the row unavailable.
    At the second upper cut, any earlier structural execution refines
    to the selected exact native wall reduction. -/
theorem successive_dimension_cuts {host : Host} {recognizer : Recognizer}
    {family : Source (.russell .formation) firstDimension.n (firstDimension.source.dimensionCount + 1)}
    {cap : Source .synth firstDimension.n firstDimension.source.dimensionCount}
    {walls : Fin 1 → Source .synth firstDimension.n (firstDimension.source.dimensionCount + 1)}
    (head : KanHead host recognizer firstDimension.sourceDecls family cap (fun _ => expression) walls)
    {residual : NativeCutProof firstDimension.target}
    (spent : ReductionPath Step (NestedKanFull.compiled (.single firstDimension) head) residual) :
    (Head.pushed (.single firstDimension) head).selectMixed FiniteGenerators.terminal.interval = none ∧
      ∃ hit, selectKanAfterSteps (.single firstDimension) head baseScope (VariableDeclarations.default baseScope)
          outerDimension spent FiniteGenerators.terminal = some hit ∧
        ReductionPath Integrated.Exact (residual.underSubstitution baseScope outerDimension.code) hit.target :=
  kan_late (.single firstDimension) head baseScope (VariableDeclarations.default baseScope)
    outerDimension spent FiniteGenerators.terminal.interval FiniteGenerators.terminal
    (fun _ => not_full_after_first) ⟨0, full_after_both⟩

end TwoDimensions

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.MovedRegistrationTransport
