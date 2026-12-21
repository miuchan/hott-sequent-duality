import CubicalSignatureLocatedFrameReindex

namespace NatCubical.Glue.Sections.SignatureInheritedOperandReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)
open SignatureCompleteTerms (Raw)
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureLocatedFrameReindex (Frame)
open SignatureOutputInheritedMethodReader (Printing OriginalCall originalCall)
open SignatureIntrinsicBoundaries (Checked Local)
open SignatureNestedInheritedOperands (CheckedOperands readOperands wholeCall structural)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : Printing earlier)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Registry" => printing.registry earlier
set_option hygiene false in
local notation "Heads" => SignatureLexicalBoundaryLowering.HeadNames.numeric (Before) printing.oldRoot printing.token

/-- The original symbolic local table uses the native parent's
    retained variables with the earlier checked header. -/
abbrev Locals (frame : Frame earlier Registry) :=
  List (Option (Local (Before) frame.names))

/-- The static ordinary check used by structural inherited methods. -/
abbrev staticCompile (frame : Frame earlier Registry) (locals : Locals printing frame) :=
  SignatureIntrinsicBoundaries.compile (Before) frame.names Registry (Heads) (structural printing frame.names)
    locals frame.root frame.sort frame.degree

variable {firstFrame nextFrame : Frame earlier Registry} (frameEq : firstFrame = nextFrame)
  (firstLocals : Locals printing firstFrame) (nextLocals : Locals printing nextFrame)
  (localsEq : HEq firstLocals nextLocals)

include frameEq localsEq in
/-- The actual ordinary option check agrees, including rejection,
    once its typed caller and symbolic locals have been identified. -/
theorem compile_reindex :
    HEq (staticCompile printing firstFrame firstLocals) (staticCompile printing nextFrame nextLocals) := by
  cases frameEq
  cases eq_of_heq localsEq
  rfl

include frameEq localsEq in
theorem compile_body_reindex :
    HEq ((staticCompile printing firstFrame firstLocals).map Checked.body)
      ((staticCompile printing nextFrame nextLocals).map Checked.body) := by
  cases frameEq
  cases eq_of_heq localsEq
  rfl

section Inherited

variable {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {domains : Signature.Domains (Before).signature}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {old next : State.{u} Value} {head : Nat} {labels : List Nat}
  (operands : ∀ branch : Resolved Registry head labels, Slot branch.val → Raw Registry)

set_option hygiene false in
local notation "OldCall" initial:arg =>
  OriginalCall (environment := environment) (external := external) (full := full) (supplier := supplier)
    (output := output) (state := initial) printing operands

variable (original : OldCall old) (shifted : OldCall next)

/-- Each actual independently checked call has the same earlier
    resolved operation, at the unchanged head and complete tape. -/
theorem selected_eq : original.selected = shifted.selected :=
  Option.some.inj (original.resolved.symm.trans shifted.resolved)

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

theorem originalCall_selected_eq {point motive : Raw Registry} {oldResult : Value old.context} {nextResult : Value next.context}
    (oldBeta : SignatureBasedJReplay.CheckedBetaWithOutput Registry environment external full supplier Adapter output
      old.locals point motive (.call head labels operands) oldResult)
    (nextBeta : SignatureBasedJReplay.CheckedBetaWithOutput Registry environment external full supplier Adapter output
      next.locals point motive (.call head labels operands) nextResult) :
    (originalCall printing operands oldBeta).selected = (originalCall printing operands nextBeta).selected :=
  selected_eq printing operands (originalCall printing operands oldBeta) (originalCall printing operands nextBeta)

set_option hygiene false in
local notation "OriginalRead" => readOperands printing firstFrame.names operands original firstLocals
set_option hygiene false in
local notation "ShiftedRead" => readOperands printing nextFrame.names operands shifted nextLocals

include frameEq localsEq in
/-- Traverse all the actual selected typed slots in each old call.
    Their static checks and the collected option agree after frame
    transport. Each call keeps its own native certificate. -/
theorem readOperands_reindex : HEq (OriginalRead) (ShiftedRead) := by
  cases frameEq
  cases eq_of_heq localsEq
  have selected := selected_eq printing operands original shifted
  rcases original with ⟨first, resolved, certificate, supplied⟩
  rcases shifted with ⟨next, nextResolved, nextCertificate, nextSupplied⟩
  dsimp only at selected
  cases selected
  rfl

variable (firstTuple : CheckedOperands printing firstFrame.names operands original firstLocals)
  (nextTuple : CheckedOperands printing nextFrame.names operands shifted nextLocals)
  (tupleEq : HEq firstTuple nextTuple)

set_option hygiene false in
local notation "OriginalBody" => wholeCall printing firstFrame.names operands original firstLocals firstTuple
set_option hygiene false in
local notation "ShiftedBody" => wholeCall printing nextFrame.names operands shifted nextLocals nextTuple

include frameEq localsEq tupleEq in
/-- Exact checked operand bodies assemble into the same old call. -/
theorem wholeCall_reindex : HEq (OriginalBody) (ShiftedBody) := by
  cases frameEq
  cases eq_of_heq localsEq
  have selected := selected_eq printing operands original shifted
  rcases original with ⟨first, resolved, certificate, supplied⟩
  rcases shifted with ⟨next, nextResolved, nextCertificate, nextSupplied⟩
  dsimp only at selected
  cases selected
  cases eq_of_heq tupleEq
  rfl

include frameEq localsEq tupleEq in
theorem wholeCall_term_reindex : (OriginalBody).term = (ShiftedBody).term := by
  cases frameEq
  cases eq_of_heq localsEq
  have selected := selected_eq printing operands original shifted
  rcases original with ⟨first, resolved, certificate, supplied⟩
  rcases shifted with ⟨next, nextResolved, nextCertificate, nextSupplied⟩
  dsimp only at selected
  cases selected
  exact congrArg (fun tuple => (wholeCall printing firstFrame.names operands
    ⟨first, resolved, certificate, supplied⟩ firstLocals tuple).term) (eq_of_heq tupleEq)

include frameEq localsEq in
theorem readOperands_replays (found : (OriginalRead) = some firstTuple) :
    ∃ target : CheckedOperands printing nextFrame.names operands shifted nextLocals,
      (ShiftedRead) = some target ∧ HEq firstTuple target ∧
        HEq (OriginalBody) (wholeCall printing nextFrame.names operands shifted nextLocals target) ∧
        (OriginalBody).term = (wholeCall printing nextFrame.names operands shifted nextLocals target).term := by
  cases frameEq
  cases eq_of_heq localsEq
  have selected := selected_eq printing operands original shifted
  rcases original with ⟨first, resolved, certificate, supplied⟩
  rcases shifted with ⟨next, nextResolved, nextCertificate, nextSupplied⟩
  dsimp only at selected
  cases selected
  exact ⟨firstTuple, found, HEq.rfl, HEq.rfl, rfl⟩

end Inherited

end

end NatCubical.Glue.Sections.SignatureInheritedOperandReindex
