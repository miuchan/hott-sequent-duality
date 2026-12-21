import CubicalSignatureLocatedClosureDispatch
import CubicalSignatureOutputComputationAppend

namespace NatCubical.Glue.Sections.SignatureLocatedCallFreeReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open InfinitaryOperands (Slot)
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureLocatedClosureDispatch (CallReference LocatedCall taggedReference taggedCallReader taggedReference_code)
open SignatureLocatedClosureDispatch.LocatedCall (NativeCut)
open SignatureOutputComputationAppend (Runtime Installed)
open SignatureLexicalTypeClosure (Value)
open SignatureNestedInfinitary (Resolved)
open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureIdentityCompiler (Context)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  {X : Diagram.{m,m,m} J} (old : earlier.Rows X)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers

variable {registry : HeadResolution.Registry (Before).interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} earlier.written.domains old}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget old (earlier.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable {runtime : Runtime environment external full supplier Adapter output sites X}
  {additions : Additions (J := J) earlier.table (Allocated.table (Token := Token) sites)}
  (installed : Installed runtime additions)

set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) sites

set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) sites (Before)

set_option hygiene false in
local notation "Free" => installed.freeRows old

set_option hygiene false in
local notation "Carrier" => installed.step.next.compiled.Free (installed.seed old)

set_option hygiene false in
local notation "Unit" => installed.unit old

set_option hygiene false in
local notation "Prior" => SignatureAppendedComputationSemantics.priorOnFree installed.step old installed.batch

set_option hygiene false in
local notation "OldTag" => Table.oldTyped earlier.table (Allocated.table (Token := Token) sites) sorts (Before) (Fresh)

/-- The old row is retained as its actual row in the left-tagged reduct
    of the canonical appended free model. -/
def inheritedRow {op : earlier.signature.Operation} (chosen : old.Row op) : (Free).Row (OldTag op) :=
  (Prior).row chosen

theorem inherited_input {op : earlier.signature.Operation} (chosen : old.Row op) (slot : Slot op) :
    (Free).input (inheritedRow old installed chosen) slot =
      ((Unit).component _).apply (old.input chosen slot) :=
  (Prior).input chosen slot

theorem inherited_output {op : earlier.signature.Operation} (chosen : old.Row op) :
    (Free).output (inheritedRow old installed chosen) =
      ((Unit).component _).apply (old.output chosen) :=
  (Prior).output chosen

variable {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
  (valuation : scope.Env (Carrier))

section GeneratedOperands

variable (site : Index) (point : runtime.Parameter site)

set_option hygiene false in
local notation "Generated" => installed.batch.operation site

set_option hygiene false in
local notation "Reference" => installed.placement.reference site

set_option hygiene false in
local notation "GeneratedHead" => (Joined).signature.head (Generated)

variable (arguments : SignatureNestedBasedMethod.Operands (names := names) (Joined) (Reference))

def generatedSymbolic : Symbolic (Joined) names (GeneratedHead).sort (GeneratedHead).cube :=
  SignatureNestedBasedMethod.callAt (Joined) (Reference) arguments

/-- A generated residual uses the row installed at its assigned
    operation, exact source input tuple and complete computed cube. -/
theorem generated_operand_evaluates
    (observes : ∀ slot, DemandTerm.Eval (Free) valuation ((arguments slot).code.lower C)
      (((Unit).component _).apply (installed.batch.inputs site point slot))) :
    DemandTerm.Eval (Free) valuation ((generatedSymbolic old installed site arguments).code.lower C)
      (((Unit).component _).apply (installed.batch.value site point)) := by
  have actual := installed.generated_exact old site point
  have computed := DemandTerm.Eval.call (records := Free) (env := valuation) (op := Generated)
    (fun slot => (arguments slot).code.lower C) (installed.generatedRow old site point)
      (fun slot => (actual.1 slot).symm ▸ observes slot)
  exact actual.2 ▸ computed

end GeneratedOperands

private theorem carry_grade {first next : J.Obj × Nat} (grade : first = next)
    (term : Symbolic (Joined) names first.1 first.2) (value : (X.carrier first.1).At first.2)
    (evaluated : DemandTerm.Eval (Free) valuation (term.code.lower C) (((Unit).component first.1).apply value)) :
    DemandTerm.Eval (Free) valuation
      ((cast (congrArg (fun grading : J.Obj × Nat => Symbolic (Joined) names grading.1 grading.2) grade) term).code.lower C)
        (((Unit).component next.1).apply (cast (congrArg (fun grading : J.Obj × Nat => (X.carrier grading.1).At grading.2) grade) value)) := by
  cases grade
  exact evaluated

/-- A generated operand is tied to one installed site and valuation.
    The only alignment is between its full assigned cube and the native
    argument slot it is used to supply. -/
structure GeneratedOperand {i : J.Obj} {d : Nat} (term : Symbolic (Joined) names i d) (expected : (X.carrier i).At d) where
  site : Index
  point : runtime.Parameter site
  grade : (((Joined).signature.head (installed.batch.operation site)).sort,
    ((Joined).signature.head (installed.batch.operation site)).cube) = (i, d)
  arguments : SignatureNestedBasedMethod.Operands (names := names) (Joined) (installed.placement.reference site)
  exactTerm : term = cast (congrArg (fun grading : J.Obj × Nat => Symbolic (Joined) names grading.1 grading.2) grade)
    (generatedSymbolic old installed site arguments)
  inputs : ∀ slot, DemandTerm.Eval (Free) valuation ((arguments slot).code.lower C)
    (((Unit).component _).apply (installed.batch.inputs site point slot))
  matchesInput : cast (congrArg (fun grading : J.Obj × Nat => (X.carrier grading.1).At grading.2) grade)
    (installed.batch.value site point) = expected

theorem GeneratedOperand.evaluates {i : J.Obj} {d : Nat} {term : Symbolic (Joined) names i d} {expected : (X.carrier i).At d}
    (actual : GeneratedOperand old installed valuation term expected) :
    DemandTerm.Eval (Free) valuation (term.code.lower C) (((Unit).component i).apply expected) := by
  have computed := generated_operand_evaluates old installed valuation actual.site actual.point actual.arguments actual.inputs
  have transported := carry_grade old installed valuation actual.grade _ _ computed
  rw [actual.matchesInput] at transported
  exact actual.exactTerm.symm ▸ transported

section OldCall

variable (heads : HeadNames (Before) registry) {head : Nat} {labels : List Nat}
  (selected : Resolved registry head labels)
  (children : CallReference.Operands (joined := Joined) (names := names) (selected := selected))

/-- Evaluate the tagged old call at the actual retained row while its
    symbolic children can contain fresh generated operations. -/
theorem tagged_call_evaluates (chosen : old.Row selected.val)
    (observes : ∀ slot, DemandTerm.Eval (Free) valuation ((children slot).code.lower C)
      (((Unit).component _).apply (old.input chosen slot))) :
    DemandTerm.Eval (Free) valuation (((taggedReference (Before) (Fresh) heads selected).symbolic children).code.lower C)
      (((Unit).component _).apply (old.output chosen)) := by
  rw [taggedReference_code]
  have computed := DemandTerm.Eval.call (records := Free) (env := valuation) (op := OldTag selected.val)
    (fun slot => (children slot).code.lower C) (inheritedRow old installed chosen)
      (fun slot => (inherited_input old installed chosen slot).symm ▸ observes slot)
  exact (inherited_output old installed chosen) ▸ computed

end OldCall

section NativeCall

variable (heads : HeadNames (Before) registry) {head : Nat} {labels : List Nat}
  {root : SignatureCompleteTerms.Raw registry}
  {written : ∀ branch : Resolved registry head labels, Slot branch.val → SignatureCompleteTerms.Raw registry}
  {position : Position root (.call head labels written)}
  (call : LocatedCall (taggedCallReader (Before) (Fresh) heads) position)
  {Γ : Context.{u}} (lexical : SignatureCompleteSignature.Locals Γ) {value : Value Γ}
  (cut : NativeCut (external := external) (full := full) (supplier := supplier) call output lexical value)
  (children : CallReference.Operands (joined := Joined) (names := names) (selected := call.selected))

/-- The original native certificate chooses the old row used by
    symbolic evaluation in the actual appended free model. -/
theorem native_call_replays
    (observes : ∀ slot, DemandTerm.Eval (Free) valuation ((children slot).code.lower C)
      (((Unit).component _).apply (cut.certificate.inputs slot))) :
    DemandTerm.Eval (Free) valuation ((call.reference.symbolic children).code.lower C)
      (((Unit).component _).apply (old.output (cut.certificate.row full).val)) := by
  have exactReference : call.reference = taggedReference (Before) (Fresh) heads call.selected :=
    (Option.some.inj call.read).symm
  rw [exactReference]
  exact tagged_call_evaluates old installed valuation heads call.selected children (cut.certificate.row full).val
    (fun slot => ((cut.certificate.row full).property slot).symm ▸ observes slot)

/-- A family can mix existing symbolic observations with generated
    residual operands. Both feed the same original chosen certificate. -/
theorem native_call_replays_with_generated
    (observes : ∀ slot, DemandTerm.Eval (Free) valuation ((children slot).code.lower C)
        (((Unit).component _).apply (cut.certificate.inputs slot)) ∨
      Nonempty (GeneratedOperand old installed valuation (children slot) (cut.certificate.inputs slot))) :
    DemandTerm.Eval (Free) valuation ((call.reference.symbolic children).code.lower C)
      (((Unit).component _).apply (old.output (cut.certificate.row full).val)) :=
  native_call_replays old installed valuation heads call lexical cut children
    (fun slot => (observes slot).elim id (fun ⟨generated⟩ => generated.evaluates _ _ _))

/-- The canonical free inclusion supplies the row and its component
equalities for located call soundness. Only transport of lexical
observations is supplied by the two host interpretations. -/
def canonicalCallTransport {targetDomains : Signature.Domains (Joined).signature}
    (targetEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} targetDomains (Free))
    (observes : ∀ {i d} (core : SignatureSurface.Synthesized Γ) {cube : (X.carrier i).At d},
      (environment.host Γ).operand core cube →
      (targetEnvironment.host Γ).operand core (((Unit).component i).apply cube))
    (coherence : SignatureIntrinsicBoundaries.SelectedOutputCoherence (Γ := Γ) full output external supplier) :
    SignatureLocatedClosureDispatch.CallTransport call output lexical value cut targetEnvironment :=
  SignatureLocatedClosureDispatch.CallTransport.ofTaggedRows (Before) (Fresh) heads output targetEnvironment
    lexical call cut (Unit) (Prior) observes coherence

end NativeCall

end

end NatCubical.Glue.Sections.SignatureLocatedCallFreeReplay
