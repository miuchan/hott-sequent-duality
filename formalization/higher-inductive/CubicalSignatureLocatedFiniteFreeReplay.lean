import CubicalSignatureLocatedFiniteCall
import CubicalSignatureLocatedCallFreeReplay

namespace NatCubical.Glue.Sections.SignatureLocatedFiniteFreeReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open InfinitaryOperands (Slot)
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureLocatedClosureDispatch (CallReference LocatedFiniteCall FiniteNumberingReader taggedReference taggedCallReader)
open SignatureLocatedCallFreeReplay (GeneratedOperand tagged_call_evaluates)
open SignatureOutputComputationAppend (Runtime Installed)
open SignatureLexicalTypeClosure (Value)
open SignatureNestedInfinitary (Resolved)
open SignatureLexicalBoundaryLowering (Denotes HeadNames)
open SignatureIntrinsicBoundaries (FiniteOutputCoherence)
open SignatureIdentityCompiler (Context)
open SignatureComputationScopes (State followWithOutput)
open SignatureCompleteSignature (Locals)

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

variable {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
  (valuation : scope.Env (Carrier)) (heads : HeadNames (Before) registry)
  {head : Nat} {labels : List Nat} {count : Nat} {root : SignatureCompleteTerms.Raw registry}
  {written : Fin count → SignatureCompleteTerms.Raw registry}
  {numbers : FiniteNumberingReader registry}
  {position : Position root (.finiteCall head labels count written)}
  (call : LocatedFiniteCall (taggedCallReader (Before) (Fresh) heads) numbers position)
  {Γ : Context.{u}} (lexical : Locals Γ)
  (children : CallReference.Operands (joined := Joined) (names := names) (selected := call.selected))

set_option hygiene false in
local notation "Native" =>
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output Γ lexical

private theorem denotes_unique {value : Value Γ} {i : J.Obj} {d : Nat} {a b : (X.carrier i).At d}
    (first : Denotes (Before) environment value a) (next : Denotes (Before) environment value b) : a = b := by
  obtain ⟨core, firstErase, firstAt⟩ := first
  obtain ⟨other, nextErase, nextAt⟩ := next
  cases Option.some.inj (firstErase.symm.trans nextErase)
  exact Option.some.inj ((((environment.host Γ).read_exact _ _).mpr firstAt).symm.trans
    (((environment.host Γ).read_exact _ _).mpr nextAt))

/-- The operand has its native result at the original numbered index.
    Its free evaluation may come from an installed generated computation. -/
structure OperandRead (slot : Slot call.selected.val) where
  value : Value Γ
  native : Native (written (call.operandIndex slot)) = some value
  cube : (X.carrier (((Before).signature.head call.selected.val).inputs.scope.sort slot)).At
    (((Before).signature.head call.selected.val).inputs.scope.cube slot)
  denotes : Denotes (Before) environment value cube
  free : DemandTerm.Eval (Free) valuation ((children slot).code.lower C) (((Unit).component _).apply cube) ∨
    Nonempty (GeneratedOperand old installed valuation (children slot) cube)

variable (operands : ∀ slot, OperandRead old installed valuation heads call lexical children slot)
  {initial : State.{u} Value} {result : Value Γ}

set_option hygiene false in
local notation "Follow" => followWithOutput registry environment external full supplier Adapter output initial

/-- The finite callback and its observations at this one actual
    numbering. The other numberings have no role in replay. -/
structure NativeObservation where
  checked : Native (.finiteCall head labels count written) = some result
  reached : Follow position = some ⟨Γ, lexical⟩
  row : old.Row call.selected.val
  arguments : ∀ slot, Follow (call.operandPosition slot) = some ⟨Γ, lexical⟩ ∧
    ∃ value, Native (written (call.operandIndex slot)) = some value ∧ Denotes (Before) environment value (old.input row slot)
  resultDenotes : Denotes (Before) environment result (old.output row)

set_option hygiene false in
local notation "Observation" => NativeObservation (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) (initial := initial) (result := result) old heads call lexical

include operands in
/-- The local observations at the written finite slots identify the
    inputs of the coherent row. Replay uses that very row in the free model. -/
theorem observed_finite_call_replays_with_generated (observed : Observation) :
    DemandTerm.Eval (Free) valuation ((call.reference.symbolic children).code.lower C)
      (((Unit).component _).apply (old.output observed.row)) := by
  have exactReference : call.reference = taggedReference (Before) (Fresh) heads call.selected :=
    (Option.some.inj call.read).symm
  rw [exactReference]
  apply tagged_call_evaluates old installed valuation heads call.selected children observed.row
  intro slot
  let actual := operands slot
  obtain ⟨_, value, read, inputAt⟩ := observed.arguments slot
  have sameValue := Option.some.inj (actual.native.symm.trans read)
  have sameCube := denotes_unique old (sameValue ▸ actual.denotes) inputAt
  have evaluated := actual.free.elim id (fun ⟨generated⟩ => generated.evaluates _ _ _)
  exact sameCube ▸ evaluated

include operands in
/-- Global finite callback coherence supplies the local observation
    package for the already chosen numbering. -/
theorem native_finite_call_replays_with_generated
    (coherence : FiniteOutputCoherence (Γ := Γ) full output external supplier)
    (reached : Follow position = some ⟨Γ, lexical⟩)
    (checked : Native (.finiteCall head labels count written) = some result) :
    ∃ chosen : old.Row call.selected.val,
      (∀ slot, Follow (call.operandPosition slot) = some ⟨Γ, lexical⟩ ∧
        ∃ value, Native (written (call.operandIndex slot)) = some value ∧ Denotes (Before) environment value (old.input chosen slot)) ∧
      Denotes (Before) environment result (old.output chosen) ∧
      DemandTerm.Eval (Free) valuation ((call.reference.symbolic children).code.lower C)
        (((Unit).component _).apply (old.output chosen)) := by
  obtain ⟨chosen, arguments, outputAt⟩ := LocatedFiniteCall.native_observed output call coherence reached checked
  exact ⟨chosen, arguments, outputAt,
    observed_finite_call_replays_with_generated old installed valuation heads call lexical children operands
      ⟨checked, reached, chosen, arguments, outputAt⟩⟩

end

end NatCubical.Glue.Sections.SignatureLocatedFiniteFreeReplay
