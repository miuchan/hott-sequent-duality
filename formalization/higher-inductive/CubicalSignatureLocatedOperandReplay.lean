import CubicalSignatureLocatedMethodReader
import CubicalSignatureLocatedLetFreeReplay

namespace NatCubical.Glue.Sections.SignatureLocatedMethodReader.CallAt

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureComputationScopes (State followWithOutput)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureAppendedComputationGuards (variables)
open SignatureIntrinsicBoundaries (Symbolic Realizes)
open SignatureGeneratedBasedMethods (inferredChildSlot inferredChildSlot_grade sourceIndex)
open SignatureSymbolicClosures (Closure Bindings)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open LedgerIteration

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Before" => current.stage.compiled.headers
set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (initial : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations

variable (requests : ∀ position (located : Reached position),
  Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (profiles : Profiles current initial locations requests)

set_option hygiene false in
local notation "Sites" => sites current initial locations requests profiles
set_option hygiene false in
local notation "Expanded" => withCompanions (Sites)
set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded (Before)
set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) Expanded

variable (parent : BetaSites (Sites))

set_option hygiene false in
local notation "Pair" => generatedPair (Sites) parent
set_option hygiene false in
local notation "Method" => (Pair).method

variable (spelling : NamesAtBeta (Token := Token) Expanded Pair)

set_option hygiene false in
local notation "Variables" => variables current.stage Expanded Pair spelling
set_option hygiene false in
local notation "Stack" => List (Option (Closure (Joined) (Variables)))

variable (entries : Stack) (child : Index)
  (occurrence : Occurrence Registry) (relative : Position Method occurrence.raw)
  (chosen : CallAt current printing initial locations requests profiles parent spelling entries child occurrence relative)

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "ChildScope" => (profiles child).1.val.1

include chosen in
/-- The child used by this actual symbolic call was checked in the
scope reached by following its relative path in the parent method. -/
theorem scope_exact :
    followWithOutput Registry environment external full supplier Adapter output (profiles parent.val).1.val.1 relative =
      some (ChildScope) :=
  SignatureLocatedBasedMethod.profile_scope_exact current initial locations requests profiles parent.val child
    occurrence (parent_source current printing initial locations requests profiles parent) relative chosen.routed.symm

include chosen in
theorem native_exact :
    SignatureCompleteTerms.elaborateWithOutput Registry environment external full supplier Adapter output
      (ChildScope).context (ChildScope).locals occurrence.raw = some (profiles child).1.val.2.lexicalValue :=
  SignatureLocatedBasedMethod.profile_native_exact current initial locations requests profiles parent.val child
    occurrence (parent_source current printing initial locations requests profiles parent) relative chosen.routed.symm

set_option hygiene false in
local notation "Ref" => Allocated.appended_reference (Token := Token) Expanded (Before) (.inl child)
set_option hygiene false in
local notation "Inputs" => ((Joined).signature.head (Ref).val).inputs.scope
set_option hygiene false in
local notation "ChildSlot" => inferredChildSlot current printing initial locations requests profiles child
set_option hygiene false in
local notation "Origin" => sourceIndex current printing initial locations requests profiles child
set_option hygiene false in
local notation "OriginalValue" slot:arg => ((profiles child).2.inputOrigin ((ChildSlot) slot)).value

section Observation

variable {targetDomains : Signature.Domains (Joined).signature}
  {Z : Diagram.{m,m,m} J}
  {targetRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) Z}
  (targetEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} targetDomains targetRows)
  (valuation : ((Joined).signature.head (Allocated.appendedOp Expanded (Before) (Pair).beta)).inputs.scope.Env Z)
  (bindings : SignatureSymbolicClosures.Bindings (Joined) (Variables) targetEnvironment external
    (ChildScope).context valuation entries (ChildScope).locals)
  (provides : (requests child (profiles child).1).ProvidesInputs)

include bindings provides in
/-- The slot read by the symbolic call denotes the native child value
at the same inferred origin in the reached scope. -/
theorem operand_realizes (slot : (Inputs).Variable) :
    Realizes (Joined) (Variables) targetEnvironment (ChildScope).context valuation
      (chosen.arguments slot).body (OriginalValue slot) := by
  obtain ⟨actual, read, known⟩ := SignatureSymbolicClosures.Bindings.visible_related bindings (Origin slot)
    ⟨_, _, (chosen.arguments slot).body⟩ (chosen.arguments slot).found
  obtain ⟨native, _, _⟩ := SignatureLocatedBasedMethod.operand_origin_exact
    current printing initial locations requests profiles child provides slot
  exact Option.some.inj (read.symm.trans native) ▸ known

/-- Transport the exact inferred cube to the identical joined slot grade. -/
def inputCube (slot : (Inputs).Variable) :
    (current.carrier.carrier ((Inputs).sort slot)).At ((Inputs).cube slot) :=
  cast (congrArg (fun grade : J.Obj × Nat => (current.carrier.carrier grade.1).At grade.2)
    (inferredChildSlot_grade current printing initial locations requests profiles child slot))
    ((profiles child).2.operandTuple provides ((ChildSlot) slot))

private theorem map_native_grade {first next : J.Obj × Nat} (same : first = next)
    (core : Synthesized (ChildScope).context)
    (cube : (current.carrier.carrier first.1).At first.2)
    (known : (environment.host (ChildScope).context).operand core cube) :
    (environment.host (ChildScope).context).operand core
      (cast (congrArg (fun grade : J.Obj × Nat => (current.carrier.carrier grade.1).At grade.2) same) cube) := by
  cases same
  exact known

variable (map : DiagramMap current.carrier Z)
  (observes : ∀ {i d} (core : Synthesized (ChildScope).context) {cube : (current.carrier.carrier i).At d},
    (environment.host (ChildScope).context).operand core cube →
      (targetEnvironment.host (ChildScope).context).operand core ((map.component i).apply cube))

include bindings observes in
/-- Along a host-compatible carrier map, the emitted operand reads
the actual child’s inferred input cube. -/
theorem operand_evaluates_along (slot : (Inputs).Variable) :
    DemandTerm.Eval targetRows valuation ((chosen.arguments slot).body.code.lower C)
      ((map.component ((Inputs).sort slot)).apply (inputCube current printing initial locations requests profiles child provides slot)) := by
  obtain ⟨cube, evaluated, core, erased, observed⟩ := operand_realizes current printing initial locations requests profiles
    parent spelling entries child occurrence relative chosen targetEnvironment valuation bindings provides slot
  obtain ⟨_, nativeErasure, nativeObserved⟩ := SignatureLocatedBasedMethod.operand_origin_exact
    current printing initial locations requests profiles child provides slot
  have sameCore := Option.some.inj (erased.symm.trans nativeErasure)
  cases sameCore
  have mapped := observes _ (map_native_grade current printing (environment := environment) initial locations requests profiles child
    (inferredChildSlot_grade current printing initial locations requests profiles child slot) _ _ nativeObserved)
  have found := ((targetEnvironment.host (ChildScope).context).read_exact _ _).mpr observed
  have exactMapped := ((targetEnvironment.host (ChildScope).context).read_exact _ _).mpr mapped
  exact Option.some.inj (found.symm.trans exactMapped) ▸ evaluated

end Observation

section Installed

variable (providesAll : ∀ index (located : Reached index), (requests index located).ProvidesInputs)

set_option hygiene false in
local notation "Runtime" => SignatureOutputGeneratedGuardDriver.expandedRuntime current initial locations requests profiles providesAll

variable {additions : Additions (J := J) current.stage.table (Allocated.table (Token := Token) Expanded)}
  (installed : SignatureOutputComputationAppend.Installed (Runtime) additions)

set_option hygiene false in
local notation "Free" => installed.freeRows current.rows
set_option hygiene false in
local notation "Carrier" => installed.step.next.compiled.Free (installed.seed current.rows)
set_option hygiene false in
local notation "Unit" => installed.unit current.rows

theorem installed_input_exact (slot : (Inputs).Variable) :
    installed.batch.inputs (.inl child) PUnit.unit slot =
      inputCube current printing initial locations requests profiles child (providesAll child (profiles child).1) slot := by
  have stored := SignatureLocatedLetFreeReplay.batch_input_exact current.rows installed (.inl child) PUnit.unit slot
  have native := cast_heq
    (congrArg (fun grade : J.Obj × Nat => (current.carrier.carrier grade.1).At grade.2)
      (inferredChildSlot_grade current printing initial locations requests profiles child slot))
    ((profiles child).2.operandTuple (providesAll child (profiles child).1) ((ChildSlot) slot))
  exact eq_of_heq (stored.trans native.symm)

variable {freeDomains : Signature.Domains (Joined).signature}
  (freeEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} freeDomains (Free))
  (valuation : ((Joined).signature.head (Allocated.appendedOp Expanded (Before) (Pair).beta)).inputs.scope.Env (Carrier))
  (bindings : Bindings (Joined) (Variables) freeEnvironment external (ChildScope).context valuation entries (ChildScope).locals)
  (observes : ∀ {i d} (core : Synthesized (ChildScope).context) {cube : (current.carrier.carrier i).At d},
    (environment.host (ChildScope).context).operand core cube →
      (freeEnvironment.host (ChildScope).context).operand core (((Unit).component i).apply cube))

set_option hygiene false in
local notation "ResultCube" => ((Unit).component ((Joined).signature.head (Ref).val).sort).apply
  (installed.batch.value (.inl child) PUnit.unit)

set_option maxHeartbeats 650000 in
include bindings observes in
/-- The actual installed row supplies the result of the compiled child
call after replaying the closure stack at each exact inferred input. -/
theorem evaluates_in_free :
    DemandTerm.Eval (Free) valuation
      ((chosen.symbolic current printing initial locations requests profiles parent spelling entries child occurrence relative).code.lower C)
      (ResultCube) := by
  apply SignatureLocatedCallFreeReplay.generated_operand_evaluates current.rows installed valuation (.inl child) PUnit.unit
    (fun slot => (chosen.arguments slot).body)
  intro slot
  rw [installed_input_exact current printing initial locations requests profiles child providesAll installed slot]
  exact operand_evaluates_along current printing initial locations requests profiles parent spelling entries child occurrence relative chosen
    freeEnvironment valuation bindings (providesAll child (profiles child).1) (Unit) observes slot

set_option maxHeartbeats 650000 in
include bindings observes in
/-- Once the selected child chart observes its assigned cube, the actual
guard call realizes the original native child reading in the free model. -/
theorem realizes_in_free
    (chart : SignatureLexicalBoundaryLowering.Denotes (Joined) freeEnvironment (profiles child).1.val.2.lexicalValue (ResultCube)) :
    Realizes (Joined) (Variables) freeEnvironment (ChildScope).context valuation
      (chosen.symbolic current printing initial locations requests profiles parent spelling entries child occurrence relative)
      (profiles child).1.val.2.lexicalValue := by
  exact ⟨ResultCube, evaluates_in_free current printing initial locations requests profiles parent spelling entries child occurrence relative chosen
    providesAll installed freeEnvironment valuation bindings observes, chart⟩

end Installed

end
end NatCubical.Glue.Sections.SignatureLocatedMethodReader.CallAt
