import CubicalSignatureLocatedOperandReplay
import CubicalSignatureLocatedUnchangedVariable
import CubicalSignatureClosureWideningSoundness

namespace NatCubical.Glue.Sections.SignatureLocatedCanonicalSoundness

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
open SignatureIntrinsicBoundaries (Local Realizes)
open SignatureLocatedMethodReader (CallAt LocatedCall UnchangedReading readCall resolve unchanged unchanged_exact calls)
open SignatureLocatedClosureDispatch (Soundness FiniteNumberingReader LocatedFiniteCall)
open SignatureClosureWideningSoundness (ClosureRequirements closure_interprets)
open SignatureLexicalBoundaryLowering (Denotes HeadNames)
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)
open BoundSides (CubeSub)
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

variable {freeDomains : Signature.Domains (Joined).signature}
  (freeEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} freeDomains (Free))
  (valuation : ((Joined).signature.head (Allocated.appendedOp Expanded (Before) (Pair).beta)).inputs.scope.Env (Carrier))

set_option hygiene false in
local notation "ChildHead" child:arg => (Joined).signature.head
  (Allocated.appended_reference (Token := Token) Expanded (Before) (.inl child)).val

/-- Observation only of the selected child's stored full cube is needed.
The hypothesis does not interpret any emitted guard expression. -/
def SelectedCharts : Prop :=
  ∀ (occurrence : Occurrence Registry) (relative : Position Method occurrence.raw) (entries : Stack)
    (packet : LocatedCall current printing initial locations requests profiles parent spelling occurrence relative entries),
    readCall current printing initial locations requests profiles parent spelling occurrence relative entries = some packet →
      SignatureLexicalBoundaryLowering.Denotes (Joined) freeEnvironment (profiles packet.1).1.val.2.lexicalValue
        (((Unit).component (ChildHead packet.1).sort).apply (installed.batch.value (.inl packet.1) PUnit.unit))

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option maxHeartbeats 750000 in
/-- Every successful located residual reads the native value from
its actual position. The installed row supplies its evaluation and
closure bindings supply the exact transported inputs. -/
theorem resolve_realizes_in_free
    (charts : SelectedCharts current printing initial locations requests profiles parent spelling providesAll installed freeEnvironment)
    (occurrence : Occurrence Registry) (relative : Position Method occurrence.raw)
    (entries : Stack) (active : State.{u} Value) {result : Value active.context} {settled : Local (Joined) (Variables)}
    (resolved : resolve current printing initial locations requests profiles parent spelling occurrence relative entries = some settled)
    (reached : followWithOutput Registry environment external full supplier Adapter output
      (profiles parent.val).1.val.1 relative = some active)
    (bindings : Bindings (Joined) (Variables) freeEnvironment external active.context valuation entries active.locals)
    (observes : ∀ {i d} (core : Synthesized active.context) {cube : (current.carrier.carrier i).At d},
      (environment.host active.context).operand core cube →
        (freeEnvironment.host active.context).operand core (((Unit).component i).apply cube))
    (checked : SignatureCompleteTerms.elaborateWithOutput Registry environment external full supplier Adapter output
      active.context active.locals occurrence.raw = some result) :
    Realizes (Joined) (Variables) freeEnvironment active.context valuation settled.2.2 result := by
  obtain ⟨⟨child, chosen⟩, found, sameLocal⟩ := Option.map_eq_some_iff.mp resolved
  subst settled
  have childAt := CallAt.scope_exact current printing initial locations requests profiles parent spelling entries child occurrence relative chosen
  have exactly := Option.some.inj (childAt.symm.trans reached)
  subst active
  have valueAt := CallAt.native_exact current printing initial locations requests profiles parent spelling entries child occurrence relative chosen
  have sameValue := Option.some.inj (valueAt.symm.trans checked)
  subst result
  exact CallAt.realizes_in_free current printing initial locations requests profiles parent spelling entries child occurrence relative
    chosen providesAll installed freeEnvironment valuation bindings observes (charts occurrence relative entries ⟨child, chosen⟩ found)

section WholeMethod

set_option hygiene false in
local notation "Initial" => (profiles parent.val).1.val.1
set_option hygiene false in
local notation "Ctx" => (Initial).context
set_option hygiene false in
local notation "Native" => SignatureCompleteTerms.elaborateWithOutput Registry environment external full supplier Adapter output Ctx
set_option hygiene false in
local notation "Follow" => followWithOutput Registry environment external full supplier Adapter output (Initial)
set_option hygiene false in
local notation "Related" => Bindings (Joined) (Variables) freeEnvironment external Ctx valuation
set_option hygiene false in
local notation "Base" => unchanged current printing initial locations requests profiles parent spelling
set_option hygiene false in
local notation "Resolve" => resolve current printing initial locations requests profiles parent spelling
set_option hygiene false in
local notation "Calls" => calls current printing initial locations requests profiles
set_option hygiene false in
local notation "Heads" => HeadNames.numeric (Before) printing.oldRoot printing.token

variable (finite : FiniteNumberingReader Registry)
  (original : List (Option (Closure (Before) (Variables))))
  (supported : SignatureLocatedMethodReader.Supported current printing initial locations requests profiles parent spelling original finite)

/-- The native finite reader is checked at the numbering selected at
its reached position. -/
def FiniteReads : Prop :=
  ∀ {head labels count} {written : Fin count → SignatureCompleteTerms.Raw Registry}
    {position : Position Method (.finiteCall head labels count written)}
    (call : LocatedFiniteCall (Calls) finite position)
    {lexical : List (Value Ctx)} {result : Value Ctx},
    Follow position = some ⟨Ctx, lexical⟩ →
    Native lexical (.finiteCall head labels count written) = some result →
    ∃ row : current.rows.Row call.selected.val,
      (∀ slot, ∃ value, Native lexical (written (call.operandIndex slot)) = some value ∧
        Denotes (Before) environment value (current.rows.input row slot)) ∧
      Denotes (Before) environment result (current.rows.output row)

set_option maxHeartbeats 1000000 in
/-- A located method realizes its actual native result in the same
installed free model. The host supplies observation compatibility and
the native reads of unchanged and finite subtrees. Generated leaves
and the retained rows of infinitary calls are recovered from the installation. -/
theorem method_realizes_in_free
    (identity : freeEnvironment.localCompiler.identity = environment.localCompiler.identity)
    (charts : SelectedCharts current printing initial locations requests profiles parent spelling providesAll installed freeEnvironment)
    (observes : ∀ {i d} (core : Synthesized Ctx) {cube : (current.carrier.carrier i).At d},
      (environment.host Ctx).operand core cube →
      (freeEnvironment.host Ctx).operand core (((Unit).component i).apply cube))
    (reflexivity : ∀ {i d} (core proof : Synthesized Ctx) (cube : ((Carrier).carrier i).At d),
      (freeEnvironment.host Ctx).operand core cube → SignatureSurface.Binding.reflectReflexivity core = some proof →
      (freeEnvironment.host Ctx).operand proof (((Carrier).carrier i).restrict cube CubeSub.weaken))
    (unchangedRead : ∀ {node : SignatureCompleteTerms.Raw Registry} (position : Position Method node)
      {entries : Stack} {closure : Closure (Joined) (Variables)} {lexical : List (Value Ctx)} {result : Value Ctx},
      NoFiniteCall node → (Base) position entries = some closure → Follow position = some ⟨Ctx, lexical⟩ →
      Related entries lexical → Native lexical node = some result →
      Closure.Interprets (Joined) (Variables) freeEnvironment external Ctx valuation closure result)
    (oldOutput : SignatureIntrinsicBoundaries.SelectedOutputCoherence (Γ := Ctx) full output external supplier)
    (finiteRead : FiniteReads current printing initial locations requests profiles parent finite)
    {result : Value Ctx}
    (binding : Related (SignatureClosureWidening.stack Fresh original) (Initial).locals)
    (nativeRead : Native (Initial).locals Method = some result) :
    Realizes (Joined) (Variables) freeEnvironment Ctx valuation supported.body result := by
  let laws : Soundness (environment := freeEnvironment) (external := external) (full := full) (supplier := supplier)
      (Base) (Resolve) output (Initial) Ctx valuation (Calls) finite := {
    identity := identity
    unchanged := unchangedRead
    based := fun occurrence relative {entries} {settled} {lexical} {result} resolved reached bindings checked =>
      resolve_realizes_in_free current printing initial locations requests profiles parent spelling providesAll installed
        freeEnvironment valuation charts occurrence relative entries ⟨Ctx, lexical⟩ resolved reached bindings observes checked
    reflexivity := reflexivity
    call := by
      intro head labels written position call lexical result reached cut
      exact ⟨SignatureLocatedCallFreeReplay.canonicalCallTransport current.rows installed (Heads) call lexical cut
        freeEnvironment observes oldOutput⟩
    finiteCall := by
      intro head labels count written position call lexical result reached checked
      obtain ⟨row, inputs, read⟩ := finiteRead call reached checked
      rcases call with ⟨selected, found, reference, readRef, numbering, numbered⟩
      have same : reference = SignatureLocatedClosureDispatch.taggedReference (Before) (Fresh) (Heads) selected :=
        (Option.some.inj readRef).symm
      subst reference
      let carried := SignatureLocatedClosureDispatch.RowTransport.ofTaggedRows
        (Before) (Fresh) (Heads) freeEnvironment selected row (Unit)
        (SignatureAppendedComputationSemantics.priorOnFree installed.step current.rows installed.batch) observes
      refine ⟨row, fun slot => ?_, read, ⟨carried⟩⟩
      obtain ⟨value, foundValue, core, erased, observed⟩ := inputs slot
      exact ⟨value, core, foundValue, erased, observed⟩ }
  exact supported.realizes laws rfl binding nativeRead

set_option hygiene false in
local notation "SourceValuation" => ((Joined).signature.head
  (Allocated.appendedOp Expanded (Before) (Pair).beta)).inputs.scope.Env current.carrier

set_option hygiene false in
local notation "Reused" node:arg entries:arg closure:arg => UnchangedReading current printing initial locations
  requests profiles parent spelling entries closure (node := node)

/-- Supply the original captures only at a reused reading picked by the
compiler. Pending positive templates also require a source observation of
each admitted target argument at their positive grades. -/
structure ReusedSourceCharts (sourceValuation : SourceValuation) : Prop where
  captures : ∀ {node : SignatureCompleteTerms.Raw Registry} (position : Position Method node)
    {entries : Stack} {closure : Closure (Joined) (Variables)} {lexical : List (Value Ctx)},
    (∀ index, node ≠ .localVar index) →
    (Base) position entries = some closure → Follow position = some ⟨Ctx, lexical⟩ →
    (reading : Reused node entries closure) →
    Bindings (Before) (Variables) environment external Ctx sourceValuation reading.old lexical
  positives : ∀ {node : SignatureCompleteTerms.Raw Registry} (position : Position Method node)
    {entries : Stack} {closure : Closure (Joined) (Variables)},
    (∀ index, node ≠ .localVar index) →
    (Base) position entries = some closure → (reading : Reused node entries closure) →
    ClosureRequirements Fresh (Unit) environment freeEnvironment Ctx reading.normalized.value

set_option maxHeartbeats 850000 in
/-- Reused subtrees replay their actual old derivation. The free unit
carries the resulting evaluation through the original tagged rows. -/
theorem reused_realizes_in_free
    (sourceValuation : SourceValuation)
    (charts : ReusedSourceCharts current printing initial locations requests profiles parent spelling providesAll
      installed freeEnvironment sourceValuation)
    (observes : SignatureClosureWideningSoundness.Forwards Fresh (Unit) environment freeEnvironment Ctx)
    (oldOutput : SignatureIntrinsicBoundaries.SelectedOutputCoherence (Γ := Ctx) full output external supplier)
    (oldReflexivity : ∀ {i d} (core proof : Synthesized Ctx) (cube : (current.carrier.carrier i).At d),
      (environment.host Ctx).operand core cube → SignatureSurface.Binding.reflectReflexivity core = some proof →
        (environment.host Ctx).operand proof ((current.carrier.carrier i).restrict cube CubeSub.weaken))
    {node : SignatureCompleteTerms.Raw Registry} (position : Position Method node)
    {entries : Stack} {closure : Closure (Joined) (Variables)} {lexical : List (Value Ctx)} {result : Value Ctx}
    (clean : NoFiniteCall node) (found : (Base) position entries = some closure)
    (reached : Follow position = some ⟨Ctx, lexical⟩)
    (binding : Bindings (Joined) (Variables) freeEnvironment external Ctx (sourceValuation.map (Unit)) entries lexical)
    (checked : Native lexical node = some result) :
    Closure.Interprets (Joined) (Variables) freeEnvironment external Ctx (sourceValuation.map (Unit)) closure result := by
  by_cases localSlot : ∃ index, node = .localVar index
  · obtain ⟨index, rfl⟩ := localSlot
    exact SignatureLocatedMethodReader.unchanged_variable_interprets current printing initial locations requests profiles
      parent spelling freeEnvironment position found binding checked
  · have other (index : Nat) (same : node = .localVar index) : False := localSlot ⟨index, same⟩
    obtain ⟨reading⟩ := unchanged_exact current printing initial locations requests profiles parent spelling position entries closure found
    have oldMeaning := reading.interprets_source oldOutput clean oldReflexivity
      (charts.captures position other found reached reading) checked
    have moved := closure_interprets Fresh (Unit)
      (SignatureAppendedComputationSemantics.priorOnFree installed.step current.rows installed.batch)
      environment freeEnvironment Ctx external observes sourceValuation (charts.positives position other found reading) oldMeaning
    exact reading.closureExact ▸ moved

set_option maxHeartbeats 1000000 in
/-- Interpret a located method at the image of its original valuation.
Reused subtrees use their exact old derivations, and every reached
finite call uses its registered numbering. -/
theorem method_realizes_with_reuse
    (sourceValuation : SourceValuation)
    (identity : freeEnvironment.localCompiler.identity = environment.localCompiler.identity)
    (charts : SelectedCharts current printing initial locations requests profiles parent spelling providesAll installed freeEnvironment)
    (reused : ReusedSourceCharts current printing initial locations requests profiles parent spelling providesAll
      installed freeEnvironment sourceValuation)
    (observes : SignatureClosureWideningSoundness.Forwards Fresh (Unit) environment freeEnvironment Ctx)
    (oldReflexivity : ∀ {i d} (core proof : Synthesized Ctx) (cube : (current.carrier.carrier i).At d),
      (environment.host Ctx).operand core cube → SignatureSurface.Binding.reflectReflexivity core = some proof →
        (environment.host Ctx).operand proof ((current.carrier.carrier i).restrict cube CubeSub.weaken))
    (reflexivity : ∀ {i d} (core proof : Synthesized Ctx) (cube : ((Carrier).carrier i).At d),
      (freeEnvironment.host Ctx).operand core cube → SignatureSurface.Binding.reflectReflexivity core = some proof →
        (freeEnvironment.host Ctx).operand proof (((Carrier).carrier i).restrict cube CubeSub.weaken))
    (oldOutput : SignatureIntrinsicBoundaries.SelectedOutputCoherence (Γ := Ctx) full output external supplier)
    (finiteRead : FiniteReads current printing initial locations requests profiles parent finite)
    {result : Value Ctx}
    (binding : Bindings (Joined) (Variables) freeEnvironment external Ctx (sourceValuation.map (Unit))
      (SignatureClosureWidening.stack Fresh original) (Initial).locals)
    (nativeRead : Native (Initial).locals Method = some result) :
    Realizes (Joined) (Variables) freeEnvironment Ctx (sourceValuation.map (Unit)) supported.body result := by
  apply method_realizes_in_free current printing initial locations requests profiles parent spelling providesAll installed
    freeEnvironment (sourceValuation.map (Unit)) finite original supported identity charts observes reflexivity
    _ oldOutput finiteRead binding nativeRead
  intro node position entries closure lexical value clean found reached bindings checked
  exact reused_realizes_in_free current printing initial locations requests profiles parent spelling providesAll installed
    freeEnvironment sourceValuation reused observes oldOutput oldReflexivity position clean found reached bindings checked

end WholeMethod

end
end NatCubical.Glue.Sections.SignatureLocatedCanonicalSoundness
