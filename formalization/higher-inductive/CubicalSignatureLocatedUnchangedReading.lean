import CubicalSignatureLocatedMethodReader
import CubicalSignatureOutputClosureMethods

namespace NatCubical.Glue.Sections.SignatureLocatedMethodReader

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureComputationScopes (State)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureAppendedComputationGuards (variables)
open SignatureSymbolicClosures (Closure Bindings Normalized normalize)
open SignatureLexicalTypeClosure (Value)
open SignatureIntrinsicBoundaries (SelectedOutputCoherence CoreOutputCoherence)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open BoundSides (CubeSub)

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

set_option hygiene false in
local notation "OldStack" => List (Option (Closure (Before) (Variables)))

set_option hygiene false in
local notation "Heads" => SignatureLexicalBoundaryLowering.HeadNames.numeric (Before) printing.oldRoot printing.token

set_option hygiene false in
local notation "Structural" => SignatureNestedInheritedOperands.structural printing (Variables)

variable {node : SignatureCompleteTerms.Raw Registry} (position : Position Method node)
  (entries : Stack) (closure : Closure (Joined) (Variables))

/-- A successful unchanged reading retains the old stack and exact
    normalization chosen by the original reader at the written node. -/
structure UnchangedReading where
  old : OldStack
  stackExact : SignatureClosureWidening.stack Fresh old = entries
  normalized : Normalized (Before) (Variables) Registry Heads Structural old node
  normalizedAt : normalize (Before) (Variables) Registry Heads Structural old node = some normalized
  closureExact : SignatureClosureWidening.closure Fresh normalized.value = closure

abbrev UnchangedReading.derives (reading : UnchangedReading current printing initial locations requests profiles
    parent spelling entries closure (node := node)) :=
  reading.normalized.derives

theorem unchanged_exact
    (found : unchanged current printing initial locations requests profiles parent spelling position entries = some closure) :
    Nonempty (UnchangedReading current printing initial locations requests profiles parent spelling entries closure (node := node)) := by
  unfold unchanged unchangedNode at found
  split at found
  · rename_i ready
    let old := Classical.choose ready
    have stackExact := (Classical.choose_spec ready).1
    have hasReading := (Classical.choose_spec ready).2
    let stored := (normalize (Before) (Variables) Registry Heads Structural old node).get hasReading
    have replay : normalize (Before) (Variables) Registry Heads Structural old node = some stored :=
      (Option.some_get hasReading).symm
    exact ⟨⟨old, stackExact, stored, replay, Option.some.inj found⟩⟩
  · cases found

variable {current printing initial locations requests profiles parent spelling entries closure}

/-- Interpret the exact old derivation returned by reuse, with the original
lexical checker and existing rows. The structural extension has no cases. -/
theorem UnchangedReading.interprets_source
    (reading : UnchangedReading current printing initial locations requests profiles
      parent spelling entries closure (node := node))
    {Γ : Context.{u}}
    {valuation : ((Joined).signature.head (Allocated.appendedOp Expanded (Before) (Pair).beta)).inputs.scope.Env current.carrier}
    (oldOutput : SelectedOutputCoherence (Γ := Γ) full output external supplier)
    (clean : NoFiniteCall node)
    (reflexivity : ∀ {i d} (core proof : Synthesized Γ) (cube : (current.carrier.carrier i).At d),
      (environment.host Γ).operand core cube → SignatureSurface.Binding.reflectReflexivity core = some proof →
        (environment.host Γ).operand proof ((current.carrier.carrier i).restrict cube CubeSub.weaken))
    {lexical : List (Value Γ)} {result : Value Γ}
    (bindings : Bindings (Before) (Variables) environment external Γ valuation reading.old lexical)
    (checked : SignatureCompleteTerms.elaborateWithOutput Registry environment external full supplier
      (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output Γ lexical node = some result) :
    Closure.Interprets (Before) (Variables) environment external Γ valuation reading.normalized.value result := by
  let laws : CoreOutputCoherence (Γ := Γ) full output external supplier valuation Structural :=
    ⟨oldOutput, reflexivity, fun impossible _ _ => False.elim impossible⟩
  exact reading.derives.interpretsWithOutputNoFinite laws clean bindings checked

end

end NatCubical.Glue.Sections.SignatureLocatedMethodReader
