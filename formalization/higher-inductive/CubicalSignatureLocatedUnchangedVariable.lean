import CubicalSignatureLocatedUnchangedReading

namespace NatCubical.Glue.Sections.SignatureLocatedUnchangedVariable

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureIntrinsicBoundaries (Local Symbolic Realizes)
open SignatureLexicalTypeClosure (Value)
open SignatureSymbolicClosures (Closure Bindings)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  {New Label : Type m} {new : Table SortLabel VarLabel Token New Label}
  (fresh : Table.Checked sorts new)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers

set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table new sorts (Before) fresh

variable {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
  {registry : HeadResolution.Registry (Before).interleaved}
  {heads : SignatureLexicalBoundaryLowering.HeadNames (Before) registry}
  {rules : SignatureIntrinsicBoundaries.Extension (Before) names registry}
  {domains : Signature.Domains (Joined).signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {Γ : Context.{u}} {valuation : scope.Env Y}
  {prior : List (Option (Closure (Before) names))} {entries : List (Option (Closure (Joined) names))}
  {lexical : List (Value Γ)} {index : Nat} {result : Value Γ}

private theorem carried_binding (same : SignatureClosureWidening.stack fresh prior = entries)
    (binding : Bindings (Joined) names environment external Γ valuation entries lexical)
    (native : lexical[index]? = some result)
    {captured : Closure (Before) names} (old : prior[index]? = some (some captured)) :
    Closure.Interprets (Joined) names environment external Γ valuation
      (SignatureClosureWidening.closure fresh captured) result := by
  have found := SignatureClosureWidening.stack_contains fresh prior old
  obtain ⟨actual, atIndex, agrees⟩ := binding index _ (same ▸ found)
  exact Option.some.inj (atIndex.symm.trans native) ▸ agrees

/-- A successful old normalization of a variable reads the same lexical
slot in the joined model. Any ordinary old readback uses the code of
that slot after widening. -/
theorem from_dispatch (same : SignatureClosureWidening.stack fresh prior = entries)
    (binding : Bindings (Joined) names environment external Γ valuation entries lexical)
    (native : lexical[index]? = some result)
    {closed : Closure (Before) names}
    (derived : SignatureSymbolicClosures.Dispatches (Before) names registry heads rules prior (.localVar index) closed) :
    Closure.Interprets (Joined) names environment external Γ valuation
      (SignatureClosureWidening.closure fresh closed) result := by
  cases derived with
  | localVar found => exact carried_binding fresh same binding native found
  | ordinary parsed =>
    cases parsed with
    | localVar found =>
      simp only [SignatureSymbolicClosures.visible, List.getElem?_map] at found
      obtain ⟨entry, oldFound, evaluated⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨captured, oldCapture, oldReadback⟩ := Option.bind_eq_some_iff.mp evaluated
      have old := carried_binding fresh same binding native (oldCapture ▸ oldFound)
      obtain ⟨widened, foundWidened, sameCode⟩ := SignatureClosureWidening.readback_code fresh oldReadback
      obtain ⟨actual, observed, nativeRead⟩ := Closure.readback_sound old foundWidened
      have transferred := congrArg (fun code => DemandTerm.Eval rows valuation (Signature.Code.lower C code) actual) sameCode
      exact ⟨actual, transferred.mp observed, nativeRead⟩
    | extension allowed _ => exact False.elim allowed

end

end NatCubical.Glue.Sections.SignatureLocatedUnchangedVariable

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
open SignatureSymbolicClosures (Closure Bindings)
open SignatureLexicalTypeClosure (Value)
open SignatureIdentityCompiler (Context)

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

variable {targetDomains : Signature.Domains (Joined).signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) Y}
  (target : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} targetDomains rows)
  {Γ : Context.{u}}
  {valuation : ((Joined).signature.head (Allocated.appendedOp Expanded (Before) (Pair).beta)).inputs.scope.Env Y}
  {index : Nat} (position : Position Method (.localVar index)) {entries : Stack}
  {closure : Closure (Joined) (Variables)} {lexical : List (Value Γ)} {result : Value Γ}

/-- An unchanged variable read is determined by the active joined
bindings and the actual native local lookup at the same index. -/
theorem unchanged_variable_interprets
    (found : unchanged current printing initial locations requests profiles parent spelling position entries = some closure)
    (binding : Bindings (Joined) (Variables) target external Γ valuation entries lexical)
    (checked : SignatureCompleteTerms.elaborateWithOutput Registry environment external full supplier
      (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output Γ lexical
      (.localVar index) = some result) :
    Closure.Interprets (Joined) (Variables) target external Γ valuation closure result := by
  obtain ⟨reading⟩ := unchanged_exact current printing initial locations requests profiles parent spelling position entries closure found
  have resultAt : lexical[index]? = some result := checked
  have replay := SignatureLocatedUnchangedVariable.from_dispatch Fresh reading.stackExact binding resultAt reading.derives
  exact reading.closureExact ▸ replay

/-- A retained old slot supplies an actual successful variable reading. -/
theorem unchanged_variable_available {prior : List (Option (Closure (Before) (Variables)))}
    {captured : Closure (Before) (Variables)}
    (same : SignatureClosureWidening.stack Fresh prior = entries)
    (old : prior[index]? = some (some captured)) :
    (unchanged current printing initial locations requests profiles parent spelling position entries).isSome := by
  classical
  let heads := SignatureLexicalBoundaryLowering.HeadNames.numeric (Before) printing.oldRoot printing.token
  let rules := SignatureNestedInheritedOperands.structural printing (Variables)
  have normalizes := (SignatureSymbolicClosures.normalize_iff (Before) (Variables) Registry heads rules
    prior (.localVar index)).mpr ⟨⟨captured, .localVar old⟩⟩
  have ready : ∃ previous : List (Option (Closure (Before) (Variables))),
      SignatureClosureWidening.stack Fresh previous = entries ∧
        (SignatureSymbolicClosures.normalize (Before) (Variables) Registry heads rules previous (.localVar index)).isSome :=
    ⟨prior, same, normalizes⟩
  unfold unchanged unchangedNode
  rw [dite_eq_left ready]
  rfl

end

end NatCubical.Glue.Sections.SignatureLocatedMethodReader
