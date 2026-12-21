import CubicalSignatureInheritedOperandReindex
import CubicalSignatureLocatedReaderReplay

namespace NatCubical.Glue.Sections.SignatureInheritedNestedReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureGeneratedComputations
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureInheritedOperandReindex (Locals selected_eq staticCompile)
open SignatureIntrinsicBoundaries (Symbolic compile)
open SignatureLexicalTypeClosure (Value)
open SignatureLocatedFrameReindex (Frame atBeta profileFrame profileFrame_eq)
open SignatureLocatedReaderReplay (RawReplay)
open SignatureMethodCaptureReindex (localTable_exact)
open SignatureMethodFamilyReplay (ReadReplay)
open SignatureNestedInheritedOperands (localTable structural widen wholeCall readOperands)
open SignatureNestedInfinitary (Resolved)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputGeneratedGuardDriver (nestedMethodReader)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing OriginalCall originalCall)
open SignatureSignedGuardReindex (betaAddress betaAddress_val)
open InfinitaryOperands (Slot)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : Printing earlier)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Registry" => printing.registry earlier
set_option hygiene false in
local notation "Caller" => Frame earlier (Registry)

abbrev TermAt (frame : Caller) := Independent.Term (J := J) (Table.append earlier.table frame.fresh.1.2)

/-- The structural fallback uses only the raw method, the checked old
header, and the actual retained variables of the original scope. -/
def structuralTerms (frame : Caller) (locals : Locals printing frame) : Option (TermAt printing frame) :=
  (staticCompile printing frame locals).map (fun checked => (widen frame.fresh.2 checked.body).term)

theorem structuralTerms_reindex {first next : Caller} (frame : first = next)
    {locals : Locals printing first} {newLocals : Locals printing next} (stack : HEq locals newLocals) :
    HEq (structuralTerms printing first locals) (structuralTerms printing next newLocals) := by
  cases frame
  cases eq_of_heq stack
  rfl

section Inherited

variable {Y : Diagram.{m,m,m} J} {domains : Signature.Domains (Before).signature}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value} {output : SignatureCompleteTerms.OutputReader environment Value}
  {firstState nextState : State.{u} Value} {head : Nat} {labels : List Nat}
  (operands : ∀ selected : Resolved Registry head labels, Slot selected.val → SignatureCompleteTerms.Raw Registry)

set_option hygiene false in
local notation "OldCall" initialState:arg => OriginalCall (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) (state := initialState) printing operands

/-- The old constructor check keeps its registered operation, exact
slot tape and the checked projected grade. -/
def inheritedTerms (frame : Caller) (locals : Locals printing frame) (original : OldCall firstState) :
    Option (TermAt printing frame) := by
  letI := sortEq
  let head := (Before).signature.head original.selected.val
  exact if (head.sort, head.cube) = (frame.sort, frame.degree) then
    (readOperands printing frame.names operands original locals).map (fun children =>
      (widen frame.fresh.2 (wholeCall printing frame.names operands original locals children)).term)
  else none

/-- Once the actual certification chooses the same old operation,
each intrinsic operand query and its raw widening are identical. -/
theorem inheritedTerms_reindex {first next : Caller} (frame : first = next)
    {locals : Locals printing first} {newLocals : Locals printing next} (stack : HEq locals newLocals)
    (original : OldCall firstState) (shifted : OldCall nextState) :
    HEq (inheritedTerms printing operands first locals original) (inheritedTerms printing operands next newLocals shifted) := by
  cases frame
  cases eq_of_heq stack
  have same := selected_eq printing operands original shifted
  rcases original with ⟨first, resolved, certificate, supplied⟩
  rcases shifted with ⟨next, nextResolved, nextCertificate, nextSupplied⟩
  dsimp only at same
  cases same
  rfl

end Inherited

section Checked

open SignatureBasedJReplay (CheckedBetaWithOutput)
open SignatureCompleteTerms (Raw)

variable {Y X : Diagram.{m,m,m} J} {domains : Signature.Domains (Before).signature}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value} {output : SignatureCompleteTerms.OutputReader environment Value}
  {state : State.{u} Value} {point motive method : Raw Registry} {value : Value state.context}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable (beta : CheckedBetaWithOutput Registry environment external full supplier Adapter output
    state.locals point motive method value)
  {request : Request sorts X VarLabel state (.computation beta)}
  (checked : request.Checked)
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts Registry)
  (position : BetaSites sites) (atSite : sites position.val = checked.site)

set_option hygiene false in
local notation "Pair" => generatedPair sites position

variable (spelling : NamesAtBeta (Token := Token) (withCompanions sites) (Pair))

set_option hygiene false in
local notation "Here" => atBeta earlier sites position spelling
set_option hygiene false in
local notation "Locals" => localTable printing checked sites position atSite spelling

/-- The projected structural reply comes from the actual intrinsic
compiler, including its original choice of typed witness. -/
theorem structural_read_terms :
    (SignatureStructuralInheritedMethod.readWithEvidence printing beta checked sites position atSite spelling).map
        (fun found => (SignatureStructuralInheritedMethod.symbolic printing beta checked sites position atSite
          spelling found.certificate).term) =
      structuralTerms printing (Here) (Locals) := by
  let emitted (body : SignatureStructuralInheritedMethod.Supported printing beta checked sites position atSite spelling) :=
    (SignatureStructuralInheritedMethod.symbolic printing beta checked sites position atSite spelling body).term
  have readBack := congrArg (Option.map emitted)
    (SignatureStructuralInheritedMethod.readWithEvidence_exact printing beta checked sites position atSite spelling)
  rw [Option.map_map] at readBack
  refine readBack.trans ?_
  let atRaw (raw : Raw Registry) :=
    (compile Before (Here).names Registry
      (SignatureLexicalBoundaryLowering.HeadNames.numeric Before printing.oldRoot printing.token)
      (structural printing (Here).names) (Locals) raw (Here).sort (Here).degree).map
        (fun body => (widen (Here).fresh.2 body.body).term)
  exact congrArg atRaw (SignatureStructuralInheritedMethod.actual_source printing beta checked sites position atSite).symm

private theorem cast_term {OldRoot OldLabel : Type m} {table : Table SortLabel VarLabel Token OldRoot OldLabel}
    {header : Table.Checked sorts table} {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
    {first next : J.Obj × Nat} (grade : first = next) (body : Symbolic header names first.1 first.2) :
    (cast (congrArg (fun grade : J.Obj × Nat => Symbolic header names grade.1 grade.2) grade) body).term = body.term := by
  cases grade
  rfl

section Call

open SignatureNestedInheritedMethodReader (readCall)

variable {head : Nat} {labels : List Nat}
  (operands : ∀ selected : Resolved Registry head labels, Slot selected.val → Raw Registry)
  (beta : CheckedBetaWithOutput Registry environment external full supplier Adapter output
    state.locals point motive (.call head labels operands) value)
  {request : Request sorts X VarLabel state (.computation beta)}
  (checked : request.Checked) (atSite : sites position.val = checked.site)

set_option hygiene false in
local notation "Original" => originalCall printing operands beta
set_option hygiene false in
local notation "OldHead" => (Before).signature.head (Original).selected.val
set_option hygiene false in
local notation "Children" =>
  readOperands printing (Here).names operands (Original) (Locals)

/-- The grade test is real. The cast at a successful test leaves the
raw term unchanged and the actual operand checker supplies every child. -/
theorem call_read_terms :
    (readCall printing sites position spelling operands beta checked atSite).map
      (fun found => (found.symbolic printing sites position spelling operands beta checked atSite).term) =
    inheritedTerms printing operands (Here) (Locals) (Original) := by
  letI := request.sortEq
  unfold readCall inheritedTerms
  dsimp only
  by_cases fits : ((OldHead).sort, (OldHead).cube) = ((Here).sort, (Here).degree)
  · rw (config := { transparency := .default }) [dite_eq_left fits, ite_eq_left fits]
    cases got : (Children) with
    | none => rw (config := { transparency := .default }) [Option.attach_eq_none_iff.mpr got]; rfl
    | some children =>
      rw (config := { transparency := .default }) [Option.attach_eq_some _ ⟨children, got⟩]
      exact congrArg some (cast_term fits (widen (Here).fresh.2
        (wholeCall printing (Here).names operands (Original) (Locals) children)))
  · rw (config := { transparency := .default }) [dite_eq_right fits, ite_eq_right fits]
    rfl

end Call

open SignatureNestedInheritedMethodReader (Read readStructural)

theorem readStructural_terms :
    (readStructural printing sites position spelling beta checked atSite).map
      (fun found => (Read.symbolic printing sites position spelling (.computation beta) checked atSite found).term) =
    structuralTerms printing (Here) (Locals) := by
  unfold readStructural
  rw [Option.map_map]
  exact structural_read_terms printing beta checked sites position atSite spelling


end Checked

section NativeRead

open SignatureNestedInheritedMethodReader (Read)

variable {Y X : Diagram.{m,m,m} J} {domains : Signature.Domains (Before).signature}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value} {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier Adapter output

variable {firstState nextState : State.{u} Value} {firstOccurrence nextOccurrence : Occurrence Registry}
  (first : ReadingAt firstState.locals firstOccurrence)
  (next : ReadingAt nextState.locals nextOccurrence)
  {firstRequest : Request sorts X VarLabel firstState first} {nextRequest : Request sorts X VarLabel nextState next}
  (checked : firstRequest.Checked) (newChecked : nextRequest.Checked)
  (firstSites nextSites : Index → Site.{m,u} (VarLabel := VarLabel) sorts Registry)
  (position : BetaSites firstSites) (newPosition : BetaSites nextSites)
  (firstAt : firstSites position.val = checked.site) (nextAt : nextSites newPosition.val = newChecked.site)
  (firstSpelling : NamesAtBeta (Token := Token) (withCompanions firstSites) (generatedPair firstSites position))
  (nextSpelling : NamesAtBeta (Token := Token) (withCompanions nextSites) (generatedPair nextSites newPosition))

set_option hygiene false in
local notation "FirstFrame" => atBeta earlier firstSites position firstSpelling
set_option hygiene false in
local notation "NextFrame" => atBeta earlier nextSites newPosition nextSpelling
set_option hygiene false in
local notation "FirstLocals" => localTable printing checked firstSites position firstAt firstSpelling
set_option hygiene false in
local notation "NextLocals" => localTable printing newChecked nextSites newPosition nextAt nextSpelling

def readTerms : Option (TermAt printing (FirstFrame)) :=
  (SignatureNestedInheritedMethodReader.read printing firstSites position firstSpelling first checked firstAt).map
    (fun selected => (Read.symbolic printing firstSites position firstSpelling first checked firstAt selected).term)

private theorem none_heq {A B : Type m} (same : A = B) : HEq (none : Option A) (none : Option B) := by
  cases same
  rfl

/-- The nested reader takes the same native root branch at the
corresponding occurrence. The emitted term preserves the original
inherited branch or the structural readback chosen in the same frame. -/
theorem readTerms_reindex (occurrence : firstOccurrence = nextOccurrence)
    (frame : (FirstFrame) = (NextFrame)) (stack : HEq (FirstLocals) (NextLocals)) :
    HEq (readTerms printing first checked firstSites position firstAt firstSpelling)
      (readTerms printing next newChecked nextSites newPosition nextAt nextSpelling) := by
  have missing := none_heq (congrArg (TermAt printing) frame)
  cases occurrence
  cases first with
  | elimination eliminated =>
    cases next
    exact missing
  | @computation point motive method firstValue firstBeta =>
    cases next with
    | computation nextBeta =>
      cases method <;> try solve | exact missing
      case call =>
        unfold readTerms
        rw (config := { transparency := .default })
          [SignatureNestedInheritedMethodReader.read_inherited, SignatureNestedInheritedMethodReader.read_inherited,
            Option.map_map, Option.map_map]
        have before := call_read_terms printing firstSites position firstSpelling _ firstBeta checked firstAt
        have after := call_read_terms printing nextSites newPosition nextSpelling _ nextBeta newChecked nextAt
        exact (heq_of_eq before).trans ((inheritedTerms_reindex printing _ frame stack
          (originalCall printing _ firstBeta) (originalCall printing _ nextBeta)).trans (heq_of_eq after).symm)
      all_goals
        have before := readStructural_terms printing firstBeta checked firstSites position firstAt firstSpelling
        have after := readStructural_terms printing nextBeta newChecked nextSites newPosition nextAt nextSpelling
        exact (heq_of_eq before).trans ((structuralTerms_reindex printing frame stack).trans (heq_of_eq after).symm)

end NativeRead

section Public

variable (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "ActualRegistry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier ActualRegistry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw ActualRegistry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := ActualRegistry) written)

set_option hygiene false in
local notation "Reached" initial:arg position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations position

variable (oldRequests : ∀ position (located : Reached old position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ position (located : Reached next position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (original : Profiles current old locations oldRequests)
  (shifted : Profiles current next locations nextRequests)
  {agrees : ValueRelation.{u}}
  (compared : ∀ index, SiteReplay current environment external full supplier output agrees old next locations
    oldRequests nextRequests (original index) (shifted index))

set_option hygiene false in
local notation "OldSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "Agreement" => fun index => (compared index).allocation
set_option hygiene false in
local notation "Route" => betaAddress OldSites NextSites (Agreement)
set_option hygiene false in
local notation "Spelling" requests:arg profiles:arg position:arg =>
  SignatureOutputGuardAssembly.spellings (Token := Token)
    (fun i => (profiles i).1.val.1) (fun i => (profiles i).1.val.2)
    (fun i => requests i (profiles i).1) (fun i => (profiles i).2) position

/-- Replay the public nested-method reader, using the exact frame and
retained local table recovered from each native inferred request. -/
def nestedMethodReader_replay :
    RawReplay (nestedMethodReader current old locations oldRequests original printing rfl)
      (nestedMethodReader current next locations nextRequests shifted printing rfl) (Route) := by
  intro position
  let moved := (Route) position
  have frame := profileFrame_eq current printing old next locations oldRequests nextRequests original shifted compared position
  have table := localTable_exact current printing old next locations oldRequests nextRequests original shifted compared position
  have sameSource : (locations position.val).source = (locations moved.val).source :=
    congrArg (fun index => (locations index).source) (betaAddress_val OldSites NextSites (Agreement) position).symm
  apply ReadReplay.ofProjected (congrArg (TermAt printing) frame)
  exact readTerms_reindex printing (original position.val).1.val.2 (shifted moved.val).1.val.2
    (original position.val).2 (shifted moved.val).2 (OldSites) (NextSites) position moved rfl rfl
    (Spelling oldRequests original position) (Spelling nextRequests shifted moved) sameSource frame table

end Public

end
end NatCubical.Glue.Sections.SignatureInheritedNestedReindex
