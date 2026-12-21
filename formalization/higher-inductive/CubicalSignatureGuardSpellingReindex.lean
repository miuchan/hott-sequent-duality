import CubicalSignatureDeclarationInferenceReindex
import CubicalSignatureOutputOperandTupleReindex
import CubicalSignatureSignedGuardReindex

namespace NatCubical.Glue.Sections.SignatureGuardSpellingReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations
open SignatureInferredParameters (PrefixState emittedFit)
open SignatureOutputInferredSites (Request)

universe m u

noncomputable section

private theorem names_ext {VarLabel Slot : Type m} {first next : Names VarLabel Slot}
    (same : ∀ name, first.lookup name = next.lookup name) : first = next := by
  have lookup := funext same
  have denotes : first.denotes = next.denotes := by
    funext name slot
    exact propext ((first.exact name slot).symm.trans
      ((by rw [same name] : first.lookup name = some slot ↔ next.lookup name = some slot).trans
        (next.exact name slot)))
  rcases first with ⟨firstDenotes, firstLookup, firstExact⟩
  rcases next with ⟨nextDenotes, nextLookup, nextExact⟩
  dsimp only at lookup denotes
  cases lookup
  cases denotes
  rfl

private theorem names_cast {VarLabel First Next : Type m} (slots : First = Next)
    (first : Names VarLabel First) (next : Names VarLabel Next)
    (same : ∀ name, next.lookup name = (first.lookup name).map (cast slots)) :
    HEq first next := by
  cases slots
  apply heq_of_eq
  apply names_ext
  intro name
  rw [same name]
  exact (congrFun Option.map_id _).symm

private theorem printed_tokens_congr {VarLabel First Next : Type m} (slots : First = Next)
    {first : Names VarLabel First} {next : Names VarLabel Next} (names : HEq first next)
    (only : ∀ slot a b, first.denotes a slot → first.denotes b slot → a = b)
    (oldPrint : ∀ slot, {name : VarLabel // first.denotes name slot})
    (newPrint : ∀ slot, {name : VarLabel // next.denotes name slot}) :
    HEq (fun slot => (oldPrint slot).val) (fun slot => (newPrint slot).val) := by
  cases slots
  cases eq_of_heq names
  exact heq_of_eq (funext fun slot => only slot _ _ (oldPrint slot).property (newPrint slot).property)

section Emitted

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}

set_option hygiene false in
local notation "ParameterList" => Parameters (VarLabel := VarLabel) sorts (Prefix.empty J)

private abbrev EmittedSlot (parameters : ParameterList) (label : SortLabel) (degree : Nat) :=
  ((parameters.emit (Token := Token) label degree).layout .empty (parameters.rawChoice label degree)).Slot

/-- The raw lookup is the checked input lookup followed by the exact
decoder of the emitted argument layout. -/
private theorem emitted_names_congr
    {first next : ParameterList} (parameters : first = next)
    {oldLabel newLabel : SortLabel} (labels : oldLabel = newLabel)
    {oldDegree newDegree : Nat} (degrees : oldDegree = newDegree)
    {oldNames : Names VarLabel first.inputs.scope.Variable} {newNames : Names VarLabel next.inputs.scope.Variable}
    (names : HEq oldNames newNames)
    (oldRaw : Names VarLabel (EmittedSlot (Token := Token) first oldLabel oldDegree))
    (newRaw : Names VarLabel (EmittedSlot (Token := Token) next newLabel newDegree))
    (oldLookup : ∀ token, oldRaw.lookup token =
      (oldNames.lookup token).map (emittedFit sorts first oldLabel oldDegree .empty).decode)
    (newLookup : ∀ token, newRaw.lookup token =
      (newNames.lookup token).map (emittedFit sorts next newLabel newDegree .empty).decode) :
    HEq oldRaw newRaw := by
  cases parameters
  cases labels
  cases degrees
  cases eq_of_heq names
  apply heq_of_eq
  exact names_ext fun token => (oldLookup token).trans (newLookup token).symm

variable {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {X Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output

variable {before after : State.{u} Value} {occurrence : Occurrence registry}
  {oldReading : ReadingAt before.locals occurrence} {newReading : ReadingAt after.locals occurrence}
  {source : Request sorts X VarLabel before oldReading} {target : Request sorts X VarLabel after newReading}
  {old : source.Checked} {contextChange : Map after.context before.context}
  {binderChange : Map newReading.binder.scope oldReading.binder.scope}
  (data : Request.Pullback source target old contextChange binderChange)

theorem inputNames_exact : HEq old.trace.inputNames data.checked.trace.inputNames :=
  names_cast (congrArg (fun arity : Arity J => arity.scope.Variable) data.arity_exact)
    old.trace.inputNames data.checked.trace.inputNames data.inputName_lookup

theorem emittedNames_exact :
    HEq (old.trace.emittedNames (Token := Token) old.site.resultToken old.site.degree)
      (data.checked.trace.emittedNames (Token := Token) data.checked.site.resultToken data.checked.site.degree) :=
  emitted_names_congr data.parameters_exact.symm data.token_exact.symm data.degree_exact.symm
    (inputNames_exact data) _ _ (fun _ => rfl) (fun _ => rfl)

theorem emittedTokens_exact :
    HEq (fun slot => source.labels.print (old.trace.emittedOrigin (Token := Token) old.site.resultToken old.site.degree slot))
      (fun slot => target.labels.print (data.checked.trace.emittedOrigin (Token := Token)
        data.checked.site.resultToken data.checked.site.degree slot)) := by
  have slots : EmittedSlot (Token := Token) old.trace.parameters old.site.resultToken old.site.degree =
      EmittedSlot (Token := Token) data.checked.trace.parameters data.checked.site.resultToken data.checked.site.degree := by
    change EmittedSlot (Token := Token) old.site.parameters old.site.resultToken old.site.degree =
      EmittedSlot (Token := Token) data.checked.site.parameters data.checked.site.resultToken data.checked.site.degree
    rw [data.parameters_exact, data.token_exact, data.degree_exact]
  refine printed_tokens_congr slots (emittedNames_exact data) ?_
    (fun slot => ⟨_, (old.trace.emitted_name_exact old.site.resultToken old.site.degree _ slot).mpr rfl⟩)
    (fun slot => ⟨_, (data.checked.trace.emitted_name_exact data.checked.site.resultToken data.checked.site.degree _ slot).mpr rfl⟩)
  intro slot a b left right
  exact ((old.trace.emitted_name_exact old.site.resultToken old.site.degree a slot).mp left).trans
    ((old.trace.emitted_name_exact old.site.resultToken old.site.degree b slot).mp right).symm

end Emitted

section ActualSpellings

open SignatureInferredComputationAssembly (BetaSites)
open SignatureOutputGuardAssembly (sites spellings)

private def transportNames {VarLabel A B : Type m} (same : A = B) (names : Names VarLabel B)
    (token : ∀ slot, {name : VarLabel // names.denotes name slot}) :
    (table : Names VarLabel A) × (∀ slot, {name : VarLabel // table.denotes name slot}) := by
  subst B
  exact ⟨names, token⟩

private theorem transported_projections {VarLabel A B : Type m} (same : A = B) (names : Names VarLabel B)
    (token : ∀ slot, {name : VarLabel // names.denotes name slot}) :
    HEq (transportNames same names token).1 names ∧
      HEq (fun slot => ((transportNames same names token).2 slot).val) (fun slot => (token slot).val) := by
  cases same
  exact ⟨HEq.rfl, HEq.rfl⟩

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output

variable (scope : Index → State.{u} Value) {occurrence : Index → Occurrence registry}
  (readings : ∀ index, ReadingAt (scope index).locals (occurrence index))
  (requests : ∀ index, Request sorts Y VarLabel (scope index) (readings index))
  (checked : ∀ index, (requests index).Checked)
  (position : BetaSites (sites scope readings requests checked))

set_option hygiene false in
local notation "Spelled" => spellings (Token := Token) scope readings requests checked position
set_option hygiene false in
local notation "TraceAt" => (checked position.val).trace
set_option hygiene false in
local notation "SiteAt" => (checked position.val).site

/-- The actual guard assembler's raw slot transport exposes the
name table and printed tokens of the original inferred trace. -/
theorem spellings_as_emitted :
    HEq (Spelled).names ((TraceAt).emittedNames (Token := Token) (SiteAt).resultToken (SiteAt).degree) ∧
      HEq (fun slot => ((Spelled).token slot).val)
        (fun slot => (requests position.val).labels.print
          ((TraceAt).emittedOrigin (Token := Token) (SiteAt).resultToken (SiteAt).degree slot)) :=
  transported_projections _ _ _

end ActualSpellings

section DeclarationProfiles

open SignatureComputationScopeReindex (ValueRelation)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputGuardAssembly (spellings)
open SignatureInferredComputationAssembly (BetaSites)
open SignatureSignedGuardReindex (betaAddress betaAddress_val)
open SignatureOutputSiteAllocationReindex (SiteAgreement)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "OldLocated" position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current old locations position
set_option hygiene false in
local notation "NextLocated" position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current next locations position

variable (oldRequests : ∀ position (found : OldLocated position),
    Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (nextRequests : ∀ position (found : NextLocated position),
    Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (original : Profiles current old locations oldRequests)
  (shifted : Profiles current next locations nextRequests)
  {agrees : ValueRelation.{u}}
  (compared : ∀ position, SiteReplay current environment external full supplier output agrees
    old next locations oldRequests nextRequests (original position) (shifted position))

set_option hygiene false in
local notation "OldSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "OldScopes" => fun index => (original index).1.val.1
set_option hygiene false in
local notation "NextScopes" => fun index => (shifted index).1.val.1
set_option hygiene false in
local notation "OldReadings" => fun index => (original index).1.val.2
set_option hygiene false in
local notation "NextReadings" => fun index => (shifted index).1.val.2
set_option hygiene false in
local notation "OldDecls" => fun index => oldRequests index (original index).1
set_option hygiene false in
local notation "NextDecls" => fun index => nextRequests index (shifted index).1
set_option hygiene false in
local notation "OldChecks" => fun index => (original index).2
set_option hygiene false in
local notation "NextChecks" => fun index => (shifted index).2
set_option hygiene false in
local notation "OldNames" position:arg => spellings (Token := Token) OldScopes OldReadings OldDecls OldChecks position
set_option hygiene false in
local notation "NextNames" position:arg => spellings (Token := Token) NextScopes NextReadings NextDecls NextChecks position

include compared in
theorem siteAgreement (position : Index) : SiteAgreement ((OldSites) position) ((NextSites) position) :=
  SiteReplay.allocation current environment external full supplier output agrees old next locations
    oldRequests nextRequests (compared position)

set_option hygiene false in
local notation "Agreement" => siteAgreement current old next locations oldRequests nextRequests original shifted compared

include compared in
theorem spellings_at_exact (first : BetaSites (OldSites)) (next : BetaSites (NextSites))
    (sameIndex : next.val = first.val) :
    HEq (OldNames first).names (NextNames next).names ∧
      HEq (fun slot => ((OldNames first).token slot).val) (fun slot => ((NextNames next).token slot).val) := by
  rcases first with ⟨index, oldBeta⟩
  rcases next with ⟨newIndex, nextBeta⟩
  change newIndex = index at sameIndex
  subst newIndex
  have oldView := spellings_as_emitted (Token := Token) OldScopes OldReadings OldDecls OldChecks ⟨index, oldBeta⟩
  have nextView := spellings_as_emitted (Token := Token) NextScopes NextReadings NextDecls NextChecks ⟨index, nextBeta⟩
  let replayed := compared index
  have names := emittedNames_exact (Token := Token) replayed.data
  have tokens := emittedTokens_exact (Token := Token) replayed.data
  rw [replayed.selected] at names tokens
  exact ⟨oldView.1.trans (names.trans nextView.1.symm), oldView.2.trans (tokens.trans nextView.2.symm)⟩

set_option hygiene false in
local notation "Moved" position:arg => betaAddress (OldSites) (NextSites) (Agreement) position

/-- At the transported beta address, the actual guard assembler
produces the same raw name table and the same printable token per slot. -/
theorem spellings_exact (position : BetaSites (OldSites)) :
    HEq (OldNames position).names (NextNames (Moved position)).names ∧
      HEq (fun slot => ((OldNames position).token slot).val) (fun slot => ((NextNames (Moved position)).token slot).val) :=
  spellings_at_exact current old next locations oldRequests nextRequests original shifted compared
    position (Moved position) (betaAddress_val (OldSites) (NextSites) (Agreement) position)

end DeclarationProfiles

end
end NatCubical.Glue.Sections.SignatureGuardSpellingReindex
