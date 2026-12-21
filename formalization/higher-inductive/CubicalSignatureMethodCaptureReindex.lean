import CubicalSignatureGuardSpellingReindex
import CubicalSignatureOutputLocatedMethodDriver

namespace NatCubical.Glue.Sections.SignatureMethodCaptureReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureGeneratedComputations
open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta)
open SignatureGeneratedComputationGuards (Pairing NamesAtBeta)
open SignatureAppendedComputationGuards (variables variableNamed)
open SignatureOutputSiteAllocationReindex (Outline outline outline_equal SiteAgreement address addresses_eq address_original)
open SignatureSignedGuardReindex (betaAddress betaAddress_val expandedSites_agree)

universe m u

noncomputable section

section TypedNames

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)

private structure NamedBeta {A : Type m}
    (sites : A → Site.{m,u} (VarLabel := VarLabel) sorts registry) where
  pair : Pairing sites
  spelling : NamesAtBeta (Token := Token) sites pair

private def NamedBeta.names {A : Type m}
    {sites : A → Site.{m,u} (VarLabel := VarLabel) sorts registry} (entry : NamedBeta (Token := Token) sites) :=
  variables earlier sites entry.pair entry.spelling

private def NamedBeta.tokens {A : Type m}
    {sites : A → Site.{m,u} (VarLabel := VarLabel) sorts registry} (entry : NamedBeta (Token := Token) sites) :=
  fun slot => (variableNamed earlier sites entry.pair entry.spelling slot).val

private def NamedBeta.matches {A B : Type m}
    {left : A → Site.{m,u} (VarLabel := VarLabel) sorts registry}
    {right : B → Site.{m,u} (VarLabel := VarLabel) sorts registry}
    (first : NamedBeta (Token := Token) left) (next : NamedBeta (Token := Token) right) : Prop :=
  HEq first.spelling.names next.spelling.names ∧
    HEq (fun slot => (first.spelling.token slot).val) (fun slot => (next.spelling.token slot).val)

section CommonOutline

variable {A : Type m} (data : A → Outline sorts registry VarLabel)
  (oldContext nextContext : A → Context.{u})
  (oldPoint : ∀ i, (oldContext i).At (data i).dimension)
  (nextPoint : ∀ i, (nextContext i).At (data i).dimension)
  (oldSort nextSort : ∀ i, sorts.denotes (data i).token (data i).sort)

set_option hygiene false in
local notation "First" => fun i => (data i).at (oldContext i) (oldPoint i) (oldSort i)
set_option hygiene false in
local notation "Next" => fun i => (data i).at (nextContext i) (nextPoint i) (nextSort i)

private theorem common_names (first : NamedBeta (Token := Token) (First)) (next : NamedBeta (Token := Token) (Next))
    (beta : first.pair.beta = next.pair.beta) (matched : first.matches next) :
    HEq (first.names earlier) (next.names earlier) ∧ HEq (first.tokens earlier) (next.tokens earlier) := by
  rcases first with ⟨⟨oldBeta, _, _, _, _, _, _⟩, oldSpelling⟩
  rcases next with ⟨⟨newBeta, _, _, _, _, _, _⟩, newSpelling⟩
  dsimp only at beta
  subst newBeta
  rcases oldSpelling with ⟨oldNames, oldTokens⟩
  rcases newSpelling with ⟨newNames, newTokens⟩
  obtain ⟨names, tokens⟩ := matched
  dsimp only at names tokens
  have sameNames : oldNames = newNames := eq_of_heq names
  subst newNames
  have sameTokens : oldTokens = newTokens := funext fun slot =>
    Subtype.ext (congrFun (eq_of_heq tokens) slot)
  subst newTokens
  exact ⟨HEq.rfl, HEq.rfl⟩

end CommonOutline

set_option maxHeartbeats 700000 in
private theorem aligned_names {A B : Type m}
    {firstSites : A → Site.{m,u} (VarLabel := VarLabel) sorts registry}
    {nextSites : B → Site.{m,u} (VarLabel := VarLabel) sorts registry}
    (first : NamedBeta (Token := Token) firstSites) (next : NamedBeta (Token := Token) nextSites)
    (types : A = B) (agrees : ∀ site, SiteAgreement (firstSites site) (nextSites (cast types site)))
    (beta : cast types first.pair.beta = next.pair.beta) (matched : first.matches next) :
    HEq (first.names earlier) (next.names earlier) ∧ HEq (first.tokens earlier) (next.tokens earlier) := by
  cases types
  let oldData : A → Outline sorts registry VarLabel := fun index => outline (firstSites index)
  let nextData : A → Outline sorts registry VarLabel := fun index => outline (nextSites index)
  have sameData : oldData = nextData := funext fun index => outline_equal (agrees index)
  have compare (firstData nextData : A → Outline sorts registry VarLabel) (same : firstData = nextData)
      (oldContext nextContext : A → Context.{u})
      (oldPoint : ∀ i, (oldContext i).At (firstData i).dimension)
      (nextPoint : ∀ i, (nextContext i).At (nextData i).dimension)
      (oldSort : ∀ i, sorts.denotes (firstData i).token (firstData i).sort)
      (nextSort : ∀ i, sorts.denotes (nextData i).token (nextData i).sort)
      (old : NamedBeta (Token := Token) (fun i => (firstData i).at (oldContext i) (oldPoint i) (oldSort i)))
      (new : NamedBeta (Token := Token) (fun i => (nextData i).at (nextContext i) (nextPoint i) (nextSort i)))
      (beta : old.pair.beta = new.pair.beta) (matched : old.matches new) :
      HEq (old.names earlier) (new.names earlier) ∧ HEq (old.tokens earlier) (new.tokens earlier) := by
    cases same
    exact common_names earlier firstData oldContext nextContext oldPoint nextPoint oldSort nextSort old new beta matched
  exact compare oldData nextData sameData (fun i => (firstSites i).context) (fun i => (nextSites i).context)
    (fun i => (firstSites i).parameter.2) (fun i => (nextSites i).parameter.2)
    (fun i => (firstSites i).sortRead) (fun i => (nextSites i).sortRead) first next beta matched

variable (firstSites nextSites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
  (agrees : ∀ position, SiteAgreement (firstSites position) (nextSites position))
  (position : BetaSites firstSites)

set_option hygiene false in
local notation "Moved" => betaAddress firstSites nextSites agrees position
set_option hygiene false in
local notation "OldPair" => generatedPair firstSites position
set_option hygiene false in
local notation "NewPair" => generatedPair nextSites Moved

variable (oldSpelling : NamesAtBeta (Token := Token) (withCompanions firstSites) (OldPair))
  (nextSpelling : NamesAtBeta (Token := Token) (withCompanions nextSites) (NewPair))

/-- The actual joined types decode the same raw spelling to the same
typed variables. The result also compares the chosen printable name. -/
theorem variables_reindex (names : HEq oldSpelling.names nextSpelling.names)
    (tokens : HEq (fun slot => (oldSpelling.token slot).val) (fun slot => (nextSpelling.token slot).val)) :
    HEq (variables earlier (withCompanions firstSites) (OldPair) oldSpelling)
      (variables earlier (withCompanions nextSites) (NewPair) nextSpelling) ∧
    HEq (fun slot => (variableNamed earlier (withCompanions firstSites) (OldPair) oldSpelling slot).val)
      (fun slot => (variableNamed earlier (withCompanions nextSites) (NewPair) nextSpelling slot).val) := by
  refine aligned_names earlier ⟨OldPair, oldSpelling⟩ ⟨NewPair, nextSpelling⟩
    (addresses_eq firstSites nextSites agrees) (expandedSites_agree firstSites nextSites agrees) ?_ ⟨names, tokens⟩
  change address firstSites nextSites agrees (OldPair).beta = (NewPair).beta
  rw [generated_beta, generated_beta, address_original, betaAddress_val]

end TypedNames

section RetainedLocals

open SignatureIntrinsicBoundaries (Local Symbolic)
open SignatureInferredParameters (Labels PrefixState Trace)
open SignatureInferredParameters.Reindex (Replayed)
open SignatureOutputInferredSites (Request)
open SignatureNestedInheritedOperands (localTable localAt localEntry localSlot actual_arity)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureComputationScopes (State)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : Printing earlier)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Registry" => printing.registry earlier

private def renderLocals (labels : Labels VarLabel) (length : Nat) (scope : PrefixState J VarLabel)
    {arity : Arity J} (same : scope.prior.arity = arity) (names : Names VarLabel arity.scope.Variable)
    (tokens : ∀ slot, {token : VarLabel // names.denotes token slot}) : List (Option (Local (Before) names)) :=
  List.ofFn fun i : Fin length =>
    (scope.names.lookup (labels.print i.val)).map fun raw =>
      let typed := cast (congrArg (fun arity : Arity J => arity.scope.Variable) same) (scope.prior.position raw)
      ⟨_, _, Symbolic.ofVariable (tokens typed).val typed (tokens typed).property⟩

private theorem renderLocals_congr
    {firstLabels nextLabels : Labels VarLabel} {firstLength nextLength : Nat}
    {firstScope nextScope : PrefixState J VarLabel} {firstArity nextArity : Arity J}
    (labels : firstLabels = nextLabels) (length : firstLength = nextLength)
    (scopes : firstScope = nextScope) (arity : firstArity = nextArity)
    (firstFits : firstScope.prior.arity = firstArity) (nextFits : nextScope.prior.arity = nextArity)
    {firstNames : Names VarLabel firstArity.scope.Variable} {nextNames : Names VarLabel nextArity.scope.Variable}
    (names : HEq firstNames nextNames)
    {firstTokens : ∀ slot, {token : VarLabel // firstNames.denotes token slot}}
    {nextTokens : ∀ slot, {token : VarLabel // nextNames.denotes token slot}}
    (tokens : HEq (fun slot => (firstTokens slot).val) (fun slot => (nextTokens slot).val)) :
    HEq (renderLocals (earlier := earlier) firstLabels firstLength firstScope firstFits firstNames firstTokens)
      (renderLocals (earlier := earlier) nextLabels nextLength nextScope nextFits nextNames nextTokens) := by
  cases labels
  cases length
  cases scopes
  cases arity
  cases eq_of_heq names
  have sameTokens : firstTokens = nextTokens := funext fun slot =>
    Subtype.ext (congrFun (eq_of_heq tokens) slot)
  cases sameTokens
  exact HEq.rfl

variable {Y X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {domains : Signature.Domains (Before).signature}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier (Registry) environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output

variable {state : State.{u} Value} {occurrence : Occurrence (Registry)}
  {reading : ReadingAt state.locals occurrence}
  {request : Request sorts X VarLabel state reading} (checked : request.Checked)
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts (Registry))
  (position : BetaSites sites) (atSite : (sites position.val) = checked.site)
  (spelling : NamesAtBeta (Token := Token) (withCompanions sites) (generatedPair sites position))

set_option hygiene false in
local notation "Variables" => variables earlier (withCompanions sites) (generatedPair sites position) spelling
set_option hygiene false in
local notation "Tokens" => variableNamed earlier (withCompanions sites) (generatedPair sites position) spelling
set_option hygiene false in
local notation "Fits" => checked.trace.inputs_exact.symm.trans (actual_arity printing checked sites position atSite).symm

private theorem slot_cast_comp {first middle last : Arity J} (step : first = middle) (next : middle = last)
    (slot : first.scope.Variable) :
    cast (congrArg (fun arity : Arity J => arity.scope.Variable) next)
        (cast (congrArg (fun arity : Arity J => arity.scope.Variable) step) slot) =
      cast (congrArg (fun arity : Arity J => arity.scope.Variable) (step.trans next)) slot := by
  cases step
  cases next
  rfl

private theorem render_actual :
    localTable printing checked sites position atSite spelling =
      renderLocals (earlier := earlier) request.labels state.locals.length checked.trace.final (Fits) (Variables) (Tokens) := by
  unfold localTable renderLocals
  apply congrArg List.ofFn
  funext index
  unfold localAt
  apply congrArg ((checked.trace.final.names.lookup (request.labels.print index.val)).map)
  funext raw
  have same : localSlot printing checked sites position atSite raw =
      cast (congrArg (fun arity : Arity J => arity.scope.Variable) (Fits)) (checked.trace.final.prior.position raw) := by
    exact slot_cast_comp checked.trace.inputs_exact.symm (actual_arity printing checked sites position atSite).symm
      (checked.trace.final.prior.position raw)
  exact congrArg (fun slot => (⟨_, _, Symbolic.ofVariable ((Tokens) slot).val slot ((Tokens) slot).property⟩ :
    Local (Before) (Variables))) same

end RetainedLocals

section Captures

open SignatureIntrinsicBoundaries (Local)
open SignatureSymbolicClosures (Closure captureStack captureStack_at)

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {firstScope nextScope : DemandScope.{m,m,m} J}
  {firstNames : Names VarLabel firstScope.Variable} {nextNames : Names VarLabel nextScope.Variable}

private theorem captureStack_congr (scope : firstScope = nextScope) (names : HEq firstNames nextNames)
    {first : List (Option (Local header firstNames))} {next : List (Option (Local header nextNames))}
    (locals : HEq first next)
    (firstFunctions : Nat → Option (Closure header firstNames))
    (nextFunctions : Nat → Option (Closure header nextNames))
    (holes : ∀ index : Nat, first[index]? = some none → HEq (firstFunctions index) (nextFunctions index)) :
    HEq (captureStack first firstFunctions) (captureStack next nextFunctions) := by
  cases scope
  cases eq_of_heq names
  cases eq_of_heq locals
  apply heq_of_eq
  apply List.ext_getElem?
  intro index
  by_cases inside : index < first.length
  · rw [captureStack_at firstFunctions index inside, captureStack_at nextFunctions index inside]
    cases stored : first[index] with
    | some _ => rfl
    | none =>
      have missing := (List.getElem?_eq_getElem inside).trans (congrArg some stored)
      exact congrArg some (eq_of_heq (holes index missing))
  · simp only [captureStack, List.getElem?_ofFn, dite_eq_right inside]

private theorem noneClosure_heq (scope : firstScope = nextScope) (names : HEq firstNames nextNames) :
    HEq (none : Option (Closure header firstNames)) (none : Option (Closure header nextNames)) := by
  cases scope
  cases eq_of_heq names
  rfl

end Captures

section ActualFunctions

open SignatureSymbolicClosures (Closure captureStack)
open SignatureOutputClosureMethods (CapturesAt entriesAt)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputInferredSites (Request)
open SignatureComputationScopes (State)
open SignatureNestedInheritedOperands (localTable)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : Printing earlier)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Registry" => printing.registry earlier

variable {Y X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {domains : Signature.Domains (Before).signature}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier (Registry) environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output

variable {state : State.{u} Value} {occurrence : Occurrence (Registry)}
  (reading : ReadingAt state.locals occurrence)
  {request : Request sorts X VarLabel state reading} (checked : request.Checked)
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts (Registry))
  (position : BetaSites sites) (atSite : sites position.val = checked.site)
  (spelling : NamesAtBeta (Token := Token) (withCompanions sites) (generatedPair sites position))
  (provided : request.ProvidesInputs)

set_option hygiene false in
local notation "Vars" => variables earlier (withCompanions sites) (generatedPair sites position) spelling
set_option hygiene false in
local notation "Candidates" => CapturesAt printing sites position spelling reading checked atSite provided

/-- The optional native representations contribute only their
symbolic function table, without discarding their checked local type. -/
def functionsAt (captures : Option Candidates) :
    Nat → Option (Closure (Before) (Vars)) := by
  cases reading with
  | elimination => exact fun _ => none
  | computation =>
    exact match captures with
    | none => fun _ => none
    | some represented => represented.functions

theorem functionsAt_none (index : Nat) :
    functionsAt printing reading checked sites position atSite spelling provided none index = none := by
  cases reading <;> rfl

theorem entriesAt_as_stack (captures : Option Candidates) :
    entriesAt printing sites position spelling reading checked atSite provided captures =
      captureStack (localTable printing checked sites position atSite spelling)
        (functionsAt printing reading checked sites position atSite spelling provided captures) := by
  cases reading with
  | elimination =>
    have impossible := (congrArg Site.source atSite) ▸ position.property
    exact False.elim impossible
  | computation => cases captures <;> rfl

end ActualFunctions

section Profiles

open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputGuardAssembly (spellings)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureNestedInheritedOperands (localTable actual_arity)
open SignatureInferredParameters (Labels Trace PrefixState Classifies)
open SignatureInferredParameters.Reindex (Replayed)
open SignatureSurface (Synthesized)
open SignatureOutputClosureMethods (CapturesAt entriesAt)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier (Registry) environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw (Registry)))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "LocatedAt" state:arg pos:arg => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current state locations pos

variable (oldRequests : ∀ position (found : LocatedAt old position), Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (nextRequests : ∀ position (found : LocatedAt next position), Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (original : Profiles current old locations oldRequests) (shifted : Profiles current next locations nextRequests)
  {agrees : ValueRelation.{u}}
  (compared : ∀ position, SiteReplay current environment external full supplier output agrees old next locations
    oldRequests nextRequests (original position) (shifted position))

set_option hygiene false in
local notation "OldSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "Agreement" => fun i => SiteReplay.allocation current environment external full supplier output agrees old next
  locations oldRequests nextRequests (compared i)
set_option hygiene false in
local notation "Route" => betaAddress (OldSites) (NextSites) (Agreement)

set_option hygiene false in
local notation "OldSpelling" pos:arg => spellings (Token := Token)
  (fun i => (original i).1.val.1) (fun i => (original i).1.val.2) (fun i => oldRequests i (original i).1)
  (fun i => (original i).2) pos
set_option hygiene false in
local notation "NextSpelling" pos:arg => spellings (Token := Token)
  (fun i => (shifted i).1.val.1) (fun i => (shifted i).1.val.2) (fun i => nextRequests i (shifted i).1)
  (fun i => (shifted i).2) pos
set_option hygiene false in
local notation "OldVars" pos:arg => variables current.stage (withCompanions (OldSites)) (generatedPair (OldSites) pos) (OldSpelling pos)
set_option hygiene false in
local notation "NextVars" pos:arg => variables current.stage (withCompanions (NextSites)) (generatedPair (NextSites) pos) (NextSpelling pos)
set_option hygiene false in
local notation "OldTokens" pos:arg =>
  variableNamed current.stage (withCompanions (OldSites)) (generatedPair (OldSites) pos) (OldSpelling pos)
set_option hygiene false in
local notation "NextTokens" pos:arg =>
  variableNamed current.stage (withCompanions (NextSites)) (generatedPair (NextSites) pos) (NextSpelling pos)
set_option hygiene false in
local notation "OldLocals" pos:arg =>
  localTable printing (original (pos).val).2 (OldSites) pos rfl (OldSpelling pos)
set_option hygiene false in
local notation "NextLocals" pos:arg =>
  localTable printing (shifted (pos).val).2 (NextSites) pos rfl (NextSpelling pos)

theorem variables_exact (position : BetaSites (OldSites)) :
    HEq (OldVars position) (NextVars ((Route) position)) ∧
      HEq (fun slot => ((OldTokens position) slot).val) (fun slot => ((NextTokens ((Route) position)) slot).val) := by
  have spelling := SignatureGuardSpellingReindex.spellings_exact (Token := Token)
    current old next locations oldRequests nextRequests original shifted compared position
  exact variables_reindex current.stage (OldSites) (NextSites) (Agreement) position
    (OldSpelling position) (NextSpelling ((Route) position)) spelling.1 spelling.2

private def labeledTrace {first next : Labels VarLabel} (same : first = next)
    {Γ : Context.{u}} {classification : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Γ}
    {keep : Nat → Synthesized Γ → Bool} {locals : List (Value Γ)} {indices : List Nat}
    (trace : Trace first sorts classification keep locals PrefixState.empty indices) :
    Trace next sorts classification keep locals PrefixState.empty indices :=
  same ▸ trace

private theorem relabel_final {first next : Labels VarLabel} (same : first = next)
    {Γ : Context.{u}} {classification : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Γ}
    {keep : Nat → Synthesized Γ → Bool} {locals : List (Value Γ)} {indices : List Nat}
    (trace : Trace first sorts classification keep locals PrefixState.empty indices) :
    (labeledTrace same trace).final = trace.final := by
  cases same
  rfl

include compared in
private theorem localTable_at_exact (position : BetaSites (OldSites)) (moved : BetaSites (NextSites))
    (sameIndex : moved.val = position.val)
    (names : HEq (OldVars position) (NextVars moved))
    (tokens : HEq (fun slot => ((OldTokens position) slot).val) (fun slot => ((NextTokens moved) slot).val)) :
    HEq (OldLocals position) (NextLocals moved) := by
  rcases position with ⟨index, oldBeta⟩
  rcases moved with ⟨newIndex, newBeta⟩
  change newIndex = index at sameIndex
  subst newIndex
  let position : BetaSites (OldSites) := ⟨index, oldBeta⟩
  let moved : BetaSites (NextSites) := ⟨index, newBeta⟩
  let replayed := compared index
  let first := (original index).2
  let last := (shifted index).2
  have final : first.trace.final = last.trace.final := by
    change first.trace.final = (shifted index).2.trace.final
    rw [← replayed.selected]
    let trace := replayed.data.trace.runInferred replayed.data.length
    change first.trace.final = (labeledTrace replayed.data.labels trace.trace).final
    exact ((relabel_final replayed.data.labels trace.trace).trans trace.final).symm
  have arities : first.site.parameters.inputs = last.site.parameters.inputs := by
    change first.site.parameters.inputs = (shifted index).2.site.parameters.inputs
    rw [← replayed.selected]
    exact replayed.data.arity_exact
  let firstAt := actual_arity (Token := Token) printing first (OldSites) position rfl
  let lastAt := actual_arity (Token := Token) printing last (NextSites) moved rfl
  have rendered := renderLocals_congr (earlier := current.stage) replayed.data.labels replayed.data.length final
    (firstAt.trans (arities.trans lastAt.symm)) (first.trace.inputs_exact.symm.trans firstAt.symm)
    (last.trace.inputs_exact.symm.trans lastAt.symm) names tokens
  exact (heq_of_eq (render_actual printing first (OldSites) position rfl (OldSpelling position))).trans
    (rendered.trans (heq_of_eq (render_actual printing last (NextSites) moved rfl (NextSpelling moved))).symm)

/-- The actual local table retains every original lexical position and
its variable at the same typed grade, including holes. -/
theorem localTable_exact (position : BetaSites (OldSites)) :
    HEq (OldLocals position) (NextLocals ((Route) position)) := by
  have names := variables_exact current printing old next locations oldRequests nextRequests original shifted compared position
  exact localTable_at_exact current printing old next locations oldRequests nextRequests original shifted compared
    position ((Route) position) (betaAddress_val (OldSites) (NextSites) (Agreement) position) names.1 names.2

set_option hygiene false in
local notation "OldArity" pos:arg =>
  ((Allocated.appendedHeader (Token := Token) (withCompanions (OldSites)) current.stage.compiled.headers).signature.head
    (Allocated.appendedOp (withCompanions (OldSites)) current.stage.compiled.headers (generatedPair (OldSites) pos).beta)).inputs
set_option hygiene false in
local notation "NextArity" pos:arg =>
  ((Allocated.appendedHeader (Token := Token) (withCompanions (NextSites)) current.stage.compiled.headers).signature.head
    (Allocated.appendedOp (withCompanions (NextSites)) current.stage.compiled.headers (generatedPair (NextSites) pos).beta)).inputs

theorem betaArity_exact (position : BetaSites (OldSites)) :
    OldArity position = NextArity ((Route) position) := by
  have heads := SignatureOutputSiteAllocationReindex.appended_head_eq (Token := Token)
    (OldSites) (NextSites) (Agreement) current.stage.compiled.headers (.inl position.val)
  rw (config := {transparency := .default}) [address_original (OldSites) (NextSites) (Agreement) position.val] at heads
  simp only [generated_beta]
  let inputsAt (index : Index) :=
    ((Allocated.appendedHeader (Token := Token) (withCompanions (NextSites)) current.stage.compiled.headers).signature.head
      (Allocated.appendedOp (withCompanions (NextSites)) current.stage.compiled.headers (.inl index))).inputs
  have atIndex := betaAddress_val (OldSites) (NextSites) (Agreement) position
  exact (congrArg Head.inputs heads).symm.trans (congrArg inputsAt atIndex).symm

variable (oldProvides : ∀ position (found : LocatedAt old position), (oldRequests position found).ProvidesInputs)
  (nextProvides : ∀ position (found : LocatedAt next position), (nextRequests position found).ProvidesInputs)

set_option hygiene false in
local notation "OldCapture" pos:arg =>
  CapturesAt printing (OldSites) pos (OldSpelling pos) (original (pos).val).1.val.2
    (original (pos).val).2 rfl (oldProvides (pos).val (original (pos).val).1)
set_option hygiene false in
local notation "NextCapture" pos:arg =>
  CapturesAt printing (NextSites) pos (NextSpelling pos) (shifted (pos).val).1.val.2
    (shifted (pos).val).2 rfl (nextProvides (pos).val (shifted (pos).val).1)
set_option hygiene false in
local notation "OldEntries" pos:arg caps:arg =>
  entriesAt printing (OldSites) pos (OldSpelling pos) (original (pos).val).1.val.2
    (original (pos).val).2 rfl (oldProvides (pos).val (original (pos).val).1) caps
set_option hygiene false in
local notation "NextEntries" pos:arg caps:arg =>
  entriesAt printing (NextSites) pos (NextSpelling pos) (shifted (pos).val).1.val.2
    (shifted (pos).val).2 rfl (nextProvides (pos).val (shifted (pos).val).1) caps
set_option hygiene false in
local notation "OldFunctions" pos:arg caps:arg =>
  functionsAt printing (original (pos).val).1.val.2 (original (pos).val).2 (OldSites) pos rfl (OldSpelling pos)
    (oldProvides (pos).val (original (pos).val).1) caps
set_option hygiene false in
local notation "NextFunctions" pos:arg caps:arg =>
  functionsAt printing (shifted (pos).val).1.val.2 (shifted (pos).val).2 (NextSites) pos rfl (NextSpelling pos)
    (nextProvides (pos).val (shifted (pos).val).1) caps

variable (position : BetaSites (OldSites))
  (first : Option (OldCapture position)) (last : Option (NextCapture ((Route) position)))

/-- Compare only symbolic functions that the actual stack can choose.
Functions supplied at a retained first-order slot are ignored. -/
structure CaptureAgreement : Prop where
  atHole : ∀ index : Nat, (OldLocals position)[index]? = some none →
    HEq ((OldFunctions position first) index) ((NextFunctions ((Route) position) last) index)

theorem entriesAt_exact
    (captures : CaptureAgreement current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position first last) :
    HEq (OldEntries position first) (NextEntries ((Route) position) last) := by
  let moved := (Route) position
  have sameArity := betaArity_exact current printing old next locations oldRequests nextRequests original shifted compared position
  have names := variables_exact current printing old next locations oldRequests nextRequests original shifted compared position
  have locals := localTable_exact current printing old next locations oldRequests nextRequests original shifted compared position
  have firstEntries := entriesAt_as_stack printing (original position.val).1.val.2 (original position.val).2
    (OldSites) position rfl (OldSpelling position) (oldProvides position.val (original position.val).1) first
  have nextEntries := entriesAt_as_stack printing (shifted moved.val).1.val.2 (shifted moved.val).2
    (NextSites) moved rfl (NextSpelling moved) (nextProvides moved.val (shifted moved.val).1) last
  exact (heq_of_eq firstEntries).trans
    ((captureStack_congr (congrArg Arity.scope sameArity) names.1 locals (OldFunctions position first)
      (NextFunctions moved last) captures.atHole).trans (heq_of_eq nextEntries).symm)

theorem captureAgreement_none :
    CaptureAgreement current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position none none := by
  constructor
  intro index _
  let moved := (Route) position
  have firstEmpty := functionsAt_none printing (original position.val).1.val.2 (original position.val).2
    (OldSites) position rfl (OldSpelling position) (oldProvides position.val (original position.val).1) index
  have nextEmpty := functionsAt_none printing (shifted moved.val).1.val.2 (shifted moved.val).2
    (NextSites) moved rfl (NextSpelling moved) (nextProvides moved.val (shifted moved.val).1) index
  have empty := noneClosure_heq (header := current.stage.compiled.headers)
    (congrArg Arity.scope (betaArity_exact current printing old next locations oldRequests nextRequests
      original shifted compared position))
    (variables_exact current printing old next locations oldRequests nextRequests original shifted compared position).1
  exact (heq_of_eq firstEmpty).trans (empty.trans (heq_of_eq nextEmpty).symm)

/-- The public located reader's default stack replays without any
represented function premise. -/
theorem entriesAt_none_exact :
    HEq (OldEntries position none) (NextEntries ((Route) position) none) :=
  entriesAt_exact current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides position none none
    (captureAgreement_none current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position)

/-- A compatibility check for the two actual public representation
families, confined to function captures that the method reader can use. -/
def CapturesAgree (first : ∀ pos, Option (OldCapture pos)) (last : ∀ pos, Option (NextCapture pos)) : Prop :=
  ∀ pos, CaptureAgreement current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides pos (first pos) (last ((Route) pos))

theorem capturesAgree_none :
    CapturesAgree current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides (fun _ => none) (fun _ => none) :=
  captureAgreement_none current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides

theorem entriesFamily_exact (first : ∀ pos, Option (OldCapture pos)) (last : ∀ pos, Option (NextCapture pos))
    (captures : CapturesAgree current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides first last) :
    ∀ pos, HEq (OldEntries pos (first pos)) (NextEntries ((Route) pos) (last ((Route) pos))) :=
  fun pos => entriesAt_exact current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides pos (first pos) (last ((Route) pos)) (captures pos)

end Profiles

end
end NatCubical.Glue.Sections.SignatureMethodCaptureReindex
