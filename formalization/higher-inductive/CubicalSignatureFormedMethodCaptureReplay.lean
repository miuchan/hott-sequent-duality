import CubicalSignatureMethodCaptureReindex
import CubicalSignatureFormedValueReplay

namespace NatCubical.Glue.Sections.SignatureFormedMethodCaptureReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap)
open SignatureFormedValueReplay (ValueChart)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputInferredSites (Request)
open SignatureOutputClosureMethods (FunctionCaptures)
open SignatureMethodCaptureReindex (functionsAt)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureAppendedComputationGuards (variables)
open SignatureGeneratedComputations
open SignatureIntrinsicBoundaries (Local)
open SignatureNestedInheritedOperands (localTable lexicalTuple)
open SignatureSymbolicClosures (Closure)

universe m u

noncomputable section

section SymbolicFrame

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  {header : Table.Checked sorts table}
  {first next : DemandScope.{m,m,m} J}
  {firstNames : Names VarLabel first.Variable} {nextNames : Names VarLabel next.Variable}
  (scopes : first = next) (names : HEq firstNames nextNames)

/-- Carry the selected symbolic function over the identified old
    names. Its template, captured positions and raw names are unchanged. -/
def carryClosure (closure : Closure header firstNames) : Closure header nextNames := by
  cases scopes
  cases eq_of_heq names
  exact closure

theorem carryClosure_pending (closure : Closure header firstNames) (pending : closure.readback = none) :
    (carryClosure scopes names closure).readback = none := by
  cases scopes
  cases eq_of_heq names
  exact pending

theorem carryFunctions_exact (closure : Option (Closure header firstNames)) :
    HEq closure (closure.map (carryClosure scopes names)) := by
  cases scopes
  cases eq_of_heq names
  cases closure <;> rfl

include scopes names in
private theorem hole_reflects
    {firstLocals : List (Option (Local header firstNames))} {nextLocals : List (Option (Local header nextNames))}
    (tables : HEq firstLocals nextLocals) (index : Nat) (found : nextLocals[index]? = some none) :
    firstLocals[index]? = some none := by
  cases scopes
  cases eq_of_heq names
  cases eq_of_heq tables
  exact found

end SymbolicFrame

section Native

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token OldIndex NewIndex : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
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
  {old next : State.{u} Value}
  {point motive method nextPoint nextMotive nextMethod : SignatureCompleteTerms.Raw (Registry)}
  {value : Value old.context} {nextValue : Value next.context}

set_option hygiene false in
local notation "Beta" => SignatureBasedJReplay.CheckedBetaWithOutput (Registry) environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output

variable (oldBeta : Beta old.locals point motive method value) (nextBeta : Beta next.locals nextPoint nextMotive nextMethod nextValue)
  {oldRequest : Request sorts X VarLabel old (.computation oldBeta)}
  {nextRequest : Request sorts X VarLabel next (.computation nextBeta)}
  (oldChecked : oldRequest.Checked) (nextChecked : nextRequest.Checked)
  (oldSites : OldIndex → Site.{m,u} (VarLabel := VarLabel) sorts (Registry))
  (nextSites : NewIndex → Site.{m,u} (VarLabel := VarLabel) sorts (Registry))
  (oldPosition : BetaSites oldSites) (nextPosition : BetaSites nextSites)
  (oldSite : oldSites oldPosition.val = oldChecked.site) (nextSite : nextSites nextPosition.val = nextChecked.site)
  (oldSpelling : NamesAtBeta (Token := Token) (withCompanions oldSites) (generatedPair oldSites oldPosition))
  (nextSpelling : NamesAtBeta (Token := Token) (withCompanions nextSites) (generatedPair nextSites nextPosition))
  (oldProvides : oldRequest.ProvidesInputs) (nextProvides : nextRequest.ProvidesInputs)

set_option hygiene false in
local notation "Caller" family:arg position:arg =>
  (((Allocated.appendedHeader (Token := Token) (withCompanions family) (Before)).signature.head
    (Allocated.appendedOp (withCompanions family) (Before) (generatedPair family position).beta)).inputs.scope)
set_option hygiene false in
local notation "OldNames" => variables earlier (withCompanions oldSites) (generatedPair oldSites oldPosition) oldSpelling
set_option hygiene false in
local notation "NextNames" => variables earlier (withCompanions nextSites) (generatedPair nextSites nextPosition) nextSpelling
set_option hygiene false in
local notation "OldLocals" => localTable printing oldChecked oldSites oldPosition oldSite oldSpelling
set_option hygiene false in
local notation "NextLocals" => localTable printing nextChecked nextSites nextPosition nextSite nextSpelling
set_option hygiene false in
local notation "OldTuple" => lexicalTuple printing oldChecked oldSites oldPosition oldSite oldProvides
set_option hygiene false in
local notation "NextTuple" => lexicalTuple printing nextChecked nextSites nextPosition nextSite nextProvides
set_option hygiene false in
local notation "OldCaptures" =>
  FunctionCaptures printing oldBeta oldChecked oldSites oldPosition oldSite oldSpelling oldProvides
set_option hygiene false in
local notation "NextCaptures" =>
  FunctionCaptures printing nextBeta nextChecked nextSites nextPosition nextSite nextSpelling nextProvides

variable (scope : ScopeMap ValueChart old next)
  (scopes : Caller oldSites oldPosition = Caller nextSites nextPosition)
  (names : HEq (OldNames) (NextNames))
  (locals : HEq (OldLocals) (NextLocals))
  (original : OldCaptures)

/-- Only the semantic proof of a selected capture is replayed at a
    new binding. The symbolic table is carried directly. -/
def BindingReplay : Prop :=
  ∀ (index : Nat) (closure : Closure (Before) (OldNames)) {first : Value old.context} {shifted : Value next.context},
    (OldLocals)[index]? = some none →
    original.functions index = some closure →
    old.locals[index]? = some first → next.locals[index]? = some shifted →
    ValueChart scope.change first shifted →
    Closure.Interprets (Before) (OldNames) environment external old.context (OldTuple) closure first →
    Closure.Interprets (Before) (NextNames) environment external next.context (NextTuple)
      (carryClosure scopes names closure) shifted

variable (replay : BindingReplay printing oldBeta nextBeta oldChecked nextChecked oldSites nextSites oldPosition
  nextPosition oldSite nextSite oldSpelling nextSpelling oldProvides nextProvides scope scopes names original)

include replay in
/-- At an actual captured index, compare the original and selected
    target bindings before replaying the representation. -/
theorem capture_binding_replays (index : Nat) (closure : Closure (Before) (OldNames))
    (omitted : (OldLocals)[index]? = some none) (selected : original.functions index = some closure) :
    ∃ first : Value old.context, ∃ shifted : Value next.context,
      old.locals[index]? = some first ∧ next.locals[index]? = some shifted ∧
      ValueChart scope.change first shifted ∧
      Closure.Interprets (Before) (NextNames) environment external next.context (NextTuple)
        (carryClosure scopes names closure) shifted := by
  obtain ⟨first, source, semantic⟩ := original.represented index closure omitted selected
  obtain ⟨shifted, target, chart⟩ := scope.locals.lookup source
  exact ⟨first, shifted, source, target, chart, replay index closure omitted selected source target chart semantic⟩

include locals in
/-- Construct the actual target's nonempty capture record. At each
    omitted slot the old representation provides a source binding.
    The proved scope alignment selects the corresponding target
    binding at that very lexical index. -/
def transportCaptures : NextCaptures where
  functions index := (original.functions index).map (carryClosure scopes names)
  pending index closure found := by
    obtain ⟨first, selected, rfl⟩ := Option.map_eq_some_iff.mp found
    exact carryClosure_pending scopes names first (original.pending index first selected)
  represented index closure hole found := by
    obtain ⟨first, selected, rfl⟩ := Option.map_eq_some_iff.mp found
    have omitted := hole_reflects scopes names locals index hole
    obtain ⟨_, shifted, _, target, _, semantic⟩ := capture_binding_replays printing oldBeta nextBeta
      oldChecked nextChecked oldSites nextSites oldPosition nextPosition oldSite nextSite oldSpelling nextSpelling
      oldProvides nextProvides scope scopes names original replay index first omitted selected
    exact ⟨shifted, target, semantic⟩

theorem transportCaptures_functions (index : Nat) :
    HEq (original.functions index)
      ((transportCaptures printing oldBeta nextBeta oldChecked nextChecked oldSites nextSites oldPosition nextPosition
        oldSite nextSite oldSpelling nextSpelling oldProvides nextProvides scope scopes names locals original replay).functions index) :=
  carryFunctions_exact scopes names (original.functions index)

/-- These are the very function choices consumed by the public
    capture-agreement check at the two actual beta occurrences. -/
theorem transportCaptures_functionsAt (index : Nat) :
    HEq (functionsAt printing (.computation oldBeta) oldChecked oldSites oldPosition oldSite
      oldSpelling oldProvides (some original) index)
      (functionsAt printing (.computation nextBeta) nextChecked nextSites nextPosition nextSite
        nextSpelling nextProvides
        (some (transportCaptures printing oldBeta nextBeta oldChecked nextChecked oldSites nextSites oldPosition nextPosition
          oldSite nextSite oldSpelling nextSpelling oldProvides nextProvides scope scopes names locals original replay)) index) :=
  transportCaptures_functions printing oldBeta nextBeta oldChecked nextChecked oldSites nextSites oldPosition nextPosition
    oldSite nextSite oldSpelling nextSpelling oldProvides nextProvides scope scopes names locals original replay index

end Native

end

end NatCubical.Glue.Sections.SignatureFormedMethodCaptureReplay
