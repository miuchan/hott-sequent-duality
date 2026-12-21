import CubicalSignatureNestedInheritedOperands

namespace NatCubical.Glue.Sections.SignatureNestedInheritedOperands

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureGeneratedComputations
open SignatureOutputInheritedMethodReader (Printing)
open SignatureIntrinsicBoundaries (Local Symbolic Related Realizes)
open SignatureOutputInferredSites (Request)
open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureAppendedComputationGuards (variables variableNamed)
open SignatureSurface (Synthesized)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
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
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable {state : State.{u} Value} {source : Occurrence Registry}
  {reading : ReadingWithOutput environment external full supplier Adapter output state.locals source}
  {request : Request sorts X VarLabel state reading} (checked : request.Checked)
  {Index : Type m} (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts Registry)
  (position : BetaSites sites) (atSite : sites position.val = checked.site)

set_option hygiene false in
local notation "Expanded" => withCompanions sites
set_option hygiene false in
local notation "Pair" => generatedPair sites position
set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded (Before)
set_option hygiene false in
local notation "Beta" => Allocated.appendedOp (Token := Token) Expanded (Before) (Pair).beta
set_option hygiene false in
local notation "TargetArity" => ((Joined).signature.head Beta).inputs

variable (spelling : NamesAtBeta (Token := Token) Expanded Pair)

set_option hygiene false in
local notation "Variables" => variables earlier Expanded Pair spelling

include atSite in
private theorem selected_site :
    Expanded (Pair).beta = checked.site := by
  rw [generated_beta]
  exact atSite

include atSite in
theorem actual_arity :
    TargetArity = checked.site.parameters.inputs :=
  (congrArg Head.inputs (Allocated.appended_head_exact (Token := Token) Expanded (Before) (Pair).beta)).trans
    (congrArg (fun site => site.parameters.inputs) (selected_site printing checked sites position atSite))

/-- Use the same dependent slot as in the actual appended operation. -/
def localSlot (raw : checked.trace.final.Scope) : (TargetArity).scope.Variable :=
  cast (congrArg (fun arity : Arity J => arity.scope.Variable)
    (actual_arity printing checked sites position atSite).symm) (checked.trace.typedSlot raw)

def localEntry (raw : checked.trace.final.Scope) : Local (Before) Variables :=
  let slot := localSlot printing checked sites position atSite raw
  let selected := variableNamed earlier Expanded Pair spelling slot
  ⟨_, _, Symbolic.ofVariable selected.val slot selected.property⟩

def localAt (index : Nat) : Option (Local (Before) Variables) :=
  (checked.trace.final.names.lookup (request.labels.print index)).map
    (localEntry printing checked sites position atSite spelling)

/-- All absolute source indices are retained. Erased or omitted
    entries contribute a hole instead of shifting any other index. -/
def localTable : List (Option (Local (Before) Variables)) :=
  List.ofFn fun index : Fin state.locals.length => localAt printing checked sites position atSite spelling index.val

theorem localTable_length :
    (localTable printing checked sites position atSite spelling).length = state.locals.length :=
  List.length_ofFn

theorem localTable_at (index : Nat) (inside : index < state.locals.length) :
    (localTable printing checked sites position atSite spelling)[index]? =
      some (localAt printing checked sites position atSite spelling index) := by
  simp only [localTable, List.getElem?_ofFn, dite_eq_left inside]

theorem localTable_hole (index : Nat) (inside : index < state.locals.length)
    (missing : checked.trace.final.names.lookup (request.labels.print index) = none) :
    (localTable printing checked sites position atSite spelling)[index]? = some none := by
  rw [localTable_at printing checked sites position atSite spelling index inside]
  rw [localAt, missing]
  rfl

variable (provides : request.ProvidesInputs)

/-- The same original tuple, in the actual beta operation's dependent
    input profile. -/
def lexicalTuple : (TargetArity).scope.Env Y :=
  (actual_arity printing checked sites position atSite).symm ▸ checked.operandTuple provides

private theorem observe_retagged_slot {first next : Arity J} (same : first = next)
    (slot : next.scope.Variable) (tuple : next.scope.Env Y)
    (core : Synthesized state.context)
    (observed : (environment.host state.context).operand core (tuple slot)) :
    let moved := cast (congrArg (fun arity : Arity J => arity.scope.Variable) same.symm) slot
    (environment.host state.context).operand core ((same.symm ▸ tuple : first.scope.Env Y) moved) := by
  cases same
  exact observed

private theorem actual_origin (index : Nat) (raw : checked.trace.final.Scope)
    (found : checked.trace.final.names.lookup (request.labels.print index) = some raw) :
    checked.trace.final.origin (checked.trace.rawSlot (checked.trace.typedSlot raw)) = index := by
  have named := (checked.trace.final.names.exact (request.labels.print index) raw).mp found
  have prints := (checked.trace.inferred_names (request.labels.print index) raw).mp named
  exact (congrArg checked.trace.final.origin (checked.trace.raw_typed raw)).trans (request.labels.injective prints).symm

/-- The inferred name itself supplies the original in-scope index,
    so callers need no separate bound on a successful local lookup. -/
theorem inferred_name_local (index : Nat) (raw : checked.trace.final.Scope)
    (found : checked.trace.final.names.lookup (request.labels.print index) = some raw) :
    state.locals[index]? = some (checked.inputOrigin (checked.trace.typedSlot raw)).value := by
  have same := actual_origin printing checked index raw found
  exact (congrArg (fun place => state.locals[place]?) same).symm.trans
    (checked.inputOrigin (checked.trace.typedSlot raw)).found

theorem localTable_lookup (index : Nat) (raw : checked.trace.final.Scope)
    (found : checked.trace.final.names.lookup (request.labels.print index) = some raw) :
    (localTable printing checked sites position atSite spelling)[index]? =
      some (some (localEntry printing checked sites position atSite spelling raw)) := by
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp (inferred_name_local printing checked index raw found)
  rw [localTable_at printing checked sites position atSite spelling index inside]
  rw [localAt, found]
  rfl

theorem localTable_eq_some_iff (index : Nat) (entry : Local (Before) Variables) :
    (localTable printing checked sites position atSite spelling)[index]? = some (some entry) ↔
      ∃ raw : checked.trace.final.Scope,
        checked.trace.final.names.lookup (request.labels.print index) = some raw ∧
        localEntry printing checked sites position atSite spelling raw = entry := by
  constructor
  · intro found
    by_cases inside : index < state.locals.length
    · rw [localTable_at printing checked sites position atSite spelling index inside] at found
      exact Option.map_eq_some_iff.mp (Option.some.inj found)
    · rw [localTable, List.getElem?_ofFn, dite_eq_right inside] at found
      cases found
  · rintro ⟨raw, found, rfl⟩
    exact localTable_lookup printing checked sites position atSite spelling index raw found

private theorem related_hit (index : Nat) (raw : checked.trace.final.Scope)
    (found : checked.trace.final.names.lookup (request.labels.print index) = some raw) :
    ∃ value, state.locals[index]? = some value ∧
      Realizes (Before) Variables environment state.context
        (lexicalTuple printing checked sites position atSite provides)
        (localEntry printing checked sites position atSite spelling raw).2.2 value := by
  let typed := checked.trace.typedSlot raw
  let source := checked.inputOrigin typed
  let target := localSlot printing checked sites position atSite raw
  let tuple := checked.operandTuple provides
  obtain ⟨_, erased, observed⟩ := checked.operand_exact provides typed
  have fromSlot : state.locals[index]? = some source.value :=
    inferred_name_local printing checked index raw found
  refine ⟨source.value, fromSlot, (lexicalTuple printing checked sites position atSite provides) target,
    .var target, source.core, erased, ?_⟩
  exact observe_retagged_slot (actual_arity printing checked sites position atSite) typed tuple source.core observed

/-- Every represented old local denotes the exact inferred operand
    at its original source index in the actual beta tuple. -/
theorem localTable_related :
    Related (Before) Variables environment state.context (lexicalTuple printing checked sites position atSite provides)
      (localTable printing checked sites position atSite spelling) state.locals := by
  intro index entry found
  obtain ⟨raw, foundRaw, rfl⟩ :=
    (localTable_eq_some_iff printing checked sites position atSite spelling index entry).mp found
  exact related_hit printing checked sites position atSite spelling provides index raw foundRaw

end
end NatCubical.Glue.Sections.SignatureNestedInheritedOperands
