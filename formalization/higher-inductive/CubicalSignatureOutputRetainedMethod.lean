import CubicalSignatureOutputInferredSites
import CubicalSignatureAppendedComputationAssembly

namespace NatCubical.Glue.Sections.SignatureOutputRetainedMethod

open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (Synthesized)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations
open SignatureOutputInferredSites (Request)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {X : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

section Fit

variable {state : State.{u} Value} {source : Occurrence registry}
  {reading : ReadingWithOutput environment external full supplier Adapter output state.locals source}
  {request : Request sorts X VarLabel state reading} (checked : request.Checked)

abbrev Slot := checked.site.parameters.inputs.scope.Variable

def slotProfile (slot : Slot checked) : J.Obj × Nat :=
  (checked.site.parameters.inputs.scope.sort slot, checked.site.parameters.inputs.scope.cube slot)

abbrev upperProfile := (checked.site.resultSort, request.parameter.1)

/-- A local method must be the actual retained lexical slot, with the
    sort and rank of the upper beta endpoint. -/
structure Fit (index : Nat) where
  slot : Slot checked
  origin : checked.trace.final.origin (checked.trace.rawSlot slot) = index
  profile : slotProfile checked slot = upperProfile checked

private theorem Fit.same_slot {index : Nat} {first next : Fit checked index}
    (same : first.slot = next.slot) : first = next := by
  cases first
  cases next
  cases same
  rfl

private theorem found_origin (index : Nat) (raw : checked.trace.final.Scope)
    (found : checked.trace.final.names.lookup (request.labels.print index) = some raw) :
    checked.trace.final.origin (checked.trace.rawSlot (checked.trace.typedSlot raw)) = index := by
  have named := (checked.trace.final.names.exact (request.labels.print index) raw).mp found
  have correct := (checked.trace.inferred_names (request.labels.print index) raw).mp named
  exact (congrArg checked.trace.final.origin (checked.trace.raw_typed raw)).trans (request.labels.injective correct).symm

/-- Use the actual inferred name table and decide the sort and degree
    at its typed slot. The accepted fit does not come from the caller. -/
def findFit (index : Nat) : Option (Fit checked index) :=
  letI := request.sortEq
  (checked.trace.final.names.lookup (request.labels.print index)).attach.bind fun raw =>
    let slot := checked.trace.typedSlot raw.val
    if same : slotProfile checked slot = upperProfile checked then
      some ⟨slot, found_origin checked index raw.val raw.property, same⟩ else none

theorem findFit_replay {index : Nat} (fit : Fit checked index) : findFit checked index = some fit := by
  let raw := checked.trace.rawSlot fit.slot
  have spelled := (checked.trace.inferred_names (request.labels.print index) raw).mpr
    (congrArg request.labels.print fit.origin).symm
  have found := (checked.trace.final.names.exact (request.labels.print index) raw).mpr spelled
  unfold findFit
  rw [Option.attach_eq_some _ ⟨raw, found⟩, Option.bind_some]
  have same : checked.trace.typedSlot raw = fit.slot := checked.trace.typed_raw fit.slot
  dsimp only
  have profile : slotProfile checked (checked.trace.typedSlot raw) = upperProfile checked :=
    (congrArg (slotProfile checked) same).trans fit.profile
  rw [dite_eq_left profile]
  exact congrArg some (Fit.same_slot checked same)

theorem findFit_iff (index : Nat) :
    (findFit checked index).isSome ↔ Nonempty (Fit checked index) := by
  constructor
  · intro supplied
    exact ⟨(findFit checked index).get supplied⟩
  · rintro ⟨fit⟩
    exact Option.isSome_of_eq_some (findFit_replay checked fit)

theorem reject_profile (index : Nat) (raw : checked.trace.final.Scope)
    (found : checked.trace.final.names.lookup (request.labels.print index) = some raw)
    (wrong : slotProfile checked (checked.trace.typedSlot raw) ≠ upperProfile checked) :
    findFit checked index = none := by
  unfold findFit
  rw [Option.attach_eq_some _ ⟨raw, found⟩, Option.bind_some]
  exact dite_eq_right wrong

end Fit

section ActualMethod

open SignatureBasedJReplay (CheckedBetaWithOutput coreReadWithOutput)

variable {state : State.{u} Value} {center motive : SignatureCompleteTerms.Raw registry}
  {index : Nat} {value : Value state.context}
  (beta : CheckedBetaWithOutput registry environment external full supplier Adapter output
    state.locals center motive (.localVar index) value)
  {request : Request sorts X VarLabel state (.computation beta)} (checked : request.Checked)
  (fit : Fit checked index)

theorem method_core_exact :
    beta.inputs.methodValue = (checked.inputOrigin fit.slot).core := by
  have seen := beta.inputs.methodRead
  change (state.locals[index]?).bind Value.eraseCore = some beta.inputs.methodValue at seen
  let source := checked.inputOrigin fit.slot
  have found : state.locals[index]? = some source.value :=
    (congrArg (fun i => state.locals[i]?) fit.origin).symm.trans source.found
  rw [found, Option.bind_some, source.read] at seen
  exact (Option.some.inj seen).symm

/-- The retained slot represents the actual method in the original
    recursive beta check, at that slot's actual operand cube. -/
theorem retained_method_operand (provides : request.ProvidesInputs) :
    (environment.host state.context).operand beta.inputs.methodValue (checked.operandTuple provides fit.slot) :=
  (method_core_exact beta checked fit).symm ▸ (checked.operand_exact provides fit.slot).2.2


section GuardedAppend

open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta)
open SignatureGeneratedComputationGuards (NamesAtBeta Pairing)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureAppendedComputationGuards (variables variableNamed)

variable {Token Index : Type m} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
  (position : Index) (atSite : sites position = checked.site)

set_option hygiene false in
local notation "Expanded" => withCompanions sites
set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded earlier.compiled.headers

def betaPosition : BetaSites sites :=
  ⟨position, by rw [atSite]; trivial⟩

abbrev pair := generatedPair sites (betaPosition beta checked sites position atSite)

set_option hygiene false in
local notation "Pair" => pair beta checked sites position atSite

theorem beta_site_exact : Expanded (Pair).beta = checked.site := by
  unfold pair
  rw [generated_beta]
  exact atSite

theorem method_source_exact : (Pair).method = .localVar index := by
  have same : (Expanded (Pair).beta).source = .jBeta center motive (.localVar index) :=
    congrArg Site.source (beta_site_exact beta checked sites position atSite)
  exact (Occurrence.jBeta.inj ((Pair).source.symm.trans same)).2.2

private theorem raw_slots :
    ((Allocated.table (Token := Token) Expanded).rawLayout (Allocated.rawOp Expanded (Pair).beta)).Slot =
    (((checked.trace.parameters.emit (Token := Token) checked.site.resultToken checked.site.degree).layout .empty
      (checked.trace.parameters.rawChoice checked.site.resultToken checked.site.degree))).Slot := by
  unfold pair
  rw [generated_beta]
  change (((sites position).parameters.emit (Token := Token) (sites position).resultToken (sites position).degree).layout .empty
      ((sites position).parameters.rawChoice (sites position).resultToken (sites position).degree)).Slot = _
  rw [atSite]
  rfl

private def retagNames {A B : Type m} (same : A = B) (names : Names VarLabel B)
    (spelling : ∀ slot : B, {name : VarLabel // names.denotes name slot}) :
    (retagged : Names VarLabel A) × (∀ slot : A, {name : VarLabel // retagged.denotes name slot}) := by
  cases same
  exact ⟨names, spelling⟩

/-- The original inferred trace supplies the name and token at every
    raw slot of the actual generated beta operation. -/
def naming : NamesAtBeta (Token := Token) Expanded Pair :=
  let tokens := retagNames (raw_slots (Token := Token) beta checked sites position atSite)
    (checked.trace.emittedNames checked.site.resultToken checked.site.degree)
    (fun slot => ⟨request.labels.print (checked.trace.emittedOrigin checked.site.resultToken checked.site.degree slot),
      (checked.trace.emitted_name_exact checked.site.resultToken checked.site.degree _ slot).mpr rfl⟩)
  ⟨tokens.1, tokens.2⟩

set_option hygiene false in
local notation "NamesAt" => naming (Token := Token) beta checked sites position atSite

set_option hygiene false in
local notation "Operation" => Allocated.appendedOp (Token := Token) Expanded earlier.compiled.headers (Pair).beta

private theorem beta_inputs :
    ((Joined).signature.head (Operation)).inputs = checked.site.parameters.inputs :=
  (congrArg Head.inputs (Allocated.appended_head_exact (Token := Token) Expanded earlier.compiled.headers (Pair).beta)).trans
    (congrArg (fun site => site.parameters.inputs) (beta_site_exact beta checked sites position atSite))

def targetSlot : ((Joined).signature.head (Operation)).inputs.scope.Variable :=
  cast (congrArg (fun arity : Arity J => arity.scope.Variable) (beta_inputs beta checked earlier sites position atSite).symm)
    fit.slot

private theorem slot_retag {fst snd : Arity J} (same : fst = snd) (slot : snd.scope.Variable) :
    let target := cast (congrArg (fun arity : Arity J => arity.scope.Variable) same.symm) slot
    (fst.scope.sort target, fst.scope.cube target) = (snd.scope.sort slot, snd.scope.cube slot) := by
  cases same
  rfl

private theorem nominalProfile :
    slotProfile checked fit.slot = ((Pair).sort, (Pair).degree) :=
  fit.profile.trans (congrArg (fun site => (site.resultSort, site.parameter.1))
    (beta_site_exact beta checked sites position atSite).symm)

theorem targetProfile :
    let slot := targetSlot beta checked fit earlier sites position atSite
    (((Joined).signature.head (Operation)).inputs.scope.sort slot,
      ((Joined).signature.head (Operation)).inputs.scope.cube slot) = ((Pair).sort, (Pair).degree) :=
  (slot_retag (beta_inputs beta checked earlier sites position atSite) fit.slot).trans
    (nominalProfile beta checked fit sites position atSite)

set_option hygiene false in
local notation "Variables" => variables earlier Expanded Pair NamesAt

private def upperAt {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
    (header : Table.Checked sorts (Table.append earlier.table (Allocated.table (Token := Token) Expanded)))
    (slot : scope.Variable) (token : VarLabel) (named : names.denotes token slot)
    (profile : J.Obj × Nat) (exactProfile : (scope.sort slot, scope.cube slot) = profile) :
    Symbolic header names profile.1 profile.2 :=
  cast (congrArg (fun grade : J.Obj × Nat => Symbolic header names grade.1 grade.2) exactProfile)
    (Symbolic.ofVariable token slot named)

def upperWithSpelling (spelling : NamesAtBeta (Token := Token) Expanded Pair) :
    Symbolic (Joined) (variables earlier Expanded Pair spelling) (Pair).sort (Pair).degree :=
  let slot := targetSlot beta checked fit earlier sites position atSite
  let printed := variableNamed earlier Expanded Pair spelling slot
  upperAt earlier sites (Joined) slot printed.val printed.property ((Pair).sort, (Pair).degree)
    (targetProfile beta checked fit earlier sites position atSite)

def upper :
    Symbolic (Joined) Variables (Pair).sort (Pair).degree :=
  upperWithSpelling beta checked fit earlier sites position atSite NamesAt

private theorem upperAt_licensed {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
    (header : Table.Checked sorts (Table.append earlier.table (Allocated.table (Token := Token) Expanded)))
    (slot : scope.Variable) (token : VarLabel) (named : names.denotes token slot)
    (profile : J.Obj × Nat) (exactProfile : (scope.sort slot, scope.cube slot) = profile)
    (domains : Signature.Domains header.signature)
    (available : DemandTest (header.signature.profile C) scope → Prop) :
    (upperAt earlier sites header slot token named profile exactProfile).code.Licensed domains C available := by
  cases exactProfile
  exact .var slot

theorem upperWithSpelling_licensed (spelling : NamesAtBeta (Token := Token) Expanded Pair)
    (domains : Signature.Domains (Joined).signature)
    (available : DemandTest ((Joined).signature.profile C) ((Joined).signature.head (Operation)).inputs.scope → Prop) :
    (upperWithSpelling beta checked fit earlier sites position atSite spelling).code.Licensed domains C available := by
  let slot := targetSlot beta checked fit earlier sites position atSite
  let printed := variableNamed earlier Expanded Pair spelling slot
  exact upperAt_licensed earlier sites (Joined) slot printed.val printed.property
    ((Pair).sort, (Pair).degree) (targetProfile beta checked fit earlier sites position atSite) domains available

theorem upper_licensed (domains : Signature.Domains (Joined).signature)
    (available : DemandTest ((Joined).signature.profile C) ((Joined).signature.head (Operation)).inputs.scope → Prop) :
    (upper beta checked fit earlier sites position atSite).code.Licensed domains C available :=
  upperWithSpelling_licensed beta checked fit earlier sites position atSite NamesAt domains available

private theorem upperAt_term {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
    (header : Table.Checked sorts (Table.append earlier.table (Allocated.table (Token := Token) Expanded)))
    (slot : scope.Variable) (token : VarLabel) (named : names.denotes token slot)
    (profile : J.Obj × Nat) (exactProfile : (scope.sort slot, scope.cube slot) = profile) :
    (upperAt earlier sites header slot token named profile exactProfile).term = .var token := by
  cases exactProfile
  rfl

theorem upper_term :
    (upper beta checked fit earlier sites position atSite).term =
      .var (variableNamed earlier Expanded Pair NamesAt (targetSlot beta checked fit earlier sites position atSite)).val := by
  let slot := targetSlot beta checked fit earlier sites position atSite
  let printed := variableNamed earlier Expanded Pair NamesAt slot
  exact upperAt_term earlier sites (Joined) slot printed.val printed.property
    ((Pair).sort, (Pair).degree) (targetProfile beta checked fit earlier sites position atSite)

def inferUpperWithSpelling (spelling : NamesAtBeta (Token := Token) Expanded Pair) :
    Option (Symbolic (Joined) (variables earlier Expanded Pair spelling) (Pair).sort (Pair).degree) :=
  (findFit checked index).map fun located => upperWithSpelling beta checked located earlier sites position atSite spelling

def inferUpper : Option (Symbolic (Joined) Variables (Pair).sort (Pair).degree) :=
  inferUpperWithSpelling beta checked earlier sites position atSite NamesAt

theorem inferUpperWithSpelling_eq_some_iff (spelling : NamesAtBeta (Token := Token) Expanded Pair)
    (named : Symbolic (Joined) (variables earlier Expanded Pair spelling) (Pair).sort (Pair).degree) :
    inferUpperWithSpelling beta checked earlier sites position atSite spelling = some named ↔
      ∃ located : Fit checked index, upperWithSpelling beta checked located earlier sites position atSite spelling = named := by
  unfold inferUpperWithSpelling
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨located, _, encoded⟩
    exact ⟨located, encoded⟩
  · rintro ⟨located, encoded⟩
    exact ⟨located, findFit_replay checked located, encoded⟩

theorem inferUpper_eq_some_iff (named : Symbolic (Joined) Variables (Pair).sort (Pair).degree) :
    inferUpper beta checked earlier sites position atSite = some named ↔
      ∃ located : Fit checked index, upper beta checked located earlier sites position atSite = named :=
  inferUpperWithSpelling_eq_some_iff beta checked earlier sites position atSite NamesAt named

theorem inferUpperWithSpelling_licensed (spelling : NamesAtBeta (Token := Token) Expanded Pair)
    {named : Symbolic (Joined) (variables earlier Expanded Pair spelling) (Pair).sort (Pair).degree}
    (found : inferUpperWithSpelling beta checked earlier sites position atSite spelling = some named)
    (domains : Signature.Domains (Joined).signature)
    (available : DemandTest ((Joined).signature.profile C) ((Joined).signature.head (Operation)).inputs.scope → Prop) :
    named.code.Licensed domains C available := by
  obtain ⟨located, rfl⟩ := (inferUpperWithSpelling_eq_some_iff beta checked earlier sites position atSite spelling named).mp found
  exact upperWithSpelling_licensed beta checked located earlier sites position atSite spelling domains available

theorem inferUpper_licensed {named : Symbolic (Joined) Variables (Pair).sort (Pair).degree}
    (found : inferUpper beta checked earlier sites position atSite = some named)
    (domains : Signature.Domains (Joined).signature)
    (available : DemandTest ((Joined).signature.profile C) ((Joined).signature.head (Operation)).inputs.scope → Prop) :
    named.code.Licensed domains C available :=
  inferUpperWithSpelling_licensed beta checked earlier sites position atSite NamesAt found domains available

/-- The entire inferred tuple is transported along the checked input
    profile of the actual installed beta operation. -/
def targetTuple {Z : Diagram.{m,m,m} J} (tuple : checked.site.parameters.inputs.scope.Env Z) :
    ((Joined).signature.head (Operation)).inputs.scope.Env Z :=
  (beta_inputs beta checked earlier sites position atSite).symm ▸ tuple

/-- The retained method cube uses only the comparison between the
    actual typed slot grade and the original upper endpoint grade. -/
def upperSlotValue {Z : Diagram.{m,m,m} J} (tuple : checked.site.parameters.inputs.scope.Env Z) :
    (Z.carrier (Pair).sort).At (Pair).degree :=
  cast (congrArg (fun grade : J.Obj × Nat => (Z.carrier grade.1).At grade.2)
    (nominalProfile beta checked fit sites position atSite)) (tuple fit.slot)

private theorem upperAt_evaluates {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
    (header : Table.Checked sorts (Table.append earlier.table (Allocated.table (Token := Token) Expanded)))
    {Z : Diagram.{m,m,m} J} (targetRows : DemandInterpretation (header.signature.profile C) Z)
    (env : scope.Env Z) (slot : scope.Variable)
    (token : VarLabel) (named : names.denotes token slot)
    (grade : J.Obj × Nat) (profile : (scope.sort slot, scope.cube slot) = grade) :
    DemandTerm.Eval targetRows env ((upperAt earlier sites header slot token named grade profile).code.lower C)
      (cast (congrArg (fun stages : J.Obj × Nat => (Z.carrier stages.1).At stages.2) profile) (env slot)) := by
  cases profile
  exact .var slot

private theorem retagged_cube {Z : Diagram.{m,m,m} J} {first next : Arity J} (same : first = next)
    (slot : next.scope.Variable) (tuple : next.scope.Env Z)
    (grade : J.Obj × Nat) (profile : (next.scope.sort slot, next.scope.cube slot) = grade) :
    let moved := cast (congrArg (fun arity : Arity J => arity.scope.Variable) same.symm) slot
    cast (congrArg (fun stages : J.Obj × Nat => (Z.carrier stages.1).At stages.2)
      ((slot_retag same slot).trans profile)) ((same.symm ▸ tuple : first.scope.Env Z) moved) =
      cast (congrArg (fun stages : J.Obj × Nat => (Z.carrier stages.1).At stages.2) profile) (tuple slot) := by
  cases same
  rfl

/-- The generated upper variable evaluates to the original retained
    method cube in the same typed tuple, with no row computation or
    guard carried as a premise. -/
theorem upperWithSpelling_evaluates {Z : Diagram.{m,m,m} J}
    (spelling : NamesAtBeta (Token := Token) Expanded Pair)
    (targetRows : DemandInterpretation ((Joined).signature.profile C) Z)
    (tuple : checked.site.parameters.inputs.scope.Env Z) :
    DemandTerm.Eval targetRows (targetTuple beta checked earlier sites position atSite tuple)
      ((upperWithSpelling beta checked fit earlier sites position atSite spelling).code.lower C)
      (upperSlotValue beta checked fit sites position atSite tuple) := by
  let slot := targetSlot beta checked fit earlier sites position atSite
  let printed := variableNamed earlier Expanded Pair spelling slot
  let env := targetTuple beta checked earlier sites position atSite tuple
  let grade := targetProfile beta checked fit earlier sites position atSite
  have reads := upperAt_evaluates earlier sites (Joined) targetRows env slot printed.val printed.property
    ((Pair).sort, (Pair).degree) grade
  have same : cast (congrArg (fun stages : J.Obj × Nat => (Z.carrier stages.1).At stages.2) grade) (env slot) =
      upperSlotValue beta checked fit sites position atSite tuple :=
    retagged_cube (beta_inputs beta checked earlier sites position atSite)
      fit.slot tuple ((Pair).sort, (Pair).degree) (nominalProfile beta checked fit sites position atSite)
  exact same ▸ reads

theorem upper_evaluates {Z : Diagram.{m,m,m} J}
    (targetRows : DemandInterpretation ((Joined).signature.profile C) Z)
    (tuple : checked.site.parameters.inputs.scope.Env Z) :
    DemandTerm.Eval targetRows (targetTuple beta checked earlier sites position atSite tuple)
      ((upper beta checked fit earlier sites position atSite).code.lower C)
      (upperSlotValue beta checked fit sites position atSite tuple) :=
  upperWithSpelling_evaluates beta checked fit earlier sites position atSite NamesAt targetRows tuple

end GuardedAppend

end ActualMethod

end
end NatCubical.Glue.Sections.SignatureOutputRetainedMethod
