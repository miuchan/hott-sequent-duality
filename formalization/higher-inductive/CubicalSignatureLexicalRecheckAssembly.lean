import CubicalSignatureAdmittedLexicalReplay
import CubicalSignatureRecheckedInference
import CubicalSignatureSymbolicClosures
import CubicalSignatureLexicalChartReindex

namespace NatCubical.Glue.Sections.SignatureLexicalRecheckAssembly

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ConstructorOperands
open LedgerIteration
open InfinitaryOperands (Slot)
open SignatureIdentityCompiler (Context Binder)
open SignatureSurface
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (Aligned ScopeMap ValueRelation ExternalDomainReplay EdgeReplay RespectsBasedLocals)
open SignatureBasedSourceReindex (binderOf forgetMap forgetLift)
open SignatureLexicalChartReindex (MemberChart)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput readWithOutput_exact)
open SignatureCompleteTerms (Raw Supplier OutputReader)
open SignatureRecheckedInference (OccurrenceRechecks)
open SignatureBasedSourceRecheck (TargetRecheck)
open SignatureReplayAdmission (ReachedScope unrestricted)
open SignatureNestedInfinitary (Resolved Attempts)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget records (domains.templates C))
  (supplier : Supplier registry environment Value) (output : OutputReader environment Value)
  (values : ValueRelation.{u}) (cores : CoreRelation.{u})

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Check" => SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "Identity" => environment.localCompiler.identity
set_option hygiene false in
local notation "Source" => Raw registry
set_option hygiene false in
local notation "Scope" => ScopeMap values

/-- Only the square actually selected for the checked external token
is used for rechecking the small product formed over that domain. -/
def ExternalFormationReplay : Prop :=
  ∀ {old next : State.{u} Value} (scope : Scope old next) {token : Nat}
    {first : Fibrant.{u+1,u} old.context}, external.domain old.context token = some first →
    ∃ shifted, external.domain next.context token = some shifted ∧
      ∃ over : FamilyMap shifted.family.projection first.family.projection scope.change,
        Nonempty over.Lift ∧ ∀ {body : Synthesized first.family.total} {nextBody : Synthesized shifted.family.total},
          cores over.value body nextBody →
            ReadAgrees (cores scope.change) (productCode first body) (productCode shifted nextBody)

theorem ExternalFormationReplay.domainReplay (replay : ExternalFormationReplay external values cores) :
    ExternalDomainReplay values external.domain external.domain := by
  intro old next scope token first found
  obtain ⟨shifted, checked, over, pulled, _⟩ := replay scope found
  exact ⟨shifted, checked, over, pulled⟩

theorem ExternalFormationReplay.of_components (domains : ExternalDomainReplay values external.domain external.domain)
    (product : ∀ {old next : State.{u} Value} (scope : Scope old next)
      {first : Fibrant.{u+1,u} old.context} {shifted : Fibrant.{u+1,u} next.context}
      (over : FamilyMap shifted.family.projection first.family.projection scope.change),
      Nonempty over.Lift → ∀ {body : Synthesized first.family.total} {nextBody : Synthesized shifted.family.total},
        cores over.value body nextBody → ReadAgrees (cores scope.change) (productCode first body) (productCode shifted nextBody)) :
    ExternalFormationReplay external values cores := by
  intro old next scope token first found
  obtain ⟨shifted, checked, over, pulled⟩ := domains scope found
  exact ⟨shifted, checked, over, pulled, product scope over pulled⟩

/-- Compare the actual primitive reads and applications. Recursive
children and local binding are handled by the assembly theorem. -/
structure PrimitiveRules : Prop where
  core : CoreReads values cores
  weakening : ScopeMap.RespectsWeakening values
  externalFormation : ExternalFormationReplay external values cores
  global : ∀ {old next : State.{u} Value} (scope : Scope old next) name,
    ReadAgrees (cores scope.change) ((Identity).lookup old.context name) ((Identity).lookup next.context name)
  finiteCall : ∀ {old next : State.{u} Value} (scope : Scope old next) (head : Nat) (labels : List Nat) {count : Nat}
    (first : Fin count → Synthesized old.context) (shifted : Fin count → Synthesized next.context),
    (∀ slot, cores scope.change (first slot) (shifted slot)) →
    ReadAgrees (cores scope.change) (environment.localCompiler.constructor old.context ⟨head, labels, count, first⟩)
      (environment.localCompiler.constructor next.context ⟨head, labels, count, shifted⟩)
  call : ∀ {old next : State.{u} Value} (scope : Scope old next) {head labels} (resolved : Resolved registry head labels)
    (written : Slot resolved.val → Source) (first : Attempts old.context resolved.val) (shifted : Attempts next.context resolved.val),
    (∀ slot, ReadAgrees (cores scope.change) (first slot) (shifted slot)) →
    ReadAgrees (values scope.change)
      ((supplier.node old.context old.locals head labels resolved written first).bind output)
      ((supplier.node next.context next.locals head labels resolved written shifted).bind output)
  memberIdentity : ∀ {old next : State.{u} Value} (scope : Scope old next)
    {first last : Synthesized old.context} {newFirst newLast : Synthesized next.context},
    cores scope.change first newFirst → cores scope.change last newLast →
    ReadAgrees (cores scope.change) (identityCode (Identity) first last) (identityCode (Identity) newFirst newLast)
  reflexivity : ∀ {old next : State.{u} Value} (scope : Scope old next)
    {first : Synthesized old.context} {shifted : Synthesized next.context}, cores scope.change first shifted →
      ReadAgrees (cores scope.change) (Binding.reflectReflexivity first) (Binding.reflectReflexivity shifted)
  externalApply : ∀ {old next : State.{u} Value} (scope : Scope old next) {first : Value old.context} {shifted : Value next.context},
    values scope.change first shifted → ∀ token,
      ReadAgrees (values scope.change) (SignatureSymbolicClosures.nativeSmallApply external first token)
        (SignatureSymbolicClosures.nativeSmallApply external shifted token)
  positiveApply : ∀ {old next : State.{u} Value} (scope : Scope old next)
    {function argument : Value old.context} {newFunction newArgument : Value next.context},
    values scope.change function newFunction → values scope.change argument newArgument →
      ReadAgrees (values scope.change) (Value.positiveApply (Identity) function argument)
        (Value.positiveApply (Identity) newFunction newArgument)
  externalLargeApply : ∀ {old next : State.{u} Value} (scope : Scope old next) {first : Value old.context} {shifted : Value next.context},
    values scope.change first shifted → ∀ token,
      ReadAgrees (values scope.change) (Value.externalLargeApply external first token) (Value.externalLargeApply external shifted token)

/-- A client may supply already paired native based reads. The
recursive interface below derives them from proper child rechecks. -/
structure Rules : Prop extends PrimitiveRules registry environment external supplier output values cores where
  based : OccurrenceRechecks registry environment external full supplier output values

set_option hygiene false in
local notation "Laws" => Rules registry environment external full supplier output values cores

theorem Rules.externalDomain (laws : Laws) : ExternalDomainReplay values external.domain external.domain :=
  ExternalFormationReplay.domainReplay external values cores laws.externalFormation

def Replay (source : Source) : Prop :=
  ∀ {old next : State.{u} Value} (scope : Scope old next),
    ReadAgrees (values scope.change) (Check old.context old.locals source) (Check next.context next.locals source)

set_option hygiene false in
local notation "Replays" => Replay registry environment external full supplier output values

def CoreReplay (source : Source) : Prop :=
  ∀ {old next : State.{u} Value} (scope : Scope old next),
    ReadAgrees (cores scope.change) ((Check old.context old.locals source).bind Value.eraseCore)
      ((Check next.context next.locals source).bind Value.eraseCore)

set_option hygiene false in
local notation "CoreReplays" => CoreReplay registry environment external full supplier output values cores

/-- Recheck one actual native reading of an occurrence, at its reached scope. -/
def RecheckAt (occurrence : Occurrence registry) : Prop :=
  ∀ {old next : State.{u} Value} (scope : Scope old next)
    (selected : ReadingWithOutput environment external full supplier Adapter output old.locals occurrence),
    ∃ checked : TargetRecheck (before := old) (after := next) scope.change selected,
      values scope.change selected.lexicalValue checked.reading.lexicalValue

set_option hygiene false in
local notation "Rechecks" => RecheckAt registry environment external full supplier output values

/-- Based syntax consumes evidence for each proper child. The motive
rule opens its own binder before invoking the child replayer. -/
structure BasedRecursion : Prop where
  eliminate : ∀ point motive method endpoint proof,
    CoreReplays point → CoreReplays motive → CoreReplays method → CoreReplays endpoint → CoreReplays proof →
      Rechecks (.j point motive method endpoint proof)
  compute : ∀ point motive method,
    CoreReplays point → CoreReplays motive → CoreReplays method → Rechecks (.jBeta point motive method)

set_option hygiene false in
local notation "Primitive" => PrimitiveRules registry environment external supplier output values cores

theorem Replay.toCoreReplay {source : Source} (replay : Replays source) (core : CoreReads values cores) : CoreReplays source :=
  fun scope => (replay scope).bind fun _ _ related => core.erase related

private theorem admit_primitives (laws : Primitive) :
    SignatureAdmittedLexicalReplay.PrimitiveRules registry environment external supplier output values cores unrestricted where
  core := laws.core
  weakening := laws.weakening
  externalFormation := by
    intro old next scope token first found
    obtain ⟨shifted, checked, over, pulled, form⟩ := laws.externalFormation scope.scope found
    exact ⟨shifted, checked, over, pulled, trivial, form⟩
  global := fun scope name => laws.global scope.scope name
  finiteCall := by
    intro old next scope head labels count first shifted compares
    exact laws.finiteCall scope.scope head labels first shifted compares
  call := by
    intro old next scope head labels resolved written first shifted compares
    exact laws.call scope.scope resolved written first shifted compares
  memberIdentity := by
    intro old next scope first last newFirst newLast lower upper
    exact laws.memberIdentity scope.scope lower upper
  reflexivity := by
    intro old next scope first shifted related
    exact laws.reflexivity scope.scope related
  externalApply := by
    intro old next scope first shifted related token
    exact laws.externalApply scope.scope related token
  positiveApply := by
    intro old next scope first argument nextFunction nextArgument fn input
    exact laws.positiveApply scope.scope fn input
  externalLargeApply := by
    intro old next scope first shifted related token
    exact laws.externalLargeApply scope.scope related token

private theorem admit_based (based : BasedRecursion registry environment external full supplier output values cores) :
    SignatureAdmittedLexicalReplay.BasedRecursion registry environment external full supplier output values cores unrestricted := by
  constructor
  · intro point motive method endpoint proof replayPoint replayMotive replayMethod replayEnd replayProof old next scope selected
    exact based.eliminate point motive method endpoint proof
      (fun map => replayPoint (.ofScopeMap map)) (fun map => replayMotive (.ofScopeMap map)) (fun map => replayMethod (.ofScopeMap map))
      (fun map => replayEnd (.ofScopeMap map)) (fun map => replayProof (.ofScopeMap map)) scope.scope selected
  · intro point motive method replayPoint replayMotive replayMethod old next scope selected
    exact based.compute point motive method
      (fun map => replayPoint (.ofScopeMap map)) (fun map => replayMotive (.ofScopeMap map)) (fun map => replayMethod (.ofScopeMap map))
      scope.scope selected

/-- Unrestricted clients use the same induction on the actual source. -/
theorem elaborate_replay_of_children (laws : Primitive)
    (based : BasedRecursion registry environment external full supplier output values cores) (source : Source) : Replays source := by
  intro old next scope
  exact SignatureAdmittedLexicalReplay.elaborate_replay_of_children registry environment external full supplier output values cores
    unrestricted (admit_primitives registry environment external supplier output values cores laws)
    (admit_based registry environment external full supplier output values cores based) source (ReachedScope.ofScopeMap scope)

theorem elaborate_replay (laws : Laws) (source : Source) : Replays source := by
  have based : BasedRecursion registry environment external full supplier output values cores := by
    constructor
    · intro point motive method endpoint proof _ _ _ _ _ old next scope selected
      exact laws.based scope (.j point motive method endpoint proof) selected
    · intro point motive method _ _ _ old next scope selected
      exact laws.based scope (.jBeta point motive method) selected
  intro old next scope
  exact elaborate_replay_of_children registry environment external full supplier output values cores laws.toPrimitiveRules based source scope

/-- The same recursive derivation also supplies the native witnesses
used subsequently by the locator and the free-model compiler. -/
theorem occurrences_of_children (laws : Primitive)
    (based : BasedRecursion registry environment external full supplier output values cores) :
    OccurrenceRechecks registry environment external full supplier output values := by
  let core (source : Source) : CoreReplays source := Replay.toCoreReplay registry environment external full supplier output values cores
    (elaborate_replay_of_children registry environment external full supplier output values cores laws based source) laws.core
  intro old next scope occurrence selected
  cases occurrence with
  | j point motive method endpoint proof =>
    exact based.eliminate point motive method endpoint proof (core point) (core motive) (core method) (core endpoint) (core proof) scope selected
  | jBeta point motive method =>
    exact based.compute point motive method (core point) (core motive) (core method) scope selected

theorem core_replay (laws : Laws) (source : Source) {old next : State.{u} Value}
    (scope : Scope old next) :
    ReadAgrees (cores scope.change) ((Check old.context old.locals source).bind Value.eraseCore)
      ((Check next.context next.locals source).bind Value.eraseCore) :=
  (elaborate_replay registry environment external full supplier output values cores laws source scope).bind
    fun _ _ related => laws.core.erase related

set_option hygiene false in
local notation "TypeHost" => SignatureOutputAwareDeclarations.fullHostWithOutput registry environment external full supplier output

/-- The actual type reader's universe-code test replays from the
ordinary term comparison and the named chart of a code. -/
theorem typeCode_replay (laws : Laws)
    (names : ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ} {code : Term Γ russellUniverse.{u}} {shifted : Synthesized Δ},
      cores change (.code code) shifted →
        ∃ actual : Term Δ russellUniverse.{u}, shifted = .code actual ∧ actual.name = change.thenMap code.name)
    {old next : State.{u} Value} (scope : Scope old next) {source : Source}
    {code : Term old.context russellUniverse.{u}}
    (found : (TypeHost).code old.context old.locals source = some code) :
    ∃ actual, (TypeHost).code next.context next.locals source = some actual ∧ actual.name = scope.change.thenMap code.name := by
  obtain ⟨value, read, erased⟩ := ((TypeHost).code_iff old.context old.locals source code).mp found
  obtain ⟨target, checked, agrees⟩ := core_replay registry environment external full supplier output values cores
    laws source scope (.code code) (Option.bind_eq_some_iff.mpr ⟨value, read, erased⟩)
  obtain ⟨actual, rfl, named⟩ := names agrees
  obtain ⟨targetValue, targetRead, targetErase⟩ := Option.bind_eq_some_iff.mp checked
  exact ⟨actual, ((TypeHost).code_iff next.context next.locals source actual).mpr ⟨targetValue, targetRead, targetErase⟩, named⟩

/-- A point comparison supplies the actual target binder, its
cartesian square, and the two fresh lexical values at that binder. -/
def BinderReplay : Prop :=
  ∀ {old next : State.{u} Value} (scope : Scope old next) {first : Synthesized old.context} {shifted : Synthesized next.context},
    cores scope.change first shifted → ∀ {binder : Binder old.context}, Binding.fromPoint first = some binder →
      ∃ nextBinder : Binder next.context, Binding.fromPoint shifted = some nextBinder ∧
        ∃ over : FamilyMap nextBinder.forget binder.forget scope.change,
          Nonempty over.Lift ∧
            values over.value (.core (SignatureLexical.bound binder).1) (.core (SignatureLexical.bound nextBinder).1) ∧
            values over.value (.core (SignatureLexical.bound binder).2) (.core (SignatureLexical.bound nextBinder).2)

/-- Compare the names of two actual selected points that can bind a
motive. Member points use their whole decoded observation. -/
inductive PointChart {Γ Δ : Context.{u}} (change : Map Δ Γ) : Synthesized Γ → Synthesized Δ → Prop where
  | code {first : Term Γ russellUniverse.{u}} {next : Term Δ russellUniverse.{u}} :
    next.name = change.thenMap first.name → PointChart change (.code first) (.code next)
  | member {code : Map Γ russellUniverse.{u}} {shifted : Map Δ russellUniverse.{u}}
      {first : MemberAt code} {next : MemberAt shifted} :
    MemberChart change first next → PointChart change (.member code first) (.member shifted next)

private theorem members_binder_eq {Γ : Context.{u}} {code target : Map Γ russellUniverse.{u}}
    (codeEq : code = target) (first : MemberAt code) (next : MemberAt target)
    (named : (show MemberAt target from codeEq ▸ first).term.name = next.term.name) :
    Binder.members code first.term.name first.atParameter = Binder.members target next.term.name next.atParameter := by
  cases codeEq
  rcases first with ⟨⟨first, oldExpr⟩, firstAt⟩
  rcases next with ⟨⟨next, newExpr⟩, nextAt⟩
  dsimp only at named
  cases named
  rfl

/-- The actual target binder is the cartesian binder of the named
point, including when the syntax of a quoted term has changed. -/
theorem PointChart.binder_exact {Γ Δ : Context.{u}} {change : Map Δ Γ}
    {first : Synthesized Γ} {shifted : Synthesized Δ} (points : PointChart change first shifted)
    {binder : Binder Γ} (checked : Binding.fromPoint first = some binder) :
    Binding.fromPoint shifted = some (binderOf change binder) := by
  cases points with
  | code named =>
    cases (Option.some.inj checked).symm
    exact congrArg (fun code => some (Binder.codes code)) named
  | @member code shifted first next chart =>
    cases (Option.some.inj checked).symm
    exact congrArg some (members_binder_eq chart.code_exact next
      (SignatureLexical.member change code (change.thenMap first.term.name) (fun parameter => first.atParameter (change.apply parameter)))
      (chart.recovers change))

theorem binderReplay_of_point_charts (fresh : RespectsBasedLocals values)
    (points : ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Synthesized Γ} {shifted : Synthesized Δ} {binder : Binder Γ},
      cores change first shifted → Binding.fromPoint first = some binder → PointChart change first shifted) :
    BinderReplay values cores := by
  intro old next scope first shifted compared binder bound
  obtain ⟨proof, endpoint⟩ := fresh scope.change binder
  exact ⟨binderOf scope.change binder, (points compared bound).binder_exact bound,
    forgetMap scope.change binder, ⟨forgetLift scope.change binder⟩, proof, endpoint⟩

set_option maxHeartbeats 800000 in
/-- Derive the lexical edge assumptions of the actual locator from
local rules. In particular, a let can bind any replayed source term
and older motive locals are transported by the binder square. -/
theorem edge_replay_of_rules (laws : Laws) (binders : BinderReplay values cores) :
    EdgeReplay registry environment environment external external full full supplier supplier output output values := by
  refine ⟨laws.weakening, ?_, laws.externalDomain, ?_⟩
  · intro old next scope source result found
    exact elaborate_replay registry environment external full supplier output values cores laws source scope result found
  · intro old next scope point start binder found bound
    obtain ⟨shifted, checked, related⟩ := core_replay registry environment external full supplier output values cores laws point scope start found
    obtain ⟨nextBinder, selected, over, pulled, proof, endpoint⟩ := binders scope related bound
    exact ⟨shifted, nextBinder, checked, selected, over, pulled, .cons proof (.cons endpoint (scope.under over laws.weakening).locals)⟩

end

end NatCubical.Glue.Sections.SignatureLexicalRecheckAssembly
