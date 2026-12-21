import CubicalSignatureReplayAdmission
import CubicalSignatureLexicalReplayCore
import CubicalSignatureSymbolicClosures
import CubicalSignatureBasedSourceRecheck

namespace NatCubical.Glue.Sections.SignatureAdmittedLexicalReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ConstructorOperands
open LedgerIteration
open InfinitaryOperands (Slot)
open SignatureSurface
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap ValueRelation)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput readWithOutput_exact)
open SignatureCompleteTerms (Raw Supplier OutputReader)
open SignatureBasedSourceRecheck (TargetRecheck)
open SignatureNestedInfinitary (Resolved Attempts)
open SignatureReplayAdmission (MapCondition ReachedScope)
open SignatureLexicalRecheckAssembly (ReadAgrees CoreRelation CoreReads identityCode identityCode_reflect productCode)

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
  (values : ValueRelation.{u}) (cores : CoreRelation.{u}) (condition : MapCondition.{u})

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Check" => SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "Identity" => environment.localCompiler.identity
set_option hygiene false in
local notation "Source" => Raw registry
set_option hygiene false in
local notation "Scope" => ReachedScope values condition

/-- Only the square actually selected for the checked external token
is used for rechecking the small product formed over that domain. -/
def ExternalFormationReplay : Prop :=
  ∀ {old next : State.{u} Value} (scope : Scope old next) {token : Nat}
    {first : Fibrant.{u+1,u} old.context}, external.domain old.context token = some first →
    ∃ shifted, external.domain next.context token = some shifted ∧
      ∃ over : FamilyMap shifted.family.projection first.family.projection scope.change,
        Nonempty over.Lift ∧ condition over.value ∧ ∀ {body : Synthesized first.family.total} {nextBody : Synthesized shifted.family.total},
          cores over.value body nextBody →
            ReadAgrees (cores scope.change) (productCode first body) (productCode shifted nextBody)

/-- Compare the actual primitive reads and applications. Recursive
children and local binding are handled by the assembly theorem. -/
structure PrimitiveRules : Prop where
  core : CoreReads values cores
  weakening : ScopeMap.RespectsWeakening values
  externalFormation : ExternalFormationReplay external values cores condition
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

def Replay (source : Source) : Prop :=
  ∀ {old next : State.{u} Value} (scope : Scope old next),
    ReadAgrees (values scope.change) (Check old.context old.locals source) (Check next.context next.locals source)

set_option hygiene false in
local notation "Replays" => Replay registry environment external full supplier output values condition

def CoreReplay (source : Source) : Prop :=
  ∀ {old next : State.{u} Value} (scope : Scope old next),
    ReadAgrees (cores scope.change) ((Check old.context old.locals source).bind Value.eraseCore)
      ((Check next.context next.locals source).bind Value.eraseCore)

set_option hygiene false in
local notation "CoreReplays" => CoreReplay registry environment external full supplier output values cores condition

/-- Recheck one actual native reading of an occurrence, at its reached scope. -/
def RecheckAt (occurrence : Occurrence registry) : Prop :=
  ∀ {old next : State.{u} Value} (scope : Scope old next)
    (selected : ReadingWithOutput environment external full supplier Adapter output old.locals occurrence),
    ∃ checked : TargetRecheck (before := old) (after := next) scope.change selected,
      values scope.change selected.lexicalValue checked.reading.lexicalValue

set_option hygiene false in
local notation "Rechecks" => RecheckAt registry environment external full supplier output values condition

/-- Based syntax consumes evidence for each proper child. The motive
rule opens its own binder before invoking the child replayer. -/
structure BasedRecursion : Prop where
  eliminate : ∀ point motive method endpoint proof,
    CoreReplays point → CoreReplays motive → CoreReplays method → CoreReplays endpoint → CoreReplays proof →
      Rechecks (.j point motive method endpoint proof)
  compute : ∀ point motive method,
    CoreReplays point → CoreReplays motive → CoreReplays method → Rechecks (.jBeta point motive method)

set_option hygiene false in
local notation "Primitive" => PrimitiveRules registry environment external supplier output values cores condition

theorem Replay.toCoreReplay {source : Source} (replay : Replays source) (core : CoreReads values cores) : CoreReplays source :=
  fun scope => (replay scope).bind fun _ _ related => core.erase related

private theorem occurrence_replay (occurrence : Occurrence registry) (checked : Rechecks occurrence) : Replays occurrence.raw := by
  intro old next scope value found
  have reading := readWithOutput_exact environment external full supplier Adapter output old.locals occurrence
  rw [found] at reading
  obtain ⟨selected, _, same⟩ := Option.map_eq_some_iff.mp reading
  subst value
  obtain ⟨rechecked, related⟩ := checked scope selected
  exact ⟨rechecked.reading.lexicalValue, rechecked.lexical_replays, related⟩

private theorem finite_tables_agree {old next : State.{u} Value} (scope : Scope old next)
    {count : Nat} (first : Fin count → Option (Synthesized old.context)) (shifted : Fin count → Option (Synthesized next.context))
    (reads : ∀ index, ReadAgrees (cores scope.change) (first index) (shifted index)) :
    ReadAgrees (fun prior target => ∀ index, cores scope.change (prior index) (target index))
      (Finite.tables count first) (Finite.tables count shifted) := by
  intro prior found
  have localAt := (Finite.tables_eq_some count first prior).mp found
  let actual (index : Fin count) := Classical.choose (reads index (prior index) (localAt index))
  have rechecked (index : Fin count) := Classical.choose_spec (reads index (prior index) (localAt index))
  exact ⟨actual, (Finite.tables_eq_some count shifted actual).mpr (fun index => (rechecked index).1),
    fun index => (rechecked index).2⟩

private theorem externalApply_equation (current : State.{u} Value) (function : Source) (token : Nat) :
    Check current.context current.locals (.externalApply function token) =
      (Check current.context current.locals function).bind (fun value => SignatureSymbolicClosures.nativeSmallApply external value token) := by
  rw [SignatureCompleteTerms.elaborateWithOutput]
  simp only [Option.bind_eq_bind, Option.bind_assoc]
  apply congrArg (fun read => (Check current.context current.locals function).bind read)
  funext value
  simp only [SignatureSymbolicClosures.nativeSmallApply, SignatureCompleteSignature.termAdapter, Option.bind_eq_bind]
  cases value.eraseCore with
  | none => rfl
  | some core => cases core <;> rfl

set_option maxHeartbeats 1200000 in
/-- Recheck actual accepted source syntax over its compared scope.
The same recursion handles finite and arbitrary-index operands and
keeps the native output reader at every lexical scope. -/
theorem elaborate_replay_of_children (laws : Primitive)
    (based : BasedRecursion registry environment external full supplier output values cores condition) (source : Source) : Replays source := by
  induction source with
  | global name =>
    intro old next scope
    exact (laws.global scope name).map fun _ _ related => laws.core.reflect related
  | localVar index =>
    intro old next scope value found
    exact scope.locals.lookup found
  | letE bound body boundReplay bodyReplay =>
    intro old next scope value found
    obtain ⟨prior, boundAt, bodyAt⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨shifted, targetBound, related⟩ := boundReplay scope prior boundAt
    obtain ⟨result, targetBody, compared⟩ := bodyReplay (scope.bind related) value bodyAt
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨shifted, targetBound, targetBody⟩, compared⟩
  | finiteCall head labels count operands childReplay =>
    intro old next scope
    let first := fun slot => (Check old.context old.locals (operands slot)).bind Value.eraseCore
    let shifted := fun slot => (Check next.context next.locals (operands slot)).bind Value.eraseCore
    have reads (slot : Fin count) : ReadAgrees (cores scope.change) (first slot) (shifted slot) :=
      (childReplay slot scope).bind fun _ _ related => laws.core.erase related
    exact (finite_tables_agree values cores condition scope first shifted reads).bind fun prior target related =>
      (laws.finiteCall scope head labels prior target related).map fun _ _ result => laws.core.reflect result
  | call head labels operands childReplay =>
    intro old next scope value found
    obtain ⟨resolved, branch, accepted⟩ := Option.bind_eq_some_iff.mp found
    let first : Attempts old.context resolved.val := fun slot => (Check old.context old.locals (operands resolved slot)).bind Value.eraseCore
    let shifted : Attempts next.context resolved.val := fun slot => (Check next.context next.locals (operands resolved slot)).bind Value.eraseCore
    have reads (slot : Slot resolved.val) : ReadAgrees (cores scope.change) (first slot) (shifted slot) :=
      (childReplay resolved slot scope).bind fun _ _ related => laws.core.erase related
    obtain ⟨result, checked, related⟩ := laws.call scope resolved (operands resolved) first shifted reads value accepted
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨resolved, branch, checked⟩, related⟩
  | memberIdentity first last firstReplay lastReplay =>
    intro old next scope
    let left := (firstReplay scope).bind fun _ _ compared => laws.core.erase compared
    let right := (lastReplay scope).bind fun _ _ compared => laws.core.erase compared
    have compared := left.bind fun _ _ firstNamed => right.bind fun _ _ lastNamed =>
      (laws.memberIdentity scope firstNamed lastNamed).map fun _ _ result => laws.core.reflect result
    simpa only [SignatureCompleteTerms.elaborateWithOutput, SignatureCompleteSignature.termAdapter, identityCode_reflect,
      Option.bind_eq_bind, Option.bind_assoc, Option.pure_def] using compared
  | refl point pointReplay =>
    intro old next scope
    exact ((pointReplay scope).bind fun _ _ related => laws.core.erase related).bind fun _ _ related =>
      (laws.reflexivity scope related).map fun _ _ result => laws.core.reflect result
  | j point motive method endpoint proof pointReplay motiveReplay methodReplay endpointReplay proofReplay =>
    apply occurrence_replay registry environment external full supplier output values condition (.j point motive method endpoint proof)
    exact based.eliminate point motive method endpoint proof
      (Replay.toCoreReplay registry environment external full supplier output values cores condition pointReplay laws.core)
      (Replay.toCoreReplay registry environment external full supplier output values cores condition motiveReplay laws.core)
      (Replay.toCoreReplay registry environment external full supplier output values cores condition methodReplay laws.core)
      (Replay.toCoreReplay registry environment external full supplier output values cores condition endpointReplay laws.core)
      (Replay.toCoreReplay registry environment external full supplier output values cores condition proofReplay laws.core)
  | jBeta point motive method pointReplay motiveReplay methodReplay =>
    apply occurrence_replay registry environment external full supplier output values condition (.jBeta point motive method)
    exact based.compute point motive method
      (Replay.toCoreReplay registry environment external full supplier output values cores condition pointReplay laws.core)
      (Replay.toCoreReplay registry environment external full supplier output values cores condition motiveReplay laws.core)
      (Replay.toCoreReplay registry environment external full supplier output values cores condition methodReplay laws.core)
  | externalProduct token body bodyReplay =>
    intro old next scope value found
    cases prior : external.domain old.context token with
    | none =>
      simp only [SignatureCompleteTerms.elaborateWithOutput, prior] at found
      cases found
    | some domain =>
      obtain ⟨shifted, target, over, _, supported, formed⟩ := laws.externalFormation scope prior
      let inside := scope.under over laws.weakening supported
      have coresRead := (bodyReplay inside).bind fun _ _ related => laws.core.erase related
      have provided := coresRead.bind fun _ _ related =>
        (formed related).map fun _ _ result => laws.core.reflect result
      simp only [SignatureCompleteTerms.elaborateWithOutput, prior, Option.bind_eq_bind] at found
      obtain ⟨bodyRead, bodyAt, resultAt⟩ := Option.bind_eq_some_iff.mp found
      cases bodyRead with
      | member | codePath => cases resultAt
      | code code =>
        cases Option.some.inj resultAt
        obtain ⟨shiftedValue, targetAt, related⟩ := provided _ (Option.bind_eq_some_iff.mpr ⟨.code code, bodyAt, rfl⟩)
        refine ⟨shiftedValue, ?_, related⟩
        simp only [SignatureCompleteTerms.elaborateWithOutput, target, Option.bind_eq_bind]
        obtain ⟨targetCode, coreAt, resultAt⟩ := Option.bind_eq_some_iff.mp targetAt
        cases targetCode with
        | member | codePath => cases resultAt
        | code code => exact Option.bind_eq_some_iff.mpr ⟨.code code, coreAt, resultAt⟩
  | externalApply function token functionReplay =>
    intro old next scope
    have replayed := (functionReplay scope).bind fun _ _ related => laws.externalApply scope related token
    simpa only [externalApply_equation] using replayed
  | positiveApply function argument functionReplay argumentReplay =>
    intro old next scope
    exact (functionReplay scope).bind fun _ _ fn => (argumentReplay scope).bind fun _ _ arg => laws.positiveApply scope fn arg
  | externalLargeApply function token functionReplay =>
    intro old next scope
    exact (functionReplay scope).bind fun _ _ related => laws.externalLargeApply scope related token

/-- The read of a core value uses the same accepted source induction
and the actual erasure at each end. -/
theorem core_replay (laws : Primitive)
    (based : BasedRecursion registry environment external full supplier output values cores condition) (source : Source) :
    CoreReplays source :=
  Replay.toCoreReplay registry environment external full supplier output values cores condition
    (elaborate_replay_of_children registry environment external full supplier output values cores condition laws based source) laws.core

end

end NatCubical.Glue.Sections.SignatureAdmittedLexicalReplay
