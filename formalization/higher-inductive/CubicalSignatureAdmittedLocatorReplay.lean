import CubicalSignatureAdmittedLexicalReplay
import CubicalSignatureFormedMotiveReplay

namespace NatCubical.Glue.Sections.SignatureAdmittedLocatorReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureIdentityCompiler (Binder Context)
open SignatureSurface
open SignatureComputationScopes (State stepWithOutput followWithOutput)
open SignatureComputationScopeReindex (Aligned ScopeMap ValueRelation)
open SignatureGeneratedComputations (Child Position)
open SignatureLexicalTypeClosure (Value)
open SignatureReplayAdmission (MapCondition ReachedScope)
open SignatureLexicalRecheckAssembly (ReadAgrees CoreRelation)
open SignatureAdmittedLexicalReplay (PrimitiveRules BasedRecursion CoreReplay Replay elaborate_replay_of_children)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (values : ValueRelation.{u}) (condition : MapCondition.{u})

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Check" => SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "Step" => stepWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "Follow" => followWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "Scope" => ReachedScope values condition

/-- The reader compares the actual domain or motive binder chosen by
a scope-changing edge, along with admissibility of that same square. -/
structure EdgeReplay : Prop where
  weakening : ScopeMap.RespectsWeakening values
  letValue : ∀ {old next : State.{u} Value} (scope : Scope old next) {term : Raw},
    ReadAgrees (values scope.change) (Check old.context old.locals term) (Check next.context next.locals term)
  externalDomain : ∀ {old next : State.{u} Value} (scope : Scope old next) {token : Nat}
    {first : Fibrant.{u+1,u} old.context}, external.domain old.context token = some first →
    ∃ shifted, external.domain next.context token = some shifted ∧
      ∃ over : FamilyMap shifted.family.projection first.family.projection scope.change,
        Nonempty over.Lift ∧ condition over.value
  based : ∀ {old next : State.{u} Value} (scope : Scope old next) {point : Raw}
    {start : Synthesized old.context} {binder : Binder old.context},
    (Check old.context old.locals point).bind Value.eraseCore = some start →
    Binding.fromPoint start = some binder →
    ∃ (shifted : Synthesized next.context) (nextBinder : Binder next.context),
      (Check next.context next.locals point).bind Value.eraseCore = some shifted ∧
      Binding.fromPoint shifted = some nextBinder ∧
      ∃ over : FamilyMap nextBinder.forget binder.forget scope.change,
        Nonempty over.Lift ∧ condition over.value ∧
        Aligned (values over.value) (old.based Adapter binder).locals (next.based Adapter nextBinder).locals

set_option hygiene false in
local notation "Edges" => EdgeReplay registry environment external full supplier output values condition

private theorem replay_motive (laws : Edges)
    {old next : State.{u} Value} (scope : Scope old next) (point : Raw)
    {entered : State.{u} Value}
    (found : (do
      let start ← (Check old.context old.locals point).bind Value.eraseCore
      let binder ← Binding.fromPoint start
      return old.based Adapter binder) = some entered) :
    ∃ shifted, (do
      let start ← (Check next.context next.locals point).bind Value.eraseCore
      let binder ← Binding.fromPoint start
      return next.based Adapter binder) = some shifted ∧
      Nonempty (Scope entered shifted) := by
  obtain ⟨start, read, step⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨binder, bound, same⟩ := Option.bind_eq_some_iff.mp step
  cases Option.some.inj same
  obtain ⟨shifted, nextBinder, checked, nextBound, over, _, allowed, aligned⟩ := laws.based scope read bound
  exact ⟨next.based Adapter nextBinder,
    Option.bind_eq_some_iff.mpr ⟨shifted, checked, Option.bind_eq_some_iff.mpr ⟨nextBinder, nextBound, rfl⟩⟩,
    ⟨⟨⟨over.value, aligned⟩, allowed⟩⟩⟩

/-- Step on the literal original syntax edge, carrying the admissible
comparison into the actual state selected by the recursive checker. -/
theorem step_reindex (laws : Edges)
    {old next : State.{u} Value} (scope : Scope old next)
    {parent node : Raw} (edge : Child parent node) {entered : State.{u} Value}
    (found : Step old edge = some entered) :
    ∃ shifted, Step next edge = some shifted ∧ Nonempty (Scope entered shifted) := by
  cases edge with
  | letBody =>
    obtain ⟨value, read, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨shifted, checked, related⟩ := laws.letValue scope value read
    exact ⟨next.bind shifted, Option.map_eq_some_iff.mpr ⟨shifted, checked, rfl⟩, ⟨scope.bind related⟩⟩
  | @jMotive point _ _ _ _ =>
    exact replay_motive registry environment external full supplier output values condition laws scope point found
  | @betaMotive point _ _ =>
    exact replay_motive registry environment external full supplier output values condition laws scope point found
  | externalBody =>
    obtain ⟨domain, read, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨shifted, checked, over, _, allowed⟩ := laws.externalDomain scope read
    exact ⟨next.product Adapter shifted,
      Option.map_eq_some_iff.mpr ⟨shifted, checked, rfl⟩, ⟨scope.under over laws.weakening allowed⟩⟩
  | finiteArgument | callArgument | letValue | identityFirst | identityNext | reflPoint | jPoint | jMethod |
    jEndpoint | jProof | betaPoint | betaMethod | externalFunction | positiveFunction | positiveArgument |
    externalLargeFunction =>
    cases Option.some.inj found
    exact ⟨next, rfl, ⟨scope⟩⟩

/-- Follow the exact original typed address. Every intermediate
scope passed to the next edge has its own verified admission. -/
theorem follow_reindex (laws : Edges)
    {old next : State.{u} Value} (scope : Scope old next)
    {root node : Raw} (position : Position root node) {entered : State.{u} Value}
    (found : Follow old position = some entered) :
    ∃ shifted, Follow next position = some shifted ∧ Nonempty (Scope entered shifted) := by
  induction position generalizing entered with
  | here =>
    cases Option.some.inj found
    exact ⟨next, rfl, ⟨scope⟩⟩
  | descend previous edge ih =>
    obtain ⟨prior, followed, stepped⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨shifted, shiftedAt, ⟨comparison⟩⟩ := ih followed
    obtain ⟨result, steppedAt, witness⟩ := step_reindex registry environment external full supplier output
      values condition laws comparison edge stepped
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨shifted, shiftedAt, steppedAt⟩, witness⟩

section Assemble

variable (cores : CoreRelation.{u})

/-- A based edge reuses the independent actual point reads. Its
admission certificate concerns their chosen binder square. -/
def BinderReplay : Prop :=
  ∀ {old next : State.{u} Value} (scope : Scope old next)
    {point : Raw} {first : Synthesized old.context} {shifted : Synthesized next.context}
    {binder : Binder old.context},
    (Check old.context old.locals point).bind Value.eraseCore = some first →
    (Check next.context next.locals point).bind Value.eraseCore = some shifted →
    cores scope.change first shifted → Binding.fromPoint first = some binder →
    ∃ nextBinder : Binder next.context, Binding.fromPoint shifted = some nextBinder ∧
      ∃ over : FamilyMap nextBinder.forget binder.forget scope.change,
        Nonempty over.Lift ∧ condition over.value ∧
        Aligned (values over.value) (old.based Adapter binder).locals (next.based Adapter nextBinder).locals

/-- The original source induction supplies the let and point reads.
The external reply contributes exactly the selected square. -/
theorem edgeReplay_of_children
    (laws : PrimitiveRules registry environment external supplier output values cores condition)
    (based : BasedRecursion registry environment external full supplier output values cores condition)
    (binders : BinderReplay registry environment external full supplier output values condition cores) :
    Edges := by
  refine ⟨laws.weakening, ?_, ?_, ?_⟩
  · intro old next scope source
    exact elaborate_replay_of_children registry environment external full supplier output values cores condition
      laws based source scope
  · intro old next scope token domain found
    obtain ⟨shifted, read, over, pullback, admitted, _⟩ := laws.externalFormation scope found
    exact ⟨shifted, read, over, pullback, admitted⟩
  · intro old next scope point first binder source bound
    have replay : Replay registry environment external full supplier output values condition point :=
      elaborate_replay_of_children registry environment external full supplier output values cores condition laws based point
    have core : CoreReplay registry environment external full supplier output values cores condition point :=
      Replay.toCoreReplay registry environment external full supplier output values cores condition replay laws.core
    obtain ⟨shifted, target, observed⟩ := core scope first source
    obtain ⟨nextBinder, fresh, over, pullback, admitted, related⟩ := binders scope source target observed bound
    exact ⟨shifted, nextBinder, target, fresh, over, pullback, admitted, related⟩

end Assemble

section Formed

open SignatureFormedValueReplay (ValueChart CoreChart)
open SignatureFormedMotiveReplay (motiveScope)
open SignatureBasedSourceReindex (binderOf forgetMap forgetLift)

theorem formedBinderReplay
    (allowed : ∀ {old next : State.{u} Value} (scope : ReachedScope ValueChart condition old next)
      {point : Raw} {first : Synthesized old.context} {shifted : Synthesized next.context}
      {binder : Binder old.context},
      (Check old.context old.locals point).bind Value.eraseCore = some first →
      (Check next.context next.locals point).bind Value.eraseCore = some shifted →
      CoreChart scope.change first shifted → Binding.fromPoint first = some binder →
      condition (forgetMap scope.change binder).value) :
    BinderReplay registry environment external full supplier output ValueChart condition CoreChart := by
  intro old next scope point first shifted binder source target chart found
  let opened := motiveScope environment.localCompiler.identity external scope.scope binder
  exact ⟨binderOf scope.change binder, (chart.point_chart found).binder_exact found,
    forgetMap scope.change binder, ⟨forgetLift scope.change binder⟩, allowed scope source target chart found, opened.locals⟩

end Formed

end
end NatCubical.Glue.Sections.SignatureAdmittedLocatorReplay
