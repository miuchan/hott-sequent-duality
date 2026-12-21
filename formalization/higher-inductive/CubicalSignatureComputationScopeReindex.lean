import CubicalSignatureOutputDeclarationScope
import CubicalSignatureBasedSourceReindex

namespace NatCubical.Glue.Sections.SignatureComputationScopeReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureIdentityCompiler (Context Binder)
open SignatureSurface
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State stepWithOutput followWithOutput)
open SignatureGeneratedComputations (Child Position)
open SignatureBasedSourceReindex (binderOf forgetMap forgetLift fromPoint_weaken)

universe m u

abbrev ValueRelation := ∀ {Γ Δ : Context.{u}}, Map Δ Γ → Value Γ → Value Δ → Prop

/-- The relation compares native values at their original lexical indices. -/
inductive Aligned {Γ Δ : Context.{u}} (agrees : Value Γ → Value Δ → Prop) :
    List (Value Γ) → List (Value Δ) → Prop where
  | nil : Aligned agrees [] []
  | cons {old next older newer} : agrees old next → Aligned agrees older newer →
      Aligned agrees (old :: older) (next :: newer)

theorem Aligned.length_eq {Γ Δ : Context.{u}} {agrees : Value Γ → Value Δ → Prop}
    {old : List (Value Γ)} {next : List (Value Δ)} (aligned : Aligned agrees old next) :
    old.length = next.length := by
  induction aligned with
  | nil => rfl
  | cons _ _ common => exact congrArg Nat.succ common

theorem Aligned.lookup {Γ Δ : Context.{u}} {agrees : Value Γ → Value Δ → Prop}
    {old : List (Value Γ)} {next : List (Value Δ)} (aligned : Aligned agrees old next)
    {index : Nat} {value : Value Γ} (found : old[index]? = some value) :
    ∃ shifted, next[index]? = some shifted ∧ agrees value shifted := by
  induction aligned generalizing index with
  | nil => cases found
  | @cons old next older newer agreed _ tail =>
    cases index with
    | zero => exact ⟨next, rfl, Option.some.inj found ▸ agreed⟩
    | succ index => exact tail found

theorem Aligned.map {Γ Δ A B : Context.{u}} {agrees : Value Γ → Value Δ → Prop}
    {shifted : Value A → Value B → Prop} {old : List (Value Γ)} {next : List (Value Δ)}
    (aligned : Aligned agrees old next) (first : Value Γ → Value A) (second : Value Δ → Value B)
    (moves : ∀ {old next}, agrees old next → shifted (first old) (second next)) :
    Aligned shifted (old.map first) (next.map second) := by
  induction aligned with
  | nil => exact .nil
  | cons agreed _ tail => exact .cons (moves agreed) tail

/-- Keep the actual substitution and a comparison of every retained local. -/
structure ScopeMap (agrees : ValueRelation.{u}) (old next : State.{u} Value) where
  change : Map next.context old.context
  locals : Aligned (agrees change) old.locals next.locals

namespace ScopeMap

variable {agrees : ValueRelation.{u}} {old next : State.{u} Value}

def bind (scope : ScopeMap agrees old next) {first : Value old.context} {second : Value next.context}
    (compares : agrees scope.change first second) : ScopeMap agrees (old.bind first) (next.bind second) :=
  ⟨scope.change, .cons compares scope.locals⟩

/-- A relation on values can be lifted along the two sides of a
commuting binder square. This is a condition on the compared values. -/
def RespectsWeakening (agrees : ValueRelation.{u}) : Prop :=
  ∀ {Γ Δ A B : Context.{u}} {change : Map Δ Γ} {first : Map A Γ} {second : Map B Δ}
    (over : FamilyMap second first change) {old : Value Γ} {next : Value Δ},
    agrees change old next → agrees over.value (old.weaken first) (next.weaken second)

def under (scope : ScopeMap agrees old next) {A B : Context.{u}}
    {first : Map A old.context} {second : Map B next.context} (over : FamilyMap second first scope.change)
    (weaken : RespectsWeakening agrees) :
    ScopeMap agrees ⟨A, old.locals.map (Value.weaken first)⟩ ⟨B, next.locals.map (Value.weaken second)⟩ :=
  ⟨over.value, scope.locals.map (Value.weaken first) (Value.weaken second) (weaken over)⟩

/-- Reindex an external binder by its actual displayed pullback. -/
def external (scope : ScopeMap agrees old next) (domain : Fibrant.{u+1,u} old.context)
    (weaken : RespectsWeakening agrees) :
    ScopeMap agrees ⟨domain.family.total, old.locals.map (Value.weaken domain.family.projection)⟩
      ⟨(domain.reindex scope.change).family.total,
        next.locals.map (Value.weaken (domain.reindex scope.change).family.projection)⟩ :=
  scope.under (domain.family.reindexFamilyMap scope.change) weaken

end ScopeMap

/-- Compare the external family actually returned by each host. The
displayed square supplies the typed pullback of its local values. -/
def ExternalDomainReplay (agrees : ValueRelation.{u})
    (first next : ∀ Γ : Context.{u}, Nat → Option (Fibrant.{u+1,u} Γ)) : Prop :=
  ∀ {old new : State.{u} Value} (scope : ScopeMap agrees old new) {token : Nat}
    {domain : Fibrant.{u+1,u} old.context}, first old.context token = some domain →
    ∃ shifted, next new.context token = some shifted ∧
      ∃ over : FamilyMap shifted.family.projection domain.family.projection scope.change, Nonempty over.Lift

theorem externalDomainReplay_of_reindex {agrees : ValueRelation.{u}}
    {first next : ∀ Γ : Context.{u}, Nat → Option (Fibrant.{u+1,u} Γ)}
    (reads : ∀ {old new : State.{u} Value} (scope : ScopeMap agrees old new) {token : Nat}
      {domain : Fibrant.{u+1,u} old.context}, first old.context token = some domain →
      next new.context token = some (domain.reindex scope.change)) : ExternalDomainReplay agrees first next := by
  intro old new scope token domain found
  exact ⟨domain.reindex scope.change, reads scope found,
    domain.family.reindexFamilyMap scope.change, ⟨domain.family.reindexLift scope.change⟩⟩

/-- The two fresh motive locals are the generic proof and endpoint.
The relation needs to compare just these values under the actual binder map. -/
def RespectsBasedLocals (agrees : ValueRelation.{u}) : Prop :=
  ∀ {Γ Δ : Context.{u}} (change : Map Δ Γ) (binder : Binder Γ),
    let old := SignatureLexical.bound binder
    let next := SignatureLexical.bound (binderOf change binder)
    let under := (forgetMap change binder).value
    agrees under (.core old.1) (.core next.1) ∧ agrees under (.core old.2) (.core next.2)

section Reader

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {oldDomains nextDomains : Signature.Domains signature.lower} {X Y : Diagram.{m,m,m} J}
  {oldRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  {nextRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (oldEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} oldDomains oldRows)
  (nextEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} nextDomains nextRows)
  (oldExternal nextExternal : SignatureExternalProducts.Host.{u})
  (oldFull : FullTarget oldRows (oldDomains.templates C)) (nextFull : FullTarget nextRows (nextDomains.templates C))
  (oldSupplier : SignatureCompleteTerms.Supplier registry oldEnvironment Value)
  (nextSupplier : SignatureCompleteTerms.Supplier registry nextEnvironment Value)
  (oldOutput : SignatureCompleteTerms.OutputReader oldEnvironment Value)
  (nextOutput : SignatureCompleteTerms.OutputReader nextEnvironment Value)
  (agrees : ValueRelation.{u})

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "OldAdapter" => SignatureCompleteSignature.termAdapter oldEnvironment.localCompiler.identity oldExternal
set_option hygiene false in
local notation "NextAdapter" => SignatureCompleteSignature.termAdapter nextEnvironment.localCompiler.identity nextExternal
set_option hygiene false in
local notation "OldCheck" => SignatureCompleteTerms.elaborateWithOutput registry oldEnvironment oldExternal oldFull oldSupplier OldAdapter oldOutput
set_option hygiene false in
local notation "NextCheck" => SignatureCompleteTerms.elaborateWithOutput registry nextEnvironment nextExternal nextFull nextSupplier NextAdapter nextOutput
set_option hygiene false in
local notation "OldStep" => stepWithOutput registry oldEnvironment oldExternal oldFull oldSupplier OldAdapter oldOutput
set_option hygiene false in
local notation "NextStep" => stepWithOutput registry nextEnvironment nextExternal nextFull nextSupplier NextAdapter nextOutput
set_option hygiene false in
local notation "OldFollow" => followWithOutput registry oldEnvironment oldExternal oldFull oldSupplier OldAdapter oldOutput
set_option hygiene false in
local notation "NextFollow" => followWithOutput registry nextEnvironment nextExternal nextFull nextSupplier NextAdapter nextOutput

/-- Only scope-changing edges read the host. Compare the actual bound
value, external family, or checked point and its motive binder. -/
structure EdgeReplay : Prop where
  weakening : ScopeMap.RespectsWeakening agrees
  letValue : ∀ {old next : State.{u} Value} (scope : ScopeMap agrees old next) {term : Raw}
    {value : Value old.context}, OldCheck old.context old.locals term = some value →
    ∃ shifted, NextCheck next.context next.locals term = some shifted ∧ agrees scope.change value shifted
  external : ExternalDomainReplay agrees oldExternal.domain nextExternal.domain
  based : ∀ {old next : State.{u} Value} (scope : ScopeMap agrees old next) {point : Raw}
    {start : Synthesized old.context} {binder : Binder old.context},
    (OldCheck old.context old.locals point).bind Value.eraseCore = some start →
    Binding.fromPoint start = some binder →
    ∃ (shifted : Synthesized next.context) (nextBinder : Binder next.context),
      (NextCheck next.context next.locals point).bind Value.eraseCore = some shifted ∧
      Binding.fromPoint shifted = some nextBinder ∧
      ∃ over : FamilyMap nextBinder.forget binder.forget scope.change,
        Nonempty over.Lift ∧
        Aligned (agrees over.value) (old.based OldAdapter binder).locals (next.based NextAdapter nextBinder).locals

/-- The native reading of a weakened point supplies the cartesian
motive comparison. Older locals move through the same square. -/
theorem based_of_weakened_point (weakening : ScopeMap.RespectsWeakening agrees)
    (boundLocals : RespectsBasedLocals agrees) {old next : State.{u} Value} (scope : ScopeMap agrees old next)
    {point : Raw} {start : Synthesized old.context} {binder : Binder old.context}
    (oldBinder : Binding.fromPoint start = some binder)
    (checked : (NextCheck next.context next.locals point).bind Value.eraseCore =
      some (SignatureLexical.weaken scope.change start)) :
    ∃ (shifted : Synthesized next.context) (nextBinder : Binder next.context),
      (NextCheck next.context next.locals point).bind Value.eraseCore = some shifted ∧
      Binding.fromPoint shifted = some nextBinder ∧
      ∃ over : FamilyMap nextBinder.forget binder.forget scope.change,
        Nonempty over.Lift ∧
        Aligned (agrees over.value) (old.based OldAdapter binder).locals (next.based NextAdapter nextBinder).locals := by
  let selected := binderOf scope.change binder
  let over := forgetMap scope.change binder
  obtain ⟨proof, endpoint⟩ := boundLocals scope.change binder
  exact ⟨_, selected, checked, by rw [fromPoint_weaken, oldBinder]; rfl,
    over, ⟨forgetLift scope.change binder⟩, .cons proof (.cons endpoint (scope.under over weakening).locals)⟩

set_option hygiene false in
local notation "Replay" => EdgeReplay registry oldEnvironment nextEnvironment oldExternal nextExternal oldFull nextFull
  oldSupplier nextSupplier oldOutput nextOutput agrees

private theorem replayMotive (laws : Replay)
    {old next : State.{u} Value} (scope : ScopeMap agrees old next) (point : Raw)
    {entered : State.{u} Value}
    (found : (do
      let start ← (OldCheck old.context old.locals point).bind Value.eraseCore
      let binder ← Binding.fromPoint start
      return old.based OldAdapter binder) = some entered) :
    ∃ shifted, (do
      let start ← (NextCheck next.context next.locals point).bind Value.eraseCore
      let binder ← Binding.fromPoint start
      return next.based NextAdapter binder) = some shifted ∧
      Nonempty (ScopeMap agrees entered shifted) := by
  obtain ⟨start, read, step⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨binder, bound, same⟩ := Option.bind_eq_some_iff.mp step
  cases Option.some.inj same
  obtain ⟨shifted, nextBinder, checked, nextBound, over, _, aligned⟩ := laws.based scope read bound
  exact ⟨next.based NextAdapter nextBinder,
    Option.bind_eq_some_iff.mpr ⟨shifted, checked, Option.bind_eq_some_iff.mpr ⟨nextBinder, nextBound, rfl⟩⟩,
    ⟨⟨over.value, aligned⟩⟩⟩

/-- Re-run the same typed source edge in the new scope. Edges that
introduce a local compare its actual native value. -/
theorem step_reindex (laws : Replay)
    {old next : State.{u} Value} (scope : ScopeMap agrees old next)
    {parent node : Raw} (edge : Child parent node) {entered : State.{u} Value}
    (found : OldStep old edge = some entered) :
    ∃ shifted, NextStep next edge = some shifted ∧ Nonempty (ScopeMap agrees entered shifted) := by
  cases edge with
  | letBody =>
    obtain ⟨value, read, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨shifted, checked, agrees⟩ := laws.letValue scope read
    exact ⟨next.bind shifted, Option.map_eq_some_iff.mpr ⟨shifted, checked, rfl⟩, ⟨scope.bind agrees⟩⟩
  | @jMotive point _ _ _ _ =>
    exact replayMotive registry oldEnvironment nextEnvironment oldExternal nextExternal oldFull nextFull
      oldSupplier nextSupplier oldOutput nextOutput agrees laws scope point found
  | @betaMotive point _ _ =>
    exact replayMotive registry oldEnvironment nextEnvironment oldExternal nextExternal oldFull nextFull
      oldSupplier nextSupplier oldOutput nextOutput agrees laws scope point found
  | externalBody =>
    obtain ⟨domain, read, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨shifted, checked, over, _⟩ := laws.external scope read
    exact ⟨next.product NextAdapter shifted,
      Option.map_eq_some_iff.mpr ⟨shifted, checked, rfl⟩, ⟨scope.under over laws.weakening⟩⟩
  | finiteArgument | callArgument | letValue | identityFirst | identityNext | reflPoint | jPoint | jMethod |
    jEndpoint | jProof | betaPoint | betaMethod | externalFunction | positiveFunction | positiveArgument | externalLargeFunction =>
    cases Option.some.inj found
    exact ⟨next, rfl, ⟨scope⟩⟩

/-- The target run reaches the same typed position with a comparison
of every lexical local in its actual reached state. -/
theorem follow_reindex (laws : Replay)
    {old next : State.{u} Value} (scope : ScopeMap agrees old next)
    {root node : Raw} (position : Position root node) {entered : State.{u} Value}
    (found : OldFollow old position = some entered) :
    ∃ shifted, NextFollow next position = some shifted ∧ Nonempty (ScopeMap agrees entered shifted) := by
  induction position generalizing entered with
  | here =>
    cases Option.some.inj found
    exact ⟨next, rfl, ⟨scope⟩⟩
  | descend previous edge ih =>
    obtain ⟨prior, followed, stepped⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨shifted, shiftedAt, ⟨comparison⟩⟩ := ih followed
    obtain ⟨result, steppedAt, witness⟩ := step_reindex registry oldEnvironment nextEnvironment oldExternal nextExternal
      oldFull nextFull oldSupplier nextSupplier oldOutput nextOutput agrees laws comparison edge stepped
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨shifted, shiftedAt, steppedAt⟩, witness⟩

end Reader

end NatCubical.Glue.Sections.SignatureComputationScopeReindex
