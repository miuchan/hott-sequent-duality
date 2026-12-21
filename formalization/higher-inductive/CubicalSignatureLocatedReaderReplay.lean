import CubicalSignatureOutputLocatedMethodDriver
import CubicalSignatureMethodFamilyReplay
import CubicalSignatureSignedGuardReindex

namespace NatCubical.Glue.Sections.SignatureLocatedReaderReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureGeneratedComputations
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureLocatedClosureDispatch (FiniteNumberingReader)
open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta)
open SignatureOutputGeneratedGuardDriver (MethodReader)
open SignatureMethodFamilyReplay (ReadReplay)
open SignatureSignedGuardReindex (betaAddress betaAddress_val)
open SignatureOutputSiteAllocationReindex (SiteAgreement)

universe m u v w c d

noncomputable section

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
local notation "Reached" initial:arg position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations position

variable (oldRequests : ∀ position (located : Reached old position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ position (located : Reached next position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (original : Profiles current old locations oldRequests)
  (shifted : Profiles current next locations nextRequests)

set_option hygiene false in
local notation "OldSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted

section Composition

variable {current old next locations oldRequests nextRequests original shifted}
  (source : MethodReader.{m,u,v} current old locations oldRequests original)
  (target : MethodReader.{m,u,w} current next locations nextRequests shifted)
  (route : BetaSites (OldSites) → BetaSites (NextSites))

/-- Compare the written result of each actual selected read. Typed
    symbolic derivations can change across the two profiles. -/
abbrev RawReply (position : BetaSites (OldSites)) : Type (max v w) :=
  ReadReplay (source.read position) (target.read (route position))
    (fun witness => (source.symbolic position witness).term)
    (fun witness => (target.symbolic (route position) witness).term)

abbrev RawReplay : Type (max m v w) := ∀ position : BetaSites (OldSites), RawReply source target route position

namespace RawReplay

variable {source target route}

def onlyWhen (replay : RawReplay source target route)
    (firstGate : BetaSites (OldSites) → Prop) (nextGate : BetaSites (NextSites) → Prop)
    (gates : ∀ position, firstGate position ↔ nextGate (route position)) :
    RawReplay (source.onlyWhen firstGate) (target.onlyWhen nextGate) route := by
  classical
  exact fun position => (replay position).onlyWhen (firstGate position) (nextGate (route position)) (gates position)

def onlyWhenOf
    (firstGate : BetaSites (OldSites) → Prop) (nextGate : BetaSites (NextSites) → Prop)
    (gates : ∀ position, firstGate position ↔ nextGate (route position))
    (replay : ∀ position, firstGate position → RawReply source target route position) :
    RawReplay (source.onlyWhen firstGate) (target.onlyWhen nextGate) route := by
  classical
  exact fun position => ReadReplay.onlyWhenOf (firstGate position) (nextGate (route position)) (gates position) (replay position)

variable {sourceFallback : MethodReader.{m,u,c} current old locations oldRequests original}
  {targetFallback : MethodReader.{m,u,d} current next locations nextRequests shifted}

def replyOrElseOfMissing (position : BetaSites (OldSites)) (first : RawReply source target route position)
    (fallback : source.read position = none → RawReply sourceFallback targetFallback route position) :
    RawReply (source.orElse sourceFallback) (target.orElse targetFallback) route position := by
  have sourceOption : ReadReplay.prefer (source.read position) (sourceFallback.read position) =
      (source.orElse sourceFallback).read position := by
    cases found : source.read position <;> simp [ReadReplay.prefer, MethodReader.orElse, found]
  have targetOption : ReadReplay.prefer (target.read (route position)) (targetFallback.read (route position)) =
      (target.orElse targetFallback).read (route position) := by
    cases found : target.read (route position) <;> simp [ReadReplay.prefer, MethodReader.orElse, found]
  unfold RawReply
  rw [← sourceOption, ← targetOption]
  refine (first.orElseOfMissing fallback).congrBodies
    (fun witness => ((source.orElse sourceFallback).symbolic position witness).term)
    (fun witness => ((target.orElse targetFallback).symbolic (route position) witness).term) ?_ ?_
  all_goals intro choice; cases choice <;> rfl

def orElseOfMissing (first : RawReplay source target route)
    (fallback : ∀ position, source.read position = none → RawReply sourceFallback targetFallback route position) :
    RawReplay (source.orElse sourceFallback) (target.orElse targetFallback) route :=
  fun position => replyOrElseOfMissing position (first position) (fallback position)

def orElse (first : RawReplay source target route) (fallback : RawReplay sourceFallback targetFallback route) :
    RawReplay (source.orElse sourceFallback) (target.orElse targetFallback) route :=
  first.orElseOfMissing (fun position _ => fallback position)

/-- The exact target witness produces the transported upper written
    term. This is the local field used by guard preparation. -/
theorem upper (replay : RawReplay source target route) (position : BetaSites (OldSites))
    (witness : source.Read position) (found : source.read position = some witness) :
    ∃ moved : target.Read (route position), target.read (route position) = some moved ∧
      HEq (source.symbolic position witness).term (target.symbolic (route position) moved).term :=
  ⟨(replay position).move witness found, (replay position).selected witness found,
    (replay position).symbolic witness found⟩

end RawReplay

end Composition

section LocatedReader

variable (oldProvides : ∀ position (located : Reached old position), (oldRequests position located).ProvidesInputs)
  (nextProvides : ∀ position (located : Reached next position), (nextRequests position located).ProvidesInputs)
  (printing : Printing current.stage) (registryExact : registry = printing.registry current.stage)
  (oldCaptures : ∀ position, Option
    (CapturesFor current old locations oldRequests oldProvides printing registryExact original position))
  (nextCaptures : ∀ position, Option
    (CapturesFor current next locations nextRequests nextProvides printing registryExact shifted position))
  (oldNumbering nextNumbering : FiniteNumberingReader registry)
  (agreement : ∀ position, SiteAgreement (OldSites position) (NextSites position))

set_option hygiene false in
local notation "Route" => betaAddress (OldSites) (NextSites) agreement
set_option hygiene false in
local notation "OldPrevious" => SignatureOutputRepresentedMethodDriver.methodReader current old locations oldRequests oldProvides
  printing registryExact original oldCaptures
set_option hygiene false in
local notation "NextPrevious" => SignatureOutputRepresentedMethodDriver.methodReader current next locations nextRequests nextProvides
  printing registryExact shifted nextCaptures
set_option hygiene false in
local notation "OldLocated" => SignatureOutputLocatedMethodDriver.locatedReader current old locations oldRequests oldProvides
  printing registryExact original oldCaptures oldNumbering
set_option hygiene false in
local notation "NextLocated" => SignatureOutputLocatedMethodDriver.locatedReader current next locations nextRequests nextProvides
  printing registryExact shifted nextCaptures nextNumbering
set_option hygiene false in
local notation "OldReader" => SignatureOutputLocatedMethodDriver.methodReader current old locations oldRequests oldProvides
  printing registryExact original oldCaptures oldNumbering
set_option hygiene false in
local notation "NextReader" => SignatureOutputLocatedMethodDriver.methodReader current next locations nextRequests nextProvides
  printing registryExact shifted nextCaptures nextNumbering

private theorem pair_source (family : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
    (position : BetaSites family) :
    (family position.val).source = .jBeta (generatedPair family position).point (generatedPair family position).motive
      (generatedPair family position).method := by
  have original := (generatedPair family position).source
  rw [generated_beta] at original
  exact original

/-- The no-finite-call gate tests the same written method at the
    corresponding beta, independently of the checked reader payload. -/
theorem gate_reindex (position : BetaSites (OldSites)) :
    NoFiniteCall (generatedPair (OldSites) position).method ↔
      NoFiniteCall (generatedPair (NextSites) ((Route) position)).method := by
  have atIndex := betaAddress_val (OldSites) (NextSites) agreement position
  have writtenEq : (OldSites position.val).source = (NextSites ((Route) position).val).source :=
    (agreement position.val).source.trans
      (congrArg (fun i => (NextSites i).source) atIndex.symm)
  have sourceEq := (pair_source current (OldSites) position).symm.trans
    (writtenEq.trans (pair_source current (NextSites) ((Route) position)))
  exact (congrArg NoFiniteCall (Occurrence.jBeta.inj sourceEq).2.2).to_iff

/-- Replaying the actual represented and positional branches gives
    exact replay of the public located reader, with its original
    no-finite-call gate and its left-biased fallback. -/
def methodReader_replay (represented : RawReplay (OldPrevious) (NextPrevious) (Route))
    (located : RawReplay (OldLocated) (NextLocated) (Route)) :
    RawReplay (OldReader) (NextReader) (Route) :=
  RawReplay.orElse (represented.onlyWhen
    (fun position => NoFiniteCall (generatedPair (OldSites) position).method)
    (fun position => NoFiniteCall (generatedPair (NextSites) position).method)
    (gate_reindex current old next locations oldRequests nextRequests original shifted agreement)) located

/-- The represented branch is checked only when its original gate is
open. The positional reader is compared only on an actual fallback. -/
def methodReader_replay_required
    (represented : ∀ position, NoFiniteCall (generatedPair (OldSites) position).method →
      RawReply (OldPrevious) (NextPrevious) (Route) position)
    (located : ∀ position,
      ((OldPrevious).onlyWhen (fun pos => NoFiniteCall (generatedPair (OldSites) pos).method)).read position = none →
      RawReply (OldLocated) (NextLocated) (Route) position) :
    RawReplay (OldReader) (NextReader) (Route) :=
  (RawReplay.onlyWhenOf
    (fun position => NoFiniteCall (generatedPair (OldSites) position).method)
    (fun position => NoFiniteCall (generatedPair (NextSites) position).method)
    (gate_reindex current old next locations oldRequests nextRequests original shifted agreement) represented).orElseOfMissing located

/-- When the written method contains a finite call, its actual gate
selects the located branch on both sides. -/
def finite_method_reply (located : RawReplay (OldLocated) (NextLocated) (Route))
    (position : BetaSites (OldSites)) (finite : HasFiniteCall (generatedPair (OldSites) position).method) :
    ReadReplay ((OldReader).read position) ((NextReader).read ((Route) position))
      (fun witness => ((OldReader).symbolic position witness).term)
      (fun witness => ((NextReader).symbolic ((Route) position) witness).term) := by
  let moved := (Route) position
  let oldGate := fun position => NoFiniteCall (generatedPair (OldSites) position).method
  let nextGate := fun position => NoFiniteCall (generatedPair (NextSites) position).method
  have oldDeclines := (OldPrevious).onlyWhen_blocked oldGate position (fun admitted => admitted finite)
  have nextDeclines := (NextPrevious).onlyWhen_blocked nextGate moved (fun admitted =>
    ((gate_reindex current old next locations oldRequests nextRequests original shifted agreement position).mpr admitted) finite)
  have prior : ReadReplay (((OldPrevious).onlyWhen oldGate).read position) (((NextPrevious).onlyWhen nextGate).read moved)
      (fun witness => ((OldPrevious).symbolic position witness).term)
      (fun witness => ((NextPrevious).symbolic moved witness).term) := by
    rw [oldDeclines, nextDeclines]
    refine ⟨?_, ?_, ?_, fun _ => rfl⟩
    all_goals intro witness impossible; cases impossible
  have firstOption : ReadReplay.prefer (((OldPrevious).onlyWhen oldGate).read position) ((OldLocated).read position) =
      (OldReader).read position := by
    cases reached : ((OldPrevious).onlyWhen oldGate).read position <;>
      simp [ReadReplay.prefer, MethodReader.orElse, SignatureOutputLocatedMethodDriver.methodReader, oldGate, reached]
  have nextOption : ReadReplay.prefer (((NextPrevious).onlyWhen nextGate).read moved) ((NextLocated).read moved) =
      (NextReader).read moved := by
    cases reached : ((NextPrevious).onlyWhen nextGate).read moved <;>
      simp [ReadReplay.prefer, MethodReader.orElse, SignatureOutputLocatedMethodDriver.methodReader, nextGate, reached]
  rw [← firstOption, ← nextOption]
  refine (prior.orElse (located position)).congrBodies _ _ ?_ ?_
  all_goals intro witness; cases witness <;> rfl

end LocatedReader

end

end NatCubical.Glue.Sections.SignatureLocatedReaderReplay
