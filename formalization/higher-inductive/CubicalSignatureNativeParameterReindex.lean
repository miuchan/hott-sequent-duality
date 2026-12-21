import CubicalSignatureNativeParameterClassifier
import CubicalSignatureOutputOperandTupleReindex
import CubicalSignatureRepresentedPositiveCoverage

namespace NatCubical.Glue.Sections.SignatureNativeParameterReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureComputationScopeReindex (ScopeMap)
open SignatureComputationScopes (State)
open SignatureFormedValueReplay (BoundChart CoreChart ValueChart coreReads)
open SignatureInferredParameters (Labels PrefixState Candidate Unique Trace)
open SignatureInferredParameters.Reindex (ClassificationReplay Replay)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeParameterClassifier (Policy classes retains)
open SignatureOutputInferredSites.Request.Pullback (OperandObservationReplay)
open SignatureSurface (Synthesized)
open SignatureUnifiedSurface (InfinitaryEnvironment)

universe m u

noncomputable section

/-- A changed historical formation keeps exactly whether its lexical
value has an ordinary core. -/
theorem erase_none_iff {Γ Δ : SignatureIdentityCompiler.Context.{u}} {change : Map Δ Γ}
    {first : Value Γ} {next : Value Δ} (related : ValueChart change first next) :
    next.eraseCore = none ↔ first.eraseCore = none := by
  cases related with
  | core _ => simp only [Value.eraseCore_core, reduceCtorEq]
  | bound historical =>
    cases historical with
    | along formation _ _ =>
      cases formation with
      | «universe» | decoded | codeIdentity =>
        constructor <;> intro impossible <;> cases impossible
      | inductiveProduct | externalProduct =>
        constructor <;> intro _ <;> rfl

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower}
  {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains rows)
  {SortLabel VarLabel : Type m} (sorts : Names SortLabel J.Obj)
  {old next : State.{u} Value} (policy : Policy SortLabel VarLabel)

private theorem has_operand (state : State.{u} Value) (core : Synthesized state.context) (grade : J.Obj × Nat) :
    ((environment.host state.context).read (i := grade.1) (d := grade.2) core).isSome ↔
      ∃ cube : (Y.carrier grade.1).At grade.2, (environment.host state.context).operand core cube := by
  constructor
  · intro defined
    exact ⟨_, ((environment.host state.context).read_exact _ _).mp (Option.some_get defined).symm⟩
  · rintro ⟨cube, observed⟩
    exact Option.isSome_of_eq_some (((environment.host state.context).read_exact _ cube).mpr observed)

variable {prior : PrefixState J VarLabel} {index : Nat} {first : Value old.context} {shifted : Value next.context}
  {firstCore : Synthesized old.context} {shiftedCore : Synthesized next.context}
  (firstFound : old.locals[index]? = some first) (firstErased : first.eraseCore = some firstCore)
  (nextFound : next.locals[index]? = some shifted) (nextErased : shifted.eraseCore = some shiftedCore)

include firstFound firstErased nextFound nextErased in
/-- Sharing the written origin policy leaves precisely the comparison
of the two installed host reads at the queried grade. -/
theorem classes_iff (shape : Shape SortLabel VarLabel) (grade : J.Obj × Nat)
    (observes : ∀ cube : (Y.carrier grade.1).At grade.2,
      (environment.host old.context).operand firstCore cube ↔ (environment.host next.context).operand shiftedCore cube) :
    classes environment old policy prior.prior prior.names prior.origin index firstCore shape grade ↔
      classes environment next policy prior.prior prior.names prior.origin index shiftedCore shape grade := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  constructor
  · rintro ⟨written, _, read⟩
    obtain ⟨cube, observed⟩ := (has_operand environment old firstCore grade).mp read
    exact ⟨written, ⟨shifted, nextFound, nextErased⟩,
      (has_operand environment next shiftedCore grade).mpr ⟨cube, (observes cube).mp observed⟩⟩
  · rintro ⟨written, _, read⟩
    obtain ⟨cube, observed⟩ := (has_operand environment next shiftedCore grade).mp read
    exact ⟨written, ⟨first, firstFound, firstErased⟩,
      (has_operand environment old firstCore grade).mpr ⟨cube, (observes cube).mpr observed⟩⟩

include nextFound nextErased in
/-- At a retained source entry, a single forward read at its selected
grade suffices. An alternative target candidate would have to read the
same written shape in the same earlier slots and therefore the same grade. -/
theorem classification (chosen : Unique sorts (classes environment old policy) prior index firstCore)
    (observes : ∀ cube : (Y.carrier chosen.val.profile.1).At chosen.val.profile.2,
      (environment.host old.context).operand firstCore cube → (environment.host next.context).operand shiftedCore cube) :
    ClassificationReplay (next := classes environment next policy) chosen shiftedCore := by
  refine ⟨?_, ?_⟩
  · obtain ⟨cube, observed⟩ := (has_operand environment old firstCore chosen.val.profile).mp chosen.val.explains.2.2
    exact ⟨chosen.val.explains.1, ⟨shifted, nextFound, nextErased⟩,
      (has_operand environment next shiftedCore chosen.val.profile).mpr ⟨cube, observes cube observed⟩⟩
  · intro alternative
    have sameShape : alternative.shape = chosen.val.shape :=
      Option.some.inj (alternative.explains.1.symm.trans chosen.val.explains.1)
    have earlier : Shape.check sorts prior.names prior.prior chosen.val.shape =
        some ⟨alternative.profile, sameShape ▸ alternative.reads⟩ :=
      Shape.check_replay sorts prior.names prior.prior _
    have sameGrade : alternative.profile = chosen.val.profile :=
      congrArg Shape.Checked.profile (Option.some.inj (earlier.symm.trans
        (Shape.check_replay sorts prior.names prior.prior ⟨chosen.val.profile, chosen.val.reads⟩)))
    rw [sameShape, sameGrade]
    exact chosen.val.explains

variable (labels : Labels VarLabel) (scope : ScopeMap ValueChart old next)

/-- Only the source trace's retained entries and their written grades
need observation transport. Both lexical lookups are at the same origin. -/
def RetainedObservations : Prop :=
  ∀ {prior : PrefixState J VarLabel} {index : Nat} {first : Value old.context} {shifted : Value next.context}
    {firstCore : Synthesized old.context} {shiftedCore : Synthesized next.context}
    (chosen : Unique sorts (classes environment old policy) prior index firstCore)
    {cube : (Y.carrier chosen.val.profile.1).At chosen.val.profile.2},
    old.locals[index]? = some first → first.eraseCore = some firstCore →
    next.locals[index]? = some shifted → shifted.eraseCore = some shiftedCore →
    ValueChart scope.change first shifted →
    (environment.host old.context).operand firstCore cube → (environment.host next.context).operand shiftedCore cube

theorem RetainedObservations.ofReplay (observes : OperandObservationReplay (environment := environment) scope) :
    RetainedObservations environment sorts policy scope := by
  intro prior index first shifted firstCore shiftedCore chosen cube _ firstErased _ nextErased chart observed
  exact observes chart firstErased nextErased observed

/-- Construct the actual trace replay from aligned locals and the native
operand reads on the selected original trace. -/
theorem traceReplay_exists (observes : RetainedObservations environment sorts policy scope)
    {prior : PrefixState J VarLabel} {indices : List Nat}
    (accepted : Trace labels sorts (classes environment old policy) (retains policy) old.locals prior indices) :
    Nonempty (Replay (classes environment next policy) (retains policy) next.locals accepted) := by
  induction accepted with
  | done => exact ⟨.done⟩
  | erased value found erased _ induction =>
    obtain ⟨shifted, targetFound, relates⟩ := scope.locals.lookup found
    obtain ⟨tail⟩ := induction
    exact ⟨.erased shifted targetFound ((erase_none_iff relates).mpr erased) tail⟩
  | omitted value found core read omitted _ induction =>
    obtain ⟨shifted, targetFound, relates⟩ := scope.locals.lookup found
    obtain ⟨targetCore, targetRead, _⟩ := coreReads.erase relates _ read
    obtain ⟨tail⟩ := induction
    exact ⟨.omitted shifted targetFound targetCore targetRead omitted tail⟩
  | retained value found core read kept chosen _ induction =>
    obtain ⟨shifted, targetFound, relates⟩ := scope.locals.lookup found
    obtain ⟨targetCore, targetRead, _⟩ := coreReads.erase relates _ read
    obtain ⟨tail⟩ := induction
    let comparison := classification environment sorts policy targetFound targetRead chosen
      fun _ observed => observes chosen found read targetFound targetRead relates observed
    exact ⟨.retained shifted targetFound targetCore targetRead kept comparison tail⟩

def traceReplay (observes : OperandObservationReplay (environment := environment) scope)
    {prior : PrefixState J VarLabel} {indices : List Nat}
    (accepted : Trace labels sorts (classes environment old policy) (retains policy) old.locals prior indices) :
    Replay (classes environment next policy) (retains policy) next.locals accepted :=
  Classical.choice (traceReplay_exists environment sorts policy labels scope
    (RetainedObservations.ofReplay environment sorts policy scope observes) accepted)

/-- Forward native observations of the paired cores give the comparison
used by both the trace and the actual operand tuple replay. -/
theorem observations_of_cores
    (observes : ∀ {first : Synthesized old.context} {shifted : Synthesized next.context} {i : J.Obj} {d : Nat}
      {cube : (Y.carrier i).At d}, CoreChart scope.change first shifted →
      (environment.host old.context).operand first cube → (environment.host next.context).operand shifted cube) :
    OperandObservationReplay (environment := environment) scope := by
  intro i d first shifted firstCore shiftedCore cube related firstErased nextErased observed
  obtain ⟨core, actual, chart⟩ := coreReads.erase related _ firstErased
  cases Option.some.inj (actual.symm.trans nextErased)
  exact observes chart observed

section Requests

open LedgerIteration
open SignatureGeneratedComputations (Occurrence ReadingWithOutput)
open SignatureNativeParameterClassifier (request)
open SignatureOutputInferredSites (Request)

variable {registry : HeadResolution.Registry signature} {external : SignatureExternalProducts.Host.{u}}
  {full : FullTarget rows (domains.templates C)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value} {source : Occurrence registry}
  {X : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "Reading" localState:arg =>
  ReadingWithOutput environment external full supplier
    (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output (localState).locals source

variable (firstReading : Reading old) (nextReading : Reading next)
  (firstParameter : (d : Nat) × old.context.At d) (nextParameter : (d : Nat) × next.context.At d)
  (sortEq : DecidableEq J.Obj)
  (firstCatalog : List (SignatureInferredResultSorts.Candidate sorts X firstReading.binder.scope))
  (nextCatalog : List (SignatureInferredResultSorts.Candidate sorts X nextReading.binder.scope))

set_option hygiene false in
local notation "FirstRequest" => request policy labels firstReading firstParameter sortEq firstCatalog
set_option hygiene false in
local notation "NextRequest" => request policy labels nextReading nextParameter sortEq nextCatalog

/-- The public request pullback reads its retained-input trace from the
same written policy and the actual compared lexical scope. -/
def requestPullback (accepted : (FirstRequest).Checked)
    (observes : OperandObservationReplay (environment := environment) scope)
    (binder : Map nextReading.binder.scope firstReading.binder.scope)
    (motive : binder.thenMap firstReading.motive.code = nextReading.motive.code)
    (catalogue : nextCatalog = firstCatalog.map (fun candidate => candidate.reindex binder))
    (conversions : ∀ candidate ∈ firstCatalog,
      environment.localCompiler.identity.converts (binder.thenMap firstReading.motive.code) (binder.thenMap candidate.code) ↔
      environment.localCompiler.identity.converts firstReading.motive.code candidate.code)
    (grade : nextParameter.1 = firstParameter.1)
    (sample : scope.change.apply (grade ▸ nextParameter.2) = firstParameter.2) :
    Request.Pullback (FirstRequest) (NextRequest) accepted scope.change binder where
  labels := rfl
  length := scope.locals.length_eq
  trace := traceReplay environment sorts policy labels scope observes accepted.trace
  motive := motive
  catalogue := catalogue
  conversions := conversions
  grade := grade
  sample := sample

end Requests

section Configured

open LedgerIteration
open SignatureConstructorObservation (Configuration Chart)
open SignatureFormedNativeCallReplay (SamplesAlong configured_operands_at)
open SignatureIdentityCompiler (Context)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureRepresentedPositiveCoverage (SelectedSourceSamples TerminalConversionsAt configured_member_observation_reflect)
open SignatureUnifiedSurface (LocalCompiler)

variable (config : Configuration signature Y) (compiler : LocalCompiler.{m})
  (full : FullTarget rows (domains.templates C))
  {Γ Δ : Context.{m}} (change : Map Δ Γ)

set_option hygiene false in
local notation "Model" => SignatureConstructorObservation.environment rows config compiler full

/-- The configured constructor host observes the same actual cube in
both scopes. Reverse availability is used at the queried grade, and
only the configured terminal-member conversions must reflect. -/
theorem configured_observations_iff
    (converts : ConversionReplay compiler.identity compiler.identity)
    (samples : SamplesAlong config change)
    (covered : SelectedSourceSamples (Γ := Γ) (Δ := Δ) config)
    (reflects : TerminalConversionsAt config compiler change)
    {first : Synthesized Γ} {shifted : Synthesized Δ} {i : J.Obj} {d : Nat}
    {cube : (Y.carrier i).At d} (related : CoreChart change first shifted) :
    ((Model).host Γ).operand first cube ↔ ((Model).host Δ).operand shifted cube := by
  refine ⟨configured_operands_at rows config compiler full converts samples related, ?_⟩
  intro observed
  cases related with
  | member chart =>
    exact configured_member_observation_reflect rows config compiler full change samples covered reflects chart observed
  | line _ =>
    obtain ⟨point, _, seen⟩ := observed
    cases chosen : config.chart i <;> rw [chosen] at seen <;> cases seen
  | @code first shifted names =>
    obtain ⟨targetPoint, foundTarget, seen⟩ := observed
    have present := covered i d (Option.isSome_of_eq_some foundTarget)
    let sourcePoint := (config.point Γ i d).get present
    have foundSource : config.point Γ i d = some sourcePoint := (Option.some_get present).symm
    obtain ⟨moved, foundMoved, atPoint⟩ := samples i d foundSource
    have same := Option.some.inj (foundMoved.symm.trans foundTarget)
    subst moved
    refine ⟨sourcePoint, foundSource, ?_⟩
    cases chosen : config.chart i with
    | member _ =>
      rw [chosen] at seen
      cases seen
    | code encoding _ =>
      rw [chosen] at seen
      change encoding.apply cube = shifted.name.apply targetPoint at seen
      change encoding.apply cube = first.name.apply sourcePoint
      exact seen.trans ((congrArg (fun map : Map Δ russellUniverse.{m} => map.apply targetPoint) names).trans
        (congrArg first.name.apply atPoint))

end Configured

end
end NatCubical.Glue.Sections.SignatureNativeParameterReindex
