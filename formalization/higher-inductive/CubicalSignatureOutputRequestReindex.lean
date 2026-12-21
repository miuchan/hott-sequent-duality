import CubicalSignatureOutputInferredSites
import CubicalSignatureInferredParametersReindex
import CubicalSignatureResultCatalogueReindex

namespace NatCubical.Glue.Sections.SignatureOutputInferredSites.Request

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput Parameters)
open SignatureInferredParameters (Labels PrefixState order)
open SignatureInferredParameters.Reindex (Replay)
open SignatureInferredResultSorts (Candidate Match resolve reindexListed output_exact resolve_reindex_replay)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {X : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option hygiene false in
local notation "NativeHost" => environment.localCompiler.identity

set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier Adapter output

variable {before after : State.{u} Value} {occurrence : Occurrence registry}
  {sourceReading : ReadingAt before.locals occurrence} {targetReading : ReadingAt after.locals occurrence}
  (source : Request sorts X VarLabel before sourceReading)
  (target : Request sorts X VarLabel after targetReading)
  (old : source.Checked)
  (contextChange : Map after.context before.context)
  (binderChange : Map targetReading.binder.scope sourceReading.binder.scope)

/-- Local data for rerunning a request at the same written occurrence.
    The binder map compares the motives actually read by both checkers. -/
structure Pullback where
  labels : source.labels = target.labels
  length : before.locals.length = after.locals.length
  trace : Replay target.classes target.retain after.locals old.trace
  motive : binderChange.thenMap sourceReading.motive.code = targetReading.motive.code
  catalogue : target.catalog = source.catalog.map (fun candidate => candidate.reindex binderChange)
  conversions : ∀ candidate ∈ source.catalog,
    (NativeHost).converts (binderChange.thenMap sourceReading.motive.code) (binderChange.thenMap candidate.code) ↔
      (NativeHost).converts sourceReading.motive.code candidate.code
  grade : target.parameter.1 = source.parameter.1
  sample : contextChange.apply (grade ▸ target.parameter.2) = source.parameter.2

namespace Pullback

variable {source target old contextChange binderChange}
  (data : Pullback source target old contextChange binderChange)

private def relabelTrace {first next : Labels VarLabel} (same : first = next)
    (trace : SignatureInferredParameters.Trace first sorts target.classes target.retain after.locals PrefixState.empty (order after)) :
    SignatureInferredParameters.Trace next sorts target.classes target.retain after.locals PrefixState.empty (order after) :=
  same ▸ trace

private theorem relabelTrace_parameters {first next : Labels VarLabel} (same : first = next)
    (trace : SignatureInferredParameters.Trace first sorts target.classes target.retain after.locals PrefixState.empty (order after)) :
    (relabelTrace (target := target) same trace).parameters = trace.parameters := by
  cases same
  rfl

def traceAt : target.Trace :=
  relabelTrace (target := target) data.labels (data.trace.runInferred data.length).trace

private theorem infer_relabel {first next : Labels VarLabel} (same : first = next)
    {trace : SignatureInferredParameters.Trace first sorts target.classes target.retain after.locals PrefixState.empty (order after)}
    (found : SignatureInferredParameters.infer first sorts after target.classes target.retain = some trace) :
    SignatureInferredParameters.infer next sorts after target.classes target.retain = some (relabelTrace (target := target) same trace) := by
  cases same
  exact found

theorem readParameters_exact : target.readParameters = some data.traceAt :=
  infer_relabel (target := target) data.labels (data.trace.infer_replays data.length)

private def castMatch {first next : Map targetReading.binder.scope russellUniverse.{u}} (same : first = next)
    (chosen : Match NativeHost first sorts X) : Match NativeHost next sorts X := same ▸ chosen

private theorem castMatch_candidate {first next : Map targetReading.binder.scope russellUniverse.{u}} (same : first = next)
    (chosen : Match NativeHost first sorts X) : (castMatch same chosen).candidate = chosen.candidate := by
  cases same
  rfl

private theorem resolve_cast {first next : Map targetReading.binder.scope russellUniverse.{u}} (same : first = next)
    (decideSort : DecidableEq J.Obj) (catalogue : List (Candidate sorts X targetReading.binder.scope))
    {chosen : Match NativeHost first sorts X} (found : resolve NativeHost first decideSort catalogue = some chosen) :
    resolve NativeHost next decideSort catalogue = some (castMatch same chosen) := by
  cases same
  exact found

set_option hygiene false in
local notation "Listed" => (output_exact (NativeHost) sourceReading.motive.code source.sortEq source.catalog old.resultRead).1

set_option hygiene false in
local notation "Moved" => reindexListed (NativeHost) sourceReading.motive.code source.catalog binderChange data.conversions old.result Listed

def resultAt : Match NativeHost targetReading.motive.code sorts X :=
  castMatch data.motive Moved

theorem readSort_exact : target.readSort = some data.resultAt := by
  have sameDecision : target.sortEq = source.sortEq := Subsingleton.elim _ _
  change resolve NativeHost targetReading.motive.code target.sortEq target.catalog = some data.resultAt
  rw [data.catalogue, sameDecision]
  exact resolve_cast data.motive source.sortEq _
    (resolve_reindex_replay NativeHost sourceReading.motive.code source.catalog binderChange data.conversions source.sortEq old.resultRead)

/-- The transported evidence builds an output of the actual target
    request, including both of its successful option readings. -/
def checked : target.Checked :=
  ⟨data.traceAt, data.readParameters_exact, data.resultAt, data.readSort_exact⟩

theorem infer_replay : target.infer = some data.checked :=
  target.infer_replay data.checked

theorem parameters_exact : data.checked.site.parameters = old.site.parameters :=
  (relabelTrace_parameters (target := target) data.labels (data.trace.runInferred data.length).trace).trans
    (data.trace.runInferred data.length).parameters

theorem candidate_exact : data.checked.result.candidate = old.result.candidate.reindex binderChange :=
  castMatch_candidate data.motive Moved

theorem token_exact : data.checked.site.resultToken = old.site.resultToken :=
  congrArg Candidate.token data.candidate_exact

theorem sort_exact : data.checked.site.resultSort = old.site.resultSort :=
  congrArg Candidate.sort data.candidate_exact

theorem degree_exact : data.checked.site.degree = old.site.degree :=
  congrArg occurrence.degree data.grade

theorem sample_exact : contextChange.apply (data.grade ▸ data.checked.site.parameter.2) = old.site.parameter.2 :=
  data.sample

/-- The raw operation emitted at this same address is literally the
    original one, with its names, parameter profiles and result grade. -/
theorem emit_exact {Token : Type m} : data.checked.site.emit (Token := Token) = old.site.emit (Token := Token) := by
  change data.checked.site.parameters.emit data.checked.site.resultToken data.checked.site.degree =
    old.site.parameters.emit old.site.resultToken old.site.degree
  rw [data.parameters_exact, data.token_exact, data.degree_exact]

theorem head_exact :
    (⟨data.checked.site.parameters.inputs, data.checked.site.resultSort, data.checked.site.degree⟩ : Head J) =
      ⟨old.site.parameters.inputs, old.site.resultSort, old.site.degree⟩ := by
  rw [data.parameters_exact, data.sort_exact, data.degree_exact]

private theorem castMatch_interpret {first next : Map targetReading.binder.scope russellUniverse.{u}} (same : first = next)
    (chosen : Match NativeHost first sorts X) : HEq (castMatch same chosen).interpret chosen.interpret := by
  cases same
  rfl

theorem interpret_exact :
    HEq data.checked.interpretation
      (cast (congrArg (fun family : Fibrant.{u+1,u} targetReading.binder.scope =>
        Map family.family.total (X.carrier old.site.resultSort))
        (Russell.decodeFibrant_reindex sourceReading.motive.code binderChange))
        (((Russell.decodeFibrant sourceReading.motive.code).family.reindexFamilyMap binderChange).value.thenMap old.interpretation)) :=
  (castMatch_interpret data.motive Moved).trans
    (heq_of_eq (old.result.interpret_reindex binderChange ((data.conversions old.result.candidate Listed).mpr old.result.converts)))

end Pullback

end

end NatCubical.Glue.Sections.SignatureOutputInferredSites.Request
