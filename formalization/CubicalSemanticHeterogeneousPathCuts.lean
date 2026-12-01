import CubicalHeterogeneousPathCuts
import CubicalLocalEndpointValues

namespace NatCubical.DependentVectors.HeterogeneousPathCuts

open BoundSides (CubeSub Profile)
open SimpleFunctions (RelatedValuationsWith SymbolicValuation singleChart)
open PathCuts (EndpointReadback EndpointForced semanticEndpoint)

/-- Each request has its own chart in its own exterior dimension set. -/
inductive RequestCharts : List Request → Type
  | nil : RequestCharts []
  | cons (chart : Profile request.signature.dims) (tail : RequestCharts rest) :
    RequestCharts (request :: rest)

inductive SemanticUse (scope : List Signature) (request : Request) (chart : Profile request.signature.dims) where
  | ordinary (value : NormalUse scope request)
  | endpoint (value : EndpointReadback chart request.argument request.signature.boundary)

def NormalUse.semanticReadback (normal : NormalUse scope request) (chart : Profile request.signature.dims) :
    SemanticUse scope request chart :=
  match semanticEndpoint chart request.signature.boundary request.argument with
  | none => .ordinary normal
  | some endpoint => .endpoint endpoint

inductive SemanticBatch (scope : List Signature) : {requests : List Request} → RequestCharts requests → Type
  | nil : SemanticBatch scope .nil
  | cons (head : SemanticUse scope request chart) (tail : SemanticBatch scope charts) :
    SemanticBatch scope (.cons chart charts)

def NormalBatch.semanticReadback (normal : NormalBatch scope requests)
    (charts : RequestCharts requests) : SemanticBatch scope charts :=
  match normal, charts with
  | .nil, .nil => .nil
  | .cons use tail, .cons chart rest => .cons (use.semanticReadback chart) (tail.semanticReadback rest)

def eliminateSemanticCuts (batch : Batch scope requests) (charts : RequestCharts requests) :
    SemanticBatch scope charts :=
  (eliminateCuts batch).semanticReadback charts

/-- An endpoint result is compared with the actual input value using
    related valuations at their own reindexed types. Ordinary results
    still use the original directed conversion. -/
def SemanticUse.Sound (result : SemanticUse scope request chart)
    (paths : Assignment scope Signature.Path) (original : request.Term) : Prop :=
  match result with
  | .ordinary normal => LocalDirectedConversion original (normal.eval paths)
  | .endpoint readback =>
    let sig := request.signature
    let actual := pathArgument request.argument
    let closed := CubeSub.close readback.side
    ∀ {v : Nat} (_ : CCHMGeometry.Consistent (BoundSides.signed chart)) (numbers : Fin v → Nat)
      {a b : SymbolicValuation v sig.dims sig.ordinary},
      RelatedValuationsWith (singleChart sig.dims) chart a b →
      ∀ (atArgument : LocalValuation numbers a (sig.lineContext.reindex actual))
        (atEndpoint : LocalValuation numbers b (sig.lineContext.reindex closed)),
        LocalReindexRelated chart sig.lineContext actual closed numbers a b atArgument atEndpoint →
          FamilyObservation.Rel chart
            ((sig.family.reindex actual).observe numbers a (original.eval numbers a atArgument))
            ((sig.family.reindex closed).observe numbers b (readback.term.eval numbers b atEndpoint))

theorem NormalUse.semanticReadback_sound (normal : NormalUse scope request) (chart : Profile request.signature.dims)
    (paths : Assignment scope Signature.Path) (path : request.signature.Path)
    (original : LocalDirectedConversion (path.apply request.argument) (normal.eval paths)) :
    (normal.semanticReadback chart).Sound paths (path.apply request.argument) := by
  unfold NormalUse.semanticReadback
  cases found : semanticEndpoint chart request.signature.boundary request.argument with
  | none => exact original
  | some endpoint =>
    intro v valid numbers a b related atArgument atEndpoint localSupport
    exact endpoint.local_sound path valid numbers related atArgument atEndpoint localSupport

/-- Recover the actual normalized path operands behind the source
    applications, without changing their heterogeneous result types. -/
inductive ApplicationPaths : List Request → Type
  | nil : ApplicationPaths []
  | cons (path : request.signature.Path) (tail : ApplicationPaths rest) :
    ApplicationPaths (request :: rest)

def ApplicationPaths.eval (operands : ApplicationPaths requests) : Results requests :=
  match operands with
  | .nil => .nil
  | .cons (request := request) path rest => .cons (path.apply request.argument) rest.eval

def Batch.pathOperands (batch : Batch scope requests) (paths : Assignment scope Signature.Path) :
    ApplicationPaths requests :=
  match batch with
  | .nil => .nil
  | .use head _ rest => .cons (head.eval paths) (rest.pathOperands paths)
  | .cut value body => body.pathOperands (paths.extend (value.eval paths))

theorem Batch.pathOperands_eval (batch : Batch scope requests) (paths : Assignment scope Signature.Path) :
    (batch.pathOperands paths).eval = batch.eval paths := by
  induction batch with
  | nil => rfl
  | use head argument rest ih => simp only [Batch.pathOperands, Batch.eval, ApplicationPaths.eval, ih]
  | cut value body ih => exact ih (paths.extend (value.eval paths))

inductive SemanticBatch.Sound {scope : List Signature} (paths : Assignment scope Signature.Path) :
    {requests : List Request} → {charts : RequestCharts requests} →
      (result : SemanticBatch scope charts) → Results requests → Prop
  | nil : Sound (@paths) .nil .nil
  | cons {request : Request} {requests : List Request} {chart : Profile request.signature.dims}
      {charts : RequestCharts requests} {use : SemanticUse scope request chart} {rest : SemanticBatch scope charts}
      {original : request.Term} {before : Results requests}
      (head : use.Sound paths original) (tail : Sound (@paths) rest before) :
      Sound (@paths) (.cons use rest) (.cons original before)

theorem NormalBatch.semanticReadback_sound (normal : NormalBatch scope requests)
    (paths : Assignment scope Signature.Path) (charts : RequestCharts requests)
    (inputs : ApplicationPaths requests) (old : Results.Equivalent inputs.eval (normal.eval paths)) :
    (normal.semanticReadback charts).Sound paths inputs.eval := by
  induction inputs with
  | nil =>
    cases normal
    cases charts
    exact .nil
  | cons head tail ih =>
    cases normal with
    | cons use rest =>
      cases charts with
      | cons chart charts =>
        cases old with
        | cons eq next =>
          exact .cons (use.semanticReadback_sound chart paths head eq) (ih rest charts next)

/-- Semantic endpoint cut elimination for heterogeneous requests. -/
theorem eliminateSemanticCuts_sound (batch : Batch scope requests) (charts : RequestCharts requests)
    (paths : Assignment scope Signature.Path) :
    (eliminateSemanticCuts batch charts).Sound paths (batch.eval paths) := by
  have previous := eliminateCuts_sound batch paths
  rw [← batch.pathOperands_eval paths] at previous ⊢
  exact (eliminateCuts batch).semanticReadback_sound paths charts (batch.pathOperands paths) previous

/-- The existing ready dependency graph computes the cut-free batch
    before performing the chart-specific semantic readback. -/
def Batch.compileSemanticElimination (batch : Batch scope requests) (charts : RequestCharts requests) :
    ReadyCuts.Rooted (SemanticBatch scope charts) :=
  batch.compileElimination.map (fun normalized => normalized.semanticReadback charts)

theorem Batch.compileSemanticElimination_terminal (batch : Batch scope requests) (charts : RequestCharts requests)
    {state : ReadyCuts.State (batch.compileSemanticElimination charts).program}
    (reachable : ReadyCuts.Reaches (ReadyCuts.initial (batch.compileSemanticElimination charts).program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values (batch.compileSemanticElimination charts).root).map
      (cast (batch.compileSemanticElimination charts).resultType) =
        some (eliminateSemanticCuts batch charts) := by
  rw [(batch.compileSemanticElimination charts).terminal_value reachable terminal]
  simp only [Batch.compileSemanticElimination, Batch.compileElimination, ReadyCuts.Rooted.canonical_map,
    Batch.compile_canonical, eliminateSemanticCuts, eliminateCuts]

namespace Examples

private def chosenCharts : RequestCharts requests :=
  .cons [] (.cons [((show Fin 1 from 0), false)] (.cons [] .nil))

private def endpointSides (batch : SemanticBatch scope charts) : List (Option Bool) :=
  match batch with
  | .nil => []
  | .cons (.ordinary _) rest => none :: endpointSides rest
  | .cons (.endpoint readback) rest => some readback.side :: endpointSides rest

/-- The two signatures in the source have independent
    telescopes. The mixed neutral use in the middle request now reads
    as zero under its own chart, without supplying either free path. -/
theorem mixedNeutral_reads_semantic_endpoint :
    endpointSides (eliminateSemanticCuts openProgram chosenCharts) = [some true, some false, some false] := by
  decide +kernel

#guard endpointSides (eliminateSemanticCuts openProgram chosenCharts) == [some true, some false, some false]

end Examples

end NatCubical.DependentVectors.HeterogeneousPathCuts
