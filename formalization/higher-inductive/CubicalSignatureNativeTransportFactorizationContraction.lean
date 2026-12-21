import CubicalSignatureStrictTransportFactorizationPath
import CubicalSignatureNativeTransportFactorizationEvaluation
import CubicalSignatureNativeVaryingSpanPathTransposition

namespace NatCubical.Glue.Sections.SignatureNativeTransportFactorizationContraction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingTransportRoutes (Way)
open SignatureNativeVaryingSignedPathFunctor (paths)
open SignatureNativeSignedPathEvaluationPullback (evaluation)
open SignatureNativeVaryingSpanLineSampling (realizedLine centerRoute toLine toLine_natural)
open SignatureNativeVaryingSpanPathTransposition
  (transpose crossing half crossing_target half_target crossing_center crossing_half half_original)
open SignatureNativeTransportFactorizationEvaluation (Fixed onEvaluated realizedEvaluation)
open SignatureStrictTransportFactorizations (category Move)
open SignatureStrictTransportFactorizationPath
  (Operation applyData applyDiagram applyComparison pointFromPathComparisons)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse Transformation)
open RoofNerves
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureCocycleNerveInitiality (constant)
open SignatureMarkedRowCartesianLifts (baseArrow baseArrow_comp)
open SignatureNativeMarkedTransportRowLifts (earlierSpan)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (source : JointSpan ends)

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev G := transport ends

def halfOp : Operation (G := G) (S := source) (paths ends) where
  apply route := transpose (half route)
  natural route arrow := (half_target route arrow).symm

def crossOp : Operation (G := G) (S := source) (paths ends) where
  apply route := transpose (crossing route)
  natural route arrow := (crossing_target route arrow).symm

def inputOp : Operation (G := G) (S := source) (Nerve.identity lines) :=
  ⟨fun r => r, fun _ _ => rfl⟩

def lowerOp : Operation (G := G) (S := source) (Nerve.identity lines) where
  apply {X} route := spans.thenDo ((halfOp source).apply route) (G.map ((evaluation ends false).component X))
  natural {X Y} route arrow := by
    let lo := evaluation ends false
    let before := (halfOp source).apply route
    have comp := (G.map_comp (lo.component X) arrow).symm.trans
      ((congrArg G.map (lo.natural arrow).symm).trans (G.map_comp ((paths ends).map arrow) (lo.component Y)))
    exact (spans.assoc _ _ _).trans ((congrArg (spans.thenDo before) comp).trans
      ((spans.assoc _ _ _).symm.trans
        (congrArg (fun r => spans.thenDo r (G.map (lo.component Y))) ((halfOp source).natural route arrow))))

def centerOp : Operation (G := G) (S := source) (Nerve.identity lines) where
  apply route := spans.thenDo (centerRoute source) (G.map (toLine route))
  natural route arrow := (spans.assoc _ _ _).trans
    (congrArg (spans.thenDo (centerRoute source))
      ((G.map_comp _ _).symm.trans (congrArg G.map (toLine_natural route arrow).symm)))

variable {targets : Bool → Model ends} (goals : ∀ i, Way source (targets i))

private abbrev dataAt := SignatureNativeTransportFactorizationEvaluation.Data (targets := targets) source goals

private theorem halfKeeps (x : dataAt source goals) (h : Fixed source goals x) :
    Fixed source (fun i => (halfOp source).apply (goals i)) (applyData (halfOp source) x) :=
  ⟨h.apex, h.route⟩

private theorem crossKeeps (x : dataAt source goals) (h : Fixed source goals x) :
    Fixed source (fun i => (crossOp source).apply (goals i)) (applyData (crossOp source) x) :=
  ⟨h.apex, h.route⟩

private theorem inputKeeps (x : dataAt source goals) (h : Fixed source goals x) :
    Fixed source goals (applyData (inputOp source) x) :=
  ⟨h.apex, h.route⟩

private def retag {V A B : P.models.Obj} (proof : A = B)
    (f : P.models.Hom V A) : P.models.Hom V B :=
  proof ▸ f

private theorem readsRetag {Z : Model ends} {base : P.models.Obj}
    (same : Z.old = base) (route : Way source Z) :
    baseArrow (earlierSpan ends) (X := source) (Y := G.obj Z) rfl same route = retag same route.middle.old := by
  cases same
  rfl

private theorem rightId {V : P.models.Obj} (proof : V = source.span.middle.old)
    (f : P.models.Hom source.span.middle.old V) :
    retag proof (P.models.thenDo f (P.models.id V)) = retag proof f :=
  congrArg (retag proof) (P.models.then_id f)

private theorem leftId {V : P.models.Obj} (proof : V = source.span.middle.old)
    (f : P.models.Hom source.span.middle.old V) :
    retag proof (P.models.thenDo (P.models.id source.span.middle.old) f) = retag proof f :=
  congrArg (retag proof) (P.models.id_then f)

private theorem lowerKeeps (x : dataAt source goals) (h : Fixed source goals x) :
    Fixed source (fun i => (lowerOp source).apply (goals i)) (applyData (lowerOp source) x) := by
  refine ⟨h.apex, ?_⟩
  exact (readsRetag source h.apex ((lowerOp source).apply x.route)).trans
    ((rightId source h.apex x.route.middle.old).trans ((readsRetag source h.apex x.route).symm.trans h.route))

private theorem centerKeeps (x : dataAt source goals) (h : Fixed source goals x) :
    Fixed source (fun i => (centerOp source).apply (goals i)) (applyData (centerOp source) x) := by
  refine ⟨h.apex, ?_⟩
  exact (readsRetag source h.apex ((centerOp source).apply x.route)).trans
    ((leftId source h.apex x.route.middle.old).trans ((readsRetag source h.apex x.route).symm.trans h.route))

private abbrev halfUpper :=
  onEvaluated source goals true (fun i => (halfOp source).apply (goals i)) (fun i => half_original (goals i))

private abbrev halfLower :=
  onEvaluated source (fun i => (lowerOp source).apply (goals i)) false
    (fun i => (halfOp source).apply (goals i)) (fun _ => rfl)

private abbrev crossLower :=
  onEvaluated source (fun i => (lowerOp source).apply (goals i)) false
    (fun i => (crossOp source).apply (goals i)) (fun i => crossing_half (goals i))

private abbrev crossUpper :=
  onEvaluated source (fun i => (centerOp source).apply (goals i)) true
    (fun i => (crossOp source).apply (goals i)) (fun i => crossing_center (goals i))

private def readHalfUpper :
    Transformation ((applyDiagram (halfOp source) (halfKeeps source goals)).comp (halfUpper source goals))
      (Nerve.identity (category (Fixed source goals))) :=
  applyComparison (halfOp source) (halfKeeps source goals) (inputOp source) (evaluation ends true)
    (inputKeeps source goals) (fun route => half_original route) (fun _ h => ⟨h.apex, h.route⟩)

private def readHalfLower :
    Transformation ((applyDiagram (halfOp source) (halfKeeps source goals)).comp (halfLower source goals))
      (applyDiagram (lowerOp source) (lowerKeeps source goals)) :=
  applyComparison (halfOp source) (halfKeeps source goals) (lowerOp source) (evaluation ends false)
    (lowerKeeps source goals) (fun _ => rfl) (fun _ h => ⟨h.apex, h.route⟩)

private def readCrossLower :
    Transformation ((applyDiagram (crossOp source) (crossKeeps source goals)).comp (crossLower source goals))
      (applyDiagram (lowerOp source) (lowerKeeps source goals)) :=
  applyComparison (crossOp source) (crossKeeps source goals) (lowerOp source) (evaluation ends false)
    (lowerKeeps source goals) (fun route => crossing_half route) (fun _ h => ⟨h.apex, h.route⟩)

private def readCrossUpper :
    Transformation ((applyDiagram (crossOp source) (crossKeeps source goals)).comp (crossUpper source goals))
      (applyDiagram (centerOp source) (centerKeeps source goals)) :=
  applyComparison (crossOp source) (crossKeeps source goals) (centerOp source) (evaluation ends true)
    (centerKeeps source goals) (fun route => crossing_center route) (fun _ h => ⟨h.apex, h.route⟩)

private def center : (category (Fixed source (fun i => (centerOp source).apply (goals i)))).Obj :=
  ⟨⟨realizedLine source, centerRoute source, fun i => toLine (goals i), fun _ => rfl⟩, ⟨rfl, rfl⟩⟩

private def readCenter :
    Transformation (constant _ _ (center source goals)) (applyDiagram (centerOp source) (centerKeeps source goals)) where
  component x := ⟨toLine x.val.route, rfl, fun i =>
    (toLine_natural x.val.route (x.val.leg i)).symm.trans (congrArg toLine (x.val.agrees i))⟩
  natural {X _Y} f := Move.ext
    ((lines.id_then _).trans ((congrArg toLine f.route).symm.trans (toLine_natural X.val.route f.value)))

/-- For any actual span source with two arbitrary strict routes to
    transported line targets, the strict factorization space over the
    source's earlier identity has a contractible realization. -/
def realizedPoint : Inverse (nativeRealization.roofPoint (category (Fixed source goals))) :=
  pointFromPathComparisons nativeRealization
    (applyDiagram (halfOp source) (halfKeeps source goals))
    (applyDiagram (crossOp source) (crossKeeps source goals))
    (halfUpper source goals) (halfLower source goals) (crossLower source goals) (crossUpper source goals)
    (applyDiagram (lowerOp source) (lowerKeeps source goals)) (center source goals)
    (applyDiagram (centerOp source) (centerKeeps source goals))
    (readHalfUpper source goals) (readHalfLower source goals) (readCrossLower source goals)
    (readCrossUpper source goals) (readCenter source goals)
    (realizedEvaluation source goals true _ (fun i => half_original (goals i)))
    (realizedEvaluation source _ false _ (fun _ => rfl))
    (realizedEvaluation source _ false _ (fun i => crossing_half (goals i)))
    (realizedEvaluation source _ true _ (fun i => crossing_center (goals i)))

end
end NatCubical.Glue.Sections.SignatureNativeTransportFactorizationContraction
