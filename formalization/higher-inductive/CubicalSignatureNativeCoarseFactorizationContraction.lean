import CubicalSignatureNativeTransportFactorizationContraction
import CubicalSignatureNativeCoarseFactorizationEvaluation

namespace NatCubical.Glue.Sections.SignatureNativeCoarseFactorizationContraction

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
open SignatureNativeCoarseFactorizationEvaluation (Marked onEvaluated realizedEvaluation pushKeeps)
open SignatureNativeTransportFactorizationContraction (halfOp crossOp inputOp lowerOp centerOp)
open SignatureStrictTransportFactorizations (category Move)
open SignatureStrictTransportFactorizationPath
  (Operation applyData applyDiagram applyComparison pointFromPathComparisons)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse Transformation)
open RoofNerves
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureCocycleNerveInitiality (constant)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (source : JointSpan ends)

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev G := transport ends

variable {targets : Bool → Model ends} (goals : ∀ i, Way source (targets i))

private abbrev dataAt := SignatureNativeTransportFactorizationEvaluation.Data (targets := targets) source goals

private theorem halfKeeps (x : dataAt source goals) (h : Marked source goals x) :
    Marked source (fun i => (halfOp source).apply (goals i)) (applyData (halfOp source) x) := h

private theorem crossKeeps (x : dataAt source goals) (h : Marked source goals x) :
    Marked source (fun i => (crossOp source).apply (goals i)) (applyData (crossOp source) x) := h

private theorem inputKeeps (x : dataAt source goals) (h : Marked source goals x) :
    Marked source goals (applyData (inputOp source) x) := h

private theorem lowerKeeps (x : dataAt source goals) (h : Marked source goals x) :
    Marked source (fun i => (lowerOp source).apply (goals i)) (applyData (lowerOp source) x) := h

private theorem centerKeeps (x : dataAt source goals) (h : Marked source goals x) :
    Marked source (fun i => (centerOp source).apply (goals i)) (applyData (centerOp source) x) := h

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
      (Nerve.identity (category (Marked source goals))) :=
  applyComparison (halfOp source) (halfKeeps source goals) (inputOp source) (evaluation ends true)
    (inputKeeps source goals) (fun route => half_original route) (pushKeeps source goals true _ (fun i => half_original (goals i)))

private def readHalfLower :
    Transformation ((applyDiagram (halfOp source) (halfKeeps source goals)).comp (halfLower source goals))
      (applyDiagram (lowerOp source) (lowerKeeps source goals)) :=
  applyComparison (halfOp source) (halfKeeps source goals) (lowerOp source) (evaluation ends false)
    (lowerKeeps source goals) (fun _ => rfl) (pushKeeps source _ false _ (fun _ => rfl))

private def readCrossLower :
    Transformation ((applyDiagram (crossOp source) (crossKeeps source goals)).comp (crossLower source goals))
      (applyDiagram (lowerOp source) (lowerKeeps source goals)) :=
  applyComparison (crossOp source) (crossKeeps source goals) (lowerOp source) (evaluation ends false)
    (lowerKeeps source goals) (fun route => crossing_half route) (pushKeeps source _ false _ (fun i => crossing_half (goals i)))

private def readCrossUpper :
    Transformation ((applyDiagram (crossOp source) (crossKeeps source goals)).comp (crossUpper source goals))
      (applyDiagram (centerOp source) (centerKeeps source goals)) :=
  applyComparison (crossOp source) (crossKeeps source goals) (centerOp source) (evaluation ends true)
    (centerKeeps source goals) (fun route => crossing_center route) (pushKeeps source _ true _ (fun i => crossing_center (goals i)))

variable (cover : P.Marked (goals false).middle.old)

private def center : (category (Marked source (fun i => (centerOp source).apply (goals i)))).Obj :=
  ⟨⟨realizedLine source, centerRoute source, fun i => toLine (goals i), fun _ => rfl⟩, cover⟩

private def readCenter :
    Transformation (constant _ _ (center source goals cover)) (applyDiagram (centerOp source) (centerKeeps source goals)) where
  component x := ⟨toLine x.val.route, rfl, fun i =>
    (toLine_natural x.val.route (x.val.leg i)).symm.trans (congrArg toLine (x.val.agrees i))⟩
  natural {X _Y} f := Move.ext
    ((lines.id_then _).trans ((congrArg toLine f.route).symm.trans (toLine_natural X.val.route f.value)))

/-- For an actual span roof marked on its earlier left leg, the global
    coarse-roof strict factorization space has a contractible
    realization, with the right earlier leg arbitrary. -/
def realizedPoint : Inverse (nativeRealization.roofPoint (category (Marked source goals))) :=
  pointFromPathComparisons nativeRealization
    (applyDiagram (halfOp source) (halfKeeps source goals))
    (applyDiagram (crossOp source) (crossKeeps source goals))
    (halfUpper source goals) (halfLower source goals) (crossLower source goals) (crossUpper source goals)
    (applyDiagram (lowerOp source) (lowerKeeps source goals)) (center source goals cover)
    (applyDiagram (centerOp source) (centerKeeps source goals))
    (readHalfUpper source goals) (readHalfLower source goals) (readCrossLower source goals)
    (readCrossUpper source goals) (readCenter source goals cover)
    (realizedEvaluation source goals true _ (fun i => half_original (goals i)))
    (realizedEvaluation source _ false _ (fun _ => rfl))
    (realizedEvaluation source _ false _ (fun i => crossing_half (goals i)))
    (realizedEvaluation source _ true _ (fun i => crossing_center (goals i)))

end
end NatCubical.Glue.Sections.SignatureNativeCoarseFactorizationContraction
