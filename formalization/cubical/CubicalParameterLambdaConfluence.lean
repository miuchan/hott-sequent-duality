import CubicalParameterAdministrativePeaks
import CubicalParameterOrdinaryPeaks
import CubicalParameterRussellPeaks
import CubicalParameterLambdaKanGluePeaks
import CubicalParameterGeneralBetaSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open NatCubical.SimpleFunctions (ReductionJoin ReductionPath)

/-- The remaining principal overlaps are two Path contractions at
the same accepted source. Their targets are written terms. -/
def LambdaPathPeaksJoin (registry : Conversions) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {source left right : ParameterRaw scope} {input : Typed scope},
    ParameterElaborates registry source input → PathRootStep source left → PathRootStep source right →
      ReductionJoin (LambdaStep registry) left right

private theorem path_root_recognized {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target other : ParameterRaw scope}
    (path : PathRootStep source target)
    (root : (lambdaBetaRule registry).moves source other) :
    PathRootStep source other := by
  have sourceShape : ∃ operand position, source = .pathApply operand position := by
    cases path <;> exact ⟨_, _, rfl⟩
  obtain ⟨operand, position, rfl⟩ := sourceShape
  rcases root with (((principal | admin) | introMove) | beta)
  · cases principal with
    | path move => exact move
    | _ => rename_i impossible; cases impossible
  · cases admin
  · cases introMove
  · cases beta

theorem lambda_root_peaks_of_path {registry : Conversions}
    (composes : registry.Composes) (pathPeaks : LambdaPathPeaksJoin registry) :
    CheckedRootPeaksJoin registry (lambdaBetaRule registry) := by
  intro _ _ _ source left right input accepted root other
  rcases root with (((principal | admin) | introMove) | beta)
  · cases principal with
    | ordinary step => exact step.join_peak other accepted
    | path step =>
      rcases other.root_or_operand with competing | inside
      · exact pathPeaks accepted step (path_root_recognized step competing)
      · exact step.join_lambda_inside inside
    | glue step => exact step.join_lambda_peak other
    | russell step => exact step.join_peak other
    | kan step => exact lambda_kan_join_peak step accepted other
    | leaf step => exact step.join_lambda_peak other accepted
  · exact admin.join_lambda_peak composes other accepted
  · exact introMove.join_lambda_peak other accepted
  · exact beta.join_peak other

/-- Under exact registry composition, the full compatible relation
has only the simultaneous Path root overlaps left for confluence. -/
theorem lambda_confluence_iff_path_peaks {registry : Conversions} (composes : registry.Composes) :
    CheckedConfluent registry (lambdaBetaRule registry) ↔ LambdaPathPeaksJoin registry := by
  constructor
  · intro confluent _ _ _ _ _ _ _ accepted first second
    exact confluent accepted (.single (.root (.inl (.inl (.inl (.path first))))))
      (.single (.root (.inl (.inl (.inl (.path second))))))
  · intro pathPeaks
    exact (checkedConfluence_iff_root_peaks (lambdaBeta_preserves registry) (lambdaBeta_decreases registry)).mpr
      (lambda_root_peaks_of_path composes pathPeaks)

/-- A sufficient condition on the checked source language, stated
only at declared Path applications with an actual endpoint code. -/
def AcceptedLambdaEndpointValues (registry : Conversions) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {term : ParameterRaw scope} {input : Typed scope},
    ParameterElaborates registry term input → LambdaPathEndpointValues registry term

theorem lambda_confluent_of_endpoint_values {registry : Conversions} (composes : registry.Composes)
    (values : AcceptedLambdaEndpointValues registry) :
    CheckedConfluent registry (lambdaBetaRule registry) := by
  apply (lambda_confluence_iff_path_peaks composes).mpr
  intro _ _ _ _ _ _ _ accepted first second
  exact first.join_lambda_root second accepted (values accepted)

/-- Successful normalization is independent of the supplied exact
matching and full-wall search when the two confluence hypotheses
hold. Both implementations use the same compatible reduction. -/
theorem lambda_normalizer_agrees {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (composes : registry.Composes) (values : AcceptedLambdaEndpointValues registry)
    (first next : AnnotationDecisions registry) (firstPrior nextPrior : AdministrativeDecisions registry)
    {source : ParameterRaw scope} {input : Typed scope} (readable : source.infer registry = some input) :
    (first.normalizeLambdas firstPrior source).normal = (next.normalizeLambdas nextPrior source).normal := by
  let a := first.normalizeLambdas firstPrior source
  let b := next.normalizeLambdas nextPrior source
  obtain ⟨common, fromA, fromB⟩ := lambda_confluent_of_endpoint_values composes values
    (infer_sound readable) a.path b.path
  exact (ReductionPath.eq_of_normal a.terminal fromA).trans (ReductionPath.eq_of_normal b.terminal fromB).symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
