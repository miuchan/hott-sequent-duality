import CubicalSignatureNativeTransportFactorizationEvaluation

namespace NatCubical.Glue.Sections.SignatureNativeCoarseFactorizationEvaluation

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingTransportRoutes (Way)
open SignatureNativeVaryingSignedPathFunctor (paths lower_marked upper_marked)
open SignatureNativeSignedPathEvaluationPullback (evaluation choose_apex_earlier choose_right_earlier)
open SignatureNativeTransportFactorizationEvaluation (first second paired realizedFor)
open SignatureNativeMarkedTransportRowLifts (earlierLine)
open SignatureMarkedRowCartesianLifts (baseArrow baseArrow_heq)
open SignatureStrictTransportFactorizations (category post push)
open SignatureSimplicialFibrantReduction (nativeRealization)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (source : JointSpan ends) {targets : Bool → Model ends} (goals : ∀ i, Way source (targets i))

abbrev Data := SignatureNativeTransportFactorizationEvaluation.Data source goals

/-- Exactly the coarse left mark on a global roof, with no
    restriction on the earlier source route or right leg. -/
abbrev Marked (x : Data source goals) := P.Marked (x.leg false).native.old

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev G := transport ends

variable (endOf : Bool) (goals' : ∀ i, Way source ((paths ends).obj (targets i)))
  (reads : ∀ i, spans.thenDo (goals' i) (G.map ((evaluation ends endOf).component (targets i))) = goals i)

private abbrev changes (i : Bool) := (evaluation ends endOf).component (targets i)

private theorem evaluationMarked (Y : Model ends) :
    P.Marked ((evaluation ends endOf).component Y).native.old := by
  cases endOf
  · exact (lower_marked Y).1
  · exact (upper_marked Y).1

theorem pushKeeps (x : Data (targets := fun i => (paths ends).obj (targets i)) source goals')
    (mark : Marked source goals' x) :
    Marked source goals (push (changes (targets := targets) endOf) goals' reads x) :=
  P.composeMarked mark (evaluationMarked endOf (targets false))

abbrev onEvaluated :=
  post (Marked source goals) (changes (targets := targets) endOf) goals' reads (Marked source goals')
    (pushKeeps source goals endOf goals' reads)

private theorem markedRetag {A A' D : P.models.Obj} (same : A = A')
    (f : P.models.Hom A D) :
    P.Marked (MarkedComma.castArrow same rfl f) → P.Marked f := by
  cases same
  exact id

private theorem asCast {X Y : Model ends} {A : P.models.Obj} (read : X.old = A)
    (f : SignatureNativePrefixCodeLineModels.Arrow X Y) :
    baseArrow (earlierLine ends) (X := X) (Y := Y) read rfl f =
      MarkedComma.castArrow read rfl f.native.old := by
  cases read
  rfl

private theorem pullKeeps (x : (category (Marked source goals)).Obj) :
    P.Marked (((paired source goals endOf (Marked source goals) x).toTargets false).native.old) := by
  let a := first source goals endOf (Marked source goals) x
  let b := second source goals endOf (Marked source goals) x
  have firstRead := choose_apex_earlier (x.val.leg false) endOf
  have oldRight : baseArrow (earlierLine ends) firstRead rfl a.line.right = (x.val.leg false).native.old :=
    eq_of_heq ((baseArrow_heq (earlierLine ends) firstRead rfl a.line.right).symm.trans
      (choose_right_earlier (x.val.leg false) endOf))
  have selected : P.Marked a.line.right.native.old :=
    markedRetag firstRead a.line.right.native.old ((asCast firstRead a.line.right).symm.trans oldRight ▸ x.property)
  exact P.composeMarked b.leftMarked.1 selected

/-- Either actual pair of signed evaluations induces an equivalence
    on global coarse-roof strict factorizations. -/
def realizedEvaluation : Inverse (nativeRealization.nerveFunctor.map (onEvaluated source goals endOf goals' reads)) :=
  realizedFor source goals endOf goals' reads (Marked source goals) (Marked source goals')
    (pushKeeps source goals endOf goals' reads) (pullKeeps source goals endOf)

end
end NatCubical.Glue.Sections.SignatureNativeCoarseFactorizationEvaluation
