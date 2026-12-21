import CubicalSignaturePairedTargetPullbacks
import CubicalSignatureNativeSignedPathEvaluationPullback
import CubicalSignatureNativeMarkedTransportRowLifts

namespace NatCubical.Glue.Sections.SignatureNativeTransportFactorizationEvaluation

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingTransportRoutes (Way)
open SignatureNativeVaryingSignedPathFunctor (paths)
open SignatureNativeSignedPathEvaluationPullback (choose evaluation transported Chosen choose_apex_earlier choose_left_earlier)
open SignatureNativeMarkedTransportRowLifts (earlierLine earlierSpan)
open SignatureMarkedRowCartesianLifts (baseArrow baseArrow_comp baseArrow_heq)
open SignaturePairedTargetPullbacks (Reads packet preserved)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open SignatureSimplicialFibrantReduction (nativeRealization)
open OperationalHypercovers (Pullback)
open SignatureStrictTransportFactorizations (category lifted lifted_projects post commaContraction realizedPost)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (source : JointSpan ends) {targets : Bool → Model ends} (goals : ∀ i, Way source (targets i))

abbrev Data := SignatureStrictTransportFactorizations.Data (transport ends) source targets goals

/-- The factoring line keeps the actual earlier source, and the
    incoming factorization route has exactly the earlier identity. -/
structure Fixed (x : Data source goals) : Prop where
  apex : x.apex.old = source.span.middle.old
  route : baseArrow (earlierSpan ends) (X := source) (Y := (transport ends).obj x.apex) rfl apex x.route = P.models.id source.span.middle.old

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev G := transport ends

private def chosenReads {A C D : Model ends} {a : Arrow A C} {b : Arrow D C}
    (choice : Chosen a b) : Reads (G := transport ends) choice.line :=
  ⟨(transported choice).lift, (transported choice).lift_left,
    (transported choice).lift_right, (transported choice).unique⟩

variable (endOf : Bool) (goals' : ∀ i, Way source ((paths ends).obj (targets i)))
  (reads : ∀ i, spans.thenDo (goals' i) (G.map ((evaluation ends endOf).component (targets i))) = goals i)

private abbrev changes (i : Bool) := (evaluation ends endOf).component (targets i)

private theorem pushKeeps (x : Data (targets := fun i => (paths ends).obj (targets i)) source goals')
    (fixed : Fixed source goals' x) :
    Fixed source goals (SignatureStrictTransportFactorizations.push (changes (targets := targets) endOf)
      goals' reads x) :=
  ⟨fixed.apex, fixed.route⟩

abbrev onEvaluated :=
  post (Fixed source goals) (changes (targets := targets) endOf) goals' reads (Fixed source goals')
    (pushKeeps source goals endOf goals' reads)

section Scope

variable (scope : Data source goals → Prop)

abbrev first (x : (category scope).Obj) :=
  choose (x.val.leg false) endOf

abbrev secondArrow (x : (category scope).Obj) :=
  (first source goals endOf scope x).line.left.thenMap (x.val.leg true)

abbrev second (x : (category scope).Obj) :=
  choose (secondArrow source goals endOf scope x) endOf

abbrev paired (x : (category scope).Obj) :=
  packet scope (changes (targets := targets) endOf) x
    (first source goals endOf scope x).line (second source goals endOf scope x).line

abbrev kept (x : (category scope).Obj) :=
  preserved scope (changes (targets := targets) endOf) x
    (first source goals endOf scope x).line (second source goals endOf scope x).line
    (chosenReads (first source goals endOf scope x)) (chosenReads (second source goals endOf scope x))

/-- The same actual paired evaluation pullbacks apply to any object
    predicate stable under the two specified target changes. -/
def realizedFor (newScope : Data (targets := fun i => (paths ends).obj (targets i)) source goals' → Prop)
    (postKeeps : ∀ x, newScope x → scope
      (SignatureStrictTransportFactorizations.push (changes (targets := targets) endOf) goals' reads x))
    (pullKeeps : ∀ (x : (category scope).Obj),
      newScope (lifted scope (changes (targets := targets) endOf) goals' reads x
        (paired source goals endOf scope x) (kept source goals endOf scope x))) :
    Inverse (nativeRealization.nerveFunctor.map
      (post scope (changes (targets := targets) endOf) goals' reads newScope postKeeps)) :=
  realizedPost nativeRealization _ fun x =>
    commaContraction scope (changes (targets := targets) endOf) goals' reads newScope postKeeps x
      (paired source goals endOf scope x) (kept source goals endOf scope x) (pullKeeps x)

end Scope

private theorem id_heq {X Y : P.models.Obj} (same : X = Y) : HEq (P.models.id X) (P.models.id Y) := by
  cases same
  rfl

private theorem firstOld (x : (category (Fixed source goals)).Obj) :
    (first source goals endOf (Fixed source goals) x).line.apex.old = source.span.middle.old :=
  (choose_apex_earlier (x.val.leg false) endOf).trans x.property.apex

private theorem pairedOld (x : (category (Fixed source goals)).Obj) :
    (paired source goals endOf (Fixed source goals) x).apex.old = source.span.middle.old :=
  (choose_apex_earlier (secondArrow source goals endOf (Fixed source goals) x) endOf).trans (firstOld source goals endOf x)

private theorem prOld (x : (category (Fixed source goals)).Obj) :
    baseArrow (earlierLine ends) (pairedOld source goals endOf x) x.property.apex
      (paired source goals endOf (Fixed source goals) x).pr = P.models.id source.span.middle.old := by
  let firstArrow := (first source goals endOf (Fixed source goals) x).line.left
  let secondLeg := (second source goals endOf (Fixed source goals) x).line.left
  let earlier := earlierLine ends
  have one : baseArrow earlier (firstOld source goals endOf x) x.property.apex firstArrow =
      P.models.id source.span.middle.old := eq_of_heq
    ((baseArrow_heq earlier _ _ _).symm.trans ((choose_left_earlier (x.val.leg false) endOf).trans
      (id_heq x.property.apex)))
  have two : baseArrow earlier (pairedOld source goals endOf x) (firstOld source goals endOf x) secondLeg =
      P.models.id source.span.middle.old := eq_of_heq
    ((baseArrow_heq earlier _ _ _).symm.trans
      ((choose_left_earlier (secondArrow source goals endOf (Fixed source goals) x) endOf).trans (id_heq (firstOld source goals endOf x))))
  exact (baseArrow_comp earlier (pairedOld source goals endOf x) (firstOld source goals endOf x) x.property.apex
    secondLeg firstArrow).trans (by rw [two, one, P.models.id_then])

private theorem liftKeeps (x : (category (Fixed source goals)).Obj) :
    Fixed source goals' (lifted (Fixed source goals) (changes (targets := targets) endOf) goals' reads x
      (paired source goals endOf (Fixed source goals) x) (kept source goals endOf (Fixed source goals) x)) := by
  let cone := paired source goals endOf (Fixed source goals) x
  let raw := lifted (Fixed source goals) (changes (targets := targets) endOf) goals' reads x cone
    (kept source goals endOf (Fixed source goals) x)
  have earlier := pairedOld source goals endOf x
  refine ⟨earlier, ?_⟩
  let q := earlierSpan ends
  let point := P.models.id source.span.middle.old
  have composed := baseArrow_comp q (X := source) (Y := G.obj cone.apex) (Z := G.obj x.val.apex) rfl earlier x.property.apex raw.route (G.map cone.pr)
  have prRead : baseArrow q (X := G.obj cone.apex) (Y := G.obj x.val.apex) earlier x.property.apex (G.map cone.pr) = point :=
    prOld source goals endOf x
  have triangle := congrArg (baseArrow q (X := source) (Y := G.obj x.val.apex) rfl x.property.apex)
    (lifted_projects (Fixed source goals) (changes (targets := targets) endOf) goals' reads x cone
      (kept source goals endOf (Fixed source goals) x))
  have read := composed.symm.trans (triangle.trans x.property.route)
  rw [prRead, P.models.then_id] at read
  exact read

/-- Evaluation of both receiving target paths induces an equivalence
    on the realized strict factorization nerves over the earlier
    identity, even when an outgoing earlier arrow is arbitrary. -/
def realizedEvaluation : Inverse (nativeRealization.nerveFunctor.map (onEvaluated source goals endOf goals' reads)) :=
  realizedPost nativeRealization _ fun x =>
    commaContraction (Fixed source goals) (changes (targets := targets) endOf) goals' reads (Fixed source goals')
      (pushKeeps source goals endOf goals' reads) x (paired source goals endOf (Fixed source goals) x) (kept source goals endOf (Fixed source goals) x)
      (liftKeeps source goals endOf goals' reads x)

end
end NatCubical.Glue.Sections.SignatureNativeTransportFactorizationEvaluation
