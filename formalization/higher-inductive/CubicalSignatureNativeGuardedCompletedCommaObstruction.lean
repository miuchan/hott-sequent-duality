import CubicalSignatureNativeGuardedVerticalRoofFibres
import CubicalSignatureNativeGuardedFixedTargetCompletion

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCompletedCommaObstruction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof)
open SignatureNativePrefixGuardedRoofComma (Before Factor factors)
open SignatureNativeGuardedFixedTargetCompletion (stationary)
open SignatureNativeGuardedVerticalRoofFibres (no_contraction_of_observation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open SignatureCocycleNerveInitiality (Contraction)

universe u

noncomputable section

variable {B Probe : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule}

/-- A fixed external probe can be read at every original earlier model.
    Naturality is along its actual input maps. -/
structure ProbeFamily (rule : Rule entry motion) (Probe : Context.{u}) where
  atModel : ∀ X, Map Probe (rule.input.space X)
  natural : ∀ {X Y} (move : old.models.Hom X Y), (atModel X).thenMap (rule.input.change move) = atModel Y

variable (probe : ProbeFamily rule Probe) {roof : EarlierRoof source target}

/-- Read the chosen field of a factor in the fixed receiving apex, at
    its actual external probe. -/
def observe (factor : Factor source target roof) : Map Probe (entry.family roof.apex).family.total :=
  ((probe.atModel factor.guarded.apex.old).thenMap factor.guarded.apex.value).thenMap (entry.change factor.leg.value).value

theorem refinements_preserve {first next : Factor source target roof} (move : (factors source target roof).Hom first next) :
    observe probe first = observe probe next := by
  have triangle : old.models.thenDo move.val.value.old next.leg.value = first.leg.value :=
    congrArg Cocycle.Refinement.value move.property
  apply Map.equal_of_apply_eq
  intro rank point
  let start := (probe.atModel first.guarded.apex.old).apply point
  let value := first.guarded.apex.value.apply start
  have composed :
      (entry.change first.leg.value).value.apply value =
        (entry.change next.leg.value).value.apply ((entry.change move.val.value.old).value.apply value) :=
    (congrArg (fun f => (entry.change f).value.apply value) triangle.symm).trans
      (congrArg (fun read => read.apply value) (entry.map_comp move.val.value.old next.leg.value))
  have fieldRead := congrArg (fun map => map.apply start) move.val.value.preserves
  have probeRead := congrArg (fun map => map.apply point) (probe.natural move.val.value.old)
  exact composed.trans (congrArg (entry.change next.leg.value).value.apply
    (fieldRead.trans (congrArg next.guarded.apex.value.apply probeRead)))

variable {receiving : EarlierRoof source target} (step : (Before source target).Hom roof receiving)

/-- Postcompose only the receiving arrow. The strict guarded roof is
    retained, including its original named field. -/
def postFactor (factor : Factor source target roof) : Factor source target receiving :=
  ⟨factor.guarded, (Before source target).thenDo factor.leg step⟩

theorem observe_post (factor : Factor source target roof) :
    observe probe (postFactor step factor) = (observe probe factor).thenMap (entry.change step.value).value := by
  apply Map.equal_of_apply_eq
  intro rank point
  exact congrArg (fun map => map.apply (factor.guarded.apex.value.apply ((probe.atModel factor.guarded.apex.old).apply point)))
    (entry.map_comp factor.leg.value step.value)

private theorem post_distinct (back : old.models.Hom receiving.apex roof.apex)
    (split : old.models.thenDo step.value back = old.models.id roof.apex)
    {first next : Factor source target roof} (different : observe probe first ≠ observe probe next) :
    observe probe (postFactor step first) ≠ observe probe (postFactor step next) := by
  intro same
  apply different
  have splitValue : (entry.change step.value).value.thenMap (entry.change back).value = Map.identityMap _ :=
    (entry.map_comp step.value back).symm.trans
      ((congrArg (fun arrow => (entry.change arrow).value) split).trans (entry.map_id roof.apex))
  have postSame := (observe_post probe step first).symm.trans (same.trans (observe_post probe step next))
  exact Map.equal_of_apply_eq fun point =>
    (congrArg (fun value => value.apply ((observe probe first).apply point)) splitValue).symm.trans
      ((congrArg (entry.change back).value.apply (congrArg (fun value => value.apply point) postSame)).trans
        (congrArg (fun value => value.apply ((observe probe next).apply point)) splitValue))

/-- Distinct strict observations survive any split expansion of
    the fixed receiving roof. This concerns the original strict
    comparison comma even if its guarded factors use other apices. -/
theorem split_comma_no_contraction (back : old.models.Hom receiving.apex roof.apex)
    (split : old.models.thenDo step.value back = old.models.id roof.apex)
    {first next : Factor source target roof} (different : observe probe first ≠ observe probe next) :
    ¬ Nonempty (Contraction (factors source target receiving)) :=
  no_contraction_of_observation (observe probe) (refinements_preserve probe)
    (a := postFactor step first) (b := postFactor step next) (post_distinct probe step back split different)

private theorem graph_split (roof : EarlierRoof source target) :
    ∃ back : old.models.Hom ((stationary source target).obj roof).apex roof.apex,
      old.models.thenDo ((stationary source target).graph roof).value back = old.models.id roof.apex := by
  let path := old.paths (old.models.id target.old)
  let covered := old.leftMarked (old.models.id target.old)
  let pullback := SignatureMarkedRoofTargetChange.pullback old.Marked old.hypercovers path.left covered roof
  refine ⟨pullback.left, ?_⟩
  exact SignatureMarkedRoofPathCompletion.graph_left old.Marked old.hypercovers path.left covered
    source.old path.graph path.graph_left roof

/-- Stationary right-path completion is a split expansion of the
    receiving apex. It retains the strict comma obstruction from
    every pair of distinct observations on a natural probe. -/
theorem stationary_comma_no_contraction
    {first next : Factor source target roof} (different : observe probe first ≠ observe probe next) :
    ¬ Nonempty (Contraction (factors source target ((stationary source target).obj roof))) :=
  (graph_split roof).elim fun back split =>
    split_comma_no_contraction probe ((stationary source target).graph roof) back split different

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCompletedCommaObstruction
