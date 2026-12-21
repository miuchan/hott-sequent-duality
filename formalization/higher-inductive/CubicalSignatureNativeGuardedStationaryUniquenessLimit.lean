import CubicalSignatureNativeGuardedStationaryJointKan

namespace NatCubical.Glue.Sections.SignatureNativeGuardedStationaryUniquenessLimit

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming Request)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLinePairMarkedPullback (markedSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof jointMap jointRequest)
open SignatureNativePrefixGuardedRoofComma (ReachMonic)
open SignatureNativeGuardedFixedTargetCompletion (stationary)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant applyPaths)
open BrownMappingPathFibration (relativeEnds relativeEndsMap RelativeEnds)
open BrownDenominators (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source : Model rule) (names : Naming entry motion)
  (supported : old.Supported D) (matching : EndpointSupport old entry)

private abbrev identity := old.models.id source.old
private abbrev path := old.paths (identity source)
private abbrev lower := (path source).left
private abbrev graph := (path source).graph
private abbrev marked := old.leftMarked (identity source)

/-- Both old legs evaluate the actual identity path at its lower end.
    Its marked left leg can forget a genuine trajectory in a result fibre. -/
def testRoof : EarlierRoof source source := ⟨(path source).apex, lower source, lower source, marked source⟩

private abbrev completed := (stationary source source).obj (testRoof source)
private abbrev cone := (old.markedPullback (lower source) (lower source) (marked source)).val.cone
private abbrev graphStep := ((stationary source source).graph (testRoof source)).value
private abbrev indexCone := markedSupport old D supported (lower source) (lower source) (marked source)
private abbrev valueCone := EndpointSupport.marked old matching (lower source) (lower source) (marked source)

private theorem graphStep_left : old.models.thenDo (graphStep source) (cone source).left =
    old.models.id (path source).apex :=
  SignatureMarkedRoofPathCompletion.graph_left old.Marked old.hypercovers (lower source) (marked source)
    source.old (graph source) (path source).graph_left (testRoof source)

private theorem graphStep_right : old.models.thenDo (graphStep source) (cone source).right =
    old.models.thenDo (lower source) (graph source) :=
  SignatureMarkedRoofPathCompletion.graph_right old.Marked old.hypercovers (lower source) (marked source)
    source.old (graph source) (path source).graph_left (testRoof source)

private theorem graphStep_reads_left : old.models.thenDo (graphStep source) (completed source).left = lower source :=
  ((stationary source source).graph (testRoof source)).left

private theorem graphStep_reads_right : old.models.thenDo (graphStep source) (completed source).right = lower source :=
  ((stationary source source).graph (testRoof source)).right

private theorem graphStep_moves_left :
    (rule.input.change (graphStep source)).thenMap (rule.input.change (completed source).left) = rule.input.change (lower source) :=
  (rule.input.change_comp _ _).symm.trans (congrArg (fun f => rule.input.change f) (graphStep_reads_left source))

private theorem graphStep_moves_right :
    (rule.input.change (graphStep source)).thenMap (rule.input.change (completed source).right) = rule.input.change (lower source) :=
  (rule.input.change_comp _ _).symm.trans (congrArg (fun f => rule.input.change f) (graphStep_reads_right source))

private abbrev A := (entry.family source.old).family.total
private abbrev project := (entry.family source.old).family.projection
private abbrev Demand := (rule.result.map source.old).pullback (project source)

private abbrev actualProbe : Map (Demand source) (rule.input.space source.old) :=
  (rule.result.map source.old).pullbackForget (project source)

private abbrev desired : Map (Demand source) (A source) :=
  (rule.result.map source.old).pullbackProjection (project source)

private abbrev demandedIndex := (actualProbe source).thenMap (rule.result.map source.old)
private abbrev cap := (actualProbe source).thenMap source.value

private theorem cap_over : (cap source).thenMap (project source) = demandedIndex source :=
  congrArg (actualProbe source).thenMap source.over

private theorem desired_over : (desired source).thenMap (project source) = demandedIndex source :=
  Map.equal_of_apply_eq fun point => point.property.symm

private def ends : Bool → Map (Demand source) (A source)
  | false => cap source
  | true => desired source

private theorem ends_over (side : Bool) : (ends source side).thenMap (project source) = demandedIndex source := by
  cases side with
  | false => exact cap_over source
  | true => exact desired_over source

private def request : Map (Demand source) (relativeEnds (project source)) where
  apply point := ⟨((demandedIndex source).thenMap (constant _)).apply point, fun side => (ends source side).apply point,
    fun side => (congrArg (fun map => map.apply point) (ends_over source side)).trans (restrict_weaken_close _ _ side).symm⟩
  natural point sub := RelativeEnds.ext (project source) (((demandedIndex source).thenMap (constant _)).natural point sub)
    (funext fun side => (ends source side).natural point sub)

variable (fills : UniformFillers (over := project source) Cofibrations.original)

private abbrev witnesses := (relativeEndsUniform (project source) fills).contractedFibres
private abbrev line := (request source).thenMap (witnesses source fills).centre

private theorem line_index : (line source fills).thenMap (applyPaths (project source)) =
    (demandedIndex source).thenMap (constant _) :=
  Map.equal_of_apply_eq fun point => congrArg RelativeEnds.named ((witnesses source fills).sectionAt ((request source).apply point))

private theorem line_end (side : Bool) : (line source fills).thenMap (endpoint (A source) side) = ends source side :=
  Map.equal_of_apply_eq fun point => congrArg (fun value => value.point side) ((witnesses source fills).sectionAt ((request source).apply point))

private abbrev oldIndex := (demandedIndex source).thenMap (D.change (graph source))

private theorem index_left : (D.change (graph source)).thenMap (D.change (lower source)) = Map.identityMap (D.space source.old) :=
  (D.change_comp (graph source) (lower source)).symm.trans
    ((congrArg (fun f => D.change f) (path source).graph_left).trans (D.change_id source.old))

private theorem cap_reaches : (cap source).thenMap (project source) =
    (oldIndex source).thenMap (D.change (lower source)) :=
  (cap_over source).trans (congrArg (demandedIndex source).thenMap (index_left source)).symm

private theorem line_over : (line source fills).thenMap (applyPaths (project source)) =
    (oldIndex source).thenMap (D.motion (identity source)) :=
  (line_index source fills).trans
    ((congrArg (fun map => (demandedIndex source).thenMap (map.thenMap (constant _))) (D.change_id source.old)).symm.trans
      (congrArg (demandedIndex source).thenMap (D.motion_graph (identity source))).symm)

private theorem line_lower : (line source fills).thenMap (endpoint (A source) false) =
    (cap source).thenMap (entry.change (identity source)).value :=
  (line_end source fills false).trans (congrArg (cap source).thenMap (entry.map_id source.old)).symm

private def namedRequest : Request entry (identity source) (Demand source) :=
  ⟨oldIndex source, cap source, line source fills, cap_reaches source, line_over source fills, line_lower source fills⟩

private def moving : Map (Demand source) (entry.family (path source).apex).family.total :=
  names.value (identity source) (namedRequest source fills)

private def stationaryValue : Map (Demand source) (entry.family (path source).apex).family.total :=
  (cap source).thenMap (entry.change (graph source)).value

private theorem moving_index : (moving source names fills).thenMap (entry.family (path source).apex).family.projection = oldIndex source :=
  names.atBase (identity source) (namedRequest source fills)

private theorem stationary_index : (stationaryValue source).thenMap (entry.family (path source).apex).family.projection = oldIndex source :=
  Map.equal_of_apply_eq fun point => ((entry.change (graph source)).over ((cap source).apply point)).trans
    (congrArg (D.change (graph source)).apply (congrArg (fun map => map.apply point) (cap_over source)))

private theorem moving_left : (moving source names fills).thenMap (entry.change (lower source)).value = cap source :=
  names.atCap (identity source) (namedRequest source fills)

private theorem moving_right : (moving source names fills).thenMap (entry.change (path source).right).value = desired source :=
  (congrArg (moving source names fills).thenMap (motion.upper (identity source))).symm.trans
    ((congrArg (fun map => map.thenMap (endpoint (A source) true)) (names.atFull (identity source) (namedRequest source fills))).trans
      (line_end source fills true))

private theorem stationary_left : (stationaryValue source).thenMap (entry.change (lower source)).value = cap source :=
  (congrArg (cap source).thenMap (entry.map_comp (graph source) (lower source)).symm).trans
    ((congrArg (fun f => (cap source).thenMap (entry.change f).value) (path source).graph_left).trans
      (congrArg (cap source).thenMap (entry.map_id source.old)))

private theorem stationary_right : (stationaryValue source).thenMap (entry.change (path source).right).value = cap source :=
  (congrArg (cap source).thenMap (entry.map_comp (graph source) (path source).right).symm).trans
    ((congrArg (fun f => (cap source).thenMap (entry.change f).value) (path source).graph_right).trans
      (congrArg (cap source).thenMap (entry.map_id source.old)))

private def probe : Map (Demand source) (rule.input.space (completed source).apex) :=
  ((actualProbe source).thenMap (rule.input.change (graph source))).thenMap (rule.input.change (graphStep source))

private theorem probe_left : (probe source).thenMap (rule.input.change (completed source).left) = actualProbe source :=
  (congrArg ((actualProbe source).thenMap (rule.input.change (graph source))).thenMap (graphStep_moves_left source)).trans
    ((congrArg (actualProbe source).thenMap (rule.input.change_comp (graph source) (lower source)).symm).trans
      ((congrArg (fun f => (actualProbe source).thenMap (rule.input.change f)) (path source).graph_left).trans
        (congrArg (actualProbe source).thenMap (rule.input.change_id source.old))))

private theorem probe_right : (probe source).thenMap (rule.input.change (completed source).right) = actualProbe source :=
  (congrArg ((actualProbe source).thenMap (rule.input.change (graph source))).thenMap (graphStep_moves_right source)).trans
    ((congrArg (actualProbe source).thenMap (rule.input.change_comp (graph source) (lower source)).symm).trans
      ((congrArg (fun f => (actualProbe source).thenMap (rule.input.change f)) (path source).graph_left).trans
        (congrArg (actualProbe source).thenMap (rule.input.change_id source.old))))

private theorem index_reads (side : Bool) :
    ((probe source).thenMap (rule.result.map (completed source).apex)).thenMap
        (D.change (if side then (cone source).right else (cone source).left)) = oldIndex source := by
  let q := if side then (cone source).right else (cone source).left
  have older_eq : old.models.thenDo (old.models.thenDo (graph source) (graphStep source)) q = graph source := by
    apply (old.models.assoc _ _ _).trans
    cases side with
    | false => exact (congrArg (old.models.thenDo (graph source)) (graphStep_left source)).trans (old.models.then_id _)
    | true =>
      exact (congrArg (old.models.thenDo (graph source)) (graphStep_right source)).trans
        ((old.models.assoc _ _ _).symm.trans ((congrArg (fun f => old.models.thenDo f (graph source)) (path source).graph_left).trans (old.models.id_then _)))
  calc
    _ = ((probe source).thenMap (rule.input.change q)).thenMap (rule.result.map (path source).apex) :=
      congrArg (probe source).thenMap (rule.result.natural q)
    _ = ((actualProbe source).thenMap (rule.input.change (graph source))).thenMap (rule.result.map (path source).apex) :=
      congrArg (fun map : Map (Demand source) (rule.input.space (path source).apex) => map.thenMap (rule.result.map (path source).apex))
        ((congrArg ((actualProbe source).thenMap (rule.input.change (graph source))).thenMap (rule.input.change_comp (graphStep source) q).symm).trans
          ((congrArg (actualProbe source).thenMap (rule.input.change_comp (graph source) (old.models.thenDo (graphStep source) q)).symm).trans
            (congrArg (fun g => (actualProbe source).thenMap (rule.input.change g))
              ((old.models.assoc _ _ _).symm.trans older_eq))))
    _ = oldIndex source := congrArg (actualProbe source).thenMap (rule.result.natural (graph source)).symm

section Pair

variable (first : Map (Demand source) (entry.family (path source).apex).family.total)
  (first_index : first.thenMap (entry.family (path source).apex).family.projection = oldIndex source)
  (first_left : first.thenMap (entry.change (lower source)).value = cap source)

include first_left in
private theorem agrees : first.thenMap (entry.change (lower source)).value =
    (stationaryValue source).thenMap (entry.change (lower source)).value :=
  first_left.trans (stationary_left source).symm

private def paired : Map (Demand source) (entry.family (completed source).apex).family.total :=
  (valueCone source matching).lift first (stationaryValue source) (agrees source first first_left)

private theorem paired_left : (paired source matching first first_left).thenMap (entry.change (cone source).left).value = first :=
  (valueCone source matching).lift_left _ _ _

private theorem paired_right : (paired source matching first first_left).thenMap (entry.change (cone source).right).value = stationaryValue source :=
  (valueCone source matching).lift_right _ _ _

include supported first_index in
private theorem paired_index : (paired source matching first first_left).thenMap (entry.family (completed source).apex).family.projection =
    (probe source).thenMap (rule.result.map (completed source).apex) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (indexCone source supported).jointlyMonic
  · exact (((entry.change (cone source).left).over ((paired source matching first first_left).apply point)).symm.trans
      ((congrArg (entry.family (path source).apex).family.projection.apply
        (congrArg (fun map => map.apply point) (paired_left source matching first first_left))).trans
        (congrArg (fun map => map.apply point) first_index))).trans
      (congrArg (fun map => map.apply point) (index_reads source false)).symm
  · exact (((entry.change (cone source).right).over ((paired source matching first first_left).apply point)).symm.trans
      ((congrArg (entry.family (path source).apex).family.projection.apply
        (congrArg (fun map => map.apply point) (paired_right source matching first first_left))).trans
        (congrArg (fun map => map.apply point) (stationary_index source)))).trans
      (congrArg (fun map => map.apply point) (index_reads source true)).symm

include supported first_index in
private theorem paired_joint {d : Nat} (point : (Demand source).At d) :
    (jointMap source source (completed source)).apply ((paired source matching first first_left).apply point) =
      (jointRequest source source (completed source)).apply ((probe source).apply point) := by
  let p := (paired source matching first first_left).apply point
  have index := congrArg (fun map => map.apply point) (paired_index source supported matching first first_index first_left)
  have start := (congrArg (fun map => map.apply p) (entry.map_comp (cone source).left (lower source))).trans
    ((congrArg (entry.change (lower source)).value.apply (congrArg (fun map => map.apply point) (paired_left source matching first first_left))).trans
      ((congrArg (fun map => map.apply point) first_left).trans
        (congrArg source.value.apply (congrArg (fun map => map.apply point) (probe_left source))).symm))
  have finish := (congrArg (fun map => map.apply p) (entry.map_comp (cone source).right (path source).right)).trans
    ((congrArg (entry.change (path source).right).value.apply (congrArg (fun map => map.apply point) (paired_right source matching first first_left))).trans
      ((congrArg (fun map => map.apply point) (stationary_right source)).trans
        (congrArg source.value.apply (congrArg (fun map => map.apply point) (probe_right source))).symm))
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext start index)) (Subtype.ext (Prod.ext finish index)))

end Pair

include supported matching names fills in
/-- On the literal stationary normalization, demanded uniqueness implies
    all demanded source result fibres are thin whenever the source output
    has uniform fillers. The common lower leg forgets the two different
    trajectories even after adjoining the fixed right path. -/
theorem thin_of_stationary (unique : ReachMonic source source (completed source))
    {d : Nat} (point : (rule.input.space source.old).At d) {value : (A source).At d}
    (over : (project source).apply value = (rule.result.map source.old).apply point) : value = source.value.apply point := by
  let demand : (Demand source).At d := ⟨(value, point), over.symm⟩
  have movingAt := paired_joint source supported matching (moving source names fills) (moving_index source names fills)
    (moving_left source names fills) demand
  have fixedAt := paired_joint source supported matching (stationaryValue source) (stationary_index source)
    (stationary_left source) demand
  have pairEq := unique ((probe source).apply demand) movingAt fixedAt
  have firstRead := congrArg (entry.change (cone source).left).value.apply pairEq
  have reads : (moving source names fills).apply demand = (stationaryValue source).apply demand :=
    (congrArg (fun map => map.apply demand) (paired_left source matching (moving source names fills) (moving_left source names fills))).symm.trans
      (firstRead.trans (congrArg (fun map => map.apply demand) (paired_left source matching (stationaryValue source) (stationary_left source))))
  exact (congrArg (fun map => map.apply demand) (moving_right source names fills)).symm.trans
    ((congrArg (entry.change (path source).right).value.apply reads).trans
      (congrArg (fun map => map.apply demand) (stationary_right source)))

end
end NatCubical.Glue.Sections.SignatureNativeGuardedStationaryUniquenessLimit
