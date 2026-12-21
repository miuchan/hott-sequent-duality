import CubicalSignatureNativeSplitLabelClock

namespace NatCubical.Glue.Sections.SignatureNativeSplitLabelClocked

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeNonSingletonEndpointUniformExample (labels)
open SignatureNativeSplitLabelClock
  (sourcePath targetPath SourcePath TargetPath target targetId base erase pathChart pathChart_reads erase_index erase_trajectory)
open SignatureNativePiClockComparison (evaluate evaluate_pre clocked lowerDrop lowerDropLift argumentClock)
open SignatureNativePiClockReindex (originalClock)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownMappingPaths (applyPaths)
open BrownDenominators (UniformFillers)
open DependentProduct (ArgumentSection matchingArgument)
open VertexLabelKernel (Vertex)

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{0}} (I : Fibrant.{1,0} B)

private abbrev forget := SignatureNativeSplitLabelClock.forget I
private abbrev Hidden := labels (TargetPath I)
private abbrev splitPath := (pathChart I).forward
private abbrev rebuild := (pathChart I).backward

private theorem rebuild_erase :
    (rebuild I).thenMap (erase I) = (Hidden I).family.projection :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply ((rebuild I).apply point)) (pathChart_reads I)).symm.trans
      (congrArg (Hidden I).family.projection.apply ((pathChart I).forward_backward point))

private theorem rebuild_index :
    (rebuild I).thenMap (sourcePath I).apex.projection.value =
      (Hidden I).family.projection.thenMap (targetPath I).apex.projection.value :=
  (congrArg (rebuild I).thenMap (erase_index I)).symm.trans
    (congrArg (fun map => map.thenMap (targetPath I).apex.projection.value) (rebuild_erase I))

private theorem split_rebuild {d : Nat} (point : (Hidden I).family.total.At d) :
    (splitPath I).apply ((rebuild I).apply point) = point :=
  (pathChart I).forward_backward point

private theorem rebuild_split : (splitPath I).thenMap (rebuild I) = Map.identityMap (SourcePath I) :=
  Map.equal_of_apply_eq (pathChart I).backward_forward

private abbrev display := native (base (B := B)).paths
private abbrev sourceFamily := (display (B := B)).family (sourcePath I).apex
private abbrev targetFamily := (display (B := B)).family (targetPath I).apex
private abbrev sourceReader := (display (B := B)).read (sourcePath I).apex
private abbrev targetReader := (display (B := B)).read (targetPath I).apex

private def eraseDecoded : Map (sourceFamily I).family.total (targetFamily I).family.total :=
  ((sourceReader I).forward.thenMap (erase I)).thenMap (targetReader I).backward

private theorem eraseDecoded_over :
    (eraseDecoded I).thenMap (targetFamily I).family.projection = (sourceFamily I).family.projection :=
  (congrArg (((sourceReader I).forward).thenMap (erase I)).thenMap
    ((display (B := B)).backward_over (targetPath I).apex)).trans
    ((congrArg (sourceReader I).forward.thenMap (erase_index I)).trans
      ((display (B := B)).over (sourcePath I).apex))

private abbrev SourceClock := (clocked (sourceFamily I)).family.total
private abbrev TargetClock := (clocked (targetFamily I)).family.total
private abbrev clockProjection := (clocked (sourceFamily I)).family.projection

private theorem eraseClock_fits {d : Nat} (point : (SourceClock I).At d) :
    (targetFamily I).family.projection.apply ((eraseDecoded I).apply ((lowerDrop (sourceFamily I)).value.apply point)) =
      ((clockProjection I).apply point).1 :=
  (congrArg (fun map => map.apply ((lowerDrop (sourceFamily I)).value.apply point)) (eraseDecoded_over I)).trans
    ((lowerDrop (sourceFamily I)).over point)

/-- The clocked native argument forgets only the hidden cap table and
    keeps the actual clock and full target trajectory. -/
def eraseClock : Map (SourceClock I) (TargetClock I) :=
  liftMap (lowerDropLift (targetFamily I)) (clockProjection I)
    ((lowerDrop (sourceFamily I)).value.thenMap (eraseDecoded I)) (eraseClock_fits I)

theorem eraseClock_site {d : Nat} (point : (SourceClock I).At d) :
    (clocked (targetFamily I)).family.projection.apply ((eraseClock I).apply point) = (clockProjection I).apply point :=
  (lowerDropLift (targetFamily I)).lift_parameter _ _ (eraseClock_fits I point)

private theorem eraseClock_drop {d : Nat} (point : (SourceClock I).At d) :
    (lowerDrop (targetFamily I)).value.apply ((eraseClock I).apply point) =
      (eraseDecoded I).apply ((lowerDrop (sourceFamily I)).value.apply point) :=
  (lowerDropLift (targetFamily I)).lift_value _ _ (eraseClock_fits I point)

private abbrev hiddenClock := labels (TargetClock I)
private abbrev rawSourceAtClock := (lowerDrop (sourceFamily I)).value.thenMap (sourceReader I).forward
private abbrev rawTargetAtClock := (lowerDrop (targetFamily I)).value.thenMap (targetReader I).forward

private def clockSplit : Map (SourceClock I) (hiddenClock I).family.total where
  apply point := ⟨(eraseClock I).apply point, ((splitPath I).apply ((rawSourceAtClock I).apply point)).2⟩
  natural point sub := Sigma.ext ((eraseClock I).natural point sub)
    (heq_of_eq (congrArg (fun value : (Hidden I).family.total.At _ => value.2)
      (((rawSourceAtClock I).thenMap (splitPath I)).natural point sub)))

private def clockInput : Map (hiddenClock I).family.total (Hidden I).family.total where
  apply point := ⟨(rawTargetAtClock I).apply point.1, point.2⟩
  natural point sub := Sigma.ext ((rawTargetAtClock I).natural point.1 sub) HEq.rfl

private abbrev rawRebuilt := (clockInput I).thenMap (rebuild I)
private abbrev decodedRebuilt := (rawRebuilt I).thenMap (sourceReader I).backward
private abbrev targetSite := (hiddenClock I).family.projection.thenMap (clocked (targetFamily I)).family.projection

private theorem decodedRebuilt_fits {d : Nat} (point : (hiddenClock I).family.total.At d) :
    (sourceFamily I).family.projection.apply ((decodedRebuilt I).apply point) = ((targetSite I).apply point).1 :=
  (congrArg (fun map => map.apply ((rawRebuilt I).apply point)) ((display (B := B)).backward_over (sourcePath I).apex)).trans
    ((congrArg (fun map => map.apply ((clockInput I).apply point)) (rebuild_index I)).trans
      ((congrArg (fun map => map.apply ((lowerDrop (targetFamily I)).value.apply point.1))
        ((display (B := B)).over (targetPath I).apex)).trans ((lowerDrop (targetFamily I)).over point.1)))

private def clockJoin : Map (hiddenClock I).family.total (SourceClock I) :=
  liftMap (lowerDropLift (sourceFamily I)) (targetSite I) (decodedRebuilt I) (decodedRebuilt_fits I)

private theorem clockJoin_site {d : Nat} (point : (hiddenClock I).family.total.At d) :
    (clockProjection I).apply ((clockJoin I).apply point) = (targetSite I).apply point :=
  (lowerDropLift (sourceFamily I)).lift_parameter _ _ (decodedRebuilt_fits I point)

private theorem clockJoin_raw {d : Nat} (point : (hiddenClock I).family.total.At d) :
    (rawSourceAtClock I).apply ((clockJoin I).apply point) = (rawRebuilt I).apply point :=
  (congrArg (sourceReader I).forward.apply ((lowerDropLift (sourceFamily I)).lift_value _ _ (decodedRebuilt_fits I point))).trans
    ((sourceReader I).forward_backward ((rawRebuilt I).apply point))

private theorem clockSplit_join {d : Nat} (point : (hiddenClock I).family.total.At d) :
    (clockSplit I).apply ((clockJoin I).apply point) = point := by
  refine Sigma.ext ?_ (heq_of_eq ?_)
  · apply (lowerDropLift (targetFamily I)).ext
    · exact (eraseClock_site I ((clockJoin I).apply point)).trans (clockJoin_site I point)
    · exact (eraseClock_drop I ((clockJoin I).apply point)).trans
        ((congrArg (fun raw => (targetReader I).backward.apply ((erase I).apply raw)) (clockJoin_raw I point)).trans
          ((congrArg (fun map : Map (Hidden I).family.total (TargetPath I) =>
            (targetReader I).backward.apply (map.apply ((clockInput I).apply point))) (rebuild_erase I)).trans
            ((targetReader I).backward_forward ((lowerDrop (targetFamily I)).value.apply point.1))))
  · change ((splitPath I).apply ((rawSourceAtClock I).apply ((clockJoin I).apply point))).2 = point.2
    exact (congrArg (fun raw => ((splitPath I).apply raw).2) (clockJoin_raw I point)).trans
      (congrArg (fun named : (Hidden I).family.total.At d => named.2) (split_rebuild I ((clockInput I).apply point)))

private theorem clockInput_split {d : Nat} (point : (SourceClock I).At d) :
    (clockInput I).apply ((clockSplit I).apply point) = (splitPath I).apply ((rawSourceAtClock I).apply point) := by
  refine Sigma.ext ?_ HEq.rfl
  exact (congrArg (targetReader I).forward.apply (eraseClock_drop I point)).trans
    ((targetReader I).forward_backward ((erase I).apply ((rawSourceAtClock I).apply point)))

private theorem clockJoin_split {d : Nat} (point : (SourceClock I).At d) :
    (clockJoin I).apply ((clockSplit I).apply point) = point := by
  apply (lowerDropLift (sourceFamily I)).ext
  · exact (clockJoin_site I ((clockSplit I).apply point)).trans (eraseClock_site I point)
  · exact ((lowerDropLift (sourceFamily I)).lift_value _ _ (decodedRebuilt_fits I ((clockSplit I).apply point))).trans
      ((congrArg (fun named => (sourceReader I).backward.apply ((rebuild I).apply named)) (clockInput_split I point)).trans
        ((congrArg (fun map : Map (SourcePath I) (SourcePath I) =>
          (sourceReader I).backward.apply (map.apply ((rawSourceAtClock I).apply point))) (rebuild_split I)).trans
          ((sourceReader I).backward_forward ((lowerDrop (sourceFamily I)).value.apply point))))

/-- At every clock, the actual erased cap is an independent table over
    the target clocked argument. -/
def clockChart : Iso (SourceClock I) (hiddenClock I).family.total :=
  ⟨clockSplit I, clockJoin I, clockJoin_split I, clockSplit_join I⟩

theorem clockChart_reads : (clockChart I).forward.thenMap (hiddenClock I).family.projection = eraseClock I := rfl

private def uniformThroughLabelChart {A D : SignatureIdentityCompiler.Context.{0}} (map : Map A D)
    (chart : Iso A (labels D).family.total)
    (reads : chart.forward.thenMap (labels D).family.projection = map)
    (cof : Cofibrations) : UniformFillers (over := map) cof :=
  UniformFillers.retract (larger := (labels D).family.projection) {
    intoDomain := chart.forward
    backDomain := chart.backward
    intoBase := Map.identityMap D
    backBase := Map.identityMap D
    intoSquare point := congrArg (fun f => f.apply point) reads
    backSquare := fun point =>
      (congrArg (fun f => f.apply (chart.backward.apply point)) reads).symm.trans
        (congrArg (labels D).family.projection.apply (chart.forward_backward point))
    domainCancel := chart.backward_forward
    baseCancel _ := rfl } (SignatureNativeVertexExtentFilling.uniform cof false)

def eraseClock_uniform (cof : Cofibrations) : UniformFillers (over := eraseClock I) cof :=
  uniformThroughLabelChart (eraseClock I) (clockChart I) (clockChart_reads I) cof

private abbrev sourceMotion := (display (B := B)).motions.value (forget I)
private abbrev idMotion := (display (B := B)).motions.value (targetId I)
private abbrev sourceClock := originalClock (display (B := B)).endpoint (display (B := B)).motions (forget I)
private abbrev targetClock := originalClock (display (B := B)).endpoint (display (B := B)).motions (targetId I)

/-- The two normalized native models retain the same whole target
    trajectory under the actual cap-forgetting arrow. -/
theorem eraseDecoded_trajectory :
    (eraseDecoded I).thenMap (idMotion I) = sourceMotion I := by
  apply Map.equal_of_apply_eq
  intro d point
  have joins : (targetReader I).forward.apply ((eraseDecoded I).apply point) =
      (erase I).apply ((sourceReader I).forward.apply point) :=
    (targetReader I).forward_backward _
  change ((display (B := B)).read (target I)).backward.apply
      ((targetPath I).totalLine.apply ((targetReader I).forward.apply ((eraseDecoded I).apply point))) =
    ((display (B := B)).read (target I)).backward.apply
      ((sourcePath I).totalLine.apply ((sourceReader I).forward.apply point))
  exact congrArg ((display (B := B)).read (target I)).backward.apply
    ((congrArg ((targetPath I).totalLine.apply) joins).trans
      (congrArg (fun map => map.apply ((sourceReader I).forward.apply point)) (erase_trajectory I)))

theorem clockMatching_factor :
    matchingArgument (sourceClock I) = (eraseClock I).thenMap (matchingArgument (targetClock I)) := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Subtype.ext (Prod.ext (eraseClock_site I point).symm ?_)
  have chart : (argumentClock (targetFamily I)).apply ((eraseClock I).apply point) =
      (cylinderMap (eraseDecoded I)).apply ((argumentClock (sourceFamily I)).apply point) :=
    Prod.ext (eraseClock_drop I point)
      (congrArg (fun clock : (Cylinder (sourcePath I).apex.index.family.total).At d => clock.2) (eraseClock_site I point))
  change (evaluate (sourceMotion I)).apply ((argumentClock (sourceFamily I)).apply point) =
    (evaluate (idMotion I)).apply ((argumentClock (targetFamily I)).apply ((eraseClock I).apply point))
  exact (congrArg (fun map => (evaluate map).apply ((argumentClock (sourceFamily I)).apply point))
    (eraseDecoded_trajectory I)).symm.trans
    ((congrArg (fun map => map.apply ((argumentClock (sourceFamily I)).apply point))
      (evaluate_pre (eraseDecoded I) (idMotion I))).trans
      (congrArg (evaluate (idMotion I)).apply chart).symm)

/-- The genuine nonidentity native label collapse has uniform clock
    matching for every class of extents, over an arbitrary fibrant index. -/
def clockUniform (cof : Cofibrations) : UniformFillers (over := matchingArgument (sourceClock I)) cof :=
  (clockMatching_factor I).symm ▸
    ((eraseClock_uniform I cof).compose (SignatureNativeMovingIndexClockTable.clockUniform I cof))

end
end NatCubical.Glue.Sections.SignatureNativeSplitLabelClocked
