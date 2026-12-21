import CubicalSignatureNativePiCofibrantGraph
import CubicalSignatureNativePrefixPathConnections
import CubicalSignatureNativePrefixDisplayPresentation

namespace NatCubical.Glue.Sections.SignatureNativeArgumentGraphContraction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (indices totals)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixPathConnections (meetPath)
open SignatureNativePiCofibrantGraph (ArgumentSpace graphArgument)
open SignatureNativePiClockComparison (evaluate evaluate_pre evaluate_post evaluate_signed)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativePrefixPaths (Name)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant endpoint applyPaths)

universe u
noncomputable section
set_option maxHeartbeats 1800000

private def dropClock (A : Context.{u}) : Map (Cylinder A) A := ⟨Prod.fst, fun _ _ => rfl⟩

private theorem evaluate_constant {A D : Context.{u}} (map : Map A D) :
    evaluate (map.thenMap (constant D)) = (dropClock A).thenMap map := by
  apply Map.equal_of_apply_eq
  rintro d ⟨point, clock⟩
  induction clock using Quot.ind with
  | mk raw =>
    change D.restrict (D.restrict (map.apply point) CubeSub.weaken) (substituteNewest (raw 0)) = map.apply point
    rw [D.compose]
    exact D.identity _

private theorem meet_outer_zero (A : Context.{u}) :
    (meetPath A).thenMap (endpoint (paths A) false) = (endpoint A false).thenMap (constant A) := by
  apply Map.equal_of_apply_eq
  intro d line
  have axes : CubeEquivalent ((Connection.diagonal d).thenDo (CubeSub.close false : CubeSub (d+1) d).lift)
      ((CubeSub.close false : CubeSub (d+1) d).thenDo CubeSub.weaken) := by
    intro axis valuation
    refine Fin.cases ?_ (fun _ => rfl) axis
    exact Bool.and_false _
  exact (A.compose line (Connection.diagonal d) (CubeSub.close false).lift).trans
    ((A.congruent line axes).trans (A.compose line (CubeSub.close false) CubeSub.weaken).symm)

private theorem meet_outer_one (A : Context.{u}) :
    (meetPath A).thenMap (endpoint (paths A) true) = Map.identityMap (paths A) :=
  Map.equal_of_apply_eq fun line =>
    (A.compose line (Connection.diagonal _) (CubeSub.close true).lift).trans
      ((A.congruent line Connection.diagonal_close_lift_upper).trans (A.identity line))

private theorem meet_inner_zero (A : Context.{u}) :
    (meetPath A).thenMap (applyPaths (endpoint A false)) = (endpoint A false).thenMap (constant A) :=
  Map.equal_of_apply_eq fun line =>
    (A.compose line (Connection.diagonal _) (CubeSub.close false)).trans
      ((A.congruent line Connection.diagonal_lower).trans (A.compose line (CubeSub.close false) CubeSub.weaken).symm)

private theorem meet_constant (A : Context.{u}) :
    (constant A).thenMap (meetPath A) = (constant A).thenMap (constant (paths A)) :=
  Map.equal_of_apply_eq fun point =>
    (A.compose point CubeSub.weaken (Connection.diagonal _)).trans
      ((A.compose point CubeSub.weaken CubeSub.weaken.lift).symm)

private theorem meet_natural {A D : Context.{u}} (map : Map A D) :
    (meetPath A).thenMap (applyPaths (applyPaths map)) = (applyPaths map).thenMap (meetPath D) :=
  Map.equal_of_apply_eq fun point => (map.natural point (Connection.diagonal _)).symm

variable {B : Context.{u}} (P : Prefix B) {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev path := P.paths f
private abbrev display := native P.paths
private abbrev baseChange := (indices P.paths).change (path P f).graph
private abbrev localFamily := (display P).family (path P f).apex
private abbrev sourceFamily := (display P).family X
private abbrev sourceModel := P.carrier.obj X
private abbrev targetModel := P.carrier.obj Y
private abbrev apexModel := P.carrier.obj (path P f).apex
private abbrev sourceTotal := (sourceModel P (X := X)).total.family.total
private abbrev targetTotal := (targetModel P (Y := Y)).total.family.total
private abbrev targetIndex := (targetModel P (Y := Y)).index.family.total
private abbrev rawGraph := (P.carrier.map (path P f).graph).total.value
private abbrev rawLeft := (P.carrier.map (path P f).left).total.value
private abbrev rawLeftIndex := (P.carrier.map (path P f).left).index.value
private abbrev rawCapMap := (P.carrier.map f).total.value

abbrev Space := ArgumentSpace (U := localFamily P f) (baseChange P f)
abbrev drawer := (display P).endpoint.change (path P f).graph

def parameter : Map (Space P f) ((indices P.paths).space X) :=
  (localFamily P f).family.projection.pullbackProjection (baseChange P f)

private abbrev rawArgument := ((localFamily P f).family.projection.pullbackForget (baseChange P f)).thenMap
  ((display P).read (path P f).apex).forward
private abbrev rawIndex := (rawArgument P f).thenMap (apexModel P f).projection.value
private abbrev rawCap := (rawArgument P f).thenMap (rawLeft P f)
private abbrev rawTrajectory := (rawArgument P f).thenMap (path P f).totalLine

abbrev addGraph := graphArgument (drawer P f)

private theorem index_reads : rawIndex P f = (parameter P f).thenMap (baseChange P f) :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply point.val.2) ((display P).over (path P f).apex)).trans point.property

private theorem cap_over : (rawCap P f).thenMap (sourceModel P (X := X)).projection.value =
    (rawIndex P f).thenMap (rawLeftIndex P f) :=
  Map.equal_of_apply_eq fun point => ((P.carrier.map (path P f).left).commutes_at ((rawArgument P f).apply point)).symm

private abbrev indexFinish := (parameter P f).thenMap (P.carrier.map f).index.value

private theorem stationary_index :
    (rawIndex P f).thenMap (path P f).indexLine = (indexFinish P f).thenMap (constant (targetIndex P (Y := Y))) :=
  (congrArg (fun map => map.thenMap (path P f).indexLine) (index_reads P f)).trans
    (congrArg (parameter P f).thenMap (path P f).index_graph)

private theorem projected_trajectory :
    (rawTrajectory P f).thenMap (applyPaths (targetModel P (Y := Y)).projection.value) =
      (indexFinish P f).thenMap (constant (targetIndex P (Y := Y))) :=
  (congrArg (rawArgument P f).thenMap (path P f).projects).trans (stationary_index P f)

private abbrev doubledTrajectory := (rawTrajectory P f).thenMap (meetPath (targetTotal P (Y := Y)))
private abbrev atClock := evaluate (doubledTrajectory P f)

private theorem atClock_cap :
    (atClock P f).thenMap (endpoint (targetTotal P (Y := Y)) false) =
      ((dropClock (Space P f)).thenMap (rawCap P f)).thenMap (rawCapMap P f) := by
  let endpointMap := endpoint (targetTotal P (Y := Y)) false
  calc
    _ = evaluate ((doubledTrajectory P f).thenMap (applyPaths endpointMap)) :=
      (evaluate_post (doubledTrajectory P f) endpointMap).symm
    _ = evaluate (((rawTrajectory P f).thenMap endpointMap).thenMap (constant (targetTotal P (Y := Y)))) :=
      congrArg (fun map => evaluate ((rawTrajectory P f).thenMap map)) (meet_inner_zero _)
    _ = (dropClock (Space P f)).thenMap ((rawTrajectory P f).thenMap endpointMap) :=
      evaluate_constant _
    _ = _ := congrArg ((dropClock (Space P f)).thenMap (rawArgument P f)).thenMap (path P f).total_lower

private theorem atClock_index :
    (atClock P f).thenMap (applyPaths (targetModel P (Y := Y)).projection.value) =
      ((dropClock (Space P f)).thenMap (rawIndex P f)).thenMap (path P f).indexLine := by
  let projection := (targetModel P (Y := Y)).projection.value
  calc
    _ = evaluate ((doubledTrajectory P f).thenMap (applyPaths (applyPaths projection))) :=
      (evaluate_post (doubledTrajectory P f) (applyPaths projection)).symm
    _ = evaluate (((rawTrajectory P f).thenMap (applyPaths projection)).thenMap (meetPath (targetIndex P (Y := Y)))) :=
      congrArg (fun map => evaluate ((rawTrajectory P f).thenMap map)) (meet_natural projection)
    _ = evaluate ((indexFinish P f).thenMap ((constant (targetIndex P (Y := Y))).thenMap (meetPath _))) :=
      congrArg (fun map => evaluate (map.thenMap (meetPath _))) (projected_trajectory P f)
    _ = evaluate (((indexFinish P f).thenMap (constant (targetIndex P (Y := Y)))).thenMap (constant _)) :=
      congrArg (fun map => evaluate ((indexFinish P f).thenMap map)) (meet_constant _)
    _ = (dropClock (Space P f)).thenMap ((indexFinish P f).thenMap (constant (targetIndex P (Y := Y)))) :=
      evaluate_constant _
    _ = _ := congrArg (dropClock (Space P f)).thenMap (stationary_index P f).symm

private def movingArgument :
    Name (P.carrier.map f) (P.carrier.map (path P f).left) (path P f).indexLine (Cylinder (Space P f)) where
  index := (dropClock (Space P f)).thenMap (rawIndex P f)
  value := (dropClock (Space P f)).thenMap (rawCap P f)
  line := atClock P f
  over := congrArg (dropClock (Space P f)).thenMap (cap_over P f)
  starts := atClock_cap P f
  projects := atClock_index P f

private abbrev shrinkRaw := (path P f).read (movingArgument P f)
private abbrev repack := ((display P).read (path P f).apex).backward

private theorem shrink_fits {d : Nat} (point : (Cylinder (Space P f)).At d) :
    (localFamily P f).family.projection.apply ((repack P f).apply ((shrinkRaw P f).apply point)) =
      (baseChange P f).apply ((parameter P f).apply point.1) :=
  (congrArg (fun map => map.apply ((shrinkRaw P f).apply point)) ((display P).backward_over (path P f).apex)).trans
    ((congrArg (fun map => map.apply point) ((path P f).read_index (movingArgument P f))).trans
      (congrArg (fun map => map.apply point.1) (index_reads P f)))

/-- The full native path argument contracts along its inner connection,
    over the unchanged original graph parameter. -/
def deform : Map (Cylinder (Space P f)) (Space P f) where
  apply point := ⟨((parameter P f).apply point.1, (repack P f).apply ((shrinkRaw P f).apply point)), shrink_fits P f point⟩
  natural point sub := Subtype.ext (Prod.ext ((parameter P f).natural point.1 sub)
    (((shrinkRaw P f).thenMap (repack P f)).natural point sub))

theorem deform_parameter :
    (deform P f).thenMap (parameter P f) = (dropClock (Space P f)).thenMap (parameter P f) := rfl

theorem deform_cap :
    (deform P f).thenMap (rawCap P f) = (dropClock (Space P f)).thenMap (rawCap P f) := by
  have names : (deform P f).thenMap (rawArgument P f) = shrinkRaw P f :=
    Map.equal_of_apply_eq fun point => ((display P).read (path P f).apex).forward_backward ((shrinkRaw P f).apply point)
  exact (congrArg (fun map => map.thenMap (rawLeft P f)) names).trans ((path P f).read_left (movingArgument P f))

/-- Read the original argument through the genuine lower leg. -/
def retract : Map (Space P f) (sourceFamily P (X := X)).family.total :=
  (rawCap P f).thenMap ((display P).read X).backward

private theorem cap_parameter :
    (rawCap P f).thenMap (sourceModel P (X := X)).projection.value = parameter P f := by
  let S := indices P.paths
  refine (cap_over P f).trans ((congrArg (fun map => map.thenMap (rawLeftIndex P f)) (index_reads P f)).trans ?_)
  exact congrArg (parameter P f).thenMap
    ((S.change_comp (path P f).graph (path P f).left).symm.trans
      ((congrArg S.change (path P f).graph_left).trans (S.change_id X)))

theorem retract_parameter :
    (retract P f).thenMap (sourceFamily P (X := X)).family.projection = parameter P f :=
  (congrArg (rawCap P f).thenMap ((display P).backward_over X)).trans (cap_parameter P f)

private theorem graph_raw :
    (addGraph P f).thenMap (rawArgument P f) = (((display P).read X).forward).thenMap (rawGraph P f) :=
  Map.equal_of_apply_eq fun point =>
    ((display P).read (path P f).apex).forward_backward
      ((rawGraph P f).apply (((display P).read X).forward.apply point))

private theorem graph_lower :
    (rawGraph P f).thenMap (rawLeft P f) = Map.identityMap (sourceTotal P (X := X)) :=
  let S := totals P.paths
  (S.change_comp (path P f).graph (path P f).left).symm.trans
    ((congrArg S.change (path P f).graph_left).trans (S.change_id X))

theorem graph_retract :
    (addGraph P f).thenMap (retract P f) = Map.identityMap (sourceFamily P (X := X)).family.total :=
  (congrArg (fun map => (map.thenMap (rawLeft P f)).thenMap ((display P).read X).backward) (graph_raw P f)).trans
    ((congrArg (fun map => ((((display P).read X).forward).thenMap map).thenMap ((display P).read X).backward)
      (graph_lower P f)).trans (Map.equal_of_apply_eq ((display P).read X).backward_forward))

private theorem retract_raw :
    (retract P f).thenMap ((display P).read X).forward = rawCap P f :=
  Map.equal_of_apply_eq fun point => ((display P).read X).forward_backward ((rawCap P f).apply point)

private theorem retractedGraph_raw :
    ((retract P f).thenMap (addGraph P f)).thenMap (rawArgument P f) = (rawCap P f).thenMap (rawGraph P f) :=
  (congrArg (retract P f).thenMap (graph_raw P f)).trans
    (congrArg (fun map => map.thenMap (rawGraph P f)) (retract_raw P f))

private theorem deform_raw :
    (deform P f).thenMap (rawArgument P f) = shrinkRaw P f :=
  Map.equal_of_apply_eq fun point => ((display P).read (path P f).apex).forward_backward ((shrinkRaw P f).apply point)

private theorem graph_raw_index :
    (rawGraph P f).thenMap (apexModel P f).projection.value =
      (sourceModel P (X := X)).projection.value.thenMap (baseChange P f) :=
  Map.equal_of_apply_eq fun point => ((P.carrier.map (path P f).graph).commutes_at point).symm

private theorem raw_zero :
    (endpointMap (Space P f) false).thenMap (shrinkRaw P f) = (rawCap P f).thenMap (rawGraph P f) := by
  apply (path P f).ext
  · refine (congrArg (endpointMap (Space P f) false).thenMap ((path P f).read_index (movingArgument P f))).trans ?_
    exact (index_reads P f).trans
      (((congrArg (rawCap P f).thenMap (graph_raw_index P f)).trans
        (congrArg (fun map => map.thenMap (baseChange P f)) (cap_parameter P f))).symm)
  · exact (congrArg (endpointMap (Space P f) false).thenMap ((path P f).read_left (movingArgument P f))).trans
      ((congrArg (rawCap P f).thenMap (graph_lower P f)).symm)
  · calc
      _ = (endpointMap (Space P f) false).thenMap (atClock P f) :=
        congrArg (endpointMap (Space P f) false).thenMap ((path P f).read_line (movingArgument P f))
      _ = (doubledTrajectory P f).thenMap (endpoint (paths (targetTotal P (Y := Y))) false) := evaluate_signed _ false
      _ = ((rawTrajectory P f).thenMap (endpoint (targetTotal P (Y := Y)) false)).thenMap
          (constant (targetTotal P (Y := Y))) :=
        congrArg (rawTrajectory P f).thenMap (meet_outer_zero _)
      _ = ((rawCap P f).thenMap (rawCapMap P f)).thenMap (constant (targetTotal P (Y := Y))) :=
        congrArg (fun map => ((rawArgument P f).thenMap map).thenMap (constant _)) (path P f).total_lower
      _ = _ := (congrArg (rawCap P f).thenMap (path P f).total_graph).symm

private theorem raw_one :
    (endpointMap (Space P f) true).thenMap (shrinkRaw P f) = rawArgument P f := by
  apply (path P f).ext
  · exact congrArg (endpointMap (Space P f) true).thenMap ((path P f).read_index (movingArgument P f))
  · exact congrArg (endpointMap (Space P f) true).thenMap ((path P f).read_left (movingArgument P f))
  · exact (congrArg (endpointMap (Space P f) true).thenMap ((path P f).read_line (movingArgument P f))).trans
      ((evaluate_signed (doubledTrajectory P f) true).trans (congrArg (rawTrajectory P f).thenMap (meet_outer_one _)))

private theorem raw_stationary :
    (cylinderMap (addGraph P f)).thenMap (shrinkRaw P f) =
      ((dropClock (sourceFamily P (X := X)).family.total).thenMap (addGraph P f)).thenMap (rawArgument P f) := by
  apply (path P f).ext
  · exact congrArg (cylinderMap (addGraph P f)).thenMap ((path P f).read_index (movingArgument P f))
  · exact congrArg (cylinderMap (addGraph P f)).thenMap ((path P f).read_left (movingArgument P f))
  · let pictured := (((display P).read X).forward).thenMap (rawCapMap P f)
    have stationary : (addGraph P f).thenMap (rawTrajectory P f) = pictured.thenMap (constant (targetTotal P (Y := Y))) :=
      (congrArg (fun map => map.thenMap (path P f).totalLine) (graph_raw P f)).trans
        (congrArg ((display P).read X).forward.thenMap (path P f).total_graph)
    let fixed := pictured.thenMap (constant (targetTotal P (Y := Y)))
    have doubled : (addGraph P f).thenMap (doubledTrajectory P f) =
        fixed.thenMap (constant (paths (targetTotal P (Y := Y)))) :=
      (congrArg (fun map => map.thenMap (meetPath (targetTotal P (Y := Y)))) stationary).trans
        (congrArg pictured.thenMap (meet_constant (targetTotal P (Y := Y))))
    exact (congrArg (cylinderMap (addGraph P f)).thenMap ((path P f).read_line (movingArgument P f))).trans
      ((evaluate_pre (addGraph P f) (doubledTrajectory P f)).symm.trans
        ((congrArg evaluate doubled).trans
          ((evaluate_constant fixed).trans (congrArg (dropClock (sourceFamily P (X := X)).family.total).thenMap stationary.symm))))

private theorem space_ext {T : Context.{u}} {first next : Map T (Space P f)}
    (parameters : first.thenMap (parameter P f) = next.thenMap (parameter P f))
    (arguments : first.thenMap (rawArgument P f) = next.thenMap (rawArgument P f)) : first = next := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) parameters) ?_)
  exact (((display P).read (path P f).apex).backward_forward (first.apply point).val.2).symm.trans
    ((congrArg (fun map => (repack P f).apply (map.apply point)) arguments).trans
      (((display P).read (path P f).apex).backward_forward (next.apply point).val.2))

theorem deform_false :
    (endpointMap (Space P f) false).thenMap (deform P f) = (retract P f).thenMap (addGraph P f) := by
  apply space_ext P f
  · exact (retract_parameter P f).symm
  · exact (congrArg (endpointMap (Space P f) false).thenMap (deform_raw P f)).trans
      ((raw_zero P f).trans (retractedGraph_raw P f).symm)

theorem deform_true :
    (endpointMap (Space P f) true).thenMap (deform P f) = Map.identityMap (Space P f) := by
  apply space_ext P f
  · rfl
  · exact (congrArg (endpointMap (Space P f) true).thenMap (deform_raw P f)).trans (raw_one P f)

/-- The complete contraction remains stationary on the graph, including
    at every generalized clock. -/
theorem deform_stationary :
    (cylinderMap (addGraph P f)).thenMap (deform P f) =
      (dropClock (sourceFamily P (X := X)).family.total).thenMap (addGraph P f) := by
  apply space_ext P f
  · rfl
  · exact (congrArg (cylinderMap (addGraph P f)).thenMap (deform_raw P f)).trans (raw_stationary P f)

section Probe

variable {Q : Context.{u}} (request : Map Q ((indices P.paths).space X))

abbrev OldArguments := (sourceFamily P (X := X)).family.projection.pullback request
abbrev NewArguments := (localFamily P f).family.projection.pullback (request.thenMap (baseChange P f))

private def toSpace : Map (NewArguments P f request) (Space P f) where
  apply point := ⟨(request.apply point.val.1, point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext (request.natural point.val.1 sub) rfl)

def addAt : Map (OldArguments P request) (NewArguments P f request) where
  apply point := ⟨(point.val.1, (drawer P f).value.apply point.val.2),
    ((drawer P f).over point.val.2).trans (congrArg (baseChange P f).apply point.property)⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((drawer P f).value.natural point.val.2 sub))

def retractAt : Map (NewArguments P f request) (OldArguments P request) where
  apply point := ⟨(point.val.1, (retract P f).apply ((toSpace P f request).apply point)),
    congrArg (fun map => map.apply ((toSpace P f request).apply point)) (retract_parameter P f)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (((toSpace P f request).thenMap (retract P f)).natural point sub))

private theorem toSpace_add :
    (addAt P f request).thenMap (toSpace P f request) =
      ((sourceFamily P (X := X)).family.projection.pullbackForget request).thenMap (addGraph P f) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext point.property.symm rfl)

theorem addAt_retractAt : (addAt P f request).thenMap (retractAt P f request) = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Subtype.ext (Prod.ext rfl ?_)
  exact (congrArg (fun map => (retract P f).apply (map.apply point)) (toSpace_add P f request)).trans
    (congrArg (fun map => map.apply point.val.2) (graph_retract P f))

private abbrev atProbe := (cylinderMap (toSpace P f request)).thenMap (deform P f)

private theorem atProbe_fits {d : Nat} (point : (Cylinder (NewArguments P f request)).At d) :
    (localFamily P f).family.projection.apply ((atProbe P f request).apply point).val.2 =
      (baseChange P f).apply (request.apply point.1.val.1) :=
  ((atProbe P f request).apply point).property.trans
    (congrArg (fun map => (baseChange P f).apply (map.apply ((cylinderMap (toSpace P f request)).apply point)))
      (deform_parameter P f))

/-- Reindex the entire deformation to an arbitrary family of actual
    compact-function parameter probes, keeping that probe literally. -/
def deformAt : Map (Cylinder (NewArguments P f request)) (NewArguments P f request) where
  apply point := ⟨(point.1.val.1, ((atProbe P f request).apply point).val.2), atProbe_fits P f request point⟩
  natural point sub := Subtype.ext (Prod.ext rfl (congrArg (fun value => value.val.2) ((atProbe P f request).natural point sub)))

theorem deformAt_parameter :
    (deformAt P f request).thenMap ((localFamily P f).family.projection.pullbackProjection (request.thenMap (baseChange P f))) =
      (dropClock (NewArguments P f request)).thenMap
        ((localFamily P f).family.projection.pullbackProjection (request.thenMap (baseChange P f))) := rfl

theorem deformAt_false :
    (endpointMap (NewArguments P f request) false).thenMap (deformAt P f request) =
      (retractAt P f request).thenMap (addAt P f request) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    (congrArg (fun map => (map.apply ((toSpace P f request).apply point)).val.2) (deform_false P f)))

theorem deformAt_true :
    (endpointMap (NewArguments P f request) true).thenMap (deformAt P f request) = Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    (congrArg (fun map => (map.apply ((toSpace P f request).apply point)).val.2) (deform_true P f)))

theorem deformAt_stationary :
    (cylinderMap (addAt P f request)).thenMap (deformAt P f request) =
      (dropClock (OldArguments P request)).thenMap (addAt P f request) := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Subtype.ext (Prod.ext rfl ?_)
  have moves := congrArg (fun map => (cylinderMap map).apply point) (toSpace_add P f request)
  exact (congrArg (fun clock => ((deform P f).apply clock).val.2) moves).trans
    (congrArg (fun map => (map.apply (point.1.val.2, point.2)).val.2) (deform_stationary P f))

end Probe

end
end NatCubical.Glue.Sections.SignatureNativeArgumentGraphContraction
