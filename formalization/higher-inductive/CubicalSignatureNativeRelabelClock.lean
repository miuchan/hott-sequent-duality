import CubicalSignatureNativeMovingIndexClockTable

namespace NatCubical.Glue.Sections.SignatureNativeRelabelClock

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeVertexExtentFilling (family)
open VertexLabelKernel (Vertex vertexSub pre evaluate evaluate_subst pre_congruent vertex_square)
open DependentVectors.RecursiveCircle (booleanVertexSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

noncomputable section
set_option maxHeartbeats 1500000

section RelativeVertexFilling

variable {K : Context.{0}} {L M : Type}

private theorem vertexRead {d : Nat} (vertex : Vertex d) : pre (vertexSub vertex) Fin.elim0 = vertex := by
  funext name
  unfold pre
  cases shown : vertex name <;> simp [vertexSub, booleanVertexSub, CubeSub.fromBasic, evaluate, shown]

private def selectedAt {d : Nat} {extent : Extent d} (boundary : Partial (family K L).family.total extent)
    (fallback : Vertex d → L) (vertex : Vertex d) : L := by
  classical
  exact if active : extent.holds (vertexSub vertex) then (boundary.value (vertexSub vertex) active).2 Fin.elim0
    else fallback vertex

private theorem selected_pull {d e : Nat} {extent : Extent d} (boundary : Partial (family K L).family.total extent)
    (fallback : Vertex d → L) (sub : CubeSub d e) (vertex : Vertex e) :
    selectedAt boundary fallback (pre sub vertex) = selectedAt (boundary.pull sub) (fun v => fallback (pre sub v)) vertex := by
  classical
  let a := vertexSub (pre sub vertex)
  let b := sub.thenDo (vertexSub vertex)
  have same : CubeEquivalent b a := vertex_square sub vertex
  change (if seen : extent.holds a then (boundary.value a seen).2 Fin.elim0 else fallback (pre sub vertex)) =
    (if seen : extent.holds b then (boundary.value b seen).2 Fin.elim0 else fallback (pre sub vertex))
  by_cases active : extent.holds a
  · have after := (extent.congruent same).mpr active
    rw [dite_eq_left active, dite_eq_left after]
    exact congrArg (fun value => value.2 Fin.elim0) (boundary.congruent same after active).symm
  · have after := fun seen => active ((extent.congruent same).mp seen)
    rw [dite_eq_right active, dite_eq_right after]

private theorem selected_agrees {d e : Nat} {extent : Extent d} (boundary : Partial (family K L).family.total extent)
    (fallback : Vertex d → L) (sub : CubeSub d e) (active : extent.holds sub) (vertex : Vertex e) :
    selectedAt boundary fallback (pre sub vertex) = (boundary.value sub active).2 vertex := by
  classical
  have after := extent.stable active (vertexSub vertex)
  have before := (extent.congruent (vertex_square sub vertex)).mp after
  unfold selectedAt
  rw [dite_eq_left before]
  have read := congrArg (fun value => value.2 Fin.elim0)
    (boundary.natural sub (vertexSub vertex) active after)
  change (boundary.value sub active).2 (pre (vertexSub vertex) Fin.elim0) =
    (boundary.value (sub.thenDo (vertexSub vertex)) after).2 Fin.elim0 at read
  rw [vertexRead vertex] at read
  exact (congrArg (fun value => value.2 Fin.elim0)
    (boundary.congruent (vertex_square sub vertex) after before)).symm.trans read.symm

variable (map : FamilyMap (family K L).family.projection (family K M).family.projection (Map.identityMap K))
  (select : Map (family K M).family.total (family K L).family.total)
  (reads : select.thenMap map.value = Map.identityMap (family K M).family.total)

include map reads in
private theorem select_base {d : Nat} (point : (family K M).family.total.At d) :
    (select.apply point).1 = point.1 :=
  (map.over (select.apply point)).symm.trans (congrArg (fun m => (m.apply point).1) reads)

private def filling {d : Nat} {extent : Extent d} (point : (family K M).family.total.At d)
    (boundary : Partial (family K L).family.total extent) : (family K L).family.total.At d :=
  ⟨point.1, selectedAt boundary (select.apply point).2⟩

include reads in
private theorem filling_reads {d : Nat} {extent : Extent d} (point : (family K M).family.total.At d)
    (boundary : Partial (family K L).family.total extent)
    (over : CubeLifting.OnCube map.value point boundary) :
    map.value.apply (filling select point boundary) = point := by
  refine Sigma.ext (map.over (filling select point boundary)) (heq_of_eq ?_)
  funext vertex
  let sub := vertexSub vertex
  have comparison : (family K M).family.total.restrict (map.value.apply (filling select point boundary)) sub =
      (family K M).family.total.restrict point sub := by
    classical
    by_cases active : extent.holds sub
    · have cap : (family K L).family.total.restrict (filling select point boundary) sub = boundary.value sub active := by
        refine Sigma.ext ((congrArg (fun value : (family K M).family.total.At _ => value.1) (over sub active)).symm.trans
          (map.over (boundary.value sub active))) (heq_of_eq ?_)
        funext value
        change selectedAt boundary (select.apply point).2 (pre sub value) = (boundary.value sub active).2 value
        exact selected_agrees boundary (select.apply point).2 sub active value
      exact (map.value.natural (filling select point boundary) sub).trans
        ((congrArg map.value.apply cap).trans (over sub active))
    · have cap : (family K L).family.total.restrict (filling select point boundary) sub =
          (family K L).family.total.restrict (select.apply point) sub := by
        refine Sigma.ext (congrArg (fun value => K.restrict value sub) (select_base map select reads point).symm) (heq_of_eq ?_)
        funext value
        change (if seen : extent.holds (vertexSub (pre sub value)) then
          (boundary.value (vertexSub (pre sub value)) seen).2 Fin.elim0 else (select.apply point).2 (pre sub value)) =
          (select.apply point).2 (pre sub value)
        rw [show pre sub value = vertex from by have same : value = Fin.elim0 := funext (fun x => nomatch x); rw [same]; exact vertexRead vertex]
        exact dite_eq_right active
      exact (map.value.natural (filling select point boundary) sub).trans
        ((congrArg map.value.apply cap).trans ((map.value.natural (select.apply point) sub).symm.trans
          (congrArg (fun m => (family K M).family.total.restrict (m.apply point) sub) reads)))
  have read := congrArg (fun named : (family K M).family.total.At 0 => named.2 Fin.elim0) comparison
  change (map.value.apply (filling select point boundary)).2 (pre sub Fin.elim0) = point.2 (pre sub Fin.elim0) at read
  rw [vertexRead vertex] at read
  exact read

include reads in
/-- Any naturally split map over the same base between literal vertex
    tables has uniform fills for every class of extents. A prescribed
    vertex keeps its original value; all other vertices use the section. -/
def uniformOfVertexSection (cof : Cofibrations) : UniformFillers (over := map.value) cof where
  lifts extent _ point boundary over :=
    ⟨filling select point boundary, filling_reads map select reads point boundary over, fun sub active =>
      Sigma.ext ((congrArg (fun value : (family K M).family.total.At _ => value.1) (over sub active)).symm.trans
          (map.over (boundary.value sub active)))
        (heq_of_eq (funext (selected_agrees boundary (select.apply point).2 sub active)))⟩
  natural _ point boundary _ sub _ := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext vertex
    have natural := congrArg (fun item : (family K L).family.total.At _ => item.2)
      (select.natural point sub)
    change (fun v => (select.apply point).2 (pre sub v)) = (select.apply ((family K M).family.total.restrict point sub)).2 at natural
    exact (selected_pull boundary (select.apply point).2 sub vertex).trans
      (congrArg (fun fallback => selectedAt (boundary.pull sub) fallback vertex) natural)

end RelativeVertexFilling

section NativePaths

open SignatureNativeDependentSortDisplays (ofDisplay sigmaIso)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixPaths (Name)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (indices)
open CubicalMaps (Iso)
open BrownMappingPaths (paths endpoint applyPaths)

variable {B : Context.{0}} (I : Fibrant.{1,0} B) {L M : Type} (relabel : L → M)

abbrev model (I : Fibrant.{1,0} B) (Label : Type) := ofDisplay I (family I.family.total Label)
private abbrev Raw (Label : Type) := (model I Label).total.family.total
private abbrev chart (Label : Type) := sigmaIso I (family I.family.total Label)

/-- The actual native arrow relabels every member vertex and retains
    the chosen fibrant index. -/
def arrow : SignatureNativeDependentSorts.Arrow (model I L) (model I M) where
  index := FamilyMap.identityFamily I.family.projection
  total := ⟨⟨fun point => ⟨point.1, ⟨point.2.1, fun vertex => relabel (point.2.2 vertex)⟩⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  commutes := FamilyMap.equal_of_value_eq fun _ => rfl

private abbrev prefixModel := Prefix.native B
abbrev path := (prefixModel (B := B)).paths (arrow I relabel)
abbrev IndexPath := (path I relabel).apex.index.family.total
abbrev pathTable := family (IndexPath I relabel) (L × M)

private def fullLabels {d : Nat} (table : Vertex d → L × M) (vertex : Vertex (d+1)) : M :=
  let slices := table (fun i => vertex i.succ)
  if vertex 0 then slices.2 else relabel slices.1

private theorem vertex_split {d : Nat} (vertex : Vertex (d+1)) :
    Fin.cases (vertex 0) (fun i => vertex i.succ) = vertex := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private def wideTrajectory : Map (pathTable I relabel).family.total (paths (family I.family.total M).family.total) where
  apply point := ⟨(path I relabel).indexLine.apply point.1, fullLabels relabel point.2⟩
  natural point sub := by
    refine Sigma.ext ((path I relabel).indexLine.natural point.1 sub) (heq_of_eq ?_)
    funext vertex
    change fullLabels relabel point.2 (pre sub.lift vertex) =
      fullLabels relabel (fun probe => point.2 (pre sub probe)) vertex
    have tail : (fun i => pre sub.lift vertex i.succ) = pre sub (fun i => vertex i.succ) := by
      funext i
      exact evaluate_subst (sub i) CubeSub.weaken vertex
    unfold fullLabels
    rw [tail]
    rfl

private def wideCap : Map (pathTable I relabel).family.total (family I.family.total L).family.total where
  apply point := ⟨(path I relabel).left.index.value.apply point.1, fun vertex => (point.2 vertex).1⟩
  natural point sub := Sigma.ext ((path I relabel).left.index.value.natural point.1 sub) HEq.rfl

private abbrev rawTrajectory := (wideTrajectory I relabel).thenMap (applyPaths (chart I M).forward)
private abbrev rawCap := (wideCap I relabel).thenMap (chart I L).forward

private def trajectoryName : Name ((prefixModel (B := B)).carrier.map (arrow I relabel))
    ((prefixModel (B := B)).carrier.map (path I relabel).left) (path I relabel).indexLine
      (pathTable I relabel).family.total where
  index := (pathTable I relabel).family.projection
  value := rawCap I relabel
  line := rawTrajectory I relabel
  over := rfl
  starts := Map.equal_of_apply_eq fun {d} point => by
    let whole := (wideTrajectory I relabel).apply point
    let start : (family I.family.total M).family.total.At d :=
      ⟨(path I relabel).left.index.value.apply point.1, fun vertex => relabel (point.2 vertex).1⟩
    have index : (((family I.family.total M).family.total).restrict whole (CubeSub.close false)).1 = start.1 :=
      congrArg (fun map => map.apply point.1) (path I relabel).index_lower
    have lower : (family I.family.total M).family.total.restrict whole (CubeSub.close false) = start :=
      Sigma.ext index HEq.rfl
    exact ((chart I M).forward.natural whole (CubeSub.close false)).trans (congrArg (chart I M).forward.apply lower)
  projects := rfl

private abbrev rebuildRaw := (path I relabel).read (trajectoryName I relabel)
private abbrev RawPath := (path I relabel).apex.total.family.total

private def readTable : Map (RawPath I relabel) (pathTable I relabel).family.total where
  apply point := ⟨(path I relabel).apex.projection.value.apply point, fun vertex =>
    (((path I relabel).left.total.value.apply point).2.2 vertex, ((path I relabel).right.total.value.apply point).2.2 vertex)⟩
  natural point sub := by
    refine Sigma.ext ((path I relabel).apex.projection.value.natural point sub) (heq_of_eq ?_)
    funext vertex
    exact Prod.ext
      (congrArg (fun value : (Raw I L).At _ => value.2.2 vertex) ((path I relabel).left.total.value.natural point sub))
      (congrArg (fun value : (Raw I M).At _ => value.2.2 vertex) ((path I relabel).right.total.value.natural point sub))

private theorem read_rebuild {d : Nat} (point : (pathTable I relabel).family.total.At d) :
    (readTable I relabel).apply ((rebuildRaw I relabel).apply point) = point := by
  refine Sigma.ext (congrArg (fun map => map.apply point) ((path I relabel).read_index (trajectoryName I relabel))) (heq_of_eq ?_)
  funext vertex
  exact Prod.ext
    (congrArg (fun map => (map.apply point).2.2 vertex) ((path I relabel).read_left (trajectoryName I relabel)))
    (congrArg (fun map => (map.apply point).2.2 vertex) ((path I relabel).read_right (trajectoryName I relabel)))

private theorem read_cap :
    (readTable I relabel).thenMap (rawCap I relabel) = (path I relabel).left.total.value := by
  apply Map.equal_of_apply_eq
  intro d point
  let cap := (path I relabel).left.total.value.apply point
  have fit := ((path I relabel).left.commutes_at point).symm
  have wide : (wideCap I relabel).apply ((readTable I relabel).apply point) = (chart I L).backward.apply cap :=
    Sigma.ext fit.symm HEq.rfl
  exact (congrArg (chart I L).forward.apply wide).trans ((chart I L).forward_backward cap)

private theorem read_full :
    (readTable I relabel).thenMap (rawTrajectory I relabel) = (path I relabel).totalLine := by
  apply Map.equal_of_apply_eq
  intro d point
  let whole := (path I relabel).totalLine.apply point
  have fits := (congrArg (fun map => map.apply point) (path I relabel).projects).symm
  suffices wide : (wideTrajectory I relabel).apply ((readTable I relabel).apply point) =
      (chart I M).backward.apply whole from
    (congrArg (chart I M).forward.apply wide).trans ((chart I M).forward_backward whole)
  refine Sigma.ext fits (heq_of_eq ?_)
  funext vertex
  let exterior : Vertex d := fun i => vertex i.succ
  have low := congrArg (fun map => map.apply point) (path I relabel).total_lower
  have high := congrArg (fun map => map.apply point) (path I relabel).total_upper
  change (if vertex 0 then ((path I relabel).right.total.value.apply point).2.2 exterior
    else relabel (((path I relabel).left.total.value.apply point).2.2 exterior)) = whole.2.2 vertex
  rw [← vertex_split vertex]
  change (if vertex 0 then ((path I relabel).right.total.value.apply point).2.2 exterior
    else relabel (((path I relabel).left.total.value.apply point).2.2 exterior)) =
      whole.2.2 (Fin.cases (vertex 0) exterior)
  have named (side : Bool) : pre (CubeSub.close side) exterior = Fin.cases side exterior := by
    funext i
    cases side <;> exact Fin.cases rfl (fun _ => rfl) i
  cases head : vertex 0
  · change relabel (((path I relabel).left.total.value.apply point).2.2 exterior) = whole.2.2 (Fin.cases false exterior)
    rw [← named false]
    exact (congrArg (fun value : (Raw I M).At d => value.2.2 exterior) low).symm
  · change ((path I relabel).right.total.value.apply point).2.2 exterior = whole.2.2 (Fin.cases true exterior)
    rw [← named true]
    exact (congrArg (fun value : (Raw I M).At d => value.2.2 exterior) high).symm

private theorem rebuild_read : (readTable I relabel).thenMap (rebuildRaw I relabel) = Map.identityMap (RawPath I relabel) := by
  apply (path I relabel).ext
  · exact congrArg (readTable I relabel).thenMap ((path I relabel).read_index (trajectoryName I relabel))
  · exact (congrArg (readTable I relabel).thenMap ((path I relabel).read_left (trajectoryName I relabel))).trans
      (read_cap I relabel)
  · exact (congrArg (readTable I relabel).thenMap ((path I relabel).read_line (trajectoryName I relabel))).trans
      (read_full I relabel)

/-- The original native path retains its complete index line, source
    lower label table and target upper label table. -/
def pathChart : Iso (RawPath I relabel) (pathTable I relabel).family.total :=
  ⟨readTable I relabel, rebuildRaw I relabel, fun point => congrArg (fun map => map.apply point) (rebuild_read I relabel),
    read_rebuild I relabel⟩

theorem pathChart_index : (pathChart I relabel).forward.thenMap (pathTable I relabel).family.projection =
    (path I relabel).apex.projection.value := rfl

theorem pathChart_trajectory : (pathChart I relabel).forward.thenMap (rawTrajectory I relabel) =
    (path I relabel).totalLine := read_full I relabel

end NativePaths

section ClockCharts

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativePiClockComparison (clocked lowerDrop lowerDropLift)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open CubicalMaps (Iso)

private def clockTruth {d : Nat} (clock : (representable 1).At d) (vertex : Vertex d) : Bool :=
  Quot.lift (fun map : CubeSub 1 d => pre map vertex 0)
    (fun _ _ same => congrArg (fun value => value 0) (pre_congruent same vertex)) clock

private theorem clockTruth_natural {d e : Nat} (clock : (representable 1).At d)
    (sub : CubeSub d e) (vertex : Vertex e) :
    clockTruth ((representable 1).restrict clock sub) vertex = clockTruth clock (pre sub vertex) := by
  induction clock using Quot.ind with
  | mk raw => exact evaluate_subst (raw 0) sub vertex

variable {K : Context.{0}} {L M : Type}

/-- At each vertex the generalized clock determines whether to read the
    relabelled cap or the original target upper entry. -/
def evaluateTable (relabel : L → M) :
    FamilyMap (family (Cylinder K) (L × M)).family.projection (family (Cylinder K) M).family.projection
      (Map.identityMap (Cylinder K)) where
  value := ⟨fun point => ⟨point.1, fun vertex =>
      if clockTruth point.1.2 vertex then (point.2 vertex).2 else relabel (point.2 vertex).1⟩,
    fun point sub => Sigma.ext rfl (heq_of_eq (funext fun vertex =>
      congrArg (fun side => if side then (point.2 (pre sub vertex)).2 else relabel (point.2 (pre sub vertex)).1)
        (clockTruth_natural point.1.2 sub vertex).symm))⟩
  over _ := rfl

private def evaluateTableSection (sectionValue : M → L) :
    Map (family (Cylinder K) M).family.total (family (Cylinder K) (L × M)).family.total :=
  ⟨fun point => ⟨point.1, fun vertex => (sectionValue (point.2 vertex), point.2 vertex)⟩, fun _ _ => rfl⟩

theorem evaluateTable_section (relabel : L → M) (sectionValue : M → L)
    (reads : ∀ value, relabel (sectionValue value) = value) :
    (evaluateTableSection (K := K) sectionValue).thenMap (evaluateTable relabel).value =
      Map.identityMap (family (Cylinder K) M).family.total := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext vertex
  change (if clockTruth point.1.2 vertex then point.2 vertex else relabel (sectionValue (point.2 vertex))) = point.2 vertex
  rw [reads (point.2 vertex)]
  cases clockTruth point.1.2 vertex <;> rfl

def evaluateTable_uniform (relabel : L → M) (sectionValue : M → L)
    (reads : ∀ value, relabel (sectionValue value) = value) (cof : Cofibrations) :
    UniformFillers (over := (evaluateTable (K := K) relabel).value) cof :=
  uniformOfVertexSection (evaluateTable relabel) (evaluateTableSection sectionValue)
    (evaluateTable_section relabel sectionValue reads) cof

variable {A D : Context.{0}} (U : Fibrant.{1,0} A) (table : Iso U.family.total (family A L).family.total)
  (over : table.forward.thenMap (family A L).family.projection = U.family.projection)

private def lowerTable (A : Context.{0}) : Map (family (Cylinder A) L).family.total (family A L).family.total :=
  ⟨fun point => ⟨point.1.1, point.2⟩, fun _ _ => rfl⟩

include over in
private theorem tableOver {d : Nat} (point : (family A L).family.total.At d) :
    U.family.projection.apply (table.backward.apply point) = point.1 :=
  (congrArg (fun map => map.apply (table.backward.apply point)) over).symm.trans
    (congrArg (family A L).family.projection.apply (table.forward_backward point))

private def clockToTable : Map (clocked U).family.total (family (Cylinder A) L).family.total where
  apply point := ⟨(clocked U).family.projection.apply point, (table.forward.apply ((lowerDrop U).value.apply point)).2⟩
  natural point sub := Sigma.ext ((clocked U).family.projection.natural point sub)
    (heq_of_eq (congrArg (fun value : (family A L).family.total.At _ => value.2)
      (((lowerDrop U).value.thenMap table.forward).natural point sub)))

private def tableToClock : Map (family (Cylinder A) L).family.total (clocked U).family.total :=
  liftMap (lowerDropLift U) (family (Cylinder A) L).family.projection ((lowerTable A).thenMap table.backward)
    (fun point => tableOver U table over ((lowerTable A).apply point))

private theorem tableToClock_site {d : Nat} (point : (family (Cylinder A) L).family.total.At d) :
    (clocked U).family.projection.apply ((tableToClock U table over).apply point) = point.1 :=
  (lowerDropLift U).lift_parameter _ _ (tableOver U table over ((lowerTable A).apply point))

private theorem tableToClock_lower {d : Nat} (point : (family (Cylinder A) L).family.total.At d) :
    (lowerDrop U).value.apply ((tableToClock U table over).apply point) = table.backward.apply ((lowerTable A).apply point) :=
  (lowerDropLift U).lift_value _ _ (tableOver U table over ((lowerTable A).apply point))

include over in
private theorem lower_round {d : Nat} (point : (clocked U).family.total.At d) :
    (lowerTable A).apply ((clockToTable U table).apply point) =
      table.forward.apply ((lowerDrop U).value.apply point) :=
  Sigma.ext (((lowerDrop U).over point).symm.trans
    (congrArg (fun map => map.apply ((lowerDrop U).value.apply point)) over).symm) HEq.rfl

private def atClockChart : Iso (clocked U).family.total (family (Cylinder A) L).family.total where
  forward := clockToTable U table
  backward := tableToClock U table over
  backward_forward point := (lowerDropLift U).ext (tableToClock_site U table over _)
    ((tableToClock_lower U table over _).trans
      ((congrArg table.backward.apply (lower_round U table over point)).trans
        (table.backward_forward ((lowerDrop U).value.apply point))))
  forward_backward point := Sigma.ext (tableToClock_site U table over point) (heq_of_eq
    ((congrArg (fun value => (table.forward.apply value).2) (tableToClock_lower U table over point)).trans
      (congrArg (fun value : (family A L).family.total.At _ => value.2) (table.forward_backward ((lowerTable A).apply point)))))

variable (base : Map D A)

private def readRequest : Map (U.family.projection.pullback base) (family D L).family.total where
  apply point := ⟨point.val.1, (table.forward.apply point.val.2).2⟩
  natural point sub := Sigma.ext rfl (heq_of_eq
    (congrArg (fun item : (family A L).family.total.At _ => item.2) (table.forward.natural point.val.2 sub)))

private def giveTableBase : Map (family D L).family.total (family A L).family.total :=
  ⟨fun point => ⟨base.apply point.1, point.2⟩, fun point sub => Sigma.ext (base.natural point.1 sub) HEq.rfl⟩

private def nameRequest : Map (family D L).family.total (U.family.projection.pullback base) where
  apply point := ⟨(point.1, table.backward.apply ((giveTableBase base).apply point)),
    tableOver U table over ((giveTableBase base).apply point)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (((giveTableBase base).thenMap table.backward).natural point sub))

private def requestChart : Iso (U.family.projection.pullback base) (family D L).family.total where
  forward := readRequest U table base
  backward := nameRequest U table over base
  backward_forward point := by
    have named : (giveTableBase base).apply ((readRequest U table base).apply point) =
        table.forward.apply point.val.2 :=
      Sigma.ext (point.property.symm.trans (congrArg (fun map => map.apply point.val.2) over).symm) HEq.rfl
    exact Subtype.ext (Prod.ext rfl
      ((congrArg table.backward.apply named).trans (table.backward_forward point.val.2)))
  forward_backward point := Sigma.ext rfl (heq_of_eq
    (congrArg (fun value : (family A L).family.total.At _ => value.2) (table.forward_backward ((giveTableBase base).apply point))))

end ClockCharts

section NativeClock

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeDependentSortDisplays (sigmaIso)
open SignatureNativePiClockComparison (clocked lowerDrop argumentClock evaluate evaluate_pre evaluate_post)
open SignatureNativePiClockReindex (originalClock)
open CubicalMaps (Iso)
open BrownMappingPaths (paths applyPaths)
open DependentProduct (matchingArgument ArgumentSection)

private def combineIso {A D E : Context.{0}} (first : Iso A D) (second : Iso D E) : Iso A E where
  forward := first.forward.thenMap second.forward
  backward := second.backward.thenMap first.backward
  backward_forward point := (congrArg first.backward.apply (second.backward_forward (first.forward.apply point))).trans
    (first.backward_forward point)
  forward_backward point := (congrArg second.forward.apply (first.forward_backward (second.backward.apply point))).trans
    (second.forward_backward point)

variable {B : Context.{0}} (I : Fibrant.{1,0} B) {L M : Type} (relabel : L → M)

private abbrev display := native (Prefix.native B).paths
private abbrev apex := (display (B := B)).family (path I relabel).apex
private abbrev output := (display (B := B)).family (model I M)
private abbrev baseMotion := evaluate (path I relabel).indexLine
private abbrev motion := (display (B := B)).motions.value (arrow I relabel)
abbrev clockArrow := originalClock (display (B := B)).endpoint (display (B := B)).motions (arrow I relabel)
abbrev ClockRequests := (output I (M := M)).family.projection.pullback (baseMotion I relabel)

private def apexChart : Iso (apex I relabel).family.total (pathTable I relabel).family.total :=
  combineIso ((display (B := B)).read (path I relabel).apex) (pathChart I relabel)

private theorem apex_over :
    (apexChart I relabel).forward.thenMap (pathTable I relabel).family.projection = (apex I relabel).family.projection :=
  (display (B := B)).over (path I relabel).apex

private def targetChart : Iso (output I (M := M)).family.total (family I.family.total M).family.total :=
  combineIso ((display (B := B)).read (model I M)) (chart I M).symm

private theorem target_over :
    (targetChart (M := M) I).forward.thenMap (family I.family.total M).family.projection =
      (output I (M := M)).family.projection :=
  (display (B := B)).over (model I M)

private def requestLabels : Iso (ClockRequests I relabel) (family (Cylinder (IndexPath I relabel)) M).family.total :=
  requestChart (U := output I (M := M)) (table := targetChart I) (over := target_over I)
    (base := baseMotion I relabel)

private def clockLabels : Iso (clocked (apex I relabel)).family.total
    (family (Cylinder (IndexPath I relabel)) (L × M)).family.total :=
  atClockChart (apex I relabel) (apexChart I relabel) (apex_over I relabel)

private theorem trajectory_read :
    (motion I relabel).thenMap (applyPaths (targetChart I).forward) =
      (apexChart I relabel).forward.thenMap (wideTrajectory I relabel) := by
  apply Map.equal_of_apply_eq
  intro d point
  let raw := ((display (B := B)).read (path I relabel).apex).forward.apply point
  let named := (path I relabel).totalLine.apply raw
  change (chart I M).backward.apply (((display (B := B)).read (model I M)).forward.apply
      (((display (B := B)).read (model I M)).backward.apply named)) =
    (wideTrajectory I relabel).apply ((pathChart I relabel).forward.apply raw)
  have finds := congrArg (fun map => map.apply raw) (pathChart_trajectory I relabel)
  exact (congrArg (chart I M).backward.apply (((display (B := B)).read (model I M)).forward_backward named)).trans
    ((congrArg (chart I M).backward.apply finds).symm.trans ((chart I M).backward_forward _))

/-- The actual whole clock evaluation has the literal vertexwise
    relabelling chart on both its domain and its original requests. -/
theorem clockMatching_square :
    (clockLabels I relabel).forward.thenMap (evaluateTable relabel).value =
      (matchingArgument (clockArrow I relabel)).thenMap (requestLabels I relabel).forward := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Sigma.ext rfl (heq_of_eq ?_)
  let named := (argumentClock (apex I relabel)).apply point
  let tab := (apexChart I relabel).forward.apply named.1
  have actual : (targetChart I).forward.apply ((clockArrow I relabel).value.apply point) =
      (evaluate (wideTrajectory I relabel)).apply (tab, named.2) :=
    (congrArg (fun map => map.apply named) (evaluate_post (motion I relabel) (targetChart I).forward)).symm.trans
      ((congrArg (fun map => (evaluate map).apply named) (trajectory_read I relabel)).trans
        (congrArg (fun map => map.apply named) (evaluate_pre (apexChart I relabel).forward (wideTrajectory I relabel))))
  funext vertex
  change (if clockTruth named.2 vertex then (tab.2 vertex).2 else relabel (tab.2 vertex).1) =
    ((targetChart I).forward.apply ((clockArrow I relabel).value.apply point)).2 vertex
  rw [actual]
  generalize named.2 = time
  induction time using Quot.ind with
  | mk raw => rfl

private def changeUniform {A D E T : Context.{0}} (map : Map A D) (standard : Map E T)
    (source : Iso A E) (target : Iso D T)
    (commutes : source.forward.thenMap standard = map.thenMap target.forward)
    (cof : Cofibrations) (uniform : UniformFillers (over := standard) cof) :
    UniformFillers (over := map) cof :=
  UniformFillers.retract (larger := standard) {
    intoDomain := source.forward
    backDomain := source.backward
    intoBase := target.forward
    backBase := target.backward
    intoSquare point := congrArg (fun q => q.apply point) commutes
    backSquare point :=
      (target.backward_forward (map.apply (source.backward.apply point))).symm.trans
        (congrArg target.backward.apply
          ((congrArg (fun q => q.apply (source.backward.apply point)) commutes).symm.trans
            (congrArg standard.apply (source.forward_backward point))))
    domainCancel := source.backward_forward
    baseCancel := target.backward_forward } uniform

/-- A chosen section of the label map yields uniform original relative
    clock matching for the actual native arrow, for any cofibration class
    and any chosen fibrant index. -/
def clockUniform (sectionValue : M → L) (reads : ∀ value, relabel (sectionValue value) = value)
    (cof : Cofibrations) : UniformFillers (over := matchingArgument (clockArrow I relabel)) cof :=
  changeUniform (matchingArgument (clockArrow I relabel)) (evaluateTable relabel).value
    (clockLabels I relabel) (requestLabels I relabel) (clockMatching_square I relabel) cof
    (evaluateTable_uniform relabel sectionValue reads cof)

private def lowerRequest (index : (IndexPath I relabel).At 0) (label : M) :
    (family (Cylinder (IndexPath I relabel)) M).family.total.At 0 :=
  ⟨(endpointMap (IndexPath I relabel) false).apply index, fun _ => label⟩

private def pickAtLower (index : (IndexPath I relabel).At 0) (choice : ArgumentSection (clockArrow I relabel))
    (label : M) : (family (Cylinder (IndexPath I relabel)) (L × M)).family.total.At 0 :=
  (clockLabels I relabel).forward.apply
    (choice.choose.apply ((requestLabels I relabel).backward.apply (lowerRequest I relabel index label)))

/-- Read a section of the relabelling directly from any natural clock
    choice at one actual native index path's lower endpoint. -/
def readLabelSection (index : (IndexPath I relabel).At 0) (choice : ArgumentSection (clockArrow I relabel)) :
    M → L :=
  fun label => ((pickAtLower I relabel index choice label).2 Fin.elim0).1

theorem readLabelSection_reads (index : (IndexPath I relabel).At 0) (choice : ArgumentSection (clockArrow I relabel))
    (label : M) : relabel (readLabelSection I relabel index choice label) = label := by
  let target := lowerRequest I relabel index label
  let request := (requestLabels I relabel).backward.apply target
  let chosen := choice.choose.apply request
  let picked := pickAtLower I relabel index choice label
  have read : (evaluateTable relabel).value.apply picked = target :=
    (congrArg (fun map => map.apply chosen) (clockMatching_square I relabel)).trans
      ((congrArg (requestLabels I relabel).forward.apply (congrArg (fun map => map.apply request) choice.reads)).trans
        ((requestLabels I relabel).forward_backward target))
  have base : picked.1 = target.1 := congrArg Sigma.fst read
  have vertex := congrArg (fun point : (family (Cylinder (IndexPath I relabel)) M).family.total.At 0 =>
    point.2 Fin.elim0) read
  change (if clockTruth picked.1.2 Fin.elim0 then (picked.2 Fin.elim0).2 else relabel (picked.2 Fin.elim0).1) = label at vertex
  rw [base] at vertex
  exact vertex

/-- At any available index vertex, ordinary native clock matching admits
    a section precisely when every target label has a chosen preimage. -/
theorem clockChoice_iff_split (index : (IndexPath I relabel).At 0) :
    Nonempty (ArgumentSection (clockArrow I relabel)) ↔ ∃ inverse : M → L, ∀ label, relabel (inverse label) = label := by
  constructor
  · rintro ⟨choice⟩
    exact ⟨readLabelSection I relabel index choice, readLabelSection_reads I relabel index choice⟩
  · rintro ⟨inverse, reads⟩
    exact ⟨ArgumentSection.ofUniform (clockUniform I relabel inverse reads Cofibrations.original)⟩

/-- A missing label rules out even a selected matching section at the
    actual native lower clock, provided an index vertex is available. -/
theorem missingLabel_noChoice (index : (IndexPath I relabel).At 0) (missing : M)
    (absent : ∀ label, relabel label ≠ missing) : ¬ Nonempty (ArgumentSection (clockArrow I relabel)) := by
  rintro ⟨choice⟩
  exact absent _ (readLabelSection_reads I relabel index choice missing)

end NativeClock

section UnequalFibres

def threeToTwo (label : Fin 3) : Bool := decide (label.val = 2)

def threeToTwoSection (label : Bool) : Fin 3 := if label then 2 else 0

theorem threeToTwoSection_reads (label : Bool) : threeToTwo (threeToTwoSection label) = label := by
  cases label <;> decide

theorem unequalFibres :
    threeToTwo 0 = false ∧ threeToTwo 1 = false ∧ (0 : Fin 3) ≠ 1 ∧
      ∀ label, threeToTwo label = true ↔ label = 2 := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  intro label
  simp [threeToTwo, Fin.ext_iff]

variable {B : SignatureIdentityCompiler.Context.{0}} (I : Fibrant.{1,0} B)

/-- The native three-to-two label relabelling has actual clock fills even
    though the two target fibres have different cardinalities. -/
def unequalFibreClock (cof : Cofibrations) :
    UniformFillers (over := DependentProduct.matchingArgument (clockArrow I threeToTwo)) cof :=
  clockUniform I threeToTwo threeToTwoSection threeToTwoSection_reads cof

end UnequalFibres

end
end NatCubical.Glue.Sections.SignatureNativeRelabelClock
