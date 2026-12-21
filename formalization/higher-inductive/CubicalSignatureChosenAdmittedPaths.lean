import CubicalSignatureOperationalPullbacks
import CubicalSignatureGuardedSaturatedEquivalences
import CubicalSignatureRankedOperationalTotality

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ChosenAdmittedPaths

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open BrownMappingPaths (pathDiagram endpointDiagram)
open OperationalPathModels (Program OutputComplete Laws Derives records)
open GuardedSaturatedEquivalences (AdmittedPathConnected rowTuple)
open GuardedSaturatedEquivalences.GeneralizedCubes (component component_eq_iff Path Zigzag)

universe m

section Connection

variable {J : SortCategory.{m,m}} {X B : Diagram.{m,m,m} J} (projection : DiagramMap X B)

/-- Compatible pairs have a chosen path natural in both signed
    substitutions and the structural projections of the diagram.
    Other paths with the same ends can retain independent data. -/
structure Connection where
  line : DiagramMap (DiagramPullback.diagram projection projection) (pathDiagram X)
  lower : composeMap line (endpointDiagram X false) = DiagramPullback.left projection projection
  upper : composeMap line (endpointDiagram X true) = DiagramPullback.right projection projection
  endpoints_agree : ∀ {sort d} (value : (X.carrier sort).At (d+1)),
    (projection.component sort).apply ((X.carrier sort).restrict value (CubeSub.close false)) =
      (projection.component sort).apply ((X.carrier sort).restrict value (CubeSub.close true))

namespace Connection

variable (connection : Connection projection)

include connection in
theorem projection_of_component {sort d} {first next : (X.carrier sort).At d}
    (same : component first = component next) :
    (projection.component sort).apply first = (projection.component sort).apply next := by
  obtain ⟨trace⟩ := component_eq_iff.mp same
  have atLine {start finish : (X.carrier sort).At d} (edge : Path start finish) :
      (projection.component sort).apply start = (projection.component sort).apply finish :=
    (congrArg (projection.component sort).apply edge.lower).symm.trans
      ((connection.endpoints_agree edge.line).trans (congrArg (projection.component sort).apply edge.upper))
  clear same
  induction trace with
  | refl _ => rfl
  | forward edge => exact atLine edge
  | backward edge => exact (atLine edge).symm
  | thenPath _ _ first next => exact first.trans next

end Connection

end Connection

section Rows

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)
  {X B : Diagram.{m,m,m} J} (projection : DiagramMap X B) (connection : Connection projection)

set_option hygiene false in
local notation "P" => sig.profile C

include connection in
/-- Pair the actual recursive guard and body derivations, then
    transport them through the same natural path selection. The
    computed endpoint rows are literally the supplied witnesses. -/
theorem row_path {op : sig.Operation} (first next : (records written program X).Row op)
    (compatible : ∀ slot, (projection.component _).apply (next.input slot) =
      (projection.component _).apply (first.input slot)) :
    ∃ line : (records written program (pathDiagram X)).Row op,
      (OperationalPathModels.rowMap written program (endpointDiagram X false)).row line = first ∧
      (OperationalPathModels.rowMap written program (endpointDiagram X true)).row line = next := by
  let paired : ((P).scopeOf op).Env (DiagramPullback.diagram projection projection) :=
    fun slot => ⟨(first.input slot,next.input slot),compatible slot⟩
  have legal := OperationalPullbacks.pair_admitted written program projection projection op paired first.admitted next.admitted
  obtain ⟨compatibleOutputs,run⟩ :=
    OperationalPullbacks.pair_evaluation written program projection projection paired
      (program.body op) first.output next.output first.calculated next.calculated
  let pairedRow : (records written program (DiagramPullback.diagram projection projection)).Row op :=
    ⟨paired,⟨(first.output,next.output),compatibleOutputs⟩,legal,run⟩
  let pathRow := (OperationalPathModels.rowMap written program connection.line).row pairedRow
  refine ⟨pathRow,?_,?_⟩
  · apply OperationalPathModels.Row.ext written program
    · funext slot
      exact congrArg (fun map => (map.component _).apply (paired slot)) connection.lower
    · exact congrArg (fun map => (map.component _).apply pairedRow.output) connection.lower
  · apply OperationalPathModels.Row.ext written program
    · funext slot
      exact congrArg (fun map => (map.component _).apply (paired slot)) connection.upper
    · exact congrArg (fun map => (map.component _).apply pairedRow.output) connection.upper

end Rows

section Models

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

variable (program : Program header.signature C) (laws : Laws (Written) program)
  {X B : Diagram.{m,m,m} J} (projection : DiagramMap X B) (connection : Connection projection)
  (total : OutputComplete (Written) program X) (pathTotal : OutputComplete (Written) program (pathDiagram X))

include connection in
/-- A natural selection on compatible pairs guarantees admitted
    path connectivity in the actual full operational model. This
    asks for a selected admitted path, even if some other paths
    with those endpoints fail the original guards. -/
theorem admittedPathConnected :
    AdmittedPathConnected covers (OperationalPathModels.checkedPaths covers program laws X total pathTotal) := by
  intro op first next equality
  obtain ⟨line,left,right⟩ := row_path (Written) program projection connection first next
    (fun slot => (connection.projection_of_component projection (congrFun equality slot)).symm)
  exact ⟨line,fun slot => congrArg (fun record => (records (Written) program X).input record slot) left,
    fun slot => congrArg (fun record => (records (Written) program X).input record slot) right⟩

end Models

namespace ProbeBlending

open StructuralPathModels.ProbeTables (space point forget)
open VertexLabelKernel (Vertex evaluate pre_congruent)

variable {k : Nat} {Label : Type m} (anchor : Vertex k)

private def readSide {d : Nat} (probe : CubeSub (d+1) k) : Bool :=
  evaluate anchor (probe 0)

/-- Each original probe reads the corresponding endpoint's label,
    selecting it by evaluating the path coordinate at a shared probe
    vertex. Interior probes are not forced by the endpoint maps. -/
def blend {d : Nat} (first next : (space k Label).At d) : (space k Label).At (d+1) :=
  Quot.lift (fun probe => if readSide anchor probe
    then next (Quot.mk _ (exteriorMap probe)) else first (Quot.mk _ (exteriorMap probe)))
    (fun a b same => by
      have sides : readSide anchor a = readSide anchor b := congrFun (pre_congruent same anchor) 0
      have exteriors : (Quot.mk _ (exteriorMap a) : (representable d).At k) = Quot.mk _ (exteriorMap b) :=
        Quot.sound (same.before CubeSub.weaken)
      rw [sides,exteriors])

theorem blend_end {d : Nat} (first next : (space k Label).At d) (side : Bool) :
    (space k Label).restrict (blend anchor first next) (CubeSub.close side) = if side then next else first := by
  funext point
  induction point using Quot.ind with
  | mk probe =>
    have sideRead : readSide anchor ((CubeSub.close side).thenDo probe) = side := by cases side <;> rfl
    change (if readSide anchor ((CubeSub.close side).thenDo probe)
      then next (Quot.mk _ (exteriorMap ((CubeSub.close side).thenDo probe)))
      else first (Quot.mk _ (exteriorMap ((CubeSub.close side).thenDo probe)))) = _
    rw [sideRead,exteriorMap_close]
    cases side <;> rfl

theorem blend_natural {d e : Nat} (first next : (space k Label).At d) (change : CubeSub d e) :
    (space k Label).restrict (blend anchor first next) change.lift =
      blend anchor ((space k Label).restrict first change) ((space k Label).restrict next change) := by
  funext point
  induction point using Quot.ind with
  | mk probe =>
    change (if readSide anchor (change.lift.thenDo probe)
      then next (Quot.mk _ (exteriorMap (change.lift.thenDo probe)))
      else first (Quot.mk _ (exteriorMap (change.lift.thenDo probe)))) =
      (if readSide anchor probe
        then next (Quot.mk _ (change.thenDo (exteriorMap probe)))
        else first (Quot.mk _ (change.thenDo (exteriorMap probe))))
    have sideRead : readSide anchor (change.lift.thenDo probe) = readSide anchor probe := rfl
    rw [sideRead,exteriorMap_lift]

theorem blend_labels {Labels : Type m} {d : Nat} (first next : (space k Label).At d) (label : Label → Labels) :
    (fun probe => label (blend anchor first next probe)) =
      blend anchor (fun probe => label (first probe)) (fun probe => label (next probe)) := by
  funext point
  induction point using Quot.ind with
  | mk probe =>
    change label (if readSide anchor probe then next _ else first _) =
      (if readSide anchor probe then label (next _) else label (first _))
    cases readSide anchor probe <;> rfl

section Constant

variable (J : SortCategory.{m,m})

def constantCarrier (A : Presheaf.{m}) : Diagram.{m,m,m} J where
  carrier _ := A
  arrow _ := Map.identityMap A
  identity _ := rfl
  compose _ _ _ := rfl

def constantProjection (k : Nat) (Label : Type m) :
    DiagramMap (constantCarrier J (space k Label)) (constantCarrier J (point.{m})) :=
  ⟨fun _ => forget k Label,fun _ _ => rfl⟩

def constantConnection (k : Nat) (Label : Type m) (anchor : Vertex k) :
    Connection (constantProjection J k Label) where
  line := ⟨fun _ => ⟨fun cube => blend anchor cube.val.1 cube.val.2,
    fun cube change => blend_natural anchor cube.val.1 cube.val.2 change⟩,fun _ _ => rfl⟩
  lower := DiagramMap.ext_components fun _ _ cube => blend_end anchor cube.val.1 cube.val.2 false
  upper := DiagramMap.ext_components fun _ _ cube => blend_end anchor cube.val.1 cube.val.2 true
  endpoints_agree _ := rfl

end Constant


section Pointwise

open CoherentTableSeedComparison (Table TableMap)

def labelledSpace (k : Nat) (model : CoherentTableSeedComparison.Table.{m}) : Presheaf.{m} where
  At d := model.Component × (space k model.Label).At d
  restrict value change := (value.1,(space k model.Label).restrict value.2 change)
  identity value := Prod.ext rfl ((space k model.Label).identity value.2)
  compose value first next := Prod.ext rfl ((space k model.Label).compose value.2 first next)
  congruent value _ _ same := Prod.ext rfl ((space k model.Label).congruent value.2 same)

def physicalMap (k : Nat) {A B : CoherentTableSeedComparison.Table.{m}} (map : TableMap A B) :
    Map (labelledSpace k A) (labelledSpace k B) :=
  ⟨fun value => (map.component value.1,fun probe => map.label value.1 (value.2 probe)),fun _ _ => rfl⟩

def discreteCore (Components : Type m) : Presheaf.{m} where
  At _ := Components
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl

/-- Structural projections of the diagram act on the stored
    components and relabel each incoming probe pointwise. -/
structure PointwiseDiagram (J : SortCategory.{m,m}) where
  table : J.Obj → CoherentTableSeedComparison.Table.{m}
  arrow : ∀ {a b}, J.Hom a b → TableMap (table a) (table b)
  identity : ∀ sort, arrow (J.id sort) = TableMap.identity (table sort)
  compose : ∀ {a b c} (first : J.Hom a b) (next : J.Hom b c),
    TableMap.comp (arrow first) (arrow next) = arrow (J.thenDo first next)

namespace PointwiseDiagram

variable {J : SortCategory.{m,m}} (diagram : PointwiseDiagram J) (k : Nat)

def carrier : Diagram.{m,m,m} J where
  carrier sort := labelledSpace k (diagram.table sort)
  arrow move := physicalMap k (diagram.arrow move)
  identity {sort _degree} point :=
    congrArg (fun map : TableMap (diagram.table sort) (diagram.table sort) => (physicalMap k map).apply point)
      (diagram.identity sort)
  compose first next point :=
    congrArg (fun map => (physicalMap k map).apply point) (diagram.compose first next)

def core : Diagram.{m,m,m} J where
  carrier sort := discreteCore (diagram.table sort).Component
  arrow move := ⟨(diagram.arrow move).component,fun _ _ => rfl⟩
  identity {sort _degree} value :=
    congrArg (fun map : TableMap (diagram.table sort) (diagram.table sort) => map.component value)
      (diagram.identity sort)
  compose first next value :=
    congrArg (fun map => map.component value) (diagram.compose first next)

def projection : DiagramMap (diagram.carrier k) diagram.core :=
  ⟨fun _ => ⟨Prod.fst,fun _ _ => rfl⟩,fun _ _ => rfl⟩

private def chosenLine (anchor : Vertex k) :
    DiagramMap (DiagramPullback.diagram (diagram.projection k) (diagram.projection k))
      (pathDiagram (diagram.carrier k)) where
  component _ := {
    apply pair := (pair.val.1.1,blend anchor pair.val.1.2 pair.val.2.2)
    natural pair move := Prod.ext rfl (blend_natural anchor pair.val.1.2 pair.val.2.2 move) }
  commutes move pair := by
    refine Prod.ext ?_ ?_
    · rfl
    let map := diagram.arrow move
    have same : pair.val.2.1 = pair.val.1.1 := pair.property
    change (fun probe => map.label pair.val.1.1 (blend anchor pair.val.1.2 pair.val.2.2 probe)) =
      blend anchor (fun probe => map.label pair.val.1.1 (pair.val.1.2 probe))
        (fun probe => map.label pair.val.2.1 (pair.val.2.2 probe))
    exact (blend_labels anchor pair.val.1.2 pair.val.2.2 (map.label pair.val.1.1)).trans
      (congrArg (fun component => blend anchor (fun probe => map.label pair.val.1.1 (pair.val.1.2 probe))
        (fun probe => map.label component (pair.val.2.2 probe))) same.symm)

/-- Probe-table diagrams admit the selected path in every degree,
    with a common probe vertex used across all structural arrows.
    This does not identify the other possible interior labels. -/
def connection (anchor : Vertex k) : Connection (diagram.projection k) where
  line := chosenLine diagram k anchor
  lower := DiagramMap.ext_components fun _ _ pair =>
    Prod.ext rfl (blend_end anchor pair.val.1.2 pair.val.2.2 false)
  upper := DiagramMap.ext_components fun _ _ pair =>
    Prod.ext pair.property.symm (blend_end anchor pair.val.1.2 pair.val.2.2 true)
  endpoints_agree _ := rfl

end PointwiseDiagram

end Pointwise

end ProbeBlending

/-- Instantiate the selected row-path theorem on the checked
    mixed-rank program whose output calls a guarded constructor. -/
theorem actual_ranked_rows_connected :
    AdmittedPathConnected _ RankedOperationalTotality.ActualGuardedBody.codePaths := by
  unfold RankedOperationalTotality.ActualGuardedBody.codePaths
  exact admittedPathConnected _ _ _
    (ProbeBlending.constantProjection _ 1 Bool)
    (ProbeBlending.constantConnection _ 1 Bool (fun _ => false)) _ _

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ChosenAdmittedPaths
