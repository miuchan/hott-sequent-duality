import CubicalSignatureReassociatedAppendRoutes

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open ProfileCompiler (Table)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteAppendTower (Stage Step Chain)

universe m

namespace SharedBatchRoutes

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
  {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq solver

variable {original : StageType} (batch first : Step original) (next : Step first.next)

set_option hygiene false in
local notation "Replay" => ReassociatedAppendRoutes.replayed first next
set_option hygiene false in
local notation "Route" => ReassociatedAppendRoutes.route first next
set_option hygiene false in
local notation "Batch" => batch.next

def exchangeFresh {A B D : Type m} : A ⊕ (B ⊕ D) → A ⊕ (D ⊕ B)
  | .inl old => .inl old
  | .inr (.inl first) => .inr (.inr first)
  | .inr (.inr second) => .inr (.inl second)

theorem exchangeFresh_twice {A B D : Type m} (root : A ⊕ (B ⊕ D)) :
    exchangeFresh (exchangeFresh root) = root := by
  rcases root with old | first | second <;> rfl

/-- Reassociating constructor names preserves the written law-address
    types. Comparing a sequential source with a binary batch also
    requires transport along these separate law-address sums. -/
theorem replay_index_addresses (i : J.Obj) (d : Nat) :
    (Replay).body.IndexLaw i d =
      ((original.body.IndexLaw i d ⊕ first.addition.IndexLaw i d) ⊕ next.addition.IndexLaw i d) :=
  rfl

theorem replay_cell_addresses :
    (Replay).body.Identity = ((original.body.Identity ⊕ first.addition.Identity) ⊕ next.addition.Identity) :=
  rfl

def batchIndexName {i d} (name : (Replay).body.IndexLaw i d) :
    original.body.IndexLaw i d ⊕ (first.addition.IndexLaw i d ⊕ next.addition.IndexLaw i d) :=
  OperationReindex.DisjointAppend.toRight name

def batchCellName (name : (Replay).body.Identity) :
    original.body.Identity ⊕ (first.addition.Identity ⊕ next.addition.Identity) :=
  OperationReindex.DisjointAppend.toRight name

theorem batchIndexName_inverse {i d} (name : (Replay).body.IndexLaw i d) :
    (OperationReindex.DisjointAppend.toLeft (batchIndexName first next name) :
      (Replay).body.IndexLaw i d) = name :=
  OperationReindex.DisjointAppend.left_right name

theorem batchCellName_inverse (name : (Replay).body.Identity) :
    (OperationReindex.DisjointAppend.toLeft (batchCellName first next name) : (Replay).body.Identity) = name :=
  OperationReindex.DisjointAppend.left_right name

section CheckedSwap

variable {A B D AL BL DL : Type m}
  {a : Table SortLabel VarLabel Token A AL} {b : Table SortLabel VarLabel Token B BL}
  {d : Table SortLabel VarLabel Token D DL}
  (checkedA : Table.Checked sorts a) (checkedB : Table.Checked sorts b) (checkedD : Table.Checked sorts d)

set_option hygiene false in
local notation "One" => (Table.appendChecked a (Table.append b d) sorts checkedA
  (Table.appendChecked b d sorts checkedB checkedD)).signature
set_option hygiene false in
local notation "Other" => (Table.appendChecked a (Table.append d b) sorts checkedA
  (Table.appendChecked d b sorts checkedD checkedB)).signature

/-- With the same actual checked declaration blocks, swapping only the
    two new summands retains every complete typed head. -/
theorem checked_swap : OperationReindex.indexed (One) exchangeFresh = (Other) := by
  apply congrArg (Signature.mk (A ⊕ (D ⊕ B)))
  funext name
  rcases name with old | second | first <;> rfl

def inverse_swap : OperationReindex.Inverse (One) exchangeFresh where
  label := exchangeFresh
  left := exchangeFresh_twice
  right := exchangeFresh_twice

end CheckedSwap

/-- The route's actual right-bracketed checked header may be read in
    the actual common batch by a bijection of complete root declarations.
    The original-root summand is fixed pointwise. -/
structure Namespaces where
  lookup : (Replay).signature.Constructor → (Batch).signature.Constructor
  inverse : OperationReindex.Inverse (Batch).signature lookup
  declarations : (fun name => (Batch).signature.declare (lookup name)) = (Replay).signature.declare
  fixes_original : ∀ root : original.Root, lookup (Sum.inl root) = Sum.inl root

namespace Namespaces

variable {batch first next} (names : Namespaces batch first next)

abbrev indexed := OperationReindex.indexed (Batch).signature names.lookup

theorem signature_eq : names.indexed = (Replay).signature :=
  congrArg (Signature.mk ((Replay).signature.Constructor)) names.declarations

noncomputable def presentation : Presentation names.indexed :=
  names.signature_eq.symm ▸ (Replay).written

private theorem typed_retag {left right : Signature J} (same : left = right)
    (p : Presentation left) (proof : ConsequentLaws.Typed (C := C) p) :
    ConsequentLaws.Typed (C := C) (same ▸ p : Presentation right) := by
  cases same
  exact proof

theorem typed : ConsequentLaws.Typed (C := C) names.presentation :=
  typed_retag names.signature_eq.symm (Replay).written (Replay).compiled.result.certificate.typed

private abbrev Rows (sig : Signature J) (Y : Diagram.{m,m,m} J) :=
  DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y

private def castRows {left right : Signature J} (same : left = right) {Y : Diagram.{m,m,m} J}
    (rows : Rows (C := C) left Y) : Rows (C := C) right Y :=
  same ▸ rows

private theorem castRows_cancel {left right : Signature J} (same : left = right) {Y : Diagram.{m,m,m} J}
    (rows : Rows (C := C) left Y) : castRows same.symm (castRows same rows) = rows := by
  cases same
  rfl

private def castMap {left right : Signature J} (same : left = right) {X Y : Diagram.{m,m,m} J}
    {one : Rows (C := C) left X} {two : Rows (C := C) left Y} {map : DiagramMap X Y}
    (strict : DemandInterpretation.Map one two map) :
    DemandInterpretation.Map (castRows same one) (castRows same two) map := by
  cases same
  exact strict

private theorem records_cast {L M : Type m} {source target : L → Declaration J} (same : source = target)
    (pick : M → L) {Y : Diagram.{m,m,m} J}
    (rows : Rows (C := C) (Signature.mk L source) Y) :
    OperationReindex.records (Signature.mk L target) pick
      (castRows (congrArg (Signature.mk L) same) rows) =
    castRows (congrArg (fun declare => Signature.mk M (declare ∘ pick)) same)
      (OperationReindex.records (Signature.mk L source) pick rows) := by
  cases same
  rfl

private theorem records_at_eq (base : Signature J) {M : Type m} {pick chosen : M → base.Constructor}
    (same : pick = chosen) {read : Signature J}
    (castSig : OperationReindex.indexed base pick = read) {Y : Diagram.{m,m,m} J}
    (rows : Rows (C := C) base Y) :
    castRows castSig (OperationReindex.records base pick rows) =
      castRows ((congrArg (OperationReindex.indexed base) same).symm.trans castSig)
        (OperationReindex.records base chosen rows) := by
  cases same
  rfl

variable {Y Z : Diagram.{m,m,m} J}

noncomputable def read (rows : (Batch).Rows Y) : (Replay).Rows Y :=
  castRows names.signature_eq (OperationReindex.records (Batch).signature names.lookup rows)

noncomputable def write (rows : (Replay).Rows Y) : (Batch).Rows Y :=
  OperationReindex.restore (Batch).signature names.lookup names.inverse (castRows names.signature_eq.symm rows)

theorem write_read (rows : (Batch).Rows Y) : names.write (names.read rows) = rows := by
  unfold read write
  rw [castRows_cancel]
  exact OperationReindex.restore_records (Batch).signature names.lookup names.inverse rows

theorem read_write (rows : (Replay).Rows Y) : names.read (names.write rows) = rows := by
  unfold read write
  rw [OperationReindex.records_restore]
  exact castRows_cancel names.signature_eq.symm rows

noncomputable def readMap {one : (Batch).Rows Y} {two : (Batch).Rows Z} {map : DiagramMap Y Z}
    (strict : DemandInterpretation.Map one two map) :
    DemandInterpretation.Map (names.read one) (names.read two) map :=
  castMap names.signature_eq (OperationReindex.rowMap (Batch).signature names.lookup one strict)

noncomputable def writeMap {one : (Replay).Rows Y} {two : (Replay).Rows Z} {map : DiagramMap Y Z}
    (strict : DemandInterpretation.Map one two map) :
    DemandInterpretation.Map (names.write one) (names.write two) map := by
  let claimed := castMap names.signature_eq.symm strict
  have originalOne := OperationReindex.records_restore (Batch).signature names.lookup names.inverse
    (castRows names.signature_eq.symm one)
  have originalTwo := OperationReindex.records_restore (Batch).signature names.lookup names.inverse
    (castRows names.signature_eq.symm two)
  have actual : DemandInterpretation.Map (OperationReindex.records (Batch).signature names.lookup (names.write one))
      (OperationReindex.records (Batch).signature names.lookup (names.write two)) map :=
    Eq.mpr ((congrArg (fun source => DemandInterpretation.Map source
        (OperationReindex.records (Batch).signature names.lookup (names.write two)) map) originalOne).trans
      (congrArg (fun target => DemandInterpretation.Map (castRows names.signature_eq.symm one) target map) originalTwo)) claimed
  exact OperationReindex.reflectRowMap (Batch).signature names.lookup names.inverse actual

/-- Fixing the old root on each operation implies literal equality of
    inherited row data, including each input and its output. -/
theorem read_original (rows : (Batch).Rows Y) :
    (Route).reduct (ReassociatedModels.leftRows original.table first.table next.table
      original.compiled.headers first.headers next.headers (names.read rows)) = batch.reduct rows := by
  let inReplay : original.Root → (Replay).signature.Constructor := Sum.inl
  let inBatch : original.Root → (Batch).signature.Constructor := Sum.inl
  have oldLookup : names.lookup ∘ inReplay = inBatch := funext names.fixes_original
  have signatureAtOld : OperationReindex.indexed (Batch).signature (names.lookup ∘ inReplay) = original.signature :=
    congrArg (fun declare => Signature.mk original.Root (declare ∘ inReplay)) names.declarations
  have casted : OperationReindex.records (Replay).signature inReplay (names.read rows) =
      castRows signatureAtOld (OperationReindex.records (Batch).signature (names.lookup ∘ inReplay) rows) :=
    records_cast names.declarations inReplay (OperationReindex.records (Batch).signature names.lookup rows)
  exact casted.trans (records_at_eq (Batch).signature oldLookup signatureAtOld rows)

end Namespaces

/-- Exact normalized dependent domains and law observations of the
    route agree with those of the independently checked common batch. -/
structure Alignment where
  names : Namespaces batch first next
  observes : OperationReindex.Alignment (Batch).signature names.lookup names.presentation (Batch).written

namespace Alignment

variable {batch first next} (aligned : Alignment batch first next)

private theorem model_cast {before after : Signature J} (same : before = after)
    (written : Presentation before) {Y : Diagram.{m,m,m} J}
    (rows : Namespaces.Rows (C := C) before Y) :
    (FullTarget rows (written.domains.templates C) ∧ written.RowsCompute rows) ↔
      (FullTarget (Namespaces.castRows same rows) (((same ▸ written : Presentation after).domains).templates C) ∧
        (same ▸ written : Presentation after).RowsCompute (Namespaces.castRows same rows)) := by
  cases same
  exact Iff.rfl

private theorem retag_presentation_cancel {left right : Signature J} (same : left = right)
    (written : Presentation right) :
    (same ▸ (same.symm ▸ written : Presentation left) : Presentation right) = written := by
  cases same
  rfl

set_option hygiene false in
local notation "MoveRight" => ReassociatedModels.rightRows original.table first.table next.table
  original.compiled.headers first.headers next.headers
set_option hygiene false in
local notation "MoveLeft" => ReassociatedModels.leftRows original.table first.table next.table
  original.compiled.headers first.headers next.headers
set_option hygiene false in
local notation "RightMap" => ReassociatedModels.rightMap original.table first.table next.table
  original.compiled.headers first.headers next.headers
set_option hygiene false in
local notation "LeftMap" => ReassociatedModels.leftMap original.table first.table next.table
  original.compiled.headers first.headers next.headers

variable {Y Z : Diagram.{m,m,m} J}

noncomputable def readRoute (rows : (Batch).Rows Y) : next.next.Rows Y := MoveLeft (aligned.names.read rows)

noncomputable def writeRoute (rows : next.next.Rows Y) : (Batch).Rows Y := aligned.names.write (MoveRight rows)

theorem read_write (rows : next.next.Rows Y) : aligned.readRoute (aligned.writeRoute rows) = rows :=
  (congrArg MoveLeft (aligned.names.read_write (MoveRight rows))).trans
    (ReassociatedModels.left_right_rows original.table first.table next.table
      original.compiled.headers first.headers next.headers rows)

theorem write_read (rows : (Batch).Rows Y) : aligned.writeRoute (aligned.readRoute rows) = rows :=
  (congrArg aligned.names.write (ReassociatedModels.right_left_rows original.table first.table next.table
      original.compiled.headers first.headers next.headers (aligned.names.read rows))).trans (aligned.names.write_read rows)

noncomputable def readMap {one : (Batch).Rows Y} {two : (Batch).Rows Z} {map : DiagramMap Y Z}
    (strict : DemandInterpretation.Map one two map) :
    DemandInterpretation.Map (aligned.readRoute one) (aligned.readRoute two) map :=
  LeftMap (aligned.names.readMap strict)

noncomputable def writeMap {one : next.next.Rows Y} {two : next.next.Rows Z} {map : DiagramMap Y Z}
    (strict : DemandInterpretation.Map one two map) :
    DemandInterpretation.Map (aligned.writeRoute one) (aligned.writeRoute two) map :=
  aligned.names.writeMap (RightMap strict)

theorem read_original (rows : (Batch).Rows Y) :
    (Route).reduct (aligned.readRoute rows) = batch.reduct rows :=
  aligned.names.read_original rows

theorem write_original (rows : next.next.Rows Y) :
    batch.reduct (aligned.writeRoute rows) = (Route).reduct rows :=
  (aligned.read_original (aligned.writeRoute rows)).symm.trans
    (congrArg (Route).reduct (aligned.read_write rows))

theorem full_read (rows : (Batch).Rows Y) (full : (Batch).Full rows) : next.next.Full (aligned.readRoute rows) := by
  let indexedRows := OperationReindex.records (Batch).signature aligned.names.lookup rows
  have viewed := (aligned.observes.full_models_iff (Batch).signature aligned.names.lookup rows
    (aligned.names.inverse.onto (Batch).signature aligned.names.lookup)).mpr full
  have typedRight : (Replay).Full (aligned.names.read rows) := by
    have moved := (model_cast aligned.names.signature_eq aligned.names.presentation indexedRows).mp viewed
    have same : (aligned.names.signature_eq ▸ aligned.names.presentation : Presentation (Replay).signature) =
        (Replay).written := by
      unfold Namespaces.presentation
      exact retag_presentation_cancel aligned.names.signature_eq (Replay).written
    exact Eq.mp (congrArg (fun presentation : Presentation (Replay).signature =>
      FullTarget (aligned.names.read rows) (presentation.domains.templates C) ∧
        presentation.RowsCompute (aligned.names.read rows)) same) moved
  exact ReassociatedAppendRoutes.full_left first next _ typedRight

theorem full_write (rows : next.next.Rows Y) (full : next.next.Full rows) :
    (Batch).Full (aligned.writeRoute rows) := by
  let rhs := MoveRight rows
  have typedRight := ReassociatedAppendRoutes.full_right first next _ full
  have typedIndexed := (model_cast aligned.names.signature_eq.symm (Replay).written rhs).mp typedRight
  let viewed := aligned.writeRoute rows
  have chosen := OperationReindex.records_restore (Batch).signature aligned.names.lookup aligned.names.inverse
    (Namespaces.castRows aligned.names.signature_eq.symm rhs)
  exact (aligned.observes.full_models_iff (Batch).signature aligned.names.lookup viewed
    (aligned.names.inverse.onto (Batch).signature aligned.names.lookup)).mp (chosen.symm ▸ typedIndexed)

end Alignment

section RelativeComparison

variable {batch first next} (aligned : Alignment batch first next)
  {X : Diagram.{m,m,m} J} (seed : original.Rows X)

set_option hygiene false in
local notation "Successive" => (Route).successive seed
set_option hygiene false in
local notation "SuccessiveUnit" => (Route).successiveUnit seed
set_option hygiene false in
local notation "BatchRows" => AcceptedModel.rows batch.accepted seed
set_option hygiene false in
local notation "BatchUnit" => AcceptedModel.unit batch.accepted seed
set_option hygiene false in
local notation "BatchFree" => AcceptedModel.Free batch.accepted seed
set_option hygiene false in
local notation "BatchCarries" => AcceptedModel.unitRows batch.accepted seed
set_option hygiene false in
local notation "SuccessiveCarries" => (Route).successiveUnitRows seed

private def identity {Y : Diagram.{m,m,m} J} : DiagramMap Y Y where
  component sort := Map.identityMap (Y.carrier sort)
  commutes _ _ := rfl

private def identityRows {sig : Signature J} {Y : Diagram.{m,m,m} J}
    (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y) :
    DemandInterpretation.Map rows rows identity where
  row row := row
  input _ _ := rfl
  output _ := rfl

private theorem successive_full : next.next.Full (Successive).rows :=
  (Route).successive_full seed (fun impossible => by cases impossible)

private theorem batch_full : (Batch).Full BatchRows :=
  ⟨AcceptedModel.full batch.accepted seed, AcceptedModel.computes batch.accepted seed⟩

/-- The common target is the model of the actual accepted batch.
    Comparisons from the two namespaces use its exact row addresses. -/
structure Comparison where
  forward : DiagramMap (Successive).carrier BatchFree
  backward : DiagramMap BatchFree (Successive).carrier
  forwardRows : DemandInterpretation.Map (aligned.writeRoute (Successive).rows) BatchRows forward
  backwardRows : DemandInterpretation.Map BatchRows (aligned.writeRoute (Successive).rows) backward
  forwardUnit : composeMap SuccessiveUnit forward = BatchUnit
  backwardUnit : composeMap BatchUnit backward = SuccessiveUnit
  leftInverse : composeMap forward backward = identity
  rightInverse : composeMap backward forward = identity

theorem comparison : Nonempty (Comparison aligned seed) := by
  have oldBatch : DemandInterpretation.Map seed ((Route).reduct (aligned.readRoute BatchRows)) BatchUnit :=
    (aligned.read_original BatchRows).symm ▸ BatchCarries
  have oldSuccessive : DemandInterpretation.Map seed (batch.reduct (aligned.writeRoute (Successive).rows)) SuccessiveUnit :=
    (aligned.write_original (Successive).rows).symm ▸ SuccessiveCarries
  obtain ⟨go, ⟨goLeft⟩, goUnit, _⟩ := (Route).successive_initial seed (aligned.readRoute BatchRows)
    (aligned.full_read BatchRows (batch_full (batch := batch) seed)) BatchUnit oldBatch
  have out : DemandInterpretation.Map (aligned.writeRoute (Successive).rows) BatchRows go :=
    Eq.mp (congrArg (fun target => DemandInterpretation.Map (aligned.writeRoute (Successive).rows) target go)
      (aligned.write_read BatchRows)) (aligned.writeMap goLeft)
  have fullTarget := aligned.full_write (Successive).rows (successive_full (first := first) (next := next) seed)
  obtain ⟨back, ⟨backRows⟩, backUnit, _⟩ :=
    Relative.initial (whole := batch.accepted.scope) (guards := batch.accepted.guards)
      (aligned.writeRoute (Successive).rows) fullTarget.1 fullTarget.2 SuccessiveUnit oldSuccessive
  refine ⟨⟨go, back, out, backRows, goUnit, backUnit, ?_, ?_⟩⟩
  · obtain ⟨_, _, _, unique⟩ := (Route).successive_initial seed (Successive).rows
      (successive_full (first := first) (next := next) seed) SuccessiveUnit SuccessiveCarries
    have agrees : composeMap SuccessiveUnit (composeMap go back) = SuccessiveUnit :=
      (congrArg (fun factor => composeMap factor back) goUnit).trans backUnit
    have strict : DemandInterpretation.Map (Successive).rows (Successive).rows (composeMap go back) :=
      Eq.mp (congrArg (fun target => DemandInterpretation.Map (Successive).rows target (composeMap go back))
        (aligned.read_write (Successive).rows)) (composeRows goLeft (aligned.readMap backRows))
    exact (unique _ strict agrees).trans (unique _ (identityRows (Successive).rows) rfl).symm
  · have complete := batch_full (batch := batch) seed
    obtain ⟨_, _, _, unique⟩ := Relative.initial (whole := batch.accepted.scope) (guards := batch.accepted.guards)
      BatchRows complete.1 complete.2 BatchUnit BatchCarries
    have agrees : composeMap BatchUnit (composeMap back go) = BatchUnit :=
      (congrArg (fun factor => composeMap factor go) backUnit).trans goUnit
    exact (unique _ (composeRows backRows out) agrees).trans (unique _ (identityRows BatchRows) rfl).symm

theorem Comparison.unique_maps (one other : Comparison aligned seed) :
    one.forward = other.forward ∧ one.backward = other.backward := by
  have oldBatch : DemandInterpretation.Map seed ((Route).reduct (aligned.readRoute BatchRows)) BatchUnit :=
    (aligned.read_original BatchRows).symm ▸ BatchCarries
  have oldSuccessive : DemandInterpretation.Map seed (batch.reduct (aligned.writeRoute (Successive).rows)) SuccessiveUnit :=
    (aligned.write_original (Successive).rows).symm ▸ SuccessiveCarries
  obtain ⟨_, _, _, forward⟩ := (Route).successive_initial seed (aligned.readRoute BatchRows)
    (aligned.full_read BatchRows (batch_full (batch := batch) seed)) BatchUnit oldBatch
  have fullTarget := aligned.full_write (Successive).rows (successive_full (first := first) (next := next) seed)
  obtain ⟨_, _, _, backward⟩ := Relative.initial (whole := batch.accepted.scope) (guards := batch.accepted.guards)
    (aligned.writeRoute (Successive).rows) fullTarget.1 fullTarget.2 SuccessiveUnit oldSuccessive
  have reflect (comparison : Comparison aligned seed) :
      DemandInterpretation.Map (Successive).rows (aligned.readRoute BatchRows) comparison.forward :=
    Eq.mp (congrArg (fun rows => DemandInterpretation.Map rows (aligned.readRoute BatchRows) comparison.forward)
      (aligned.read_write (Successive).rows)) (aligned.readMap comparison.forwardRows)
  exact ⟨(forward _ (reflect one) one.forwardUnit).trans (forward _ (reflect other) other.forwardUnit).symm,
    (backward _ one.backwardRows one.backwardUnit).trans (backward _ other.backwardRows other.backwardUnit).symm⟩

noncomputable def routeTerminal : AcceptedBranchFamilies.Model seed (Route) where
  carrier := (Successive).carrier
  rows := (Successive).rows
  full := successive_full (first := first) (next := next) seed
  unit := SuccessiveUnit
  carries := SuccessiveCarries

noncomputable def batchTerminal : AcceptedBranchFamilies.Model seed (Route) where
  carrier := BatchFree
  rows := aligned.readRoute BatchRows
  full := aligned.full_read BatchRows (batch_full (batch := batch) seed)
  unit := BatchUnit
  carries := (aligned.read_original BatchRows).symm ▸ BatchCarries

/-- The transport to the common batch agrees with the strict legs at
    every actual prefix of this sequential compiler route. -/
theorem Comparison.commutes_at_prefix (one : Comparison aligned seed)
    {atStage : StageType} (prior : Chain original atStage) (tail : Chain atStage next.next)
    (occurs : prior.concat tail = (Route)) :
    composeMap (AcceptedMergeCocones.Path.leg (routeTerminal (first := first) (next := next) seed) prior tail occurs).map
      one.forward = (AcceptedMergeCocones.Path.leg (batchTerminal aligned seed) prior tail occurs).map := by
  let before := AcceptedMergeCocones.Path.leg (routeTerminal (first := first) (next := next) seed) prior tail occurs
  let endView := AcceptedMergeCocones.Path.atCut (batchTerminal aligned seed) prior tail occurs
  have forward : DemandInterpretation.Map (Successive).rows (aligned.readRoute BatchRows) one.forward :=
    Eq.mp (congrArg (fun records => DemandInterpretation.Map records (aligned.readRoute BatchRows) one.forward)
      (aligned.read_write (Successive).rows)) (aligned.readMap one.forwardRows)
  let composed : AcceptedBranchFamilies.Model.Arrow (AcceptedBranchFamilies.complete seed prior) endView tail :=
    ⟨composeMap before.map one.forward, composeRows before.strict (tail.restrictMap forward),
      (congrArg (fun factor => composeMap factor one.forward) before.agrees).trans one.forwardUnit⟩
  exact AcceptedMergeCocones.Path.leg_unique (batchTerminal aligned seed) prior tail occurs composed

end RelativeComparison

section TwoSchedules

variable {batch : Step original} {firstLeft firstRight : Step original}
    {thenRight : Step firstLeft.next} {thenLeft : Step firstRight.next}
    (left : Alignment batch firstLeft thenRight) (right : Alignment batch firstRight thenLeft)
    {X : Diagram.{m,m,m} J} (seed : original.Rows X)

set_option hygiene false in
local notation "LeftRoute" => ReassociatedAppendRoutes.route firstLeft thenRight
set_option hygiene false in
local notation "RightRoute" => ReassociatedAppendRoutes.route firstRight thenLeft
set_option hygiene false in
local notation "LeftModel" => (LeftRoute).successive seed
set_option hygiene false in
local notation "RightModel" => (RightRoute).successive seed

/-- The two actual schedules have strict inverse comparisons to one
    and the same batch model, with the same original seed. -/
structure CommonComparison where
  leftPath : Comparison left seed
  rightPath : Comparison right seed

theorem compare_both : Nonempty (CommonComparison left right seed) := by
  obtain ⟨fromLeft⟩ := comparison left seed
  obtain ⟨fromRight⟩ := comparison right seed
  exact ⟨fromLeft, fromRight⟩

namespace CommonComparison

variable {left right seed} (pair : CommonComparison left right seed)

noncomputable def leftToRight : DiagramMap (LeftModel).carrier (RightModel).carrier :=
  composeMap pair.leftPath.forward pair.rightPath.backward

noncomputable def rightToLeft : DiagramMap (RightModel).carrier (LeftModel).carrier :=
  composeMap pair.rightPath.forward pair.leftPath.backward

noncomputable def leftToRightRows :
    DemandInterpretation.Map (left.writeRoute (LeftModel).rows) (right.writeRoute (RightModel).rows) pair.leftToRight :=
  composeRows pair.leftPath.forwardRows pair.rightPath.backwardRows

noncomputable def rightToLeftRows :
    DemandInterpretation.Map (right.writeRoute (RightModel).rows) (left.writeRoute (LeftModel).rows) pair.rightToLeft :=
  composeRows pair.rightPath.forwardRows pair.leftPath.backwardRows

theorem leftToRight_seed : composeMap ((LeftRoute).successiveUnit seed) pair.leftToRight = (RightRoute).successiveUnit seed :=
  (congrArg (fun map => composeMap map pair.rightPath.backward) pair.leftPath.forwardUnit).trans pair.rightPath.backwardUnit

theorem rightToLeft_seed : composeMap ((RightRoute).successiveUnit seed) pair.rightToLeft = (LeftRoute).successiveUnit seed :=
  (congrArg (fun map => composeMap map pair.leftPath.backward) pair.rightPath.forwardUnit).trans pair.leftPath.backwardUnit

theorem inverse_maps :
    composeMap pair.leftToRight pair.rightToLeft = identity ∧
      composeMap pair.rightToLeft pair.leftToRight = identity :=
  ⟨(congrArg (fun map => composeMap (composeMap pair.leftPath.forward map) pair.leftPath.backward)
      pair.rightPath.rightInverse).trans pair.leftPath.leftInverse,
    (congrArg (fun map => composeMap (composeMap pair.rightPath.forward map) pair.rightPath.backward)
      pair.leftPath.rightInverse).trans pair.rightPath.leftInverse⟩

/-- Changing either strict factorization through the common batch
    gives the same underlying comparison between the two schedules. -/
theorem composite_unique (other : CommonComparison left right seed) :
    pair.leftToRight = other.leftToRight ∧ pair.rightToLeft = other.rightToLeft := by
  obtain ⟨leftForward, leftBackward⟩ := Comparison.unique_maps left seed pair.leftPath other.leftPath
  obtain ⟨rightForward, rightBackward⟩ := Comparison.unique_maps right seed pair.rightPath other.rightPath
  exact ⟨(congrArg (fun map => composeMap map pair.rightPath.backward) leftForward).trans
      (congrArg (composeMap other.leftPath.forward) rightBackward),
    (congrArg (fun map => composeMap map pair.leftPath.backward) rightForward).trans
      (congrArg (composeMap other.rightPath.forward) leftBackward)⟩

end CommonComparison

end TwoSchedules

end SharedBatchRoutes

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
