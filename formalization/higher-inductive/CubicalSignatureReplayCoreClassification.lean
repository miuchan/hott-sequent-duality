import CubicalSignatureReplayCoreInclusions
import CubicalSignatureReplayDependencySynthesis

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ReplayCoreClassification

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Inverse)
open OperationalPathModels (Program OutputComplete)
open OperationalInitiality (Agrees)
open OperationalRowClosure (RowKey Replayed)
open OperationalReplayCores (coreInclusion)
open ReplayDependencySynthesis (Depends Tables replayed_iff_accessible)
open ReplayCoreInclusions (EveryRowReplayed ReplayComponents core_strictInverse_iff
  localizedInverse_iff_allReplayed_of_component_reflection missing_component_detected)
open GuardedCarrierReflection (localize)
open GuardedSaturatedEquivalences (localizedAdmitted)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

variable (program : Program header.signature C) (typed : ConsequentLaws.Typed (C := C) (Written))
  (old : Model covers sortEq) (agreement : Agrees program old.rows)
  (complete : OutputComplete (Written) program old.carrier)

set_option hygiene false in
local notation "Inclusion" => coreInclusion covers program typed old agreement complete

/-- No geometry of the carrier changes the replay criterion of one
inhabited operation. It depends on the checked strict call graph. -/
def AccessibleOnInhabited : Prop :=
  ∀ op, Nonempty (old.rows.Row op) → Acc (Depends (Written) program) op

include agreement in
theorem everyRowReplayed_iff_accessibleOnInhabited :
    EveryRowReplayed covers program old ↔ AccessibleOnInhabited covers program old := by
  constructor
  · rintro all op ⟨row⟩
    exact (replayed_iff_accessible (Written) program old.rows old.full.1 agreement ⟨op,row⟩).mp (all ⟨op,row⟩)
  · rintro supported ⟨op,row⟩
    exact (replayed_iff_accessible (Written) program old.rows old.full.1 agreement ⟨op,row⟩).mpr (supported op ⟨row⟩)

include agreement in
/-- Covering the admitted components is equivalent here to replaying
all admitted rows. If one row replays, its accessibility certificate
also replays every other row of that same operation. -/
theorem replayComponents_iff_accessibleOnInhabited :
    ReplayComponents covers program old ↔ AccessibleOnInhabited covers program old := by
  constructor
  · rintro components op ⟨row⟩
    obtain ⟨replay, replayed, _⟩ := components row
    exact (replayed_iff_accessible (Written) program old.rows old.full.1 agreement ⟨op,replay⟩).mp replayed
  · intro support op row
    exact ⟨row, (replayed_iff_accessible (Written) program old.rows old.full.1 agreement ⟨op,row⟩).mpr (support op ⟨row⟩), rfl⟩

/-- The actual core inclusion is inverted by guarded localization
exactly when every inhabited operation is accessible. This uses the
descended admitted-component functor, and needs no relative Kan
or matching assumptions. -/
theorem localizedCoreInverse_iff_accessibleOnInhabited :
    Nonempty (Inverse ((localize covers sortEq).map (Inclusion))) ↔ AccessibleOnInhabited covers program old := by
  apply (localizedInverse_iff_allReplayed_of_component_reflection covers program typed old agreement complete ?_).trans
    (everyRowReplayed_iff_accessibleOnInhabited covers program old agreement)
  intro op first next _ reading
  exact (replayed_iff_accessible (Written) program old.rows old.full.1 agreement ⟨op,next⟩).mpr
    ((replayed_iff_accessible (Written) program old.rows old.full.1 agreement ⟨op,first⟩).mp reading)

theorem localizedCoreInverse_iff_strictInverse :
    Nonempty (Inverse ((localize covers sortEq).map (Inclusion))) ↔
      Nonempty (Inverse (E := RoofLocalization.strictCategory covers sortEq) (Inclusion)) :=
  (localizedCoreInverse_iff_accessibleOnInhabited covers program typed old agreement complete).trans
    ((core_strictInverse_iff covers program typed old agreement complete).trans
      (everyRowReplayed_iff_accessibleOnInhabited covers program old agreement)).symm

variable [DecidableEq (stage (sortEq := sortEq) covers).compiled.headers.signature.Operation]

/-- For a finite signature, deciding which inhabited operations pass
the executable dependency check decides the accessibility criterion. -/
theorem localizedCoreInverse_iff_checked (tables : Tables (Written)) :
    Nonempty (Inverse ((localize covers sortEq).map (Inclusion))) ↔
      ∀ op, Nonempty (old.rows.Row op) → Tables.check (Written) program tables op = true := by
  rw [localizedCoreInverse_iff_accessibleOnInhabited covers program typed old agreement complete]
  constructor
  · intro supported op inhabited
    exact (Tables.check_exact (Written) program tables op).mpr (supported op inhabited)
  · intro accepted op inhabited
    exact (Tables.check_exact (Written) program tables op).mp (accepted op inhabited)

/-- An inhabited rejected operation is already detected by a single
admitted-component functor on the guarded localization. -/
theorem rejected_operation_detected (tables : Tables (Written)) {op : header.signature.Operation}
    (row : old.rows.Row op) (rejected : Tables.check (Written) program tables op = false) :
    ¬ Nonempty (Inverse ((localizedAdmitted covers sortEq op).map ((localize covers sortEq).map (Inclusion)))) := by
  apply missing_component_detected covers program typed old agreement complete row
  intro other replayed _
  have access := (replayed_iff_accessible (Written) program old.rows old.full.1 agreement ⟨op,other⟩).mp replayed
  exact Bool.noConfusion (rejected.symm.trans ((Tables.check_exact (Written) program tables op).mpr access))

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ReplayCoreClassification
