import CubicalSignatureOperationalReplayCores
import CubicalSignatureGuardedSaturatedEquivalences

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ReplayCoreInclusions

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Inverse)
open OperationalPathModels (Program Derives OutputComplete)
open OperationalInitiality (Agrees)
open OperationalRowClosure (RowKey Replayed)
open OperationalReplayCores (coreModel coreInclusion)
open GuardedRoofComposition (Denominator)
open ComponentRoofNerves (CoversRows)
open GuardedSaturatedEquivalences
open GuardedCarrierReflection (localize localizedCarrier mapInverse)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "Cat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "Models" => Model covers sortEq

variable (program : Program header.signature C) (typed : ConsequentLaws.Typed (C := C) (Written))
  (old : Models) (agreement : Agrees program old.rows)
  (complete : OutputComplete (Written) program old.carrier)

set_option hygiene false in
local notation "Core" => coreModel covers program typed old agreement complete
set_option hygiene false in
local notation "Inclusion" => coreInclusion covers program typed old agreement complete

def EveryRowReplayed : Prop :=
  ∀ key : RowKey old.rows, Replayed (Written) program old.rows key

/-- Replay is invariant under replacement by a row with the same
literal inputs. Functionality fixes the original output as well. -/
theorem replay_of_equal_inputs {op : header.signature.Operation} {first next : old.rows.Row op}
    (same : ∀ slot, old.rows.input first slot = old.rows.input next slot)
    (known : Replayed (Written) program old.rows (⟨op,first⟩ : RowKey old.rows)) :
    Replayed (Written) program old.rows (⟨op,next⟩ : RowKey old.rows) := by
  have inputs : (fun slot => old.rows.input first slot) = (fun slot => old.rows.input next slot) := funext same
  have output := old.full.1.functional first next same
  change Derives (Written) program old.carrier (.admitted op (fun slot => old.rows.input first slot)) ∧
    Derives (Written) program old.carrier (.evaluation (fun slot => old.rows.input first slot)
      (program.body op) (old.rows.output first)) at known
  exact ⟨inputs ▸ known.1,output ▸ (inputs ▸ known.2)⟩

theorem core_coverage_iff :
    CoversRows covers (Inclusion) ↔ EveryRowReplayed covers program old := by
  constructor
  · intro coverage key
    rcases key with ⟨op,row⟩
    obtain ⟨lifted,actual⟩ := coverage row
    exact replay_of_equal_inputs covers program old actual lifted.property
  · intro replay op row
    exact ⟨⟨row,replay ⟨op,row⟩⟩,fun _ => rfl⟩

/-- The core uses the identity carrier, so uniform face lifting is
automatic. It is a denominator exactly when every row replays. -/
theorem core_denominator_iff :
    Denominator covers (Inclusion) ↔ EveryRowReplayed covers program old :=
  ⟨fun denominator => (core_coverage_iff covers program typed old agreement complete).mp denominator.rows,
    fun replay => ⟨⟨BrownDenominators.UniformLeg.identity old.carrier Cofibrations.original⟩,
      (core_coverage_iff covers program typed old agreement complete).mpr replay⟩⟩

/-- Restore the literal old witnesses, not just representatives
chosen by independent input tuples. -/
noncomputable def coreInclusionInverse (all : EveryRowReplayed covers program old) :
    Inverse (E := Cat) (Inclusion) where
  inv := ⟨CoverModels.identity _,⟨fun {op} row => ⟨row,all ⟨op,row⟩⟩,fun _ _ => rfl,fun _ => rfl⟩⟩
  forward_inv := Strict.ext covers rfl (fun _ _ => Subtype.ext rfl)
  inv_forward := Strict.ext covers rfl (fun _ _ => rfl)

theorem core_strictInverse_iff :
    Nonempty (Inverse (E := Cat) (Inclusion)) ↔ EveryRowReplayed covers program old :=
  ⟨fun ⟨inverse⟩ => (core_denominator_iff covers program typed old agreement complete).mp
    (Denominator.ofInverse covers inverse), fun all => ⟨coreInclusionInverse covers program typed old agreement complete all⟩⟩

/-- Preserve every admitted input-component class, even when the
literal original row tuple has no replay proof. -/
def ReplayComponents : Prop :=
  ∀ {op} (row : old.rows.Row op), ∃ replay : old.rows.Row op,
    Replayed (Written) program old.rows (⟨op,replay⟩ : RowKey old.rows) ∧
      rowTuple covers old replay = rowTuple covers old row

private theorem replayComponent_of_surjective {op : header.signature.Operation} (row : old.rows.Row op)
    (surj : Function.Surjective (admittedMap covers (Inclusion) op)) :
    ∃ replay : old.rows.Row op, Replayed (Written) program old.rows (⟨op,replay⟩ : RowKey old.rows) ∧
      rowTuple covers old replay = rowTuple covers old row := by
  let target : admittedComponents covers old op := ⟨rowTuple covers old row,row,rfl⟩
  obtain ⟨inputClass,over⟩ := surj target
  obtain ⟨lifted,reads⟩ := inputClass.property
  refine ⟨lifted.val,lifted.property,funext fun slot => ?_⟩
  exact (congrFun reads slot).trans
    ((GeneralizedCubes.componentMap_id (inputClass.val slot)).symm.trans
      (congrFun (congrArg Subtype.val over) slot))

theorem admittedSurjective_iff_replayComponents :
    (∀ op, Function.Surjective (admittedMap covers (Inclusion) op)) ↔ ReplayComponents covers program old := by
  constructor
  · intro coversAll op row
    exact replayComponent_of_surjective covers program typed old agreement complete row (coversAll op)
  · intro hasComponent op inputClass
    obtain ⟨original,reads⟩ := inputClass.property
    obtain ⟨lifted,replayed,equation⟩ := hasComponent original
    let witness : (Core).rows.Row op := ⟨lifted,replayed⟩
    refine ⟨⟨rowTuple covers (Core) witness,witness,rfl⟩,Subtype.ext (funext fun slot => ?_)⟩
    exact (GeneralizedCubes.componentMap_id (rowTuple covers (Core) witness slot)).trans
      ((congrFun equation slot).trans (congrFun reads slot))

theorem core_saturated_iff_replayComponents :
    Saturated covers sortEq (Inclusion) ↔ ReplayComponents covers program old := by
  constructor
  · intro sat
    exact (admittedSurjective_iff_replayComponents covers program typed old agreement complete).mp
      ((saturated_iff_weak_and_surjective covers sortEq (Inclusion)).mp sat).2
  · intro has
    refine (saturated_iff_weak_and_surjective covers sortEq (Inclusion)).mpr ⟨fun sort => ?_,?_⟩
    let carrier := old.carrier.carrier sort
    let identity := Map.identityMap carrier
    exact ⟨identity,.refl identity,.refl identity⟩
    exact (admittedSurjective_iff_replayComponents covers program typed old agreement complete).mpr has

/-- Every inverse in the actual guarded word localization preserves
all admitted component classes. The condition survives arbitrary
chains of inverted denominators. -/
theorem localizedCoreInverse_covers_components
    (inverse : Inverse ((localize covers sortEq).map (Inclusion))) :
    ReplayComponents covers program old :=
  (core_saturated_iff_replayComponents covers program typed old agreement complete).mp
    (Saturated.ofLocalizedInverse covers sortEq (Inclusion) inverse)

/-- The missing class is already detected by one actual admitted
component functor, after that functor descends to guarded localization. -/
theorem missing_component_detected {op : header.signature.Operation} (row : old.rows.Row op)
    (missing : ∀ replay : old.rows.Row op, Replayed (Written) program old.rows (⟨op,replay⟩ : RowKey old.rows) →
      rowTuple covers old replay ≠ rowTuple covers old row) :
    ¬ Nonempty (Inverse ((localizedAdmitted covers sortEq op).map ((localize covers sortEq).map (Inclusion)))) := by
  rintro ⟨inverse⟩
  have seen : Inverse (E := sets) (admittedMap covers (Inclusion) op) := inverse
  obtain ⟨lifted,replayed,same⟩ := replayComponent_of_surjective covers program typed old agreement complete row
    (set_inverse_surjective seen)
  exact missing lifted replayed same

/-- A missing admitted component is a stable obstruction for the
actual core inclusion; the admitted component functor descends
through the existing guarded universal property. -/
theorem missing_component_obstructs {op : header.signature.Operation} (row : old.rows.Row op)
    (missing : ∀ replay : old.rows.Row op, Replayed (Written) program old.rows (⟨op,replay⟩ : RowKey old.rows) →
      rowTuple covers old replay ≠ rowTuple covers old row) :
    ¬ Nonempty (Inverse ((localize covers sortEq).map (Inclusion))) := by
  rintro ⟨inverse⟩
  exact missing_component_detected covers program typed old agreement complete row missing
    ⟨mapInverse (localizedAdmitted covers sortEq op) inverse⟩

/-- In particular, an admitted operation with an entirely empty
replay core detects noninvertibility of the actual inclusion. -/
theorem empty_core_operation_obstructs (op : header.signature.Operation)
    (oldRow : Nonempty (old.rows.Row op))
    (empty : ¬ Nonempty ((Core).rows.Row op)) :
    ¬ Nonempty (Inverse ((localize covers sortEq).map (Inclusion))) := by
  obtain ⟨row⟩ := oldRow
  exact missing_component_obstructs covers program typed old agreement complete row
    (fun previous replayed _ => empty ⟨⟨previous,replayed⟩⟩)

/-- When replay is constant on admitted component classes, ordinary
guarded localization inverts the core inclusion exactly when it was
already a strict isomorphism. -/
theorem localizedInverse_iff_allReplayed_of_component_reflection
    (reflects : ∀ {op : header.signature.Operation} (first next : old.rows.Row op),
      rowTuple covers old first = rowTuple covers old next →
      Replayed (Written) program old.rows (⟨op,first⟩ : RowKey old.rows) →
      Replayed (Written) program old.rows (⟨op,next⟩ : RowKey old.rows)) :
    Nonempty (Inverse ((localize covers sortEq).map (Inclusion))) ↔ EveryRowReplayed covers program old := by
  constructor
  · rintro ⟨inverse⟩ ⟨op,row⟩
    obtain ⟨lifted,replay,same⟩ := localizedCoreInverse_covers_components covers program typed old agreement complete inverse row
    exact reflects lifted row same replay
  · intro all
    exact ⟨mapInverse (localize covers sortEq) (coreInclusionInverse covers program typed old agreement complete all)⟩

section RigidComponents

open BoundSides (CubeSub)
open GeneralizedCubes (component_eq_iff)

private theorem rigid_zigzag {P : Presheaf.{m}} {d : Nat}
    (rigid : ∀ line : P.At (d+1),
      P.restrict line (CubeSub.close false) = P.restrict line (CubeSub.close true))
    {first next : P.At d} (trace : GeneralizedCubes.Zigzag first next) : first = next := by
  induction trace with
  | refl _ => rfl
  | forward path => exact path.lower.symm.trans ((rigid path.line).trans path.upper)
  | backward path => exact (path.lower.symm.trans ((rigid path.line).trans path.upper)).symm
  | thenPath _ _ lower upper => exact lower.trans upper

/-- Endpoint-rigid actual carriers have no distinction between
literal and component coverage for a replay-core inclusion. -/
theorem localizedInverse_iff_allReplayed_of_rigid_carriers
    (rigid : ∀ sort d (line : (old.carrier.carrier sort).At (d+1)),
      (old.carrier.carrier sort).restrict line (CubeSub.close false) =
        (old.carrier.carrier sort).restrict line (CubeSub.close true)) :
    Nonempty (Inverse ((localize covers sortEq).map (Inclusion))) ↔ EveryRowReplayed covers program old :=
  localizedInverse_iff_allReplayed_of_component_reflection covers program typed old agreement complete
    (fun first next same replay => replay_of_equal_inputs covers program old (fun slot => by
      obtain ⟨trace⟩ := component_eq_iff.mp (congrFun same slot)
      exact rigid_zigzag (rigid _ _) trace) replay)

end RigidComponents

section MappingPath

open BrownMappingPaths (CheckedPathRows)
open BrownMappingPathDenominators (CarrierKan strictLeftDenominator)
open BrownWellFoundedMatching (RootedChart matchingCone)
open CarrierAdjointification (strictRightDenominator_iff_weakInverse)

variable (checked : CheckedPathRows covers old)
  (connected : AdmittedPathConnected covers checked)
  (fibrant : ∀ sort, CarrierKan (old.carrier.carrier sort))
  (charts : ∀ sort, RootedChart J sort)
  (matchingKan : ∀ sort (node : (charts sort).shape.Node),
    Kan Cofibrations.original (matchingCone (charts sort).shape old.carrier node))

include checked connected fibrant charts matchingKan in
/-- When the original checked path rows realize admitted paths,
coverage of admitted components is the exact strict-localization
criterion for the core inclusion. -/
theorem localizedCoreInverse_iff_replayComponents :
    Nonempty (Inverse ((localize covers sortEq).map (Inclusion))) ↔ ReplayComponents covers program old :=
  (localized_inverse_iff_saturated_of_admitted_paths covers sortEq checked fibrant (Inclusion)
    connected fibrant charts matchingKan).trans (core_saturated_iff_replayComponents covers program typed old agreement complete)

/-- The exact inclusion factors through the two guarded legs of a
real mapping path. This strict witness can be sent to any
localization target, not just to the ordinary word category. -/
structure GuardedCoreFactorization where
  apex : Models
  sourceLeg : (Cat).Hom apex (Core)
  targetLeg : (Cat).Hom apex old
  entry : (Cat).Hom (Core) apex
  sourceDenominator : Denominator covers sourceLeg
  targetDenominator : Denominator covers targetLeg
  split : (Cat).thenDo entry sourceLeg = (Cat).id (Core)
  factor : (Cat).thenDo entry targetLeg = Inclusion

noncomputable def factor_of_replayComponents (rows : ReplayComponents covers program old) :
    GuardedCoreFactorization covers program typed old agreement complete := by
  let arrow := Inclusion
  let left := checked.project covers arrow
  let right := checked.value covers arrow
  have source : Denominator covers left := strictLeftDenominator covers checked arrow charts matchingKan
  have target : Denominator covers right := by
    obtain ⟨weak,surjective⟩ := (saturated_iff_weak_and_surjective covers sortEq arrow).mp
      ((core_saturated_iff_replayComponents covers program typed old agreement complete).mpr rows)
    exact (strictRightDenominator_iff_weakInverse covers checked arrow fibrant fibrant).mpr
      ⟨weak,(mappingPath_right_coverage_iff_admitted_surjective covers checked arrow connected).mpr surjective⟩
  exact ⟨checked.mappingPath covers arrow,left,right,checked.sectionMap covers arrow,source,target,
    checked.section_project covers arrow,checked.section_value covers arrow⟩

end MappingPath

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ReplayCoreInclusions
