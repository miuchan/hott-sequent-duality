import CubicalSignatureOperationalHypercovers
import CubicalSignatureOperationalRowClosure

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalClosureLocalization

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Inverse Functor Transformation)
open RoofNerves
open RawPrefixRecovery.Models (Full)
open OperationalPathModels (Program records rowMap evaluation_iff full_domains_iff)
open OperationalInitiality (Agrees generated_rowSeparated)
open OperationalRowClosure (Replayed RowKey)
open OperationalHypercovers (Pullback HypercoverSystem IsHypercover hypercover_id hypercover_comp hypercover_pullback)
open GuardedRoofComposition (Denominator)
open ComponentRoofNerves (CoversRows)

universe m

section Pullbacks

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)
  {X Y Z : Diagram.{m,m,m} J} (first : DiagramMap X Z) (next : DiagramMap Y Z)

/-- Fullness of the operational rows holds on an actual pullback of
full operational carriers. The proof combines both the domain and
the original written law derivations on the paired data. -/
theorem pullback_full (left : Full written (records written program X))
    (right : Full written (records written program Y)) :
    Full written (records written program (DiagramPullback.diagram first next)) := by
  refine ⟨(full_domains_iff written program).mpr (OperationalPullbacks.pullback_complete written program first next
    ((full_domains_iff written program).mp left.1) ((full_domains_iff written program).mp right.1)), ?_⟩
  intro i d law
  dsimp only
  intro row
  let lower := (written.equation law).lower C
  let term := (written.equation law).result.lower C
  let lowerMap := DiagramPullback.left first next
  let upperMap := DiagramPullback.right first next
  have projected {target : Diagram.{m,m,m} J} (map : DiagramMap (DiagramPullback.diagram first next) target)
      (admits : Full written (records written program target)) :
      OperationalPathModels.Derives written program target
        (.evaluation (row.input.map map) term ((map.component i).apply (lower.observe row.output))) := by
    have lawRead := admits.2 law ((rowMap written program map).row row)
    change DemandTerm.Eval (records written program target) (row.input.map map) term
      (lower.observe ((map.component _).apply row.output)) at lawRead
    rw [lower.observe_map map row.output] at lawRead
    exact (evaluation_iff written program _ _ _).mpr lawRead
  obtain ⟨compat, derivation⟩ := OperationalPullbacks.pair_evaluation written program first next row.input term
    ((lowerMap.component i).apply (lower.observe row.output)) ((upperMap.component i).apply (lower.observe row.output))
    (projected lowerMap left) (projected upperMap right)
  have observed : (⟨(_, _), compat⟩ : ((DiagramPullback.diagram first next).carrier i).At d) = lower.observe row.output :=
    Subtype.ext rfl
  exact (evaluation_iff written program row.input term (lower.observe row.output)).mp (observed ▸ derivation)

end Pullbacks

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

variable (program : Program header.signature C)

/-- Admissible carriers are certified at their actual diagrams.
There is no assumption of global output completeness or global laws. -/
abbrev Carrier := {diagram : Diagram.{m,m,m} J // Full (Written) (records (Written) program diagram)}

def carriers : SortCategory.{m+1,m} where
  Obj := Carrier covers (sortEq := sortEq) program
  Hom first next := DiagramMap first.val next.val
  id model := CoverModels.identity model.val
  thenDo := composeMap
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

set_option hygiene false in
local notation "Carriers" => carriers covers (sortEq := sortEq) program
set_option hygiene false in
local notation "W" => IsHypercover covers (sortEq := sortEq) program

noncomputable def generated (object : (Carriers).Obj) : Models := ⟨object.val, records (Written) program object.val, object.property⟩

noncomputable def generatedMap {X Y : (Carriers).Obj} (arrow : (Carriers).Hom X Y) :
    (ModelCat).Hom (generated covers program X) (generated covers program Y) :=
  ⟨arrow, rowMap (Written) program arrow⟩

theorem generatedMap_hypercover_iff {X Y : (Carriers).Obj} (arrow : (Carriers).Hom X Y) :
    W arrow ↔ Denominator covers (generatedMap covers program arrow) := by
  constructor
  · rintro ⟨uniform, admitted⟩
    refine ⟨uniform, ?_⟩
    intro op row
    obtain ⟨lifted, canRead, reads⟩ := admitted row.input row.admitted
    obtain ⟨result, computed⟩ := ((full_domains_iff (Written) program).mp X.property.1) op lifted canRead
    exact ⟨⟨lifted, result, canRead, computed⟩, congrFun reads⟩
  · intro cover
    refine ⟨cover.uniform, ?_⟩
    intro op input admitted
    obtain ⟨value, computed⟩ := ((full_domains_iff (Written) program).mp Y.property.1) op input admitted
    obtain ⟨row, reads⟩ := cover.rows ⟨input, value, admitted, computed⟩
    exact ⟨row.input, row.admitted, funext reads⟩

noncomputable def generatedFunctor : Functor Carriers ModelCat where
  obj := generated covers program
  map := generatedMap covers program
  map_id _ := ComponentRoofNerves.strict_eq_of_carrier covers (generated_rowSeparated (Written) program) rfl
  map_comp _ _ := ComponentRoofNerves.strict_eq_of_carrier covers (generated_rowSeparated (Written) program) rfl

def carrierPullback {X Y Z : (Carriers).Obj} (first : (Carriers).Hom X Z) (next : (Carriers).Hom Y Z) :
    Pullback (D := Carriers) first next where
  apex := ⟨DiagramPullback.diagram first next, pullback_full (Written) program first next X.property Y.property⟩
  left := DiagramPullback.left first next
  right := DiagramPullback.right first next
  square := DiagramPullback.commutes first next
  lift f g agrees := DiagramPullback.lift first next f g agrees
  lift_left _ _ _ := rfl
  lift_right _ _ _ := rfl
  unique _ _ _ arrow left right := DiagramPullback.lift_unique first next arrow left right

/-- The locally full carrier category itself satisfies the
hypercover pullback condition. Every field is a strict categorical
property of the literal maps. -/
def carrierHypercoverSystem : HypercoverSystem (D := Carriers) W where
  identities object := hypercover_id covers program object.val
  composition {_ _ _} {first next} := hypercover_comp covers program first next
  isomorphisms {_ _} {arrow} hasInverse := hasInverse.elim fun inverse =>
    let witness := GuardedCarrierReflection.mapInverse (generatedFunctor covers program) inverse
    (generatedMap_hypercover_iff covers program arrow).mpr
      (Denominator.ofInverse covers ⟨witness.inv, witness.forward_inv, witness.inv_forward⟩)
  baseChange first next marked :=
    ⟨carrierPullback covers program first next, hypercover_pullback covers program first next marked⟩

/-- Realizations may store any actual duplicate row witnesses. Each
of their rows comes with a readback proof from the least operational
closure. No single operation order is required. -/
structure ReplayedModel where
  model : Models
  agrees : Agrees program model.rows
  everyRow : ∀ key : RowKey model.rows, Replayed (Written) program model.rows key

def realizations : SortCategory.{m+1,m} where
  Obj := ReplayedModel covers (sortEq := sortEq) program
  Hom first next := (ModelCat).Hom first.model next.model
  id object := (ModelCat).id object.model
  thenDo first next := (ModelCat).thenDo first next
  id_then arrow := (ModelCat).id_then arrow
  then_id arrow := (ModelCat).then_id arrow
  assoc first next last := (ModelCat).assoc first next last

set_option hygiene false in
local notation "Realized" => realizations covers (sortEq := sortEq) program

def readCarrier : Functor Realized Carriers where
  obj object := ⟨object.model.carrier, OperationalRowClosure.full_of_all_replayed (Written) program object.model.rows
    object.agrees object.everyRow object.model.full⟩
  map arrow := arrow.carrier
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem generatedAgreement (object : (Carriers).Obj) : Agrees program (generated covers program object).rows := by
  intro op row
  exact (evaluation_iff (Written) program row.input (program.body op) row.output).mp row.calculated

private theorem generatedReplayed (object : (Carriers).Obj) :
    ∀ key : RowKey (generated covers program object).rows, Replayed (Written) program (generated covers program object).rows key := by
  rintro ⟨op, row⟩
  exact ⟨row.admitted, row.calculated⟩

noncomputable def writeCarrier : Functor Carriers Realized where
  obj object := ⟨generated covers program object, generatedAgreement covers program object, generatedReplayed covers program object⟩
  map arrow := generatedMap covers program arrow
  map_id := (generatedFunctor covers program).map_id
  map_comp := (generatedFunctor covers program).map_comp

theorem read_after_write : (writeCarrier covers program).comp (readCarrier covers program) = Nerve.identity Carriers := rfl

/-- This is the actual natural denominator from an original witness
model to the generated rows on the identical carrier. -/
noncomputable def readback : Transformation (Nerve.identity Realized)
    ((readCarrier covers program).comp (writeCarrier covers program)) where
  component object := OperationalRowClosure.readback covers program object.model object.agrees object.everyRow
  natural _arrow := ComponentRoofNerves.strict_eq_of_carrier covers (generated_rowSeparated (Written) program) rfl

theorem readback_marked (object : (Realized).Obj) : Denominator covers ((readback covers program).component object) :=
  OperationalRowClosure.readback_denominator covers program object.model object.agrees object.everyRow

theorem writeCarrier_marked {X Y : (Carriers).Obj} (arrow : (Carriers).Hom X Y) :
    W arrow ↔ Denominator covers ((writeCarrier covers program).map arrow) :=
  generatedMap_hypercover_iff covers program arrow

/-- The marked maps between original realizations are detected
exactly by the hypercover tests on the admitted carriers. -/
theorem readCarrier_marked {X Y : (Realized).Obj} (arrow : (Realized).Hom X Y) :
    W ((readCarrier covers program).map arrow) ↔ Denominator covers arrow := by
  constructor
  · rintro ⟨lifts, cover⟩
    refine ⟨lifts, ?_⟩
    intro op target
    obtain ⟨lifted, admitted, exact⟩ := cover _ (Y.everyRow ⟨op, target⟩).1
    obtain ⟨source, reads⟩ := X.model.full.1.eligible lifted
      (OperationalInitiality.interpreted (Written) program X.model.rows X.model.full.1 X.agrees admitted)
    exact ⟨source, fun slot => (arrow.rows.input source slot).trans
      ((congrArg (fun point => (arrow.carrier.component _).apply point) (reads slot)).trans (congrFun exact slot))⟩
  · intro cover
    refine ⟨cover.uniform, ?_⟩
    intro op input admitted
    obtain ⟨target, reads⟩ := Y.model.full.1.eligible input
      (OperationalInitiality.interpreted (Written) program Y.model.rows Y.model.full.1 Y.agrees admitted)
    obtain ⟨source, lifted⟩ := cover.rows target
    exact ⟨_, (X.everyRow ⟨op, source⟩).1, funext fun slot => (arrow.rows.input source slot).symm.trans
      ((lifted slot).trans (reads slot))⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalClosureLocalization
