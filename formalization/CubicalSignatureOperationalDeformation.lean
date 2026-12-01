import CubicalSignatureOperationalHypercovers
import CubicalSignatureOperationalInitiality

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalDeformation

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Functor Transformation)
open RoofNerves
open OperationalPathModels (Program Laws OutputComplete Derives records)
open OperationalInitiality (Agrees Stratification replay_original)
open OperationalPullbacks (diagrams generated generatedMap generated_ext)
open OperationalHypercovers (IsHypercover hypercover_iff_denominator)
open GuardedRoofComposition (Denominator)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

variable (program : Program header.signature C)

/-- The original full models realizing these actual body equations
may have independently stored, duplicate row witnesses. -/
structure Realization where
  model : Models
  agrees : Agrees program model.rows

def realizations : SortCategory.{m+1,m} where
  Obj := Realization covers (sortEq := sortEq) program
  Hom first next := (ModelCat).Hom first.model next.model
  id model := (ModelCat).id model.model
  thenDo first next := (ModelCat).thenDo first next
  id_then first := (ModelCat).id_then first
  then_id first := (ModelCat).then_id first
  assoc first next last := (ModelCat).assoc first next last

set_option hygiene false in
local notation "Realized" => realizations covers (sortEq := sortEq) program

def carrier : Functor Realized (diagrams J) where
  obj object := object.model.carrier
  map arrow := arrow.carrier
  map_id _ := rfl
  map_comp _ _ := rfl

variable (laws : Laws (Written) program)
  (complete : ∀ carrier : Diagram.{m,m,m} J, OutputComplete (Written) program carrier)
  (order : Stratification (Written) program)

theorem generated_agrees (diagram : Diagram.{m,m,m} J) :
    Agrees program (generated covers program laws complete diagram).rows := by
  intro op row
  exact (OperationalPathModels.evaluation_iff (Written) program _ _ _).mp row.calculated

noncomputable def interpretDiagram : Functor (diagrams J) Realized where
  obj diagram := ⟨generated covers program laws complete diagram, generated_agrees covers program laws complete diagram⟩
  map arrow := generatedMap covers program laws complete arrow
  map_id _ := generated_ext covers program laws complete rfl
  map_comp _ _ := generated_ext covers program laws complete rfl

theorem interpret_carrier :
    (interpretDiagram covers program laws complete).comp (carrier covers program) = Nerve.identity (diagrams J) := rfl

/-- Forget only a row witness and retain its exact inputs and output.
The component is the actual ranked readback on the identity carrier. -/
noncomputable def readbackTransformation :
    Transformation (Nerve.identity Realized) ((carrier covers program).comp (interpretDiagram covers program laws complete)) where
  component object := OperationalInitiality.readback covers program order object.model object.agrees
  natural _arrow := ComponentRoofNerves.strict_eq_of_carrier covers
    (OperationalInitiality.generated_rowSeparated (Written) program) rfl

theorem readbackTransformation_denominator (object : (Realized).Obj) :
    Denominator covers ((readbackTransformation covers program laws complete order).component object) :=
  OperationalInitiality.readback_denominator covers program order object.model object.agrees

theorem interpret_preserves_hypercover {X Y : Diagram.{m,m,m} J} (arrow : DiagramMap X Y)
    (cover : IsHypercover covers (sortEq := sortEq) program arrow) :
    Denominator covers ((interpretDiagram covers program laws complete).map arrow) :=
  (hypercover_iff_denominator covers program laws complete arrow).mp cover

variable {X Y : (Realized).Obj} (arrow : (Realized).Hom X Y)

include order in
/-- Marking is detected on the geometric carrier with its actual
admitted tuple tests. In the forward direction use the original
row coverage; in the reverse direction reconstruct a qualified
original row over the chosen lifted tuple. -/
theorem carrier_hypercover_iff : IsHypercover covers (sortEq := sortEq) program ((carrier covers program).map arrow) ↔
    Denominator covers arrow := by
  constructor
  · rintro ⟨fills, covered⟩
    refine ⟨fills, ?_⟩
    intro op target
    let proof := replay_original (Written) program Y.model.rows Y.model.full.1 Y.agrees order op target
    obtain ⟨lifted, admitted, exact⟩ := covered (fun slot => Y.model.rows.input target slot) proof.1
    have fact := OperationalInitiality.interpreted (Written) program X.model.rows X.model.full.1 X.agrees admitted
    obtain ⟨source, reads⟩ := X.model.full.1.eligible lifted fact
    refine ⟨source, fun slot => ?_⟩
    exact (arrow.rows.input source slot).trans
      ((congrArg (fun input => (arrow.carrier.component _).apply input) (reads slot)).trans (congrFun exact slot))
  · intro marked
    refine ⟨marked.uniform, ?_⟩
    intro op inputs admitted
    have fact := OperationalInitiality.interpreted (Written) program Y.model.rows Y.model.full.1 Y.agrees admitted
    obtain ⟨target, targetReads⟩ := Y.model.full.1.eligible inputs fact
    obtain ⟨source, sourceReads⟩ := marked.rows target
    let replayed := replay_original (Written) program X.model.rows X.model.full.1 X.agrees order op source
    exact ⟨_, replayed.1, funext fun slot => (arrow.rows.input source slot).symm.trans
      ((sourceReads slot).trans (targetReads slot))⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalDeformation
