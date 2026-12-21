import CubicalSignatureOperationalRoofNerves
import CubicalSignatureChosenAdmittedPaths

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Inverse)
open OperationalPathModels (Program Derives OutputComplete Laws derives_natural)
open OperationalPullbacks (diagrams generated generatedMap generated_ext)
open OperationalRoofNerves (CoversAdmission coversRows_iff_admission)
open GuardedRoofComposition (Denominator)
open BrownDenominators (UniformLeg)
open RecursivePathModels (Claim)
open RoofNerves

universe m u v

section Category

variable {D : SortCategory.{u,v}}

/-- Chosen categorical pullback with its exact universal property. -/
structure Pullback {A B T : D.Obj} (first : D.Hom A T) (last : D.Hom B T) where
  apex : D.Obj
  left : D.Hom apex A
  right : D.Hom apex B
  square : D.thenDo left first = D.thenDo right last
  lift : ∀ {P : D.Obj} (p : D.Hom P A) (q : D.Hom P B), D.thenDo p first = D.thenDo q last → D.Hom P apex
  lift_left : ∀ {P : D.Obj} (p : D.Hom P A) (q : D.Hom P B) (agreement), D.thenDo (lift p q agreement) left = p
  lift_right : ∀ {P : D.Obj} (p : D.Hom P A) (q : D.Hom P B) (agreement), D.thenDo (lift p q agreement) right = q
  unique : ∀ {P : D.Obj} (p : D.Hom P A) (q : D.Hom P B) (agreement) (map : D.Hom P apex),
    D.thenDo map left = p → D.thenDo map right = q → map = lift p q agreement

/-- The categorical hypotheses for treating the nerve of an ordinary
category as a category with hypercovers. -/
structure HypercoverSystem (W : ∀ {A B : D.Obj}, D.Hom A B → Prop) where
  identities : ∀ A, W (D.id A)
  composition : ∀ {A B C : D.Obj} {first : D.Hom A B} {next : D.Hom B C}, W first → W next → W (D.thenDo first next)
  isomorphisms : ∀ {A B : D.Obj} {arrow : D.Hom A B}, Nonempty (Inverse arrow) → W arrow
  baseChange : ∀ {A B T : D.Obj} (first : D.Hom A T) (last : D.Hom B T),
    W last → { pulled : Pullback first last // W pulled.left }

variable (W : ∀ {A B : D.Obj}, D.Hom A B → Prop)

/-- The ordinary cocycle category has all strict refinements as
morphisms, with both strict triangles retained. -/
structure Cocycle (X Y : D.Obj) where
  apex : D.Obj
  left : D.Hom apex X
  right : D.Hom apex Y
  cover : W left

namespace Cocycle

structure Refinement {X Y : D.Obj} (first next : Cocycle W X Y) where
  value : D.Hom first.apex next.apex
  left : D.thenDo value next.left = first.left
  right : D.thenDo value next.right = first.right

namespace Refinement

variable {X Y : D.Obj} {first next last : Cocycle W X Y}

def identity (roof : Cocycle W X Y) : Refinement W roof roof :=
  ⟨D.id roof.apex,D.id_then roof.left,D.id_then roof.right⟩

def compose (one : Refinement W first next) (two : Refinement W next last) : Refinement W first last :=
  ⟨D.thenDo one.value two.value,
    (D.assoc one.value two.value last.left).trans ((congrArg (D.thenDo one.value) two.left).trans one.left),
    (D.assoc one.value two.value last.right).trans ((congrArg (D.thenDo one.value) two.right).trans one.right)⟩

theorem ext {one two : Refinement W first next} (same : one.value = two.value) : one = two := by
  cases one
  cases two
  cases same
  rfl

end Refinement

def category (X Y : D.Obj) : SortCategory.{max u v,v} where
  Obj := Cocycle W X Y
  Hom := Refinement W
  id := Refinement.identity W
  thenDo := Refinement.compose W
  id_then move := Refinement.ext W (D.id_then move.value)
  then_id move := Refinement.ext W (D.then_id move.value)
  assoc first next last := Refinement.ext W (D.assoc first.value next.value last.value)

end Cocycle

end Category

section Operational

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "Profile" => header.signature.profile C
set_option hygiene false in
local notation "Faces" => Cofibrations.original

variable (program : Program header.signature C) (laws : Laws (Written) program)
  (complete : ∀ carrier : Diagram.{m,m,m} J, OutputComplete (Written) program carrier)

set_option hygiene false in
local notation "Gen(" diagram ")" => generated covers program laws complete diagram
set_option hygiene false in
local notation "Map(" arrow ")" => generatedMap covers program laws complete arrow
set_option hygiene false in
local notation "DiagramCat" => diagrams J

/-- Hypercovers are the genuine guarded denominator conditions on
the diagram formulation of generated operational models. -/
def IsHypercover {X Y : Diagram.{m,m,m} J} (arrow : DiagramMap X Y) : Prop :=
  Nonempty (UniformLeg arrow Faces) ∧ CoversAdmission covers (sortEq := sortEq) program arrow

set_option hygiene false in
local notation "W" => IsHypercover covers (sortEq := sortEq) program

variable {X Y T : Diagram.{m,m,m} J}

theorem hypercover_iff_denominator (arrow : DiagramMap X Y) :
    W arrow ↔ Denominator covers (Map(arrow)) :=
  ⟨fun ⟨fill,admit⟩ => ⟨fill,(coversRows_iff_admission covers program laws complete arrow).mpr admit⟩,
    fun witness => ⟨witness.uniform,(coversRows_iff_admission covers program laws complete arrow).mp witness.rows⟩⟩

theorem hypercover_id (object : Diagram.{m,m,m} J) : W (CoverModels.identity object) :=
  ⟨⟨UniformLeg.identity object Faces⟩,fun tuple admits => ⟨tuple,admits,rfl⟩⟩

theorem hypercover_comp (first : DiagramMap X Y) (last : DiagramMap Y T) (one : W first) (two : W last) :
    W (composeMap first last) := by
  obtain ⟨firstLift, firstAdmit⟩ := one
  obtain ⟨lastLift,lastAdmit⟩ := two
  refine ⟨⟨UniformLeg.compose _ (Classical.choice firstLift) (Classical.choice lastLift)⟩,?_⟩
  intro op tuple admitted
  obtain ⟨middle,middleAdmit,middleReads⟩ := lastAdmit tuple admitted
  obtain ⟨start,startAdmit,startReads⟩ := firstAdmit middle middleAdmit
  exact ⟨start,startAdmit,(congrArg (fun input => input.map last) startReads).trans middleReads⟩

include laws complete in
theorem hypercover_of_inverse (arrow : DiagramMap X Y) (inverse : Inverse (E := DiagramCat) arrow) :
    W arrow := by
  let assigned := OperationalPullbacks.writeStrict covers program laws complete
  let witness := GuardedCarrierReflection.mapInverse assigned inverse
  exact (hypercover_iff_denominator covers program laws complete arrow).mpr
    (Denominator.ofInverse covers ⟨witness.inv,witness.forward_inv,witness.inv_forward⟩)

/-- The actual diagram pullback with its literal universal maps. -/
def diagramPullback (first : DiagramMap X T) (last : DiagramMap Y T) :
    Pullback (D := DiagramCat) first last where
  apex := DiagramPullback.diagram first last
  left := DiagramPullback.left first last
  right := DiagramPullback.right first last
  square := DiagramPullback.commutes first last
  lift p q compatible := DiagramPullback.lift first last p q compatible
  lift_left _ _ _ := rfl
  lift_right _ _ _ := rfl
  unique _ _ _ map left right := DiagramPullback.lift_unique first last map left right

/-- The chosen pullback lifts its carrier cubical data and the actual
guard/body derivations; no guard is dropped by base change. -/
theorem hypercover_pullback (first : DiagramMap X T) (last : DiagramMap Y T) (certified : W last) :
    W (DiagramPullback.left first last) := by
  obtain ⟨fills,covered⟩ := certified
  refine ⟨⟨UniformLeg.pullback last (Classical.choice fills) first⟩,?_⟩
  intro op tuple admitted
  obtain ⟨old,legal,reads⟩ := covered (tuple.map first) (derives_natural (Written) program first admitted)
  let lifted : ((Profile).scopeOf op).Env (DiagramPullback.diagram first last) :=
    fun slot => ⟨(tuple slot,old slot),congrFun reads slot⟩
  exact ⟨lifted,OperationalPullbacks.pair_admitted (Written) program first last op lifted admitted legal,rfl⟩

/-- These are actual chosen pullbacks and all stability hypotheses
of the ordinary hypercover criterion. -/
def operationalHypercoverSystem : HypercoverSystem (D := DiagramCat) W where
  identities := hypercover_id covers program
  composition {_ _ _} {first next} := hypercover_comp covers program first next
  isomorphisms {_ _} {arrow} witness := witness.elim (hypercover_of_inverse covers program laws complete arrow)
  baseChange first next certified :=
    ⟨diagramPullback first next, hypercover_pullback covers program first next certified⟩

section RoofComparison

set_option hygiene false in
local notation "Cocycles(" a "," b ")" => Cocycle.category (D := DiagramCat) W a b
set_option hygiene false in
local notation "Geometric(" a "," b ")" => OperationalRoofNerves.diagramCategory covers (sortEq := sortEq) program a b
set_option hygiene false in
local notation "Operational(" a "," b ")" => OperationalRoofNerves.operationalCategory covers program laws complete a b

private def exportDiagram : Functor (Geometric(X,Y)) (Cocycles(X,Y)) where
  obj roof := ⟨roof.apex,roof.left,roof.right,⟨roof.uniform,roof.coversInputs⟩⟩
  map arrow := ⟨arrow.value,arrow.left,arrow.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def importDiagram : Functor (Cocycles(X,Y)) (Geometric(X,Y)) where
  obj roof := ⟨roof.apex,roof.left,roof.right,roof.cover.1,roof.cover.2⟩
  map arrow := ⟨arrow.value,arrow.left,arrow.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The actual operational roof functor to the ordinary cocycle
category of the verified hypercover system. -/
noncomputable def readCocycle : Functor (Operational(X,Y)) (Cocycles(X,Y)) :=
  (OperationalRoofNerves.read covers program laws complete).comp (exportDiagram covers program)

noncomputable def writeCocycle : Functor (Cocycles(X,Y)) (Operational(X,Y)) :=
  (importDiagram covers program).comp (OperationalRoofNerves.write covers program laws complete)

theorem read_write_cocycle :
    (readCocycle (X := X) (Y := Y) covers program laws complete).comp (writeCocycle covers program laws complete) =
      Nerve.identity (Operational(X,Y)) :=
  OperationalRoofNerves.read_write covers program laws complete

theorem write_read_cocycle :
    (writeCocycle (X := X) (Y := Y) covers program laws complete).comp (readCocycle covers program laws complete) =
      Nerve.identity (Cocycles(X,Y)) :=
  rfl

/-- The all-degree comparison is on genuine ladders in the cocycle
category used by the ordinary category with hypercovers. -/
theorem recover_operational {d : Nat} (simplex : Nerve.Simplex (Operational(X,Y)) d) :
    Nerve.map (writeCocycle covers program laws complete)
      (Nerve.map (readCocycle covers program laws complete) simplex) = simplex :=
  OperationalRoofNerves.reconstructSimplex covers program laws complete simplex

theorem recover_cocycle {d : Nat} (simplex : Nerve.Simplex (Cocycles(X,Y)) d) :
    Nerve.map (readCocycle covers program laws complete)
      (Nerve.map (writeCocycle covers program laws complete) simplex) = simplex :=
  rfl

theorem readCocycle_restrict {d e : Nat} (simplex : Nerve.Simplex (Operational(X,Y)) d) (shape : Nerve.OrdinalMap e d) :
    Nerve.map (readCocycle covers program laws complete) (Nerve.restrict simplex shape) =
      Nerve.restrict (Nerve.map (readCocycle covers program laws complete) simplex) shape :=
  rfl

end RoofComparison

section SaturatedFactorization

open BrownMappingPaths (pathDiagram endpointDiagram CheckedPathRows)
open BrownMappingPathDenominators (CarrierKan strictRightUniform strictLeftDenominator)
open BrownWellFoundedMatching (RootedChart matchingCone)
open GuardedSaturatedEquivalences
  (Saturated saturated_iff_weak_and_surjective AdmittedPathConnected mappingPath_right_coverage_iff_admitted_surjective)

set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

/-- A strict right-fraction witness for an original arrow. Both legs
are actual hypercovers, and the section and factor triangles are
literal. These equations make sense in any localization target. -/
structure Factorization (arrow : DiagramMap X Y) where
  apex : Diagram.{m,m,m} J
  sourceLeg : DiagramMap apex X
  targetLeg : DiagramMap apex Y
  enter : DiagramMap X apex
  sourceCover : W sourceLeg
  targetCover : W targetLeg
  split : composeMap enter sourceLeg = CoverModels.identity X
  factor : composeMap enter targetLeg = arrow

private noncomputable abbrev pathRows (target : Diagram.{m,m,m} J) :=
  OperationalPathModels.checkedPaths covers program laws target (complete target) (complete (pathDiagram target))

/-- A saturated arrow with admitted path connectivity has a strict
factorization by the two real hypercover legs of its mapping path.
The operational pullback comparison moves the original paired rows
to the generated apex while retaining all endpoint maps. -/
noncomputable def factor_saturated (arrow : DiagramMap X Y)
    (saturated : Saturated covers sortEq (Map(arrow)))
    (connected : AdmittedPathConnected covers (pathRows covers program laws complete Y))
    (sourceKan : ∀ sort, CarrierKan (X.carrier sort))
    (targetKan : ∀ sort, CarrierKan (Y.carrier sort))
    (charts : ∀ sort, RootedChart J sort)
    (matchingKan : ∀ sort (node : (charts sort).shape.Node),
      Kan Faces (matchingCone (charts sort).shape Y node)) :
    Factorization covers (sortEq := sortEq) program arrow := by
  let original := Map(arrow)
  let checked := pathRows covers program laws complete Y
  let left := checked.project covers original
  let right := checked.value covers original
  let enter := checked.sectionMap covers original
  let compare := OperationalPullbacks.pullbackInverse covers program laws complete arrow (endpointDiagram Y false)
  have back : Denominator covers left := strictLeftDenominator covers checked original charts matchingKan
  have raise : Denominator covers right := by
    obtain ⟨weak,rows⟩ := (saturated_iff_weak_and_surjective covers sortEq original).mp saturated
    let fibre := fun sort =>
      ((Classical.choice (weak sort)).compress (sourceKan sort) (targetKan sort)).extension (sourceKan sort) (targetKan sort)
    exact ⟨⟨strictRightUniform covers checked original fibre⟩,
      (mappingPath_right_coverage_iff_admitted_surjective covers checked original connected).mpr rows⟩
  have restore : Denominator covers compare.inv :=
    Denominator.ofInverse covers ⟨OperationalPullbacks.toDirect covers program laws complete arrow (endpointDiagram Y false),
      compare.inv_forward,compare.forward_inv⟩
  have preserves {target : Diagram.{m,m,m} J} (map : (ModelCat).Hom (checked.mappingPath covers original) (Gen(target)))
      (denom : Denominator covers map) : W map.carrier := by
    have same : (ModelCat).thenDo compare.inv map = Map(map.carrier) :=
      generated_ext covers program laws complete rfl
    exact (hypercover_iff_denominator covers program laws complete map.carrier).mpr
      (same ▸ Denominator.compose covers restore denom)
  exact ⟨_,left.carrier,right.carrier,enter.carrier,preserves left back,preserves right raise,
    congrArg Strict.carrier (checked.section_project covers original),
    congrArg Strict.carrier (checked.section_value covers original)⟩

/-- A natural chosen connection suffices at the actual target. Other
paths may still fail to admit the written guarded operations. -/
noncomputable def factor_saturated_of_connection (arrow : DiagramMap X Y)
    (saturated : Saturated covers sortEq (Map(arrow)))
    {Core : Diagram.{m,m,m} J} (projection : DiagramMap Y Core) (connection : ChosenAdmittedPaths.Connection projection)
    (sourceKan : ∀ sort, CarrierKan (X.carrier sort))
    (targetKan : ∀ sort, CarrierKan (Y.carrier sort))
    (charts : ∀ sort, RootedChart J sort)
    (matchingKan : ∀ sort (node : (charts sort).shape.Node),
      Kan Faces (matchingCone (charts sort).shape Y node)) : Factorization covers (sortEq := sortEq) program arrow :=
  factor_saturated covers program laws complete arrow saturated
    (ChosenAdmittedPaths.admittedPathConnected covers program laws projection connection (complete Y)
      (complete (pathDiagram Y))) sourceKan targetKan charts matchingKan

end SaturatedFactorization

end Operational

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
