import CubicalSignatureAdaptiveCoverRelativeElimination
import CubicalSignatureGuardedDerivedInitiality

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.AdaptiveCoverDerivedElimination

open Signature LedgerIteration ConstructorCharts ScheduledTarget PresentationEquivalence
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Transformation)
open GuardedRoofComposition (Denominator)
open GuardedDerivedInitiality (Initial)
open OperationalHypercovers (Pullback HypercoverSystem Cocycle)
open RoofNerves

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table} {body : Body (J := J) table}
  {I : Type m} {parts : I → Prefix (C := C) header body} (covers : Cover header body parts)
  {X : Diagram.{m,m,m} J} (seed : MatchingRows (parts := parts) X)

set_option hygiene false in
local notation "Raw" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "ModelType" => Model covers sortEq
set_option hygiene false in
local notation "Assigned" => seed.glue covers
set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "ReflectRows" => FullModelRowReflection.reflect covers sortEq

/-- Full models under the actual seed row table glued from the
independently accepted pieces. Their unit records every original
constructor witness along with its cubical carrier map. -/
structure Seeded where
  model : ModelType
  unit : RowImage.Strict (Assigned) model.rows

private def underlying {A B : ModelType} (arrow : (Raw).Hom A B) : RowImage.Strict A.rows B.rows :=
  ⟨arrow.carrier,arrow.rows⟩

def category : SortCategory.{m+1,m} where
  Obj := Seeded (sortEq := sortEq) covers seed
  Hom first next := {move : (Raw).Hom first.model next.model // first.unit.thenMap (underlying covers move) = next.unit}
  id object := ⟨(Raw).id object.model,rfl⟩
  thenDo first next := ⟨(Raw).thenDo first.val next.val,
    (congrArg (fun unit => unit.thenMap (underlying covers next.val)) first.property).trans next.property⟩
  id_then move := Subtype.ext ((Raw).id_then move.val)
  then_id move := Subtype.ext ((Raw).then_id move.val)
  assoc first next last := Subtype.ext ((Raw).assoc first.val next.val last.val)

set_option hygiene false in
local notation "Full" => category (sortEq := sortEq) covers seed

/-- Row separation is solely a condition on the target model's
witnesses. The original seed may have arbitrary duplicate rows. -/
def separatedCategory : SortCategory.{m+1,m} where
  Obj := {model : (Full).Obj // RowImage.Separated model.model.rows}
  Hom first next := (Full).Hom first.val next.val
  id first := (Full).id first.val
  thenDo first next := (Full).thenDo first next
  id_then move := (Full).id_then move
  then_id move := (Full).then_id move
  assoc first next last := (Full).assoc first next last

set_option hygiene false in
local notation "Sep" => separatedCategory (sortEq := sortEq) covers seed

def cover {first next : (Full).Obj} (arrow : (Full).Hom first next) : Prop := Denominator covers arrow.val

def separatedCover {first next : (Sep).Obj} (arrow : (Sep).Hom first next) : Prop := cover covers seed arrow

set_option hygiene false in
local notation "Marked" => cover (sortEq := sortEq) covers seed
set_option hygiene false in
local notation "SepMarked" => separatedCover (sortEq := sortEq) covers seed

def includeSeparated : Functor (Sep) (Full) where
  obj := Subtype.val
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def reflect : Functor (Full) (Sep) where
  obj object := ⟨⟨((ReflectRows).obj object.model).val,
      object.unit.thenMap (underlying covers (RoofLocalization.collapse covers object.model))⟩,
    ((ReflectRows).obj object.model).property⟩

  map {first next} arrow := ⟨(ReflectRows).map arrow.val, by
    apply RowImage.Strict.ext ((ReflectRows).obj next.model).property
    have same := congrArg (fun unit : RowImage.Strict (Assigned) next.model.rows => unit.1) arrow.property
    exact same⟩
  map_id object := Subtype.ext ((ReflectRows).map_id object.model)
  map_comp first next := Subtype.ext ((ReflectRows).map_comp first.val next.val)

/-- Literal collapse of witnesses is already a guarded denominator
and preserves the chosen seed rows by its definition. -/
def unit : Transformation (Nerve.identity (Full))
    ((reflect covers seed).comp (includeSeparated covers seed)) where
  component object := ⟨RoofLocalization.collapse covers object.model,rfl⟩
  natural arrow := Subtype.ext ((FullModelRowReflection.unit covers sortEq).natural arrow.val)

noncomputable def counit : Transformation ((includeSeparated covers seed).comp (reflect covers seed))
    (Nerve.identity (Sep)) where
  component object :=
    ⟨FullModelRowReflection.representative object.val.model, RowImage.Strict.ext object.property rfl⟩

  natural {_ target} _ :=
    Subtype.ext (ComponentRoofNerves.strict_eq_of_carrier covers target.property rfl)

theorem unit_marked (object : (Full).Obj) : Marked ((unit covers seed).component object) :=
  GuardedRoofComposition.collapse_denominator covers object.model

theorem counit_marked (object : (Sep).Obj) : SepMarked ((counit covers seed).component object) :=
  Denominator.ofInverse covers
    ⟨RoofLocalization.collapse covers object.val.model,
      FullModelRowReflection.representative_project object.val.model,
      FullModelRowReflection.project_representative object.val.model object.property⟩

theorem reflect_marked_iff {first next : (Full).Obj} (move : (Full).Hom first next) :
    Marked move ↔ SepMarked ((reflect covers seed).map move) :=
  GuardedRoofComposition.denominator_reflects covers move.val

theorem include_marked_iff {first next : (Sep).Obj} (move : (Sep).Hom first next) :
    SepMarked move ↔ Marked ((includeSeparated covers seed).map move) :=
  Iff.rfl

section Free

/-- The genuine relative free model of the covered union. -/
noncomputable def freeFull : (Full).Obj :=
  ⟨⟨CoverModels.free (sortEq := sortEq) covers seed,CoverModels.freeRows (sortEq := sortEq) covers seed,
    CoverModels.free_full covers seed⟩,
    ⟨CoverModels.unit (sortEq := sortEq) covers seed,RelativeModel.unitRows (Written) (Assigned)⟩⟩

noncomputable def freeSeparated : (Sep).Obj := (reflect covers seed).obj (freeFull covers seed)

theorem strict_initial (target : (Sep).Obj) :
    ∃ move : (Sep).Hom (freeSeparated covers seed) target,
      ∀ other : (Sep).Hom (freeSeparated covers seed) target, other = move := by
  obtain ⟨factor,⟨rows⟩,agrees,unique⟩ :=
    RelativeModel.initial (Written) (Assigned) (stage (sortEq := sortEq) covers).certificate.typed
      target.val.model.rows target.val.model.full.1 target.val.model.full.2 target.val.unit.1 target.val.unit.2
  let raw : (Raw).Hom (freeFull covers seed).model target.val.model := ⟨factor,rows⟩
  let adapted := (Raw).thenDo (FullModelRowReflection.representative (freeFull covers seed).model) raw
  refine ⟨⟨adapted,RowImage.Strict.ext target.property agrees⟩,?_⟩
  intro other
  let candidate := (Raw).thenDo (RoofLocalization.collapse covers (freeFull covers seed).model) other.val
  have same := unique candidate.carrier candidate.rows (congrArg Sigma.fst other.property)
  exact Subtype.ext (ComponentRoofNerves.strict_eq_of_carrier covers target.property same)

noncomputable def initialMap (target : (Sep).Obj) : (Sep).Hom (freeSeparated covers seed) target :=
  Classical.choose (strict_initial covers seed target)

noncomputable def initial : Initial (D := Sep) (freeSeparated covers seed) where
  arrow := initialMap covers seed
  unique target other := (Classical.choose_spec (strict_initial covers seed target)) other

end Free


section Stability

variable {A B D : (Sep).Obj}

private def separatedModel (object : (Sep).Obj) :
    (FullModelRowReflection.separatedCategory covers sortEq).Obj := ⟨object.val.model,object.property⟩

private theorem specified_unit {first next : (Full).Obj} (arrow : (Full).Hom first next) :
    composeMap first.unit.1 arrow.val.carrier = next.unit.1 :=
  congrArg (fun unit : RowImage.Strict (Assigned) next.model.rows => unit.1) arrow.property

/-- Even the chosen seed row map is pulled back. The strict triangles
use the genuine paired rows, including the original input data. -/
noncomputable def separatedPullback (first : (Sep).Hom A D) (next : (Sep).Hom B D) :
    Pullback (D := Sep) first next := by
  let a := separatedModel covers seed A
  let b := separatedModel covers seed B
  let d := separatedModel covers seed D
  let f : (FullModelRowReflection.separatedCategory covers sortEq).Hom a d := first.val
  let g : (FullModelRowReflection.separatedCategory covers sortEq).Hom b d := next.val
  let common := BackwardNormalization.pullback covers f g
  let commute := (specified_unit covers seed first).trans (specified_unit covers seed next).symm
  let seedMap := DiagramPullback.lift f.carrier g.carrier A.val.unit.1 B.val.unit.1 commute
  let seedRows := DemandInterpretation.Pullback.liftRows f.rows g.rows
    d.val.full.1.functional A.val.unit.2 B.val.unit.2 commute
  let object : (Sep).Obj := ⟨⟨common.val,⟨seedMap,seedRows⟩⟩,common.property⟩
  let left : (Sep).Hom object A :=
    ⟨BackwardNormalization.projectionLeft covers f g,RowImage.Strict.ext A.property rfl⟩
  let right : (Sep).Hom object B :=
    ⟨BackwardNormalization.projectionRight covers f g,RowImage.Strict.ext B.property rfl⟩
  let lift {P : (Sep).Obj} (p : (Sep).Hom P A) (q : (Sep).Hom P B)
      (square : (Sep).thenDo p first = (Sep).thenDo q next) : (Sep).Hom P object := by
    let choice := BackwardNormalization.lift covers f g (d := separatedModel covers seed P) p.val q.val (congrArg Subtype.val square)
    refine ⟨choice,RowImage.Strict.ext common.property ?_⟩
    apply DiagramMap.ext_components
    intro sort dim value
    apply Subtype.ext
    exact Prod.ext
      (congrArg (fun map => (map.component sort).apply value) (specified_unit covers seed p))
      (congrArg (fun map => (map.component sort).apply value) (specified_unit covers seed q))

  refine ⟨object,left,right,Subtype.ext (BackwardNormalization.pullback_square covers f g),
    lift,fun _ _ _ => rfl,fun _ _ _ => rfl,?_⟩
  intro P p q square other atLeft atRight
  exact Subtype.ext (BackwardNormalization.lift_unique covers f g (d := separatedModel covers seed P)
    p.val q.val (congrArg Subtype.val square) other.val (congrArg Subtype.val atLeft) (congrArg Subtype.val atRight))

noncomputable def hypercoverSystem : HypercoverSystem (D := Sep) SepMarked where
  identities model := Denominator.identity covers model.val.model
  composition first next := Denominator.compose covers first next
  isomorphisms inverse := inverse.elim fun actual =>
    Denominator.ofInverse covers ⟨actual.inv.val,congrArg Subtype.val actual.forward_inv,congrArg Subtype.val actual.inv_forward⟩
  baseChange {A B D} first next marked := by
    let f : (FullModelRowReflection.separatedCategory covers sortEq).Hom
      (separatedModel covers seed A) (separatedModel covers seed D) := first.val
    let g : (FullModelRowReflection.separatedCategory covers sortEq).Hom
      (separatedModel covers seed B) (separatedModel covers seed D) := next.val

    refine ⟨separatedPullback covers seed first next,?_⟩
    change Denominator covers (BackwardNormalization.projectionLeft covers f g)
    exact GuardedRoofComposition.separated_pullback_denominator covers f g marked

end Stability

section Derived

set_option hygiene false in
local notation "FreeSep" => freeSeparated covers seed
set_option hygiene false in
local notation "Slice" => GuardedDerivedInitiality.overCategory (D := Sep) FreeSep
set_option hygiene false in
local notation "SliceMarked" => GuardedDerivedInitiality.overCover (W := SepMarked)

noncomputable def mappingContraction (target : (Sep).Obj) :=
  GuardedDerivedInitiality.nerveContraction (initial covers seed) SepMarked
    ((hypercoverSystem covers seed).identities (FreeSep)) target

noncomputable def sectionHypercoverSystem : HypercoverSystem (D := Slice) SliceMarked :=
  GuardedDerivedInitiality.sliceSystem (hypercoverSystem covers seed)

noncomputable def sectionContraction {target : (Sep).Obj} (projection : (Sep).Hom target (FreeSep)) :=
  GuardedDerivedInitiality.nerveContraction
    (GuardedDerivedInitiality.overInitial (initial covers seed)) SliceMarked
    ((sectionHypercoverSystem covers seed).identities (GuardedDerivedInitiality.overIdentity (FreeSep)))
    (⟨target,projection⟩ : (Slice).Obj)

end Derived

section RawSlices

variable (base : (Sep).Obj)

set_option hygiene false in
local notation "FullSlice" => GuardedDerivedInitiality.overCategory (D := Full) base.val
set_option hygiene false in
local notation "SepSlice" => GuardedDerivedInitiality.overCategory (D := Sep) base
set_option hygiene false in
local notation "Included" => includeSeparated covers seed
set_option hygiene false in
local notation "Reflected" => reflect covers seed

private noncomputable def sliceFactor {source : (Full).Obj} (arrow : (Full).Hom source base.val) :
    (Sep).Hom ((Reflected).obj source) base :=
  ⟨(FullModelRowReflection.homBijection covers sortEq source.model ⟨base.val.model,base.property⟩).toImage arrow.val,
    RowImage.Strict.ext base.property (specified_unit covers seed arrow)⟩

def includeSlice : Functor SepSlice FullSlice where
  obj point := ⟨(Included).obj point.object,(Included).map point.projection⟩
  map move := ⟨(Included).map move.val,congrArg (Included).map move.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The strict slice over the separated relative free model can still
have arbitrary duplicate witnesses in its total models. This functor
normalizes those witnesses without changing any carrier, seed map,
or projection. -/
noncomputable def reflectSlice : Functor FullSlice SepSlice where
  obj point := ⟨(Reflected).obj point.object,sliceFactor covers seed base point.projection⟩
  map {first next} move := ⟨(Reflected).map move.val,by
    apply Subtype.ext
    apply ComponentRoofNerves.strict_eq_of_carrier covers base.property
    exact congrArg (fun arrow : (Full).Hom first.object base.val => arrow.val.carrier) move.property⟩
  map_id point := Subtype.ext ((Reflected).map_id point.object)
  map_comp one next := Subtype.ext ((Reflected).map_comp one.val next.val)

noncomputable def sliceUnit :
    Transformation (Nerve.identity FullSlice) ((reflectSlice covers seed base).comp (includeSlice covers seed base)) where
  component point := ⟨(unit covers seed).component point.object,by
    apply Subtype.ext
    exact (FullModelRowReflection.homBijection covers sortEq point.object.model
      ⟨base.val.model,base.property⟩).left_right point.projection.val⟩
  natural edge := Subtype.ext ((unit covers seed).natural edge.val)

noncomputable def sliceCounit :
    Transformation ((includeSlice covers seed base).comp (reflectSlice covers seed base)) (Nerve.identity SepSlice) where
  component point := ⟨(counit covers seed).component point.object,by
    apply Subtype.ext
    exact ComponentRoofNerves.strict_eq_of_carrier covers base.property rfl⟩
  natural edge := Subtype.ext ((counit covers seed).natural edge.val)

theorem reflect_slice_marked_iff {first next : (FullSlice).Obj} (move : (FullSlice).Hom first next) :
    GuardedDerivedInitiality.overCover (W := Marked) move ↔
      GuardedDerivedInitiality.overCover (W := SepMarked) ((reflectSlice covers seed base).map move) :=
  reflect_marked_iff covers seed move.val

theorem include_slice_marked_iff {first next : (SepSlice).Obj} (move : (SepSlice).Hom first next) :
    GuardedDerivedInitiality.overCover (W := SepMarked) move ↔
      GuardedDerivedInitiality.overCover (W := Marked) ((includeSlice covers seed base).map move) :=
  Iff.rfl

theorem sliceUnit_marked (point : (FullSlice).Obj) :
    GuardedDerivedInitiality.overCover (W := Marked) ((sliceUnit covers seed base).component point) :=
  unit_marked covers seed point.object

theorem sliceCounit_marked (point : (SepSlice).Obj) :
    GuardedDerivedInitiality.overCover (W := SepMarked) ((sliceCounit covers seed base).component point) :=
  counit_marked covers seed point.object

end RawSlices


section LocalDisplayed

variable (display : AdaptiveCoverRelativeElimination.Displayed covers (sortEq := sortEq) seed)

private noncomputable def originalLiftRows :
    DemandInterpretation.Map (Assigned) (display.rows.glue covers) display.originalLift := by
  apply Classical.choice
  apply (strict_iff covers).mpr
  intro level
  simp only [LocalMap,seed.restrict_glue covers level,display.rows.restrict_glue covers level]
  exact ⟨display.originalLiftRows level⟩

/-- The initial assigned row witness table and the coherent local
target tables determine this full object before separation. -/
noncomputable def displayedFull : (Full).Obj :=
  ⟨⟨display.carrier,display.rows.glue covers,display.glued_full⟩,
    ⟨display.originalLift,originalLiftRows covers seed display⟩⟩

noncomputable def displayedSeparated : (Sep).Obj :=
  (reflect covers seed).obj (displayedFull covers seed display)

/-- Taking input images forces the exact seeded triangle from the
checked carrier triangle, including for duplicated local witnesses. -/
noncomputable def displayedProjection :
    (Sep).Hom (displayedSeparated covers seed display) (freeSeparated covers seed) := by
  let raw : (Raw).Hom (displayedFull covers seed display).model (freeFull covers seed).model :=
    ⟨display.projection,display.gluedProjection⟩
  refine ⟨(ReflectRows).map raw,RowImage.Strict.ext (freeSeparated covers seed).property ?_⟩
  exact display.overOriginal

noncomputable def displayedSectionContraction :=
  sectionContraction covers seed (displayedProjection covers seed display)

/-- The centre of the cocycle contraction is exactly the already
verified assembled dependent section on the underlying total diagram. -/
theorem center_is_local_elimination :
    (initialMap covers seed (displayedSeparated covers seed display)).val.carrier = display.sectionMap := by
  let raw : (Raw).Hom (freeFull covers seed).model (displayedFull covers seed display).model :=
    ⟨display.sectionMap,display.gluedSection⟩
  let chosen : (Sep).Hom (freeSeparated covers seed) (displayedSeparated covers seed display) :=
    ⟨(ReflectRows).map raw,RowImage.Strict.ext (displayedSeparated covers seed display).property display.section_seed⟩
  exact congrArg (fun move => move.val.carrier) (((initial covers seed).unique _ chosen).symm)

/-- The actual full displayed total model remains available with
arbitrary duplicate witnesses in the strict slice. Only the base
uses its separated presentation. -/
noncomputable def fullDisplayedProjection :
    (Full).Hom (displayedFull covers seed display) (freeSeparated covers seed).val := by
  let raw : (Raw).Hom (displayedFull covers seed display).model (freeFull covers seed).model :=
    ⟨display.projection,display.gluedProjection⟩
  exact ⟨(Raw).thenDo raw (RoofLocalization.collapse covers (freeFull covers seed).model),
    RowImage.Strict.ext (freeSeparated covers seed).property display.overOriginal⟩

noncomputable def fullDisplayed :
    (GuardedDerivedInitiality.overCategory (D := Full) (freeSeparated covers seed).val).Obj :=
  ⟨displayedFull covers seed display,fullDisplayedProjection covers seed display⟩

theorem reflect_full_displayed :
    (reflectSlice covers seed (freeSeparated covers seed)).obj (fullDisplayed covers seed display) =
      (⟨displayedSeparated covers seed display,displayedProjection covers seed display⟩ :
        (GuardedDerivedInitiality.overCategory (D := Sep) (freeSeparated covers seed)).Obj) := by
  have projectionExact :
      sliceFactor covers seed (freeSeparated covers seed) (fullDisplayedProjection covers seed display) =
        displayedProjection covers seed display :=
    Subtype.ext (ComponentRoofNerves.strict_eq_of_carrier covers (freeSeparated covers seed).property rfl)
  exact congrArg (fun projection : (Sep).Hom (displayedSeparated covers seed display) (freeSeparated covers seed) =>
    (⟨displayedSeparated covers seed display,projection⟩ :
      (GuardedDerivedInitiality.overCategory (D := Sep) (freeSeparated covers seed)).Obj)) projectionExact

/-- The selected centre has the literal graph of the glued dependent
section after packing into the displayed split motive. -/
theorem center_is_split_graph :
    composeMap (initialMap covers seed (displayedSeparated covers seed display)).val.carrier
      (SplitMotive.pack display.projection) = display.eliminate.graph :=
  (congrArg (fun map => composeMap map (SplitMotive.pack display.projection))
    (center_is_local_elimination covers seed display)).trans display.eliminate_graph.symm


end LocalDisplayed

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.AdaptiveCoverDerivedElimination
