import CubicalSignatureGuardedDerivedInitiality

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FullGuardedDerivedInitiality

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Transformation)
open GuardedRoofComposition (Denominator)
open OperationalHypercovers (Pullback Cocycle)
open ReflectedEndpointRoofs (mixedPullback projectLeft projectRight mixedLift mixed_square mixed_lift_unique)
open RoofNerves

universe m u v

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) {sortEq : DecidableEq J.Obj} (seed : Diagram.{m,m,m} J)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "Raw" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "Sep" => GuardedDerivedInitiality.category covers (sortEq := sortEq) seed
set_option hygiene false in
local notation "Rows" => FullModelRowReflection.reflect covers sortEq

/-- All full strict realizations of the signature over the chosen seed. -/
structure Seeded where
  model : Models
  unit : DiagramMap seed model.carrier

def category : SortCategory.{m+1,m} where
  Obj := Seeded covers (sortEq := sortEq) seed
  Hom first next := {arrow : (Raw).Hom first.model next.model // composeMap first.unit arrow.carrier = next.unit}
  id first := ⟨(Raw).id first.model,rfl⟩
  thenDo first next := ⟨(Raw).thenDo first.val next.val,
    (congrArg (fun map => composeMap map next.val.carrier) first.property).trans next.property⟩
  id_then arrow := Subtype.ext ((Raw).id_then arrow.val)
  then_id arrow := Subtype.ext ((Raw).then_id arrow.val)
  assoc first next last := Subtype.ext ((Raw).assoc first.val next.val last.val)

set_option hygiene false in
local notation "Full" => category covers (sortEq := sortEq) seed

def cover {first next : (Full).Obj} (arrow : (Full).Hom first next) : Prop := Denominator covers arrow.val

set_option hygiene false in
local notation "W" => cover covers (sortEq := sortEq) seed

def includeSeparated : Functor (Sep) (Full) where
  obj object := ⟨object.model.val,object.unit⟩
  map arrow := ⟨arrow.val,arrow.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def reflect : Functor (Full) (Sep) where
  obj object := ⟨(Rows).obj object.model,object.unit⟩
  map arrow := ⟨(Rows).map arrow.val,arrow.property⟩
  map_id object := Subtype.ext ((Rows).map_id object.model)
  map_comp first next := Subtype.ext ((Rows).map_comp first.val next.val)

/-- The literal collapse retains the seed and is natural on every
strict row function, even with duplicate source and target witnesses. -/
def unit : Transformation (Nerve.identity (Full))
    ((reflect covers seed).comp (includeSeparated covers seed)) where
  component object := ⟨RoofLocalization.collapse covers object.model,rfl⟩
  natural arrow := Subtype.ext ((FullModelRowReflection.unit covers sortEq).natural arrow.val)

theorem unit_marked (object : (Full).Obj) : W ((unit covers seed).component object) :=
  GuardedRoofComposition.collapse_denominator covers object.model

theorem reflect_marked_iff {first next : (Full).Obj} (arrow : (Full).Hom first next) :
    W arrow ↔ GuardedDerivedInitiality.cover covers seed ((reflect covers seed).map arrow) :=
  GuardedRoofComposition.denominator_reflects covers arrow.val

theorem include_marked_iff {first next : (Sep).Obj} (arrow : (Sep).Hom first next) :
    GuardedDerivedInitiality.cover covers seed arrow ↔ W ((includeSeparated covers seed).map arrow) :=
  Iff.rfl

/-- The pair construction keeps both original witness functions. It
is an exact pullback when its common model is separated. -/
noncomputable def pullback {X Y : (Full).Obj} (Z : (Sep).Obj)
    (first : (Full).Hom X ((includeSeparated covers seed).obj Z))
    (next : (Full).Hom Y ((includeSeparated covers seed).obj Z)) :
    Pullback (D := Full) first next := by
  let common := mixedPullback covers first.val next.val
  let unit := DiagramPullback.lift first.val.carrier next.val.carrier X.unit Y.unit
    (first.property.trans next.property.symm)
  let object : (Full).Obj := ⟨common,unit⟩
  let left : (Full).Hom object X := ⟨projectLeft covers first.val next.val,rfl⟩
  let right : (Full).Hom object Y := ⟨projectRight covers first.val next.val,rfl⟩
  let lift {A : (Full).Obj} (f : (Full).Hom A X) (g : (Full).Hom A Y)
      (square : (Full).thenDo f first = (Full).thenDo g next) : (Full).Hom A object := by
    let agree : (Raw).thenDo f.val first.val = (Raw).thenDo g.val next.val := congrArg Subtype.val square
    let value := mixedLift covers first.val next.val f.val g.val agree
    refine ⟨value,?_⟩
    apply DiagramMap.ext_components
    intro sort d point
    apply Subtype.ext
    exact Prod.ext
      (congrArg (fun map => (map.component sort).apply point) f.property)
      (congrArg (fun map => (map.component sort).apply point) g.property)
  exact ⟨object,left,right,Subtype.ext (mixed_square covers first.val next.val Z.model.property),
    lift,fun _ _ _ => rfl,fun _ _ _ => rfl,fun f g agrees candidate atLeft atRight =>
      Subtype.ext (mixed_lift_unique covers first.val next.val f.val g.val (congrArg Subtype.val agrees)
        candidate.val (congrArg Subtype.val atLeft) (congrArg Subtype.val atRight))⟩

theorem pullback_marked {X Y : (Full).Obj} (Z : (Sep).Obj)
    (first : (Full).Hom X ((includeSeparated covers seed).obj Z))
    (next : (Full).Hom Y ((includeSeparated covers seed).obj Z)) (marked : W next) :
    W ((pullback covers seed Z first next).left) :=
  Denominator.pullback covers first.val marked


/-- On separated models the collapse has an actual inverse preserving
the seed. Its component retains the original witness function. -/
noncomputable def counit :
    Transformation ((includeSeparated covers seed).comp (reflect covers seed)) (Nerve.identity (Sep)) where
  component object := ⟨FullModelRowReflection.representative object.model.val,rfl⟩
  natural arrow := Subtype.ext ((FullModelRowReflection.counit covers sortEq).natural arrow.val)

theorem counit_marked (object : (Sep).Obj) :
    GuardedDerivedInitiality.cover covers seed ((counit covers seed).component object) :=
  Denominator.ofInverse covers
    ⟨RoofLocalization.collapse covers object.model.val,
      FullModelRowReflection.representative_project object.model.val,
      FullModelRowReflection.project_representative object.model.val object.model.property⟩

section NormalizeApex

variable {X Y : (Sep).Obj}

set_option hygiene false in
local notation "Included" => includeSeparated covers seed
set_option hygiene false in
local notation "Reflected" => reflect covers seed
set_option hygiene false in
local notation "MarkedSep" => GuardedDerivedInitiality.cover covers (sortEq := sortEq) seed
set_option hygiene false in
local notation "SepRoof" => Cocycle.category (D := Sep) MarkedSep X Y
set_option hygiene false in
local notation "FullRoof" => Cocycle.category (D := Full) W ((Included).obj X) ((Included).obj Y)

private noncomputable def normalizeLeg {apex : (Full).Obj} {target : (Sep).Obj}
    (arrow : (Full).Hom apex ((Included).obj target)) :
    (Sep).Hom ((Reflected).obj apex) target :=
  ⟨(FullModelRowReflection.homBijection covers sortEq apex.model target.model).toImage arrow.val,arrow.property⟩

private theorem factor_leg {apex : (Full).Obj} {target : (Sep).Obj}
    (arrow : (Full).Hom apex ((Included).obj target)) :
    (Full).thenDo ((unit covers seed).component apex) ((Included).map (normalizeLeg covers seed arrow)) = arrow :=
  Subtype.ext ((FullModelRowReflection.homBijection covers sortEq apex.model target.model).left_right arrow.val)

private theorem normalize_leg_marked {apex : (Full).Obj} {target : (Sep).Obj}
    (arrow : (Full).Hom apex ((Included).obj target)) (marked : W arrow) :
    MarkedSep (normalizeLeg covers seed arrow) := by
  apply Denominator.right_factor covers
    (p := ((unit covers seed).component apex).val)
    { component := fun sort => Map.identityMap (apex.model.carrier.carrier sort)
      split := fun _ {_} _ => rfl }
  change W ((Full).thenDo ((unit covers seed).component apex) ((Included).map (normalizeLeg covers seed arrow)))
  rw [factor_leg covers seed arrow]
  exact marked

private theorem normalize_commutes {A B : (Full).Obj} {target : (Sep).Obj}
    (map : (Full).Hom A B) (first : (Full).Hom A ((Included).obj target))
    (next : (Full).Hom B ((Included).obj target)) (triangle : (Full).thenDo map next = first) :
    (Sep).thenDo ((Reflected).map map) (normalizeLeg covers seed next) = normalizeLeg covers seed first := by
  apply Subtype.ext
  apply ComponentRoofNerves.strict_eq_of_carrier covers target.model.property
  exact congrArg (fun arrow : (Full).Hom A ((Included).obj target) => arrow.val.carrier) triangle

noncomputable def normalizeApex : Functor FullRoof SepRoof where
  obj roof := ⟨(Reflected).obj roof.apex,normalizeLeg covers seed roof.left,normalizeLeg covers seed roof.right,
    normalize_leg_marked covers seed roof.left roof.cover⟩
  map move := ⟨(Reflected).map move.value,normalize_commutes covers seed move.value _ _ move.left,
    normalize_commutes covers seed move.value _ _ move.right⟩
  map_id roof := Cocycle.Refinement.ext _ ((Reflected).map_id roof.apex)
  map_comp one two := Cocycle.Refinement.ext _ ((Reflected).map_comp one.value two.value)

def includeApex : Functor SepRoof FullRoof where
  obj roof := ⟨(Included).obj roof.apex,(Included).map roof.left,(Included).map roof.right,roof.cover⟩
  map move := ⟨(Included).map move.value,congrArg (Included).map move.left,congrArg (Included).map move.right⟩
  map_id roof := Cocycle.Refinement.ext _ ((Included).map_id roof.apex)
  map_comp one two := Cocycle.Refinement.ext _ ((Included).map_comp one.value two.value)

noncomputable def normalizeUnit :
    Transformation (Nerve.identity FullRoof)
      ((normalizeApex covers seed).comp (includeApex covers seed)) where
  component roof := ⟨(unit covers seed).component roof.apex,
    factor_leg covers seed roof.left,factor_leg covers seed roof.right⟩
  natural move := Cocycle.Refinement.ext _ ((unit covers seed).natural move.value)

noncomputable def normalizeApexHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity FullRoof)
      ((normalizeApex covers seed).comp (includeApex covers seed)) :=
  Nerve.transformationHomotopy (normalizeUnit covers seed)

end NormalizeApex


section ChangeEndpoints

variable {D : SortCategory.{u,v}} (marked : ∀ {A B : D.Obj}, D.Hom A B → Prop)
  (combine : ∀ {A B E : D.Obj} {first : D.Hom A B} {next : D.Hom B E},
    marked first → marked next → marked (D.thenDo first next))
  {X Y A B : D.Obj} (leftEndpoint : D.Hom X A) (rightEndpoint : D.Hom Y B) (leftMarked : marked leftEndpoint)

set_option hygiene false in
local notation "Old" => Cocycle.category (D := D) marked X Y
set_option hygiene false in
local notation "New" => Cocycle.category (D := D) marked A B
local infixl:67 " ≫ " => D.thenDo

def push : Functor Old New where
  obj roof := ⟨roof.apex,roof.left ≫ leftEndpoint,roof.right ≫ rightEndpoint,combine roof.cover leftMarked⟩
  map move := ⟨move.value,(D.assoc _ _ _).symm.trans (congrArg (fun leg => leg ≫ leftEndpoint) move.left),
    (D.assoc _ _ _).symm.trans (congrArg (fun leg => leg ≫ rightEndpoint) move.right)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

set_option hygiene false in
local notation "Push" => push marked combine leftEndpoint rightEndpoint leftMarked

variable (first : ∀ roof : (New).Obj,
    { data : Pullback leftEndpoint roof.left // marked data.left })
  (second : ∀ roof : (New).Obj,
    { data : Pullback (D.thenDo (first roof).val.right roof.right) rightEndpoint // marked data.left })

private def restoredRoof (roof : (New).Obj) : (Old).Obj :=
  let early := (first roof).val
  let late := (second roof).val
  ⟨late.apex,late.left ≫ early.left,late.right,combine (second roof).property (first roof).property⟩

private def middle (roof : (New).Obj) : D.Hom (restoredRoof marked combine leftEndpoint rightEndpoint first second roof).apex roof.apex :=
  (second roof).val.left ≫ (first roof).val.right

private def restoration (roof : (New).Obj) :
    (New).Hom ((Push).obj (restoredRoof marked combine leftEndpoint rightEndpoint first second roof)) roof where
  value := middle marked combine leftEndpoint rightEndpoint first second roof
  left := by
    change ((second roof).val.left ≫ (first roof).val.right) ≫ roof.left =
      ((second roof).val.left ≫ (first roof).val.left) ≫ leftEndpoint
    rw [D.assoc, ← (first roof).val.square, ← D.assoc]
  right := (D.assoc _ _ _).trans (second roof).val.square

variable {source : (Old).Obj} {roof : (New).Obj} (edge : (New).Hom ((Push).obj source) roof)

private def liftFirst : D.Hom source.apex (first roof).val.apex :=
  (first roof).val.lift source.left edge.value edge.left.symm

private theorem lift_first_right :
    liftFirst marked combine leftEndpoint rightEndpoint leftMarked first edge ≫ (first roof).val.right = edge.value :=
  (first roof).val.lift_right _ _ _

private def liftSecond : D.Hom source.apex (second roof).val.apex :=
  (second roof).val.lift (liftFirst marked combine leftEndpoint rightEndpoint leftMarked first edge) source.right
    ((D.assoc _ _ _).symm.trans
      ((congrArg (fun leg => leg ≫ roof.right) (lift_first_right marked combine leftEndpoint rightEndpoint leftMarked first edge)).trans edge.right))

private def liftRefinement :
    (Old).Hom source (restoredRoof marked combine leftEndpoint rightEndpoint first second roof) where
  value := liftSecond marked combine leftEndpoint rightEndpoint leftMarked first second edge
  left := (D.assoc _ _ _).symm.trans
    ((congrArg (fun leg => leg ≫ (first roof).val.left) ((second roof).val.lift_left _ _ _)).trans
      ((first roof).val.lift_left _ _ _))
  right := (second roof).val.lift_right _ _ _

private theorem lift_refinement_exact :
    (New).thenDo ((Push).map (liftRefinement marked combine leftEndpoint rightEndpoint leftMarked first second edge))
      (restoration marked combine leftEndpoint rightEndpoint leftMarked first second roof) = edge := by
  apply Cocycle.Refinement.ext marked
  change liftSecond marked combine leftEndpoint rightEndpoint leftMarked first second edge ≫
    ((second roof).val.left ≫ (first roof).val.right) = edge.value

  have firstProjection :
      liftSecond marked combine leftEndpoint rightEndpoint leftMarked first second edge ≫ (second roof).val.left =
        liftFirst marked combine leftEndpoint rightEndpoint leftMarked first edge :=
    (second roof).val.lift_left _ _ _
  exact (D.assoc _ _ _).symm.trans
    ((congrArg (fun move => move ≫ (first roof).val.right) firstProjection).trans
      (lift_first_right marked combine leftEndpoint rightEndpoint leftMarked first edge))

private theorem lift_refinement_unique
    (other : (Old).Hom source (restoredRoof marked combine leftEndpoint rightEndpoint first second roof))
    (mediates : (New).thenDo ((Push).map other) (restoration marked combine leftEndpoint rightEndpoint leftMarked first second roof) = edge) :
    other = liftRefinement marked combine leftEndpoint rightEndpoint leftMarked first second edge := by
  apply Cocycle.Refinement.ext marked
  have firstUnique : other.value ≫ (second roof).val.left = liftFirst marked combine leftEndpoint rightEndpoint leftMarked first edge :=
    (first roof).val.unique _ _ _ _
      ((D.assoc _ _ _).trans other.left)
      ((D.assoc _ _ _).trans (congrArg Cocycle.Refinement.value mediates))
  exact (second roof).val.unique _ _ _ _ firstUnique other.right

private theorem restoration_injective
    {one two : (Old).Hom source (restoredRoof marked combine leftEndpoint rightEndpoint first second roof)}
    (comparison : (New).thenDo ((Push).map one) (restoration marked combine leftEndpoint rightEndpoint leftMarked first second roof) =
      (New).thenDo ((Push).map two) (restoration marked combine leftEndpoint rightEndpoint leftMarked first second roof)) :
    one = two :=
  (lift_refinement_unique marked combine leftEndpoint rightEndpoint leftMarked first second _ one comparison).trans
    (lift_refinement_unique marked combine leftEndpoint rightEndpoint leftMarked first second _ two rfl).symm

def pull : Functor New Old where
  obj := restoredRoof marked combine leftEndpoint rightEndpoint first second
  map {source target} edge := liftRefinement marked combine leftEndpoint rightEndpoint leftMarked first second
    ((New).thenDo (restoration marked combine leftEndpoint rightEndpoint leftMarked first second source) edge)
  map_id roof := by
    apply restoration_injective marked combine leftEndpoint rightEndpoint leftMarked first second
    rw [lift_refinement_exact, (Push).map_id, (New).id_then, (New).then_id]

  map_comp {start pivot target} one two := by
    let comparison := restoration marked combine leftEndpoint rightEndpoint leftMarked first second
    let liftMap' {source target : (New).Obj} (edge : (New).Hom source target) :=
      liftRefinement marked combine leftEndpoint rightEndpoint leftMarked first second ((New).thenDo (comparison source) edge)
    have reads {source target : (New).Obj} (edge : (New).Hom source target) :
        (New).thenDo ((Push).map (liftMap' edge)) (comparison target) = (New).thenDo (comparison source) edge :=
      lift_refinement_exact marked combine leftEndpoint rightEndpoint leftMarked first second _
    change liftMap' ((New).thenDo one two) = (Old).thenDo (liftMap' one) (liftMap' two)
    apply restoration_injective marked combine leftEndpoint rightEndpoint leftMarked first second
    change (New).thenDo ((Push).map (liftMap' ((New).thenDo one two))) (comparison target) =
      (New).thenDo ((Push).map ((Old).thenDo (liftMap' one) (liftMap' two))) (comparison target)
    calc
      _ = (New).thenDo (comparison start) ((New).thenDo one two) := reads _
      _ = (New).thenDo ((New).thenDo (comparison start) one) two := ((New).assoc _ _ _).symm
      _ = (New).thenDo ((New).thenDo ((Push).map (liftMap' one)) (comparison pivot)) two :=
        congrArg (fun move => (New).thenDo move two) (reads one).symm
      _ = (New).thenDo ((Push).map (liftMap' one)) ((New).thenDo (comparison pivot) two) :=
        (New).assoc _ _ _
      _ = (New).thenDo ((Push).map (liftMap' one))
          ((New).thenDo ((Push).map (liftMap' two)) (comparison target)) :=
        congrArg ((New).thenDo ((Push).map (liftMap' one))) (reads two).symm
      _ = _ := ((New).assoc _ _ _).symm.trans
        (congrArg (fun move => (New).thenDo move (comparison target)) ((Push).map_comp _ _).symm)

set_option hygiene false in
local notation "Pull" => pull marked combine leftEndpoint rightEndpoint leftMarked first second

def restoreCounit : Transformation ((Pull).comp (Push)) (Nerve.identity New) where
  component := restoration marked combine leftEndpoint rightEndpoint leftMarked first second
  natural _ := lift_refinement_exact marked combine leftEndpoint rightEndpoint leftMarked first second _

def restoreUnit : Transformation (Nerve.identity Old) ((Push).comp (Pull)) where
  component roof := liftRefinement marked combine leftEndpoint rightEndpoint leftMarked first second ((New).id ((Push).obj roof))

  natural {source target} edge := by
    let comparison := restoration marked combine leftEndpoint rightEndpoint leftMarked first second
    let insert (vertex : (Old).Obj) :=
      liftRefinement marked combine leftEndpoint rightEndpoint leftMarked first second ((New).id ((Push).obj vertex))
    have reads (vertex : (Old).Obj) :
        (New).thenDo ((Push).map (insert vertex)) (comparison ((Push).obj vertex)) = (New).id ((Push).obj vertex) :=
      lift_refinement_exact marked combine leftEndpoint rightEndpoint leftMarked first second _
    let value := (Pull).map ((Push).map edge)
    have through :
        (New).thenDo ((Push).map value) (comparison ((Push).obj target)) =
          (New).thenDo (comparison ((Push).obj source)) ((Push).map edge) :=
      lift_refinement_exact marked combine leftEndpoint rightEndpoint leftMarked first second _
    change (Old).thenDo edge (insert target) = (Old).thenDo (insert source) value
    apply restoration_injective marked combine leftEndpoint rightEndpoint leftMarked first second
    change (New).thenDo ((Push).map ((Old).thenDo edge (insert target))) (comparison ((Push).obj target)) =
      (New).thenDo ((Push).map ((Old).thenDo (insert source) value)) (comparison ((Push).obj target))

    have leftEquality :
        (New).thenDo ((Push).map ((Old).thenDo edge (insert target))) (comparison ((Push).obj target)) =
          (Push).map edge := by
      exact (congrArg (fun move => (New).thenDo move (comparison ((Push).obj target))) ((Push).map_comp _ _)).trans
        (((New).assoc _ _ _).trans
          ((congrArg ((New).thenDo ((Push).map edge)) (reads target)).trans ((New).then_id _)))
    have rightEquality :
        (New).thenDo ((Push).map ((Old).thenDo (insert source) value)) (comparison ((Push).obj target)) =
          (Push).map edge := by
      exact (congrArg (fun move => (New).thenDo move (comparison ((Push).obj target))) ((Push).map_comp _ _)).trans
        (((New).assoc _ _ _).trans
          ((congrArg ((New).thenDo ((Push).map (insert source))) through).trans
            (((New).assoc _ _ _).symm.trans
              ((congrArg (fun move => (New).thenDo move ((Push).map edge)) (reads source)).trans ((New).id_then _)))))
    exact leftEquality.trans rightEquality.symm

end ChangeEndpoints


section ActualEndpoints

open GuardedDerivedInitiality (Initial)

variable (source target : (Full).Obj)

set_option hygiene false in
local notation "Included" => includeSeparated covers seed
set_option hygiene false in
local notation "Reflected" => reflect covers seed
set_option hygiene false in
local notation "Source" => (Reflected).obj source
set_option hygiene false in
local notation "Target" => (Reflected).obj target
set_option hygiene false in
local notation "ImageSource" => (Included).obj (Source)
set_option hygiene false in
local notation "ImageTarget" => (Included).obj (Target)
set_option hygiene false in
local notation "SourceCollapse" => ((unit covers seed).component source)
set_option hygiene false in
local notation "TargetCollapse" => ((unit covers seed).component target)
set_option hygiene false in
local notation "Compose" => Denominator.compose covers
set_option hygiene false in
local notation "Covered" => unit_marked covers seed source
set_option hygiene false in
local notation "FullRoof" => Cocycle.category (D := Full) W source target
set_option hygiene false in
local notation "ImageRoof" => Cocycle.category (D := Full) W ImageSource ImageTarget
set_option hygiene false in
local notation "MarkedSep" => GuardedDerivedInitiality.cover covers (sortEq := sortEq) seed
set_option hygiene false in
local notation "SepRoof" => Cocycle.category (D := Sep) MarkedSep Source Target

noncomputable def firstPullback (roof : (ImageRoof).Obj) :
    { data : Pullback (D := Full) (SourceCollapse) roof.left // W data.left } :=
  ⟨pullback covers seed (Source) (SourceCollapse) roof.left,pullback_marked covers seed (Source) (SourceCollapse) roof.left roof.cover⟩

noncomputable def secondPullback (roof : (ImageRoof).Obj) :
    { data : Pullback (D := Full)
      ((Full).thenDo (firstPullback covers seed source target roof).val.right roof.right) (TargetCollapse) // W data.left } :=
  let above := (Full).thenDo (firstPullback covers seed source target roof).val.right roof.right
  ⟨pullback covers seed (Target) above (TargetCollapse),
    pullback_marked covers seed (Target) above (TargetCollapse) (unit_marked covers seed target)⟩

set_option hygiene false in
local notation "First" => firstPullback covers seed source target
set_option hygiene false in
local notation "Second" => secondPullback covers seed source target

noncomputable def pushEndpoints : Functor FullRoof ImageRoof :=
  push W (Compose) (SourceCollapse) (TargetCollapse) (Covered)

noncomputable def pullEndpoints : Functor ImageRoof FullRoof :=
  pull W (Compose) (SourceCollapse) (TargetCollapse) (Covered) First Second

set_option hygiene false in
local notation "Push" => pushEndpoints covers seed source target
set_option hygiene false in
local notation "Pull" => pullEndpoints covers seed source target

noncomputable def endpointUnit :
    Nerve.SimplicialHomotopy (Nerve.identity FullRoof) ((Push).comp (Pull)) :=
  Nerve.transformationHomotopy (restoreUnit W (Compose) (SourceCollapse) (TargetCollapse) (Covered) First Second)

noncomputable def endpointCounit :
    Nerve.SimplicialHomotopy ((Pull).comp (Push)) (Nerve.identity ImageRoof) :=
  Nerve.transformationHomotopy (restoreCounit W (Compose) (SourceCollapse) (TargetCollapse) (Covered) First Second)

set_option hygiene false in
local notation "Normalize" => normalizeApex covers seed (X := Source) (Y := Target)
set_option hygiene false in
local notation "Include" => includeApex covers seed (X := Source) (Y := Target)

/-- The original roofs retain duplicate witnesses on both endpoint
legs, while reflecting them and their apices gives separated roofs. -/
noncomputable def normalizeRoofs : Functor FullRoof SepRoof := (Push).comp (Normalize)

noncomputable def restoreRoofs : Functor SepRoof FullRoof := (Include).comp (Pull)

noncomputable def normalizationHomotopy :

    Nerve.SimplicialHomotopy ((Push).comp (Pull))
      ((normalizeRoofs covers seed source target).comp (restoreRoofs covers seed source target)) := by
  let collapse := normalizeUnit covers seed (X := Source) (Y := Target)
  let move : Transformation ((Push).comp (Pull))
      ((normalizeRoofs covers seed source target).comp (restoreRoofs covers seed source target)) := {
    component roof := (Pull).map (collapse.component ((Push).obj roof))
    natural edge := ((Pull).map_comp _ _).symm.trans
      ((congrArg (Pull).map (collapse.natural ((Push).map edge))).trans ((Pull).map_comp _ _)) }
  exact Nerve.transformationHomotopy move

variable (initial : Initial (D := Sep) (Source))

set_option hygiene false in
local notation "MarkIdentity" => Denominator.identity covers (Source).model.val
set_option hygiene false in
local notation "SepConstant" => GuardedDerivedInitiality.constantCocycle initial MarkedSep (MarkIdentity) (Target)

/-- The constant diagram after restoring the actual endpoint witnesses. -/
noncomputable def originalCenter : (FullRoof).Obj :=
  (restoreRoofs covers seed source target).obj
    (GuardedDerivedInitiality.centerCocycle initial MarkedSep (MarkIdentity) (Target))

noncomputable def originalConstant : Functor FullRoof FullRoof :=
  ((normalizeRoofs covers seed source target).comp (SepConstant)).comp (restoreRoofs covers seed source target)

theorem original_constant_map {first next : (FullRoof).Obj} (edge : (FullRoof).Hom first next) :
    (originalConstant covers seed source target initial).map edge =
      (FullRoof).id (originalCenter covers seed source target initial) :=
  (restoreRoofs covers seed source target).map_id _


noncomputable def contractionHomotopy :
    Nerve.SimplicialHomotopy (originalConstant covers seed source target initial)
      ((normalizeRoofs covers seed source target).comp (restoreRoofs covers seed source target)) := by
  let before := normalizeRoofs covers seed source target
  let after := restoreRoofs covers seed source target
  let contract := GuardedDerivedInitiality.contractCocycles initial MarkedSep (MarkIdentity) (Target)
  let move : Transformation (originalConstant covers seed source target initial) (before.comp after) := {
    component roof := after.map (contract.component (before.obj roof))
    natural edge := (after.map_comp _ _).symm.trans
      ((congrArg after.map (contract.natural (before.map edge))).trans (after.map_comp _ _)) }
  exact Nerve.transformationHomotopy move

/-- These three simplicial homotopies exhibit the contraction of the
entire fixed-endpoint guarded cocycle nerve, in every finite degree. -/
structure Contraction (initial : Initial (D := Sep) (Source)) where
  restore : Nerve.SimplicialHomotopy (Nerve.identity FullRoof) ((Push).comp (Pull))
  normalize : Nerve.SimplicialHomotopy ((Push).comp (Pull))
    ((normalizeRoofs covers seed source target).comp (restoreRoofs covers seed source target))
  contract : Nerve.SimplicialHomotopy (originalConstant covers seed source target initial)
    ((normalizeRoofs covers seed source target).comp (restoreRoofs covers seed source target))

noncomputable def contractFullRoofs : Contraction covers seed source target initial :=
  ⟨endpointUnit covers seed source target,normalizationHomotopy covers seed source target,
    contractionHomotopy covers seed source target initial⟩

end ActualEndpoints

section CanonicalSource

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "GeometricSeed" => Signature.Domains.seed C (Written).domains seed
set_option hygiene false in
local notation "Compiled" => MultiSortedBoundaries.canonicalTheory (Signature.Presentation.lower C (Written)) (GeometricSeed)
set_option hygiene false in
local notation "Canonical" => CanonicalDisplayed.canonical (Compiled) (GeometricSeed)

variable (typed : ConsequentLaws.Typed (C := C) (Written))

/-- The original canonical model, with its entire family of row
witnesses and all written computation laws. -/
noncomputable def freeFull : (Full).Obj :=
  ⟨⟨Canonical,(Written).model C seed,
    ⟨(Compiled).canonical_full (GeometricSeed),ConsequentLaws.canonical_computes (Written) seed typed⟩⟩,
    ((Compiled).canonicalSeed (GeometricSeed)).map⟩

theorem free_full_reflects :
    (reflect covers seed).obj (freeFull covers seed typed) = GuardedDerivedInitiality.free covers seed typed :=
  rfl

noncomputable def freeFullRoofContraction (target : (Full).Obj) :
    Contraction covers seed (freeFull covers seed typed) target (GuardedDerivedInitiality.freeInitial covers seed typed) :=
  contractFullRoofs covers seed (freeFull covers seed typed) target (GuardedDerivedInitiality.freeInitial covers seed typed)

end CanonicalSource

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FullGuardedDerivedInitiality
