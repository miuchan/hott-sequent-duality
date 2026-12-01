import CubicalSignatureGuardedRoofComposition
import CubicalSignatureFunctionalRoofCylinders

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedHomotopyInversion

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Transformation Inverse)
open BrownDenominators (UniformLeg)
open GuardedRoofComposition (Denominator composeRoof composeMove composeMove_id composeMove_comp)
open ReflectedEndpointRoofs (mixedLift mixed_lift_unique projectLeft projectRight)
open RoofFillerIndependence (BareRoof)
open RoofNerves

universe m u v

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
local notation "Faces" => Cofibrations.original
set_option hygiene false in
local notation "Roofs(" a "," b ")" => ComponentRoofNerves.roofCategory covers a b
set_option hygiene false in
local infixl:70 " ≫ₘ " => (ModelCat).thenDo

variable {X A B D : Models}

/-- A strict algebra homotopy uses a full model with two strict
    sections. The actual carrier projection has uniform cube fills.
    Its strict sections already ensure coverage of admitted rows. -/
structure GuardedHomotopy (endpoints : Bool → (ModelCat).Hom A B) where
  cylinder : FunctionalRoofCylinders.CertifiedHomotopy covers Faces endpoints
  uniform : UniformLeg cylinder.cylinder.projection.carrier Faces

namespace GuardedHomotopy

variable {endpoints : Bool → (ModelCat).Hom A B} (homotopy : GuardedHomotopy covers endpoints)

theorem denominator : Denominator covers homotopy.cylinder.cylinder.projection :=
  ⟨⟨homotopy.uniform⟩,Denominator.rows_of_split covers (homotopy.cylinder.cylinder.ends false)
    (homotopy.cylinder.cylinder.over false)⟩

/-- A cylinder with strict sections requires no independent coverage
    proof. Chosen face fills are read from its uniform operation. -/
def ofStrictCylinder (apex : Models) (projection : (ModelCat).Hom apex A)
    (uniform : UniformLeg projection.carrier Faces)
    (ends : Bool → (ModelCat).Hom A apex) (split : ∀ side, ends side ≫ₘ projection = (ModelCat).id A)
    (evaluation : (ModelCat).Hom apex B) (reads : ∀ side, ends side ≫ₘ evaluation = endpoints side) :
    GuardedHomotopy covers endpoints :=
  ⟨⟨⟨apex,projection,fun sort => (uniform sort).lifts,ends,split⟩,evaluation,reads⟩,uniform⟩

def reflexive (arrow : (ModelCat).Hom A B) : GuardedHomotopy covers (fun _ => arrow) :=
  ofStrictCylinder covers A ((ModelCat).id A) (UniformLeg.identity A.carrier Faces)
    (fun _ => (ModelCat).id A) (fun _ => rfl) arrow (fun _ => rfl)

/-- An original certified cylinder whose apex and source are table
    models acquires uniform fills on its exact original projection. -/
noncomputable def ofTableCylinder (original : FunctionalRoofCylinders.CertifiedHomotopy covers Faces endpoints)
    (apexTables : TableUniformRoofs.HasTables covers original.cylinder.apex)
    (sourceTables : TableUniformRoofs.HasTables covers A) : GuardedHomotopy covers endpoints :=
  ⟨original, Classical.choice (TableUniformRoofs.uniformLeg_of_tableModels covers apexTables sourceTables
    original.cylinder.projection.carrier ⟨original.cylinder.lifts⟩)⟩

/-- Pull back the cylinder along an arbitrary strict map, keeping
    the exact guarded laws of the paired full model. -/
noncomputable def precompose (change : (ModelCat).Hom X A) :
    GuardedHomotopy covers (fun side => change ≫ₘ endpoints side) where
  cylinder :=
    ⟨homotopy.cylinder.cylinder.pull covers Faces change,
      projectRight covers change homotopy.cylinder.cylinder.projection ≫ₘ homotopy.cylinder.evaluate,
      fun side =>
        (congrArg (fun map => map ≫ₘ homotopy.cylinder.evaluate)
          (homotopy.cylinder.cylinder.pulled_end_right covers Faces change side)).trans
        (congrArg ((ModelCat).thenDo change) (homotopy.cylinder.reads side))⟩
  uniform := UniformLeg.pullback _ homotopy.uniform change.carrier

def postcompose (change : (ModelCat).Hom B D) :
    GuardedHomotopy covers (fun side => endpoints side ≫ₘ change) where
  cylinder := ⟨homotopy.cylinder.cylinder,homotopy.cylinder.evaluate ≫ₘ change,
    fun side => congrArg (fun map => map ≫ₘ change) (homotopy.cylinder.reads side)⟩
  uniform := homotopy.uniform

def roof : (Roofs(A,B)).Obj :=
  ⟨⟨⟨homotopy.cylinder.cylinder.apex,homotopy.cylinder.cylinder.projection,homotopy.cylinder.evaluate,
      ⟨fun sort => (homotopy.uniform sort).lifts⟩⟩,⟨homotopy.uniform⟩⟩,
    (denominator covers homotopy).rows⟩

def endpoint (side : Bool) :
    (Roofs(A,B)).Hom (GuardedRoofComposition.graphRoof covers (endpoints side)) (roof covers homotopy) :=
  ⟨homotopy.cylinder.cylinder.ends side,homotopy.cylinder.cylinder.over side,homotopy.cylinder.reads side⟩

def endpointPath :
    Nerve.EdgePath (Roofs(A,B)) (GuardedRoofComposition.graphRoof covers (endpoints false))
      (GuardedRoofComposition.graphRoof covers (endpoints true)) :=
  .thenPath (.edge (endpoint covers homotopy false)) (.backward (endpoint covers homotopy true))

end GuardedHomotopy

/-- Postcomposition changes the right leg literally. It retains
    each chosen strict refinement and all the original left-leg data. -/
def post (arrow : (ModelCat).Hom A B) : Functor (Roofs(X,A)) (Roofs(X,B)) where
  obj roof := ⟨⟨⟨roof.val.val.apex,roof.val.val.left,roof.val.val.right ≫ₘ arrow,roof.val.val.certified⟩,
    roof.val.property⟩,roof.property⟩
  map move := ⟨move.value,move.left,congrArg (fun leg => leg ≫ₘ arrow) move.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem post_id : post covers (X := X) ((ModelCat).id A) = Nerve.identity (Roofs(X,A)) := rfl

theorem post_comp (first : (ModelCat).Hom A B) (next : (ModelCat).Hom B D) :
    post covers (X := X) (first ≫ₘ next) = (post covers first).comp (post covers next) := rfl

section HorizontalLaws

variable {first first' : (Roofs(X,A)).Obj} {next next' : (Roofs(A,B)).Obj}
  (left : (Roofs(X,A)).Hom first first') (right : (Roofs(A,B)).Hom next next')

/-- Horizontal refinement commutes with each actual row projection. -/
private theorem horizontal_projects_left :
    (composeMove covers left right).value ≫ₘ projectLeft covers first'.val.val.right next'.val.val.left =
      projectLeft covers first.val.val.right next.val.val.left ≫ₘ left.value := rfl

private theorem horizontal_projects_right :
    (composeMove covers left right).value ≫ₘ projectRight covers first'.val.val.right next'.val.val.left =
      projectRight covers first.val.val.right next.val.val.left ≫ₘ right.value := rfl

end HorizontalLaws

namespace GuardedHomotopy

variable {endpoints : Bool → (ModelCat).Hom A B} (homotopy : GuardedHomotopy covers endpoints)

set_option hygiene false in
local notation "H" => GuardedHomotopy.roof covers homotopy

set_option hygiene false in
local notation "Composed(" prior ")" => composeRoof covers prior (H)

/-- Compose every incoming roof with the one fixed certified
    homotopy roof, including all its higher refinement data. -/
noncomputable def paired (source : Models) : Functor (Roofs(source,A)) (Roofs(source,B)) where
  obj roof := Composed(roof)
  map move := composeMove covers move ((Roofs(A,B)).id (H))
  map_id roof := composeMove_id covers roof (H)
  map_comp first next :=
    composeMove_comp covers first next ((Roofs(A,B)).id (H)) ((Roofs(A,B)).id (H))

variable (incoming : (Roofs(X,A)).Obj) (side : Bool)

set_option hygiene false in
local notation "Right(" prior ")" => (prior).val.val.right
set_option hygiene false in
local notation "Proj" => homotopy.cylinder.cylinder.projection
set_option hygiene false in
local notation "End(" bit ")" => homotopy.cylinder.cylinder.ends bit

private theorem section_square :
    (ModelCat).id incoming.val.val.apex ≫ₘ Right(incoming) =
      (Right(incoming) ≫ₘ End(side)) ≫ₘ (Proj) :=
  (congrArg ((ModelCat).thenDo Right(incoming)) (homotopy.cylinder.cylinder.over side)).symm

/-- The actual graph section into the paired model gives a
    refinement from right postcomposition to the common roof. -/
noncomputable def toPaired :
    (Roofs(X,B)).Hom ((post covers (endpoints side)).obj incoming) (Composed(incoming)) :=
  ⟨mixedLift covers Right(incoming) (Proj)
      ((ModelCat).id incoming.val.val.apex) (Right(incoming) ≫ₘ End(side))
      (section_square covers homotopy incoming side),rfl,
    congrArg ((ModelCat).thenDo Right(incoming)) (homotopy.cylinder.reads side)⟩

variable {incoming} {next : (Roofs(X,A)).Obj}

theorem toPaired_natural (move : (Roofs(X,A)).Hom incoming next) :
    (Roofs(X,B)).thenDo ((post covers (endpoints side)).map move) (toPaired covers homotopy next side) =
      (Roofs(X,B)).thenDo (toPaired covers homotopy incoming side) ((paired covers homotopy X).map move) := by
  apply BareRoof.Arrow.ext covers Faces
  let mark := (((paired covers homotopy X).map move).value)
  let left := ((post covers (endpoints side)).map move).value ≫ₘ (toPaired covers homotopy next side).value
  let right := (toPaired covers homotopy incoming side).value ≫ₘ mark
  let nextLeft := projectLeft covers Right(next) (Proj)
  let nextRight := projectRight covers Right(next) (Proj)
  let before := fun (arrow : (ModelCat).Hom incoming.val.val.apex A) => arrow ≫ₘ End(side)
  have corner : move.value ≫ₘ Right(next) = Right(incoming) := move.right
  have liftSquare :
      move.value ≫ₘ Right(next) = (Right(incoming) ≫ₘ End(side)) ≫ₘ (Proj) :=
    corner.trans (section_square covers homotopy incoming side)
  have leftToLeft : left ≫ₘ nextLeft = move.value := rfl
  have leftToRight : left ≫ₘ nextRight = (Right(incoming) ≫ₘ End(side)) := congrArg before corner
  have rightToLeft : right ≫ₘ nextLeft = move.value :=
    congrArg ((ModelCat).thenDo (toPaired covers homotopy incoming side).value)
      (horizontal_projects_left covers move ((Roofs(A,B)).id (H)))
  have rightToRight : right ≫ₘ nextRight = (Right(incoming) ≫ₘ End(side)) :=
    congrArg ((ModelCat).thenDo (toPaired covers homotopy incoming side).value)
      (horizontal_projects_right covers move ((Roofs(A,B)).id (H)))
  exact (mixed_lift_unique covers Right(next) (Proj) move.value (Right(incoming) ≫ₘ End(side)) liftSquare
    left leftToLeft leftToRight).trans
    (mixed_lift_unique covers Right(next) (Proj) move.value (Right(incoming) ≫ₘ End(side)) liftSquare
      right rightToLeft rightToRight).symm

noncomputable def endpointComparison (source : Models) :
    Transformation (post covers (X := source) (endpoints side)) (paired covers homotopy source) where
  component incoming := toPaired covers homotopy incoming side
  natural := toPaired_natural covers homotopy side

/-- At every simplicial degree, either strict endpoint action is
    compared with the identical common paired-roof action. -/
noncomputable def postHomotopy (source : Models) :
    Nerve.SimplicialHomotopy (post covers (X := source) (endpoints side)) (paired covers homotopy source) :=
  Nerve.transformationHomotopy (endpointComparison covers homotopy side source)

section Ordinary

variable {E : SortCategory.{u,v}} (F : Functor (ModelCat) E)
  (inverts : ∀ {a b : Models} (map : (ModelCat).Hom a b), Denominator covers map → Inverse (F.map map))

include homotopy inverts in
/-- Every strict functor inverting the guarded denominators
    identifies the actual endpoints of this cylinder. -/
theorem images_equal : F.map (endpoints false) = F.map (endpoints true) := by
  let project := homotopy.cylinder.cylinder.projection
  let eval := homotopy.cylinder.evaluate
  let start := homotopy.cylinder.cylinder.ends false
  let last := homotopy.cylinder.cylinder.ends true
  have sections (side : Bool) :
      E.thenDo (F.map (homotopy.cylinder.cylinder.ends side)) (F.map project) = E.id (F.obj A) :=
    (F.map_comp _ _).symm.trans
      ((congrArg F.map (homotopy.cylinder.cylinder.over side)).trans (F.map_id _))
  have endpoints_read (side : Bool) :
      E.thenDo (F.map (homotopy.cylinder.cylinder.ends side)) (F.map eval) = F.map (endpoints side) :=
    (F.map_comp _ _).symm.trans (congrArg F.map (homotopy.cylinder.reads side))
  have same : F.map start = F.map last :=
    Inverse.cancel_right (inverts project (denominator covers homotopy))
      ((sections false).trans (sections true).symm)
  exact (endpoints_read false).symm.trans
    ((congrArg (fun leg => E.thenDo leg (F.map eval)) same).trans (endpoints_read true))

end Ordinary

end GuardedHomotopy

/-- The inverse need only satisfy its triangle equations through
    actual row-preserving, uniformly certified homotopy cylinders. -/
structure HomotopyInverse (arrow : (ModelCat).Hom A B) where
  inv : (ModelCat).Hom B A
  unit : GuardedHomotopy covers (fun side => if side then (ModelCat).id A else arrow ≫ₘ inv)
  counit : GuardedHomotopy covers (fun side => if side then (ModelCat).id B else inv ≫ₘ arrow)

namespace HomotopyInverse

variable {arrow : (ModelCat).Hom A B} (witness : HomotopyInverse covers arrow)

section AllDegrees

variable (source : Models)

set_option hygiene false in
local notation "Forward" => post covers (X := source) arrow
set_option hygiene false in
local notation "Reverse" => post covers (X := source) witness.inv

/-- The forward and reverse strict actions are homotopy inverses on
    all roof nerves with a fixed source, via two common paired models. -/
noncomputable def unit_start :
    Nerve.SimplicialHomotopy ((Forward).comp (Reverse)) (witness.unit.paired covers source) :=
  witness.unit.postHomotopy covers false source

noncomputable def unit_end :
    Nerve.SimplicialHomotopy (Nerve.identity (Roofs(source,A))) (witness.unit.paired covers source) :=
  witness.unit.postHomotopy covers true source

noncomputable def counit_start :
    Nerve.SimplicialHomotopy ((Reverse).comp (Forward)) (witness.counit.paired covers source) :=
  witness.counit.postHomotopy covers false source

noncomputable def counit_end :
    Nerve.SimplicialHomotopy (Nerve.identity (Roofs(source,B))) (witness.counit.paired covers source) :=
  witness.counit.postHomotopy covers true source

end AllDegrees

variable {E : SortCategory.{u,v}} (F : Functor (ModelCat) E)
  (inverts : ∀ {a b : Models} (map : (ModelCat).Hom a b), Denominator covers map → Inverse (F.map map))

/-- Inverting the guarded denominator class already inverts every
    displayed row-preserving homotopy equivalence. The inverse is
    exactly the image of the original strict inverse map. -/
def inverseIn : Inverse (F.map arrow) where
  inv := F.map witness.inv
  forward_inv := (F.map_comp _ _).symm.trans
    ((witness.unit.images_equal covers F inverts).trans (F.map_id _))
  inv_forward := (F.map_comp _ _).symm.trans
    ((witness.counit.images_equal covers F inverts).trans (F.map_id _))

noncomputable def ambientInverse : Inverse ((RoofLocalization.graph covers Faces).map arrow) :=
  inverseIn covers witness (RoofLocalization.graph covers Faces)
    (fun map denominator => RoofLocalization.graph_inverts covers Faces map
      (fun sort => (Classical.choice denominator.uniform sort).lifts))

theorem ambient_inverse_exact :
    (ambientInverse covers witness).inv = (RoofLocalization.graph covers Faces).map witness.inv := rfl

end HomotopyInverse

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedHomotopyInversion
