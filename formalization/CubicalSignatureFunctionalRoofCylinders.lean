import CubicalSignatureAdaptiveRoofPathComparison
import CubicalSignatureAdaptiveReflectedEndpointRoofs

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FunctionalRoofCylinders

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Inverse)
open RoofNerves
open ReflectedEndpointRoofs (mixedPullback projectLeft projectRight mixedLift)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations)

set_option hygiene false in
local notation "Models" => Model covers sortEq

set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

set_option hygiene false in
local notation "Roofs(" a "," b ")" => WholeRoof (sortEq := sortEq) covers cof (Model.rows a) (Model.rows b)

set_option hygiene false in
local notation "RoofCat(" a "," b ")" => wholeCategory covers cof (Model.rows a) (Model.rows b) sortEq

/-- A certified cylinder uses an actual full model. Both sections
    retain the literal assigned rows as well as the carrier. -/
structure Cylinder (source : Models) where
  apex : Models
  projection : (ModelCat).Hom apex source
  lifts : LeftLeg cof projection.carrier
  ends : Bool → (ModelCat).Hom source apex
  over : ∀ side, (ModelCat).thenDo (ends side) projection = (ModelCat).id source

namespace Cylinder

variable {source : Models} (cylinder : Cylinder covers cof source)

/-- Pulling back a split certified cylinder uses the actual paired
    rows and preserves the existing full model laws. -/
noncomputable def pull {newBase : Models} (change : (ModelCat).Hom newBase source) :
    Cylinder covers cof newBase where
  apex := mixedPullback covers change cylinder.projection
  projection := projectLeft covers change cylinder.projection
  lifts := ReflectedEndpointRoofs.mixed_left_certified covers cof change cylinder.projection cylinder.lifts
  ends side := mixedLift covers change cylinder.projection ((ModelCat).id newBase)
    ((ModelCat).thenDo change (cylinder.ends side))
    (((ModelCat).id_then change).trans
      (((ModelCat).then_id change).symm.trans
        ((congrArg ((ModelCat).thenDo change) (cylinder.over side).symm).trans
          ((ModelCat).assoc change (cylinder.ends side) cylinder.projection).symm)))
  over _ := rfl

theorem pulled_end_right {newBase : Models} (change : (ModelCat).Hom newBase source) (side : Bool) :
    (ModelCat).thenDo ((cylinder.pull covers cof change).ends side)
      (projectRight covers change cylinder.projection) =
      (ModelCat).thenDo change (cylinder.ends side) :=
  rfl

theorem pulled_commutes {newBase : Models} (change : (ModelCat).Hom newBase source)
    (separated : RowSeparated source.rows) :
    (ModelCat).thenDo (cylinder.pull covers cof change).projection change =
      (ModelCat).thenDo (projectRight covers change cylinder.projection) cylinder.projection :=
  ReflectedEndpointRoofs.mixed_square covers change cylinder.projection separated

theorem pulled_separated {newBase : Models} (change : (ModelCat).Hom newBase source)
    (left : RowSeparated newBase.rows) (right : RowSeparated cylinder.apex.rows) :
    RowSeparated ((cylinder.pull covers cof change).apex.rows) := by
  intro op first next same
  have onLeft : first.left = next.left := left first.left next.left
    (fun slot => congrArg (fun pair => pair.val.1) (same slot))
  have onRight : first.right = next.right := right first.right next.right
    (fun slot => congrArg (fun pair => pair.val.2) (same slot))
  cases first
  cases next
  cases onLeft
  cases onRight
  rfl

end Cylinder

section Paths

variable {D : SortCategory.{m+1,m}} {first next last span : D.Obj}

private abbrev PathCat (D : SortCategory.{m+1,m}) := Nerve.PathClass.category D

private def edgeClass (move : D.Hom first next) : (PathCat D).Hom first next :=
  Quot.mk _ (.edge move)

private def edgeInverse (move : D.Hom first next) : Inverse (edgeClass move) :=
  ⟨Quot.mk _ (.backward move),Quot.sound (.cancel move),Quot.sound (.cancelBackward move)⟩

private theorem edge_comp (left : D.Hom first next) (right : D.Hom next last) :
    (PathCat D).thenDo (edgeClass left) (edgeClass right) = edgeClass (D.thenDo left right) :=
  Quot.sound (.triangle left right)

private theorem bridge_class (left : D.Hom first span) (right : D.Hom next span) (comparison : D.Hom span last) :
    (PathCat D).thenDo (edgeClass left) (edgeInverse right).inv =
      (PathCat D).thenDo (edgeClass (D.thenDo left comparison)) (edgeInverse (D.thenDo right comparison)).inv := by
  symm
  rw [← edge_comp left comparison, Inverse.inverse_comp (edgeInverse right) (edgeInverse comparison)
    (edgeInverse (D.thenDo right comparison)) (edge_comp right comparison)]
  let K := PathCat D
  let l := edgeClass left
  let r := (edgeInverse right).inv
  let move := edgeClass comparison
  let backward := (edgeInverse comparison).inv
  calc
    K.thenDo (K.thenDo l move) (K.thenDo backward r) =
      K.thenDo l (K.thenDo move (K.thenDo backward r)) := K.assoc _ _ _
    _ = K.thenDo l (K.thenDo (K.thenDo move backward) r) :=
      congrArg (K.thenDo l) (K.assoc _ _ _).symm
    _ = K.thenDo l (K.thenDo (K.id span) r) :=
      congrArg (fun arrow => K.thenDo l (K.thenDo arrow r)) (edgeInverse comparison).forward_inv
    _ = K.thenDo l r := congrArg (K.thenDo l) (K.id_then _)

end Paths

section Mapping

variable {source target : Models} (endpoints : Bool → (ModelCat).Hom source target)

/-- A common-parameter evaluation can enter the roof mapping model
    once its actual full domain and certified projection are given. -/
structure CertifiedHomotopy where
  cylinder : Cylinder covers cof source
  evaluate : (ModelCat).Hom cylinder.apex target
  reads : ∀ side, (ModelCat).thenDo (cylinder.ends side) evaluate = endpoints side

namespace CertifiedHomotopy

variable (homotopy : CertifiedHomotopy covers cof endpoints)

def roof : Roofs(source,target) :=
  ⟨⟨homotopy.cylinder.apex.carrier,homotopy.cylinder.projection.carrier,homotopy.evaluate.carrier,
    homotopy.cylinder.lifts⟩,
  ⟨homotopy.cylinder.apex.rows,homotopy.cylinder.apex.full,homotopy.cylinder.projection.rows,homotopy.evaluate.rows⟩⟩

def graph (side : Bool) : Roofs(source,target) :=
  graphRoof (cof := cof) covers (endpoints side).rows source.full

/-- Each endpoint graph refines to the very same certified roof.
    Both of the refinement's exact row triangles are read from the
    strict structural equations of the cylinder. -/
def endpointRefinement (side : Bool) :
    (RoofCat(source,target)).Hom (graph covers cof endpoints side) (homotopy.roof covers cof endpoints) where
  value := (homotopy.cylinder.ends side).carrier
  carries := (homotopy.cylinder.ends side).rows
  left := congrArg (fun move : (ModelCat).Hom source source => move.carrier) (homotopy.cylinder.over side)
  right := congrArg (fun move : (ModelCat).Hom source target => move.carrier) (homotopy.reads side)
  leftRows op row := congrArg (fun move : (ModelCat).Hom source source => move.rows.row (op := op) row)
    (homotopy.cylinder.over side)
  rightRows op row := congrArg (fun move : (ModelCat).Hom source target => move.rows.row (op := op) row)
    (homotopy.reads side)

def endpointPath :
    Nerve.EdgePath (RoofCat(source,target)) (graph covers cof endpoints false) (graph covers cof endpoints true) :=
  .thenPath (.edge (homotopy.endpointRefinement covers cof endpoints false))
    (.backward (homotopy.endpointRefinement covers cof endpoints true))

include homotopy in
/-- A full certified cylinder equates the endpoint graphs in the
    actual original roof localization, with a specified nerve path. -/
theorem endpoints_same_roof_class :
    (RoofLocalization.graph covers cof).map (endpoints false) =
      (RoofLocalization.graph covers cof).map (endpoints true) :=
  Quot.sound (.trans (.step ⟨homotopy.endpointRefinement covers cof endpoints false⟩)
    (.reverse (.step ⟨homotopy.endpointRefinement covers cof endpoints true⟩)))

section SeparatedPaths

variable (sourceSeparated : RowSeparated source.rows)
  (cylinderSeparated : RowSeparated homotopy.cylinder.apex.rows)

set_option hygiene false in
local notation "Separated" => separatedCategory covers cof source.rows target.rows sortEq

private def separatedGraph (side : Bool) : (Separated).Obj :=
  ⟨graph covers cof endpoints side,fun same =>
    sourceSeparated _ _ (fun slot => congrArg (fun key => key.inputs slot) same)⟩

private def separatedRoof : (Separated).Obj :=
  ⟨homotopy.roof covers cof endpoints,fun same =>
    cylinderSeparated _ _ (fun slot => congrArg (fun key => key.inputs slot) same)⟩

/-- With input-separated source and cylinder, the path already lives
    in the actual separated-apex roof category. -/
def separatedPath :
    Nerve.EdgePath (Separated)
      (separatedGraph covers cof endpoints sourceSeparated false)
      (separatedGraph covers cof endpoints sourceSeparated true) := by
  let middle := separatedRoof covers cof endpoints homotopy cylinderSeparated
  let lower : (Separated).Hom (separatedGraph covers cof endpoints sourceSeparated false) middle :=
    homotopy.endpointRefinement covers cof endpoints false
  let upper : (Separated).Hom (separatedGraph covers cof endpoints sourceSeparated true) middle :=
    homotopy.endpointRefinement covers cof endpoints true
  exact .thenPath (.edge lower) (.backward upper)

theorem separated_path_forget :
    (homotopy.separatedPath covers cof endpoints sourceSeparated cylinderSeparated).map
      (includeSeparated covers cof source.rows target.rows) = homotopy.endpointPath covers cof endpoints :=
  rfl

end SeparatedPaths

/-- An actual refinement of full cylinders, preserving the two
    sections, the projection, and evaluation as strict row maps. -/
structure Comparison (first next : CertifiedHomotopy covers cof endpoints) where
  value : (ModelCat).Hom first.cylinder.apex next.cylinder.apex
  onBase : (ModelCat).thenDo value next.cylinder.projection = first.cylinder.projection
  onEvaluation : (ModelCat).thenDo value next.evaluate = first.evaluate
  onEnds : ∀ side, (ModelCat).thenDo (first.cylinder.ends side) value = next.cylinder.ends side

namespace Comparison

variable {first next : CertifiedHomotopy covers cof endpoints}
  (move : Comparison covers cof endpoints first next)

def roofRefinement :
    (RoofCat(source,target)).Hom (first.roof covers cof endpoints) (next.roof covers cof endpoints) where
  value := move.value.carrier
  carries := move.value.rows
  left := congrArg (fun arrow : (ModelCat).Hom first.cylinder.apex source => arrow.carrier) move.onBase
  right := congrArg (fun arrow : (ModelCat).Hom first.cylinder.apex target => arrow.carrier) move.onEvaluation
  leftRows op row :=
    congrArg (fun arrow : (ModelCat).Hom first.cylinder.apex source => arrow.rows.row (op := op) row) move.onBase
  rightRows op row :=
    congrArg (fun arrow : (ModelCat).Hom first.cylinder.apex target => arrow.rows.row (op := op) row) move.onEvaluation

theorem refines_endpoint (side : Bool) :
    (RoofCat(source,target)).thenDo (first.endpointRefinement covers cof endpoints side)
      (move.roofRefinement covers cof endpoints) = next.endpointRefinement covers cof endpoints side := by
  apply WholeHom.ext covers
  · exact congrArg (fun arrow : (ModelCat).Hom source next.cylinder.apex => arrow.carrier) (move.onEnds side)
  · intro op row
    exact congrArg (fun arrow : (ModelCat).Hom source next.cylinder.apex => arrow.rows.row (op := op) row)
      (move.onEnds side)

include move in
/-- Strict cylinder refinement preserves the relative path class in
    the actual roof nerve, with the two endpoint roofs kept fixed. -/
theorem endpoint_pathClass_eq :
    (Quot.mk _ (first.endpointPath covers cof endpoints) :
      Nerve.PathClass (RoofCat(source,target)) (graph covers cof endpoints false) (graph covers cof endpoints true)) =
    Quot.mk _ (next.endpointPath covers cof endpoints) := by
  have same := bridge_class
    (D := RoofCat(source,target))
    (first.endpointRefinement covers cof endpoints false)
    (first.endpointRefinement covers cof endpoints true)
    (move.roofRefinement covers cof endpoints)
  rw [move.refines_endpoint covers cof endpoints false,move.refines_endpoint covers cof endpoints true] at same
  exact same

end Comparison

end CertifiedHomotopy

end Mapping

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FunctionalRoofCylinders
