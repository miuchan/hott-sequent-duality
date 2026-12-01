import CubicalSignatureFunctionalRoofCubes

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FunctionalRoofCylinders.Cubes.Refinement

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Transformation)
open RoofNerves
open Squares.Refinement (Axis MarkedSquare Incidence Position productMap)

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
local infixl:70 " ≫ₘ " => (ModelCat).thenDo

variable {source : Models}

private theorem axis_ext {first next : Cylinder covers cof source} {left right : Axis covers cof first next}
    (same : left.value = right.value) : left = right := by
  cases left
  cases right
  cases same
  rfl

section CubeMap

variable {X X' Y Y' Z Z' : Cylinder covers cof source}
  (moveX : Axis covers cof X X') (moveY : Axis covers cof Y Y') (moveZ : Axis covers cof Z Z')

/-- The first two refined axes give a strict refinement of the
    grouped plane cylinder, with exactly its two diagonal sections. -/
noncomputable def planeAxis : Axis covers cof (plane covers cof X Y) (plane covers cof X' Y') where
  value := productMap covers cof moveX moveY
  over := Squares.Refinement.product_over covers cof moveX moveY
  ends i := Squares.Refinement.product_corner covers cof moveX moveY i i

/-- The actual three-coordinate strict refinement, using the pair
    row map twice. -/
noncomputable def cubeMap : (ModelCat).Hom (apex covers cof X Y Z) (apex covers cof X' Y' Z') :=
  productMap covers cof (planeAxis covers cof moveX moveY) moveZ

theorem cube_over :
    cubeMap covers cof moveX moveY moveZ ≫ₘ projection covers cof X' Y' Z' =
      projection covers cof X Y Z :=
  Squares.Refinement.product_over covers cof (planeAxis covers cof moveX moveY) moveZ

private theorem cube_maps_ext {origin : Models} {left right : (ModelCat).Hom origin (apex covers cof X' Y' Z')}
    (planeEq : left ≫ₘ Squares.leftProjection covers cof (plane covers cof X' Y') Z' =
      right ≫ₘ Squares.leftProjection covers cof (plane covers cof X' Y') Z')
    (lastEq : left ≫ₘ Squares.rightProjection covers cof (plane covers cof X' Y') Z' =
      right ≫ₘ Squares.rightProjection covers cof (plane covers cof X' Y') Z') : left = right := by
  apply Strict.ext covers
  · apply DiagramMap.ext_components
    intro sort _ value
    exact Subtype.ext (Prod.ext
      (congrArg (fun arrow => (arrow.carrier.component sort).apply value) planeEq)
      (congrArg (fun arrow => (arrow.carrier.component sort).apply value) lastEq))
  · intro op row
    have onPlane := congrArg (fun arrow => arrow.rows.row (op := op) row) planeEq
    have onLast := congrArg (fun arrow => arrow.rows.row (op := op) row) lastEq
    change (left.rows.row row).left = (right.rows.row row).left at onPlane
    change (left.rows.row row).right = (right.rows.row row).right at onLast
    generalize left.rows.row row = leftRow at *
    generalize right.rows.row row = rightRow at *
    cases leftRow
    cases rightRow
    cases onPlane
    cases onLast
    rfl

theorem cube_corner (x y z : Bool) :
    corner covers cof X Y Z x y z ≫ₘ cubeMap covers cof moveX moveY moveZ =
      corner covers cof X' Y' Z' x y z :=
  cube_maps_ext covers cof
    (Squares.Refinement.product_corner covers cof moveX moveY x y)
    (moveZ.ends z)

theorem face_xy_natural (z : Bool) :
    faceXY covers cof X Y Z z ≫ₘ cubeMap covers cof moveX moveY moveZ =
      productMap covers cof moveX moveY ≫ₘ faceXY covers cof X' Y' Z' z :=
  Squares.Refinement.product_horizontal covers cof (planeAxis covers cof moveX moveY) moveZ z

theorem face_xz_natural (y : Bool) :
    faceXZ covers cof X Y Z y ≫ₘ cubeMap covers cof moveX moveY moveZ =
      productMap covers cof moveX moveZ ≫ₘ faceXZ covers cof X' Y' Z' y := by
  apply cube_maps_ext covers cof
  · exact congrArg (fun arrow => Squares.leftProjection covers cof X Z ≫ₘ arrow)
      (Squares.Refinement.product_horizontal covers cof moveX moveY y)
  · rfl

theorem face_yz_natural (x : Bool) :
    faceYZ covers cof X Y Z x ≫ₘ cubeMap covers cof moveX moveY moveZ =
      productMap covers cof moveY moveZ ≫ₘ faceYZ covers cof X' Y' Z' x := by
  apply cube_maps_ext covers cof
  · exact congrArg (fun arrow => Squares.leftProjection covers cof Y Z ≫ₘ arrow)
      (Squares.Refinement.product_vertical covers cof moveX moveY x)
  · rfl

theorem cube_id (x y z : Cylinder covers cof source) :
    cubeMap covers cof (Axis.identity covers cof x) (Axis.identity covers cof y) (Axis.identity covers cof z) =
      (ModelCat).id (apex covers cof x y z) := by
  have first : planeAxis covers cof (Axis.identity covers cof x) (Axis.identity covers cof y) =
      Axis.identity covers cof (plane covers cof x y) :=
    axis_ext covers cof (Squares.Refinement.product_id covers cof x y)
  unfold cubeMap
  rw [first]
  exact Squares.Refinement.product_id covers cof (plane covers cof x y) z

theorem cube_comp {X'' Y'' Z'' : Cylinder covers cof source}
    (nextX : Axis covers cof X' X'') (nextY : Axis covers cof Y' Y'') (nextZ : Axis covers cof Z' Z'') :
    cubeMap covers cof (moveX.comp covers cof nextX) (moveY.comp covers cof nextY) (moveZ.comp covers cof nextZ) =
      cubeMap covers cof moveX moveY moveZ ≫ₘ cubeMap covers cof nextX nextY nextZ := by
  have first : planeAxis covers cof (moveX.comp covers cof nextX) (moveY.comp covers cof nextY) =
      (planeAxis covers cof moveX moveY).comp covers cof (planeAxis covers cof nextX nextY) :=
    axis_ext covers cof (Squares.Refinement.product_comp covers cof moveX moveY nextX nextY)
  unfold cubeMap
  rw [first]
  exact Squares.Refinement.product_comp covers cof (planeAxis covers cof moveX moveY) moveZ
    (planeAxis covers cof nextX nextY) nextZ

end CubeMap

section MarkedCube

variable {target : Models} {X Y Z : Cylinder covers cof source}
  (fixed : Corner → (ModelCat).Hom source target)

set_option hygiene false in
local notation "Global" => wholeCategory covers cof source.rows target.rows sortEq

set_option hygiene false in
local infixl:70 " ≫ᵣ " => (Global).thenDo

/-- An evaluated triple uses one prescribed strict endpoint map for
    each corner, shared by all six face diagrams. -/
structure MarkedCube where
  value : (ModelCat).Hom (apex covers cof X Y Z) target
  reads : ∀ position, evaluatedCorner covers cof X Y Z value position = fixed position

private def toCenter : ∀ position, Incidence position .center
  | .corner x y => .cornerCenter x y
  | .horizontal y => .horizontalCenter y
  | .vertical x => .verticalCenter x
  | .center => .same .center

private theorem to_center_comp {first next : Position} (arrow : Incidence first next) :
    Incidence.category.thenDo arrow (toCenter next) = toCenter first := by
  cases arrow <;> rfl

namespace MarkedCube

variable (cube : MarkedCube covers cof (X := X) (Y := Y) (Z := Z) fixed)

noncomputable def homotopy (choose : Bool → Corner) :
    CertifiedHomotopy covers cof (fun i => fixed (choose i)) :=
  ⟨centralCylinderAt covers cof X Y Z choose,cube.value,fun i => cube.reads (choose i)⟩

noncomputable def roof : (Global).Obj :=
  (cube.homotopy covers cof fixed (fun _ => (false,false,false))).roof covers cof _

noncomputable def constantDiagram : Functor Incidence.category (Global) where
  obj _ := cube.roof covers cof fixed
  map _ := (Global).id (cube.roof covers cof fixed)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {horizontal vertical : Cylinder covers cof source} {position : Bool × Bool → Corner}
  (face : FaceCertificate covers cof X Y Z horizontal vertical position)

set_option hygiene false in
local notation "FaceFixed" => fun point => fixed (position point)

noncomputable def faceSquare : MarkedSquare covers cof (horizontal := horizontal) (vertical := vertical) FaceFixed where
  value := face.inclusion ≫ₘ cube.value
  agrees point := (congrArg (fun arrow => arrow ≫ₘ cube.value) (face.onCorners point.1 point.2)).trans
    (cube.reads (position point))

noncomputable def faceDiagram : Functor Incidence.category (Global) :=
  (cube.faceSquare covers cof fixed face).diagram covers cof FaceFixed

noncomputable def faceCenterComparison (choose : Bool → Bool × Bool) :
    CertifiedHomotopy.Comparison covers cof _
      ((cube.faceSquare covers cof fixed face).centerFor covers cof FaceFixed choose)
      (cube.homotopy covers cof fixed (fun side => position (choose side))) where
  value := face.inclusion
  onBase := face.over
  onEvaluation := rfl
  onEnds side := face.onCorners (choose side).1 (choose side).2

noncomputable def faceCenterMove :
    (Global).Hom ((cube.faceDiagram covers cof fixed face).obj .center) (cube.roof covers cof fixed) :=
  (cube.faceCenterComparison covers cof fixed face (fun _ => (false,false))).roofRefinement covers cof _

/-- Each face cone routes all regions through that face's actual
    center. The corner, edge and center readings are shared literally. -/
noncomputable def faceCone :
    Transformation (cube.faceDiagram covers cof fixed face) (cube.constantDiagram covers cof fixed) where
  component region :=
    ((cube.faceDiagram covers cof fixed face).map (toCenter region)) ≫ᵣ cube.faceCenterMove covers cof fixed face
  natural {_ next} arrow := by
    let diagram := cube.faceDiagram covers cof fixed face
    exact congrArg (fun move => move ≫ᵣ cube.faceCenterMove covers cof fixed face)
      ((diagram.map_comp arrow (toCenter next)).symm.trans (congrArg diagram.map (to_center_comp arrow)))

end MarkedCube
end MarkedCube

namespace ConeIncidence

universe u v w h

variable (D : SortCategory.{u,v})

abbrev Arrow (first next : Option D.Obj) : Type v :=
  match next with
  | .none => PUnit
  | .some b =>
    match first with
    | .some a => D.Hom a b
    | .none => PEmpty

private def identity : ∀ a, Arrow D a a
  | .some a => D.id a
  | .none => PUnit.unit

private def comp : ∀ {a b c}, Arrow D a b → Arrow D b c → Arrow D a c
  | .some _,.some _,.some _,first,next => D.thenDo first next
  | .none,.some _,_,first,_ => first.elim
  | _,.none,.some _,_,next => next.elim
  | _,_,.none,_,_ => PUnit.unit

/-- The given incidence category with one common terminal shape
    adjoined. Its maps to the new vertex represent the actual cones. -/
def category : SortCategory.{u,v} where
  Obj := Option D.Obj
  Hom := Arrow D
  id := identity D
  thenDo := comp D
  id_then {a b} arrow := by
    cases a <;> cases b
    all_goals first | exact D.id_then arrow | exact Subsingleton.elim _ _ | exact arrow.elim
  then_id {a b} arrow := by
    cases a <;> cases b
    all_goals first | exact D.then_id arrow | exact Subsingleton.elim _ _ | exact arrow.elim
  assoc {a b c d} first next last := by
    cases a <;> cases b <;> cases c <;> cases d
    all_goals first
      | exact D.assoc first next last
      | exact Subsingleton.elim _ _
      | exact first.elim
      | exact next.elim
      | exact last.elim

variable {D} {E : SortCategory.{w,h}}

def constant (D : SortCategory.{u,v}) (apex : E.Obj) : Functor D E where
  obj _ := apex
  map _ := E.id apex
  map_id _ := rfl
  map_comp _ _ := (E.id_then (E.id apex)).symm

variable {F G : Functor D E} {first next : E.Obj}

private def attachObject (F : Functor D E) (apex : E.Obj) : Option D.Obj → E.Obj
  | .some position => F.obj position
  | .none => apex

private def attachArrow (cone : Transformation F (constant D first)) :
    ∀ {a b}, Arrow D a b → E.Hom (attachObject F first a) (attachObject F first b)
  | .some _,.some _,arrow => F.map arrow
  | .some a,.none,_ => cone.component a
  | .none,.some _,arrow => arrow.elim
  | .none,.none,_ => E.id first

def attach (cone : Transformation F (constant D first)) : Functor (category D) E where
  obj := attachObject F first
  map := attachArrow cone
  map_id point := by cases point; exact rfl; exact F.map_id _
  map_comp {a b c} left right := by
    cases a <;> cases b <;> cases c
    all_goals first
      | exact F.map_comp left right
      | exact ((cone.natural left).trans (E.then_id _)).symm
      | exact (E.id_then _).symm
      | exact (E.then_id _).symm
      | exact left.elim
      | exact right.elim

/-- A strict square of cones extends to a natural transformation on
    the incidence category with its common apex retained. -/
def attachTransformation (left : Transformation F (constant D first))
    (right : Transformation G (constant D next)) (change : Transformation F G)
    (tip : E.Hom first next)
    (commutes : ∀ i, E.thenDo (left.component i) tip = E.thenDo (change.component i) (right.component i)) :
    Transformation (attach left) (attach right) where
  component
    | .some region => change.component region
    | .none => tip
  natural {a b} arrow := by
    cases a <;> cases b
    all_goals first
      | exact change.natural arrow
      | exact commutes _
      | exact (E.id_then tip).trans (E.then_id tip).symm
      | exact arrow.elim

end ConeIncidence

section CompatibleEvaluation

variable {target : Models} {X X' Y Y' Z Z' : Cylinder covers cof source}
  (moveX : Axis covers cof X X') (moveY : Axis covers cof Y Y') (moveZ : Axis covers cof Z Z')
  (fixed : Corner → (ModelCat).Hom source target)
  (first : MarkedCube covers cof (X := X) (Y := Y) (Z := Z) fixed)
  (next : MarkedCube covers cof (X := X') (Y := Y') (Z := Z') fixed)
  (agrees : cubeMap covers cof moveX moveY moveZ ≫ₘ next.value = first.value)

set_option hygiene false in
local notation "Global" => wholeCategory covers cof source.rows target.rows sortEq

set_option hygiene false in
local infixl:70 " ≫ᵣ " => (Global).thenDo

/-- An evaluation compatible with the whole-cube refinement inherits
    all eight previously fixed strict corner maps. -/
noncomputable def markRefinement (evaluate : (ModelCat).Hom (apex covers cof X' Y' Z') target)
    (preserves : cubeMap covers cof moveX moveY moveZ ≫ₘ evaluate = first.value) :
    MarkedCube covers cof (X := X') (Y := Y') (Z := Z') fixed where
  value := evaluate
  reads position :=
    (congrArg (fun move => move ≫ₘ evaluate)
      (cube_corner covers cof moveX moveY moveZ position.1 position.2.1 position.2.2)).symm.trans
      ((congrArg ((ModelCat).thenDo (corner covers cof X Y Z position.1 position.2.1 position.2.2)) preserves).trans
        (first.reads position))

noncomputable def comparableCylinders (choose : Bool → Corner) :
    CertifiedHomotopy.Comparison covers cof _
      (first.homotopy covers cof fixed choose) (next.homotopy covers cof fixed choose) where
  value := cubeMap covers cof moveX moveY moveZ
  onBase := cube_over covers cof moveX moveY moveZ
  onEvaluation := agrees
  onEnds side := cube_corner covers cof moveX moveY moveZ (choose side).1 (choose side).2.1 (choose side).2.2

/-- The same single strict roof refinement is used for each of the
    six face comparisons. -/
noncomputable def roofRefinement : (Global).Hom (first.roof covers cof fixed) (next.roof covers cof fixed) :=
  (comparableCylinders covers cof moveX moveY moveZ fixed first next agrees (fun _ => (false,false,false))).roofRefinement covers cof _

variable {A A' B B' : Cylinder covers cof source} {position : Bool × Bool → Corner}
  (oldFace : FaceCertificate covers cof X Y Z A B position)
  (newFace : FaceCertificate covers cof X' Y' Z' A' B' position)

structure FaceLink where
  horizontal : Axis covers cof A A'
  vertical : Axis covers cof B B'
  includes : oldFace.inclusion ≫ₘ cubeMap covers cof moveX moveY moveZ =
    productMap covers cof horizontal vertical ≫ₘ newFace.inclusion

noncomputable def xyLink (z : Bool) :
    FaceLink covers cof moveX moveY moveZ (xy covers cof X Y Z z) (xy covers cof X' Y' Z' z) :=
  ⟨moveX,moveY,face_xy_natural covers cof moveX moveY moveZ z⟩

noncomputable def xzLink (y : Bool) :
    FaceLink covers cof moveX moveY moveZ (xz covers cof X Y Z y) (xz covers cof X' Y' Z' y) :=
  ⟨moveX,moveZ,face_xz_natural covers cof moveX moveY moveZ y⟩

noncomputable def yzLink (x : Bool) :
    FaceLink covers cof moveX moveY moveZ (yz covers cof X Y Z x) (yz covers cof X' Y' Z' x) :=
  ⟨moveY,moveZ,face_yz_natural covers cof moveX moveY moveZ x⟩

namespace FaceLink

variable (faceLink : FaceLink covers cof moveX moveY moveZ oldFace newFace)

set_option hygiene false in
local notation "FaceFixed" => fun point => fixed (position point)

set_option hygiene false in
local notation "OldDiagram" => first.faceDiagram covers cof fixed oldFace

set_option hygiene false in
local notation "NextDiagram" => next.faceDiagram covers cof fixed newFace

include agrees in
private theorem face_evaluation :
    productMap covers cof faceLink.horizontal faceLink.vertical ≫ₘ (next.faceSquare covers cof fixed newFace).value =
      (first.faceSquare covers cof fixed oldFace).value :=
  (congrArg (fun arrow => arrow ≫ₘ next.value) faceLink.includes).symm.trans
    (congrArg ((ModelCat).thenDo oldFace.inclusion) agrees)

noncomputable def incidenceRefinement : Transformation (OldDiagram) (NextDiagram) :=
  Squares.Refinement.incidenceRefinement covers cof faceLink.horizontal faceLink.vertical FaceFixed
    (first.faceSquare covers cof fixed oldFace) (next.faceSquare covers cof fixed newFace)
    (faceLink.face_evaluation covers cof moveX moveY moveZ fixed first next agrees oldFace newFace)

theorem corner_fixed (x y : Bool) :
    (faceLink.incidenceRefinement covers cof moveX moveY moveZ fixed first next agrees oldFace newFace).component (.corner x y) =
      (Global).id ((OldDiagram).obj (.corner x y)) :=
  rfl

theorem center_commutes :
    first.faceCenterMove covers cof fixed oldFace ≫ᵣ roofRefinement covers cof moveX moveY moveZ fixed first next agrees =
      (faceLink.incidenceRefinement covers cof moveX moveY moveZ fixed first next agrees oldFace newFace).component .center ≫ᵣ
        next.faceCenterMove covers cof fixed newFace := by
  apply WholeHom.ext covers
  · exact congrArg (fun arrow : (ModelCat).Hom (Squares.apex covers cof A B) (apex covers cof X' Y' Z') => arrow.carrier)
      faceLink.includes
  · intro op row
    exact congrArg (fun arrow : (ModelCat).Hom (Squares.apex covers cof A B) (apex covers cof X' Y' Z') =>
      arrow.rows.row (op := op) row) faceLink.includes

/-- For all six faces, every corner, edge and center cone map is
    compatible with that same roof refinement. All comparisons
    take place before the nerve path quotient. -/
theorem cone_commutes (region : Position) :
    (first.faceCone covers cof fixed oldFace).component region ≫ᵣ
      roofRefinement covers cof moveX moveY moveZ fixed first next agrees =
    (faceLink.incidenceRefinement covers cof moveX moveY moveZ fixed first next agrees oldFace newFace).component region ≫ᵣ
      (next.faceCone covers cof fixed newFace).component region := by
  let comparison := faceLink.incidenceRefinement covers cof moveX moveY moveZ fixed first next agrees oldFace newFace
  let through := toCenter region
  let fit := next.faceCenterMove covers cof fixed newFace
  exact (congrArg ((Global).thenDo ((OldDiagram).map through))
    (faceLink.center_commutes covers cof moveX moveY moveZ fixed first next agrees oldFace newFace)).trans
      (congrArg (fun arrow => arrow ≫ᵣ fit) (comparison.natural through))

noncomputable def simplicialComparison : Nerve.SimplicialHomotopy (OldDiagram) (NextDiagram) :=
  Nerve.transformationHomotopy (faceLink.incidenceRefinement covers cof moveX moveY moveZ fixed first next agrees oldFace newFace)

/-- This compares the faces together with their chosen cone tips,
    in the actual simplicial nerve in every degree. -/
noncomputable def conedRefinement :
    Transformation (ConeIncidence.attach (first.faceCone covers cof fixed oldFace))
      (ConeIncidence.attach (next.faceCone covers cof fixed newFace)) :=
  ConeIncidence.attachTransformation
    (first.faceCone covers cof fixed oldFace) (next.faceCone covers cof fixed newFace)
    (faceLink.incidenceRefinement covers cof moveX moveY moveZ fixed first next agrees oldFace newFace)
    (roofRefinement covers cof moveX moveY moveZ fixed first next agrees)
    (faceLink.cone_commutes covers cof moveX moveY moveZ fixed first next agrees oldFace newFace)

noncomputable def conedSimplicialComparison :
    Nerve.SimplicialHomotopy (ConeIncidence.attach (first.faceCone covers cof fixed oldFace))
      (ConeIncidence.attach (next.faceCone covers cof fixed newFace)) :=
  Nerve.transformationHomotopy (faceLink.conedRefinement covers cof moveX moveY moveZ
    fixed first next agrees oldFace newFace)

end FaceLink
end CompatibleEvaluation

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FunctionalRoofCylinders.Cubes.Refinement
