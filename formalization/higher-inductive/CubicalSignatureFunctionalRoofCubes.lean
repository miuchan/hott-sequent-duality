import CubicalSignatureFunctionalRoofSquareRefinement

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FunctionalRoofCylinders.Cubes

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)
open RoofNerves
open ReflectedEndpointRoofs (mixedPullback projectLeft projectRight)
open Squares (centralCylinder alongHorizontal alongVertical horizontal_projection vertical_projection
  horizontal_corner vertical_corner leftProjection rightProjection corner_projection)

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

section PairedRows

variable {A B D E : Models} (f : (ModelCat).Hom A D) (g : (ModelCat).Hom B D)

private noncomputable def pair (fromLeft : (ModelCat).Hom E A) (fromRight : (ModelCat).Hom E B)
    (compat : (fromLeft ≫ₘ f).carrier = (fromRight ≫ₘ g).carrier) :
    (ModelCat).Hom E (mixedPullback covers f g) :=
  ⟨DiagramPullback.lift f.carrier g.carrier fromLeft.carrier fromRight.carrier compat,
    DemandInterpretation.Pullback.liftRows f.rows g.rows D.full.1.functional fromLeft.rows fromRight.rows compat⟩

private theorem pair_ext {one two : (ModelCat).Hom E (mixedPullback covers f g)}
    (left : one ≫ₘ projectLeft covers f g = two ≫ₘ projectLeft covers f g)
    (right : one ≫ₘ projectRight covers f g = two ≫ₘ projectRight covers f g) :
    one = two := by
  apply Strict.ext covers
  · apply DiagramMap.ext_components
    intro sort _ value
    exact Subtype.ext (Prod.ext
      (congrArg (fun arrow => (arrow.carrier.component sort).apply value) left)
      (congrArg (fun arrow => (arrow.carrier.component sort).apply value) right))
  · intro op row
    have onLeft := congrArg (fun arrow => arrow.rows.row (op := op) row) left
    have onRight := congrArg (fun arrow => arrow.rows.row (op := op) row) right
    change (one.rows.row row).left = (two.rows.row row).left at onLeft
    change (one.rows.row row).right = (two.rows.row row).right at onRight
    generalize one.rows.row row = oneRow at *
    generalize two.rows.row row = twoRow at *
    cases oneRow
    cases twoRow
    cases onLeft
    cases onRight
    rfl

end PairedRows

section Cube

variable {source : Models} (first second third : Cylinder covers cof source)

/-- A full three-axis apex, with the first pair grouped only for
    the purpose of forming its actual strict pullback. -/
noncomputable abbrev plane := centralCylinder covers cof first second (fun side => (side,side))

noncomputable abbrev apex := Squares.apex covers cof (plane covers cof first second) third

noncomputable abbrev projection := Squares.projection covers cof (plane covers cof first second) third

noncomputable def certified : LeftLeg cof (projection covers cof first second third).carrier :=
  Squares.certified covers cof (plane covers cof first second) third

set_option hygiene false in
local notation "Plane" => plane covers cof first second

set_option hygiene false in
local notation "Square(" a "," b ")" => Squares.apex covers cof a b

private theorem corner_compatible (x y z : Bool) :
    (Squares.corner covers cof first second x y ≫ₘ (Plane).projection).carrier =
      (third.ends z ≫ₘ third.projection).carrier :=
  congrArg (fun arrow : (ModelCat).Hom source source => arrow.carrier)
    ((corner_projection covers cof first second x y).trans (third.over z).symm)

noncomputable def corner (x y z : Bool) :
    (ModelCat).Hom source (apex covers cof first second third) :=
  pair covers (Plane).projection third.projection (Squares.corner covers cof first second x y) (third.ends z)
    (corner_compatible covers cof first second third x y z)

theorem corner_over (x y z : Bool) :
    corner covers cof first second third x y z ≫ₘ projection covers cof first second third =
      (ModelCat).id source :=
  corner_projection covers cof first second x y

noncomputable def faceXY (z : Bool) :
    (ModelCat).Hom (Square(first,second)) (apex covers cof first second third) :=
  alongHorizontal covers cof (Plane) third z

private theorem face_xz_compatible (y : Bool) :
    ((leftProjection covers cof first third ≫ₘ alongHorizontal covers cof first second y) ≫ₘ (Plane).projection).carrier =
      (rightProjection covers cof first third ≫ₘ third.projection).carrier :=
  (congrArg (composeMap (leftProjection covers cof first third).carrier)
    (congrArg (fun arrow : (ModelCat).Hom first.apex source => arrow.carrier)
      (horizontal_projection covers cof first second y))).trans
    (DiagramPullback.commutes first.projection.carrier third.projection.carrier)

noncomputable def faceXZ (y : Bool) :
    (ModelCat).Hom (Square(first,third)) (apex covers cof first second third) :=
  pair covers (Plane).projection third.projection
    (leftProjection covers cof first third ≫ₘ alongHorizontal covers cof first second y)
    (rightProjection covers cof first third) (face_xz_compatible covers cof first second third y)

private theorem face_yz_compatible (x : Bool) :
    ((leftProjection covers cof second third ≫ₘ alongVertical covers cof first second x) ≫ₘ (Plane).projection).carrier =
      (rightProjection covers cof second third ≫ₘ third.projection).carrier :=
  (congrArg (composeMap (leftProjection covers cof second third).carrier)
    (congrArg (fun arrow : (ModelCat).Hom second.apex source => arrow.carrier)
      (vertical_projection covers cof first second x))).trans
    (DiagramPullback.commutes second.projection.carrier third.projection.carrier)

noncomputable def faceYZ (x : Bool) :
    (ModelCat).Hom (Square(second,third)) (apex covers cof first second third) :=
  pair covers (Plane).projection third.projection
    (leftProjection covers cof second third ≫ₘ alongVertical covers cof first second x)
    (rightProjection covers cof second third) (face_yz_compatible covers cof first second third x)

theorem face_xy_over (z : Bool) :
    faceXY covers cof first second third z ≫ₘ projection covers cof first second third =
      Squares.projection covers cof first second :=
  rfl

theorem face_xz_over (y : Bool) :
    faceXZ covers cof first second third y ≫ₘ projection covers cof first second third =
      Squares.projection covers cof first third :=
  congrArg (fun arrow => leftProjection covers cof first third ≫ₘ arrow)
    (horizontal_projection covers cof first second y)

theorem face_yz_over (x : Bool) :
    faceYZ covers cof first second third x ≫ₘ projection covers cof first second third =
      Squares.projection covers cof second third :=
  congrArg (fun arrow => leftProjection covers cof second third ≫ₘ arrow)
    (vertical_projection covers cof first second x)

theorem face_xy_corner (x y z : Bool) :
    Squares.corner covers cof first second x y ≫ₘ faceXY covers cof first second third z =
      corner covers cof first second third x y z := by
  apply pair_ext covers (Plane).projection third.projection
  · rfl
  · exact congrArg (fun arrow => arrow ≫ₘ third.ends z) (corner_projection covers cof first second x y)

theorem face_xz_corner (x y z : Bool) :
    Squares.corner covers cof first third x z ≫ₘ faceXZ covers cof first second third y =
      corner covers cof first second third x y z := by
  apply pair_ext covers (Plane).projection third.projection
  · exact horizontal_corner covers cof first second x y
  · rfl

theorem face_yz_corner (x y z : Bool) :
    Squares.corner covers cof second third y z ≫ₘ faceYZ covers cof first second third x =
      corner covers cof first second third x y z := by
  apply pair_ext covers (Plane).projection third.projection
  · exact vertical_corner covers cof first second x y
  · rfl

/-- The two readings of an actual edge agree as strict maps,
    including the full row witnesses at its inputs and output. -/
theorem x_edge_shared (y z : Bool) :
    alongHorizontal covers cof first second y ≫ₘ faceXY covers cof first second third z =
      alongHorizontal covers cof first third z ≫ₘ faceXZ covers cof first second third y := by
  apply pair_ext covers (Plane).projection third.projection
  · rfl
  · exact congrArg (fun arrow => arrow ≫ₘ third.ends z) (horizontal_projection covers cof first second y)

theorem y_edge_shared (x z : Bool) :
    alongVertical covers cof first second x ≫ₘ faceXY covers cof first second third z =
      alongHorizontal covers cof second third z ≫ₘ faceYZ covers cof first second third x := by
  apply pair_ext covers (Plane).projection third.projection
  · rfl
  · exact congrArg (fun arrow => arrow ≫ₘ third.ends z) (vertical_projection covers cof first second x)

theorem z_edge_shared (x y : Bool) :
    alongVertical covers cof first third x ≫ₘ faceXZ covers cof first second third y =
      alongVertical covers cof second third y ≫ₘ faceYZ covers cof first second third x := by
  apply pair_ext covers (Plane).projection third.projection
  · exact (congrArg (fun arrow => third.projection ≫ₘ arrow) (horizontal_corner covers cof first second x y)).trans
      (congrArg (fun arrow => third.projection ≫ₘ arrow) (vertical_corner covers cof first second x y)).symm
  · rfl

theorem apex_separated (firstSep : RowSeparated first.apex.rows) (secondSep : RowSeparated second.apex.rows)
    (thirdSep : RowSeparated third.apex.rows) :
    RowSeparated (apex covers cof first second third).rows :=
  Squares.apex_separated covers cof (Plane) third
    (Squares.apex_separated covers cof first second firstSep secondSep) thirdSep

end Cube

section MarkedFaces

open Squares.Refinement (MarkedSquare Position Incidence)
open RoofLocalization (Functor Transformation)

variable {source target : Models} (first second third : Cylinder covers cof source)
  (evaluate : (ModelCat).Hom (apex covers cof first second third) target)

abbrev Corner := Bool × Bool × Bool

noncomputable def evaluatedCorner (point : Corner) : (ModelCat).Hom source target :=
  corner covers cof first second third point.1 point.2.1 point.2.2 ≫ₘ evaluate

/-- An actual face inclusion with both its base and all four strict
    corner sections identified in the three-axis apex. -/
structure FaceCertificate (horizontal vertical : Cylinder covers cof source) (position : Bool × Bool → Corner) where
  inclusion : (ModelCat).Hom (Squares.apex covers cof horizontal vertical) (apex covers cof first second third)
  over : inclusion ≫ₘ projection covers cof first second third = Squares.projection covers cof horizontal vertical
  onCorners : ∀ x y, Squares.corner covers cof horizontal vertical x y ≫ₘ inclusion =
    corner covers cof first second third (position (x,y)).1 (position (x,y)).2.1 (position (x,y)).2.2

noncomputable def xy (z : Bool) : FaceCertificate covers cof first second third first second
    (fun point => (point.1,point.2,z)) :=
  ⟨faceXY covers cof first second third z,face_xy_over covers cof first second third z,
    fun x y => face_xy_corner covers cof first second third x y z⟩

noncomputable def xz (y : Bool) : FaceCertificate covers cof first second third first third
    (fun point => (point.1,y,point.2)) :=
  ⟨faceXZ covers cof first second third y,face_xz_over covers cof first second third y,
    fun x z => face_xz_corner covers cof first second third x y z⟩

noncomputable def yz (x : Bool) : FaceCertificate covers cof first second third second third
    (fun point => (x,point.1,point.2)) :=
  ⟨faceYZ covers cof first second third x,face_yz_over covers cof first second third x,
    fun y z => face_yz_corner covers cof first second third x y z⟩

noncomputable def centralCylinderAt (choose : Bool → Corner) : Cylinder covers cof source where
  apex := apex covers cof first second third
  projection := projection covers cof first second third
  lifts := certified covers cof first second third
  ends i := corner covers cof first second third (choose i).1 (choose i).2.1 (choose i).2.2
  over i := corner_over covers cof first second third (choose i).1 (choose i).2.1 (choose i).2.2

noncomputable def centralEvaluation (choose : Bool → Corner) :
    CertifiedHomotopy covers cof (fun i => evaluatedCorner covers cof first second third evaluate (choose i)) :=
  ⟨centralCylinderAt covers cof first second third choose,evaluate,fun _ => rfl⟩

set_option hygiene false in
local notation "Global" => wholeCategory covers cof source.rows target.rows sortEq

noncomputable def cubeRoof : (Global).Obj :=
  (centralEvaluation covers cof first second third evaluate (fun _ => (false,false,false))).roof covers cof _

noncomputable def constantRoof : Functor Incidence.category (Global) where
  obj _ := cubeRoof covers cof first second third evaluate
  map _ := (Global).id (cubeRoof covers cof first second third evaluate)
  map_id _ := rfl
  map_comp _ _ := rfl

namespace FaceCertificate

variable {horizontal vertical : Cylinder covers cof source} {position : Bool × Bool → Corner}
  (face : FaceCertificate covers cof first second third horizontal vertical position)

set_option hygiene false in
local notation "Fixed" => fun point => evaluatedCorner covers cof first second third evaluate (position point)

noncomputable def marked : MarkedSquare covers cof (horizontal := horizontal) (vertical := vertical) Fixed where
  value := face.inclusion ≫ₘ evaluate
  agrees point := congrArg (fun arrow => arrow ≫ₘ evaluate) (face.onCorners point.1 point.2)

noncomputable def diagram : Functor Incidence.category (Global) :=
  (face.marked covers cof first second third evaluate).diagram covers cof Fixed

noncomputable def centerComparison (choose : Bool → Bool × Bool) :
    CertifiedHomotopy.Comparison covers cof _
      ((face.marked covers cof first second third evaluate).centerFor covers cof Fixed choose)
      (centralEvaluation covers cof first second third evaluate (fun i => position (choose i))) where
  value := face.inclusion
  onBase := face.over
  onEvaluation := rfl
  onEnds i := face.onCorners (choose i).1 (choose i).2

noncomputable def centerMove :
    (Global).Hom ((face.diagram covers cof first second third evaluate).obj .center)
      (cubeRoof covers cof first second third evaluate) :=
  (face.centerComparison covers cof first second third evaluate (fun _ => (false,false))).roofRefinement covers cof _

set_option hygiene false in
local notation "FaceDiagram" => face.diagram covers cof first second third evaluate

noncomputable def coneMove : ∀ region, (Global).Hom ((FaceDiagram).obj region) (cubeRoof covers cof first second third evaluate)
  | .corner x y =>
      (centralEvaluation covers cof first second third evaluate (fun _ => position (x,y))).endpointRefinement covers cof _ false
  | .horizontal y => (Global).thenDo ((FaceDiagram).map (Incidence.horizontalCenter y))
      (face.centerMove covers cof first second third evaluate)
  | .vertical x => (Global).thenDo ((FaceDiagram).map (Incidence.verticalCenter x))
      (face.centerMove covers cof first second third evaluate)
  | .center => face.centerMove covers cof first second third evaluate

/-- Every actual marked face diagram has a coherent strict cone
    in the same whole-cube roof. The maps on rows commute literally. -/
noncomputable def cone :
    Transformation (FaceDiagram) (constantRoof covers cof first second third evaluate) where
  component := face.coneMove covers cof first second third evaluate
  natural arrow := by
    cases arrow with
    | same _ => rfl
    | horizontalCenter _ => rfl
    | verticalCenter _ => rfl
    | cornerCenter x y =>
      exact (face.centerComparison covers cof first second third evaluate (fun _ => (x,y))).refines_endpoint covers cof _ false
    | cornerHorizontal x y =>
      let horizontal := (face.marked covers cof first second third evaluate).compareHorizontal covers cof Fixed y
      let above := face.centerComparison covers cof first second third evaluate (fun side => (side,y))
      have composeFace := horizontal.refines_endpoint covers cof _ x
      have composeCube := above.refines_endpoint covers cof _ x
      exact (congrArg (fun arrow => (Global).thenDo arrow (face.centerMove covers cof first second third evaluate))
        composeFace).trans composeCube
    | cornerVertical x y =>
      let vertical := (face.marked covers cof first second third evaluate).compareVertical covers cof Fixed x
      let above := face.centerComparison covers cof first second third evaluate (fun side => (x,side))
      have composeFace := vertical.refines_endpoint covers cof _ y
      have composeCube := above.refines_endpoint covers cof _ y
      exact (congrArg (fun arrow => (Global).thenDo arrow (face.centerMove covers cof first second third evaluate))
        composeFace).trans composeCube

noncomputable def contraction :
    Nerve.SimplicialHomotopy (FaceDiagram) (constantRoof covers cof first second third evaluate) :=
  Nerve.transformationHomotopy (face.cone covers cof first second third evaluate)

private def lowerSide : Nerve.OrdinalMap 2 3 where
  value i := ⟨i.val,Nat.lt_trans i.isLt (by decide)⟩
  mono order := order

private def repeatLast : Nerve.OrdinalMap 3 2 where
  value i := ⟨min i.val 2,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  mono {a b} order := by
    have monotone : a.val ≤ b.val := order
    change min a.val 2 ≤ min b.val 2
    omega

private def topTime : Nerve.OrdinalMap 3 1 where
  value i := if i.val = 3 then 1 else 0
  mono {a b} increasing := by
    have less : a.val ≤ b.val := increasing
    change (if a.val = 3 then (1 : Fin 2) else 0) ≤ (if b.val = 3 then (1 : Fin 2) else 0)
    by_cases last : a.val = 3
    · have both : b.val = 3 := by omega
      simp [last,both]
    · by_cases atEnd : b.val = 3
      · simp [last,atEnd]
      · simp [last,atEnd]

private theorem ordinal_ext {a b : Nat} {first next : Nerve.OrdinalMap a b}
    (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

private theorem repeats_lower : lowerSide.comp repeatLast = Nerve.OrdinalMap.identity 2 := by
  apply ordinal_ext
  funext vertex
  apply Fin.ext
  exact Nat.min_eq_left (Nat.le_of_lt_succ vertex.isLt)

private theorem lower_time : lowerSide.comp topTime = Nerve.constantTime 2 false := by
  apply ordinal_ext
  funext vertex
  have notTop : vertex.val ≠ 3 := by omega
  change (if vertex.val = 3 then (1 : Fin 2) else 0) = 0
  exact ite_eq_right notTop

/-- Cone an actual face triangle to the whole-cube roof. This is a
    3-simplex of the actual refinement nerve, with no quotienting. -/
noncomputable def tetrahedron (triangle : Nerve.Simplex Incidence.category 2) :
    Nerve.Simplex (Global) 3 :=
  (face.contraction covers cof first second third evaluate).value (Nerve.restrict triangle repeatLast) topTime

theorem tetrahedron_base (triangle : Nerve.Simplex Incidence.category 2) :
    Nerve.restrict (face.tetrahedron covers cof first second third evaluate triangle) lowerSide =
      Nerve.map (FaceDiagram) triangle := by
  let contraction := face.contraction covers cof first second third evaluate
  have restricted := (contraction.natural (Nerve.restrict triangle repeatLast) topTime lowerSide).symm
  refine restricted.trans ?_
  rw [Nerve.restrict_comp,repeats_lower,Nerve.restrict_id,lower_time]
  exact contraction.atZero triangle

theorem tetrahedron_tip (triangle : Nerve.Simplex Incidence.category 2) :
    (face.tetrahedron covers cof first second third evaluate triangle).obj 3 =
      cubeRoof covers cof first second third evaluate :=
  rfl

end FaceCertificate

/-- The evaluations on incident marked faces agree at their shared
    edges before passing to a nerve, including on every assigned row. -/
theorem evaluated_x_edge_shared (y z : Bool) :
    alongHorizontal covers cof first second y ≫ₘ ((xy covers cof first second third z).marked covers cof first second third evaluate).value =
      alongHorizontal covers cof first third z ≫ₘ ((xz covers cof first second third y).marked covers cof first second third evaluate).value :=
  congrArg (fun arrow => arrow ≫ₘ evaluate) (x_edge_shared covers cof first second third y z)

theorem evaluated_y_edge_shared (x z : Bool) :
    alongVertical covers cof first second x ≫ₘ ((xy covers cof first second third z).marked covers cof first second third evaluate).value =
      alongHorizontal covers cof second third z ≫ₘ ((yz covers cof first second third x).marked covers cof first second third evaluate).value :=
  congrArg (fun arrow => arrow ≫ₘ evaluate) (y_edge_shared covers cof first second third x z)

theorem evaluated_z_edge_shared (x y : Bool) :
    alongVertical covers cof first third x ≫ₘ ((xz covers cof first second third y).marked covers cof first second third evaluate).value =
      alongVertical covers cof second third y ≫ₘ ((yz covers cof first second third x).marked covers cof first second third evaluate).value :=
  congrArg (fun arrow => arrow ≫ₘ evaluate) (z_edge_shared covers cof first second third x y)

end MarkedFaces

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FunctionalRoofCylinders.Cubes
