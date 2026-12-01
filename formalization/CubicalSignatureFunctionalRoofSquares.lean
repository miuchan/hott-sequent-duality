import CubicalSignatureFunctionalRoofCylinders

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FunctionalRoofCylinders.Squares

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)
open RoofNerves
open ReflectedEndpointRoofs (mixedPullback projectLeft projectRight mixedLift mixed_lift_unique)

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

set_option hygiene false in
local notation "RoofCat(" a "," b ")" => wholeCategory covers cof (Model.rows a) (Model.rows b) sortEq

section Pullback

variable {source : Models} (horizontal vertical : Cylinder covers cof source)

private theorem along_end {origin : Models} (clock : Cylinder covers cof source)
    (change : (ModelCat).Hom origin source) (side : Bool) :
    (change ≫ₘ clock.ends side) ≫ₘ clock.projection = change :=
  ((ModelCat).assoc change (clock.ends side) clock.projection).trans
    ((congrArg ((ModelCat).thenDo change) (clock.over side)).trans ((ModelCat).then_id change))

/-- Both axes use the actual full strict pullback, with paired rows. -/
noncomputable abbrev apex := mixedPullback covers horizontal.projection vertical.projection

noncomputable abbrev leftProjection := projectLeft covers horizontal.projection vertical.projection
noncomputable abbrev rightProjection := projectRight covers horizontal.projection vertical.projection

noncomputable def projection : (ModelCat).Hom (apex covers cof horizontal vertical) source :=
  leftProjection covers cof horizontal vertical ≫ₘ horizontal.projection

noncomputable def certified : LeftLeg cof (projection covers cof horizontal vertical).carrier :=
  (ReflectedEndpointRoofs.mixed_left_certified covers cof horizontal.projection vertical.projection vertical.lifts).compose
    horizontal.lifts

private theorem corner_square (x y : Bool) :
    horizontal.ends x ≫ₘ horizontal.projection = vertical.ends y ≫ₘ vertical.projection :=
  (horizontal.over x).trans (vertical.over y).symm

noncomputable def corner (x y : Bool) : (ModelCat).Hom source (apex covers cof horizontal vertical) :=
  mixedLift covers horizontal.projection vertical.projection (horizontal.ends x) (vertical.ends y)
    (corner_square covers cof horizontal vertical x y)

theorem corner_projection (x y : Bool) :
    corner covers cof horizontal vertical x y ≫ₘ projection covers cof horizontal vertical = (ModelCat).id source :=
  horizontal.over x

/-- Hold the vertical coordinate at one of its original sections. -/
noncomputable def alongHorizontal (y : Bool) :
    (ModelCat).Hom horizontal.apex (apex covers cof horizontal vertical) :=
  mixedLift covers horizontal.projection vertical.projection ((ModelCat).id horizontal.apex)
    (horizontal.projection ≫ₘ vertical.ends y)
    (((ModelCat).id_then horizontal.projection).trans (along_end covers cof vertical horizontal.projection y).symm)

/-- Hold the horizontal coordinate at one of its original sections. -/
noncomputable def alongVertical (x : Bool) :
    (ModelCat).Hom vertical.apex (apex covers cof horizontal vertical) :=
  mixedLift covers horizontal.projection vertical.projection (vertical.projection ≫ₘ horizontal.ends x)
    ((ModelCat).id vertical.apex)
    ((along_end covers cof horizontal vertical.projection x).trans ((ModelCat).id_then vertical.projection).symm)

theorem horizontal_projection (y : Bool) :
    alongHorizontal covers cof horizontal vertical y ≫ₘ projection covers cof horizontal vertical =
      horizontal.projection :=
  rfl

theorem vertical_projection (x : Bool) :
    alongVertical covers cof horizontal vertical x ≫ₘ projection covers cof horizontal vertical =
      vertical.projection :=
  along_end covers cof horizontal vertical.projection x

theorem horizontal_corner (x y : Bool) :
    horizontal.ends x ≫ₘ alongHorizontal covers cof horizontal vertical y =
      corner covers cof horizontal vertical x y := by
  apply mixed_lift_unique covers horizontal.projection vertical.projection (horizontal.ends x) (vertical.ends y)
    (corner_square covers cof horizontal vertical x y)
  · rfl
  · change (horizontal.ends x ≫ₘ horizontal.projection) ≫ₘ vertical.ends y = vertical.ends y
    exact (congrArg (fun previous => previous ≫ₘ vertical.ends y) (horizontal.over x)).trans
      ((ModelCat).id_then (vertical.ends y))

theorem vertical_corner (x y : Bool) :
    vertical.ends y ≫ₘ alongVertical covers cof horizontal vertical x =
      corner covers cof horizontal vertical x y := by
  apply mixed_lift_unique covers horizontal.projection vertical.projection (horizontal.ends x) (vertical.ends y)
    (corner_square covers cof horizontal vertical x y)
  · change (vertical.ends y ≫ₘ vertical.projection) ≫ₘ horizontal.ends x = horizontal.ends x
    exact (congrArg (fun previous => previous ≫ₘ horizontal.ends x) (vertical.over y)).trans
      ((ModelCat).id_then (horizontal.ends x))
  · rfl

theorem apex_separated (first : RowSeparated horizontal.apex.rows) (second : RowSeparated vertical.apex.rows) :
    RowSeparated (apex covers cof horizontal vertical).rows :=
  vertical.pulled_separated covers cof horizontal.projection first second

end Pullback

section Evaluation

variable {source target : Models} (horizontal vertical : Cylinder covers cof source)
  (evaluate : (ModelCat).Hom (apex covers cof horizontal vertical) target)

noncomputable def evaluatedCorner (position : Bool × Bool) : (ModelCat).Hom source target :=
  corner covers cof horizontal vertical position.1 position.2 ≫ₘ evaluate

/-- The common square apex with any two of its corners as sections. -/
noncomputable def centralCylinder (choose : Bool → Bool × Bool) : Cylinder covers cof source where
  apex := apex covers cof horizontal vertical
  projection := projection covers cof horizontal vertical
  lifts := certified covers cof horizontal vertical
  ends side := corner covers cof horizontal vertical (choose side).1 (choose side).2
  over side := corner_projection covers cof horizontal vertical (choose side).1 (choose side).2

noncomputable def centralHomotopy (choose : Bool → Bool × Bool) :
    CertifiedHomotopy covers cof (fun side => evaluatedCorner covers cof horizontal vertical evaluate (choose side)) where
  cylinder := centralCylinder covers cof horizontal vertical choose
  evaluate := evaluate
  reads _ := rfl

/-- The lower and upper horizontal edges have their original
    horizontal cylinder and the actual evaluated inclusion. -/
noncomputable def horizontalEdge (y : Bool) :
    CertifiedHomotopy covers cof (fun x => evaluatedCorner covers cof horizontal vertical evaluate (x,y)) where
  cylinder := horizontal
  evaluate := alongHorizontal covers cof horizontal vertical y ≫ₘ evaluate
  reads x := ((ModelCat).assoc (horizontal.ends x) (alongHorizontal covers cof horizontal vertical y) evaluate).symm.trans
    (congrArg (fun move => move ≫ₘ evaluate) (horizontal_corner covers cof horizontal vertical x y))

noncomputable def verticalEdge (x : Bool) :
    CertifiedHomotopy covers cof (fun y => evaluatedCorner covers cof horizontal vertical evaluate (x,y)) where
  cylinder := vertical
  evaluate := alongVertical covers cof horizontal vertical x ≫ₘ evaluate
  reads y := ((ModelCat).assoc (vertical.ends y) (alongVertical covers cof horizontal vertical x) evaluate).symm.trans
    (congrArg (fun move => move ≫ₘ evaluate) (vertical_corner covers cof horizontal vertical x y))

noncomputable def horizontal_comparison (y : Bool) :
    CertifiedHomotopy.Comparison covers cof _
      (horizontalEdge covers cof horizontal vertical evaluate y)
      (centralHomotopy covers cof horizontal vertical evaluate (fun x => (x,y))) where
  value := alongHorizontal covers cof horizontal vertical y
  onBase := horizontal_projection covers cof horizontal vertical y
  onEvaluation := rfl
  onEnds x := horizontal_corner covers cof horizontal vertical x y

noncomputable def vertical_comparison (x : Bool) :
    CertifiedHomotopy.Comparison covers cof _
      (verticalEdge covers cof horizontal vertical evaluate x)
      (centralHomotopy covers cof horizontal vertical evaluate (fun y => (x,y))) where
  value := alongVertical covers cof horizontal vertical x
  onBase := vertical_projection covers cof horizontal vertical x
  onEvaluation := rfl
  onEnds y := vertical_corner covers cof horizontal vertical x y

set_option hygiene false in
local notation "Global" => RoofCat(source,target)

noncomputable def vertex (position : Bool × Bool) : (Global).Obj :=
  graphRoof (cof := cof) covers (evaluatedCorner covers cof horizontal vertical evaluate position).rows source.full

noncomputable def commonRoof : (Global).Obj :=
  (centralHomotopy covers cof horizontal vertical evaluate (fun _ => (false,false))).roof covers cof _

/-- A strict refinement from the specified corner graph into the
    certified whole square roof. -/
noncomputable def vertexMove (position : Bool × Bool) :
    (Global).Hom (vertex covers cof horizontal vertical evaluate position)
      (commonRoof covers cof horizontal vertical evaluate) :=
  (centralHomotopy covers cof horizontal vertical evaluate (fun _ => position)).endpointRefinement covers cof _ false

set_option hygiene false in
local notation "Vertex(" p ")" => vertex covers cof horizontal vertical evaluate p

set_option hygiene false in
local notation "PC(" a "," b ")" => Nerve.PathClass (Global) (Vertex(a)) (Vertex(b))

noncomputable def commonPath (first next : Bool × Bool) : PC(first,next) :=
  Quot.mk _ (.thenPath (.edge (vertexMove covers cof horizontal vertical evaluate first))
    (.backward (vertexMove covers cof horizontal vertical evaluate next)))

theorem common_path_comp (first middle last : Bool × Bool) :
    Nerve.PathClass.comp (commonPath covers cof horizontal vertical evaluate first middle)
      (commonPath covers cof horizontal vertical evaluate middle last) =
      commonPath covers cof horizontal vertical evaluate first last := by
  let a := vertexMove covers cof horizontal vertical evaluate first
  let b := vertexMove covers cof horizontal vertical evaluate middle
  let c := vertexMove covers cof horizontal vertical evaluate last
  let edgeA := Nerve.EdgePath.edge (D := Global) a
  let edgeB := Nerve.EdgePath.edge (D := Global) b
  let backB := Nerve.EdgePath.backward (D := Global) b
  let backC := Nerve.EdgePath.backward (D := Global) c
  apply Quot.sound
  exact (Nerve.EdgeHomotopy.assoc edgeA backB (.thenPath edgeB backC)).symm.trans
    ((Nerve.EdgeHomotopy.before edgeA (Nerve.EdgeHomotopy.assoc backB edgeB backC)).trans
      ((Nerve.EdgeHomotopy.before edgeA
        (Nerve.EdgeHomotopy.after backC (Nerve.EdgeHomotopy.cancelBackward b))).trans
        (Nerve.EdgeHomotopy.before edgeA (Nerve.EdgeHomotopy.leftUnit backC))))

noncomputable def horizontalPath (y : Bool) : PC((false,y),(true,y)) :=
  Quot.mk _ ((horizontalEdge covers cof horizontal vertical evaluate y).endpointPath covers cof _)

noncomputable def verticalPath (x : Bool) : PC((x,false),(x,true)) :=
  Quot.mk _ ((verticalEdge covers cof horizontal vertical evaluate x).endpointPath covers cof _)

theorem horizontal_path_common (y : Bool) :
    horizontalPath covers cof horizontal vertical evaluate y =
      commonPath covers cof horizontal vertical evaluate (false,y) (true,y) :=
  (horizontal_comparison covers cof horizontal vertical evaluate y).endpoint_pathClass_eq covers cof _

theorem vertical_path_common (x : Bool) :
    verticalPath covers cof horizontal vertical evaluate x =
      commonPath covers cof horizontal vertical evaluate (x,false) (x,true) :=
  (vertical_comparison covers cof horizontal vertical evaluate x).endpoint_pathClass_eq covers cof _

/-- The two boundary routes of the actual certified square agree as
    relative paths in the roof nerve, with both opposite corners fixed. -/
theorem boundary_paths_equal :
    Nerve.PathClass.comp (horizontalPath covers cof horizontal vertical evaluate false)
      (verticalPath covers cof horizontal vertical evaluate true) =
    Nerve.PathClass.comp (verticalPath covers cof horizontal vertical evaluate false)
      (horizontalPath covers cof horizontal vertical evaluate true) := by
  rw [horizontal_path_common,vertical_path_common,vertical_path_common,horizontal_path_common,
    common_path_comp,common_path_comp]

section SeparatedPaths

variable (sourceSeparated : RowSeparated source.rows)
  (firstSeparated : RowSeparated horizontal.apex.rows) (secondSeparated : RowSeparated vertical.apex.rows)

set_option hygiene false in
local notation "Separated" => separatedCategory covers cof source.rows target.rows sortEq

noncomputable def separatedVertex (position : Bool × Bool) : (Separated).Obj :=
  ⟨vertex covers cof horizontal vertical evaluate position, fun same =>
    sourceSeparated _ _ (fun slot => congrArg (fun key => key.inputs slot) same)⟩

noncomputable def separatedCenter : (Separated).Obj :=
  ⟨commonRoof covers cof horizontal vertical evaluate,fun same =>
    apex_separated covers cof horizontal vertical firstSeparated secondSeparated _ _
      (fun slot => congrArg (fun key => key.inputs slot) same)⟩

noncomputable def separatedVertexMove (position : Bool × Bool) :
    (Separated).Hom (separatedVertex covers cof horizontal vertical evaluate sourceSeparated position)
      (separatedCenter covers cof horizontal vertical evaluate firstSeparated secondSeparated) :=
  vertexMove covers cof horizontal vertical evaluate position

set_option hygiene false in
local notation "SPC(" a "," b ")" => Nerve.PathClass (Separated)
  (separatedVertex covers cof horizontal vertical evaluate sourceSeparated a)
  (separatedVertex covers cof horizontal vertical evaluate sourceSeparated b)

noncomputable def separatedHorizontal (y : Bool) : SPC((false,y),(true,y)) :=
  Quot.mk _ ((horizontalEdge covers cof horizontal vertical evaluate y).separatedPath covers cof _
    sourceSeparated firstSeparated)

noncomputable def separatedVertical (x : Bool) : SPC((x,false),(x,true)) :=
  Quot.mk _ ((verticalEdge covers cof horizontal vertical evaluate x).separatedPath covers cof _
    sourceSeparated secondSeparated)

theorem separated_boundary_forget :
    Nerve.PathClass.map (includeSeparated covers cof source.rows target.rows)
      (Nerve.PathClass.comp
        (separatedHorizontal covers cof horizontal vertical evaluate sourceSeparated firstSeparated false)
        (separatedVertical covers cof horizontal vertical evaluate sourceSeparated secondSeparated true)) =
    Nerve.PathClass.map (includeSeparated covers cof source.rows target.rows)
      (Nerve.PathClass.comp
        (separatedVertical covers cof horizontal vertical evaluate sourceSeparated secondSeparated false)
        (separatedHorizontal covers cof horizontal vertical evaluate sourceSeparated firstSeparated true)) :=
  boundary_paths_equal covers cof horizontal vertical evaluate

end SeparatedPaths

end Evaluation

section Nullary

variable {source target : Models}
  (first next : (ModelCat).Hom source target)
  {op : header.signature.Operation}
  (empty : (header.signature.head op).inputs.scope.Variable → False)
  (row : source.rows.Row op)

include empty in
/-- Strict endpoints preserve the same nullary output, even with
    different actual witnesses for that row in the target. -/
theorem nullary_output_eq :
    (first.carrier.component (header.signature.head op).sort).apply (source.rows.output row) =
      (next.carrier.component (header.signature.head op).sort).apply (source.rows.output row) :=
  (first.rows.output row).symm.trans
    ((target.full.1.functional (first.rows.row row) (next.rows.row row)
      (fun slot => (empty slot).elim)).trans (next.rows.output row))

include empty in
/-- At an input-separated target, the full nullary row witness
    already agrees before passing to any roof equivalence. -/
theorem nullary_row_eq (separated : RowSeparated target.rows) :
    first.rows.row row = next.rows.row row :=
  separated _ _ (fun slot => (empty slot).elim)

end Nullary

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FunctionalRoofCylinders.Squares
