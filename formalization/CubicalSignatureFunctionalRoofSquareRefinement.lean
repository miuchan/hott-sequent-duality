import CubicalSignatureFunctionalRoofSquares

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FunctionalRoofCylinders.Squares.Refinement

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Transformation)
open RoofNerves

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

/-- Keep the weak projection and both chosen sections, as maps of
    the actual full row models. -/
structure Axis (first next : Cylinder covers cof source) where
  value : (ModelCat).Hom first.apex next.apex
  over : value ≫ₘ next.projection = first.projection
  ends : ∀ side, first.ends side ≫ₘ value = next.ends side

namespace Axis

def identity (axis : Cylinder covers cof source) : Axis covers cof axis axis where
  value := (ModelCat).id axis.apex
  over := rfl
  ends _ := rfl

def comp {first middle last : Cylinder covers cof source}
    (one : Axis covers cof first middle) (two : Axis covers cof middle last) :
    Axis covers cof first last where
  value := one.value ≫ₘ two.value
  over := (congrArg (fun arrow => one.value ≫ₘ arrow) two.over).trans one.over
  ends side := (congrArg (fun arrow => arrow ≫ₘ two.value) (one.ends side)).trans (two.ends side)

end Axis

section ProductMap

variable {firstH nextH firstV nextV : Cylinder covers cof source}
  (movesH : Axis covers cof firstH nextH) (movesV : Axis covers cof firstV nextV)

set_option hygiene false in
local notation "Old" => apex covers cof firstH firstV

set_option hygiene false in
local notation "New" => apex covers cof nextH nextV

private theorem product_carrier_square :
    composeMap ((leftProjection covers cof firstH firstV ≫ₘ movesH.value).carrier) nextH.projection.carrier =
      composeMap ((rightProjection covers cof firstH firstV ≫ₘ movesV.value).carrier) nextV.projection.carrier := by
  have left := congrArg (fun arrow : (ModelCat).Hom firstH.apex source => arrow.carrier) movesH.over
  have right := congrArg (fun arrow : (ModelCat).Hom firstV.apex source => arrow.carrier) movesV.over
  exact (congrArg (composeMap (leftProjection covers cof firstH firstV).carrier) left).trans
    ((DiagramPullback.commutes firstH.projection.carrier firstV.projection.carrier).trans
      (congrArg (composeMap (rightProjection covers cof firstH firstV).carrier) right).symm)

/-- The literal map of paired rows. The carrier square suffices
    for this lift, even when the common model has duplicate rows. -/
noncomputable def productMap : (ModelCat).Hom (Old) (New) :=
  ⟨DiagramPullback.lift nextH.projection.carrier nextV.projection.carrier
      (leftProjection covers cof firstH firstV ≫ₘ movesH.value).carrier
      (rightProjection covers cof firstH firstV ≫ₘ movesV.value).carrier
      (product_carrier_square covers cof movesH movesV),
    DemandInterpretation.Pullback.liftRows nextH.projection.rows nextV.projection.rows source.full.1.functional
      (leftProjection covers cof firstH firstV ≫ₘ movesH.value).rows
      (rightProjection covers cof firstH firstV ≫ₘ movesV.value).rows (product_carrier_square covers cof movesH movesV)⟩

theorem product_left :
    productMap covers cof movesH movesV ≫ₘ leftProjection covers cof nextH nextV =
      leftProjection covers cof firstH firstV ≫ₘ movesH.value :=
  rfl

theorem product_right :
    productMap covers cof movesH movesV ≫ₘ rightProjection covers cof nextH nextV =
      rightProjection covers cof firstH firstV ≫ₘ movesV.value :=
  rfl

theorem product_over :
    productMap covers cof movesH movesV ≫ₘ projection covers cof nextH nextV =
      projection covers cof firstH firstV :=
  congrArg (fun arrow => leftProjection covers cof firstH firstV ≫ₘ arrow) movesH.over

private theorem product_maps_ext {origin : Models} {one two : (ModelCat).Hom origin (New)}
    (onLeft : one ≫ₘ leftProjection covers cof nextH nextV = two ≫ₘ leftProjection covers cof nextH nextV)
    (onRight : one ≫ₘ rightProjection covers cof nextH nextV = two ≫ₘ rightProjection covers cof nextH nextV) :
    one = two := by
  apply Strict.ext covers
  · apply DiagramMap.ext_components
    intro sort _ value
    exact Subtype.ext (Prod.ext
      (congrArg (fun arrow => (arrow.carrier.component sort).apply value) onLeft)
      (congrArg (fun arrow => (arrow.carrier.component sort).apply value) onRight))
  · intro op row
    have left := congrArg (fun arrow => arrow.rows.row (op := op) row) onLeft
    have right := congrArg (fun arrow => arrow.rows.row (op := op) row) onRight
    change (one.rows.row row).left = (two.rows.row row).left at left
    change (one.rows.row row).right = (two.rows.row row).right at right
    generalize one.rows.row row = oneRow at *
    generalize two.rows.row row = twoRow at *
    cases oneRow
    cases twoRow
    cases left
    cases right
    rfl

theorem product_corner (x y : Bool) :
    corner covers cof firstH firstV x y ≫ₘ productMap covers cof movesH movesV =
      corner covers cof nextH nextV x y :=
  product_maps_ext covers cof (movesH.ends x) (movesV.ends y)

theorem product_horizontal (y : Bool) :
    alongHorizontal covers cof firstH firstV y ≫ₘ productMap covers cof movesH movesV =
      movesH.value ≫ₘ alongHorizontal covers cof nextH nextV y := by
  apply product_maps_ext covers cof
  · rfl
  · change firstH.projection ≫ₘ (firstV.ends y ≫ₘ movesV.value) =
      (movesH.value ≫ₘ nextH.projection) ≫ₘ nextV.ends y
    exact (congrArg (fun arrow => firstH.projection ≫ₘ arrow) (movesV.ends y)).trans
      (congrArg (fun arrow => arrow ≫ₘ nextV.ends y) movesH.over.symm)

theorem product_vertical (x : Bool) :
    alongVertical covers cof firstH firstV x ≫ₘ productMap covers cof movesH movesV =
      movesV.value ≫ₘ alongVertical covers cof nextH nextV x := by
  apply product_maps_ext covers cof
  · change firstV.projection ≫ₘ (firstH.ends x ≫ₘ movesH.value) =
      (movesV.value ≫ₘ nextV.projection) ≫ₘ nextH.ends x
    exact (congrArg (fun arrow => firstV.projection ≫ₘ arrow) (movesH.ends x)).trans
      (congrArg (fun arrow => arrow ≫ₘ nextH.ends x) movesV.over.symm)
  · rfl

theorem product_id (horizontal vertical : Cylinder covers cof source) :
    productMap covers cof (Axis.identity covers cof horizontal) (Axis.identity covers cof vertical) =
      (ModelCat).id (apex covers cof horizontal vertical) := by
  exact product_maps_ext covers cof rfl rfl

theorem product_comp {finishH finishV : Cylinder covers cof source}
    (lastH : Axis covers cof nextH finishH) (lastV : Axis covers cof nextV finishV) :
    productMap covers cof (movesH.comp covers cof lastH) (movesV.comp covers cof lastV) =
      productMap covers cof movesH movesV ≫ₘ productMap covers cof lastH lastV := by
  exact product_maps_ext covers cof rfl rfl

end ProductMap

/-- Corners and axis edges together with the common square roof. -/
inductive Position
  | corner (x y : Bool)
  | horizontal (y : Bool)
  | vertical (x : Bool)
  | center

inductive Incidence : Position → Position → Type
  | same (position : Position) : Incidence position position
  | cornerHorizontal (x y : Bool) : Incidence (.corner x y) (.horizontal y)
  | cornerVertical (x y : Bool) : Incidence (.corner x y) (.vertical x)
  | cornerCenter (x y : Bool) : Incidence (.corner x y) .center
  | horizontalCenter (y : Bool) : Incidence (.horizontal y) .center
  | verticalCenter (x : Bool) : Incidence (.vertical x) .center

namespace Incidence

private def comp : ∀ {a b c}, Incidence a b → Incidence b c → Incidence a c
  | _, _, _, .same _, next => next
  | _, _, _, first, .same _ => first
  | _, _, _, .cornerHorizontal x y, .horizontalCenter _ => .cornerCenter x y
  | _, _, _, .cornerVertical x y, .verticalCenter _ => .cornerCenter x y

private theorem unique {a b : Position} (first next : Incidence a b) : first = next := by
  cases first <;> cases next <;> rfl

/-- A thin category with the two possible corner-to-center composites
    identified as the one given incidence. -/
def category : SortCategory.{0,0} where
  Obj := Position
  Hom := Incidence
  id := Incidence.same
  thenDo := comp
  id_then _ := unique _ _
  then_id _ := unique _ _
  assoc _ _ _ := unique _ _

end Incidence

section IncidenceDiagram

variable {target : Models} {horizontal vertical : Cylinder covers cof source}
  (fixed : Bool × Bool → (ModelCat).Hom source target)

set_option hygiene false in
local notation "Global" => wholeCategory covers cof source.rows target.rows sortEq

/-- The specified boundary corners are literal strict maps. Each
    evaluated corner of the square is required to be that map. -/
structure MarkedSquare where
  value : (ModelCat).Hom (apex covers cof horizontal vertical) target
  agrees : ∀ position, evaluatedCorner covers cof horizontal vertical value position = fixed position

namespace MarkedSquare

variable (square : MarkedSquare covers cof (horizontal := horizontal) (vertical := vertical) fixed)

noncomputable def horizontalBoundary (y : Bool) :
    CertifiedHomotopy covers cof (fun x => fixed (x,y)) :=
  let assessed := horizontalEdge covers cof horizontal vertical square.value y
  ⟨assessed.cylinder,assessed.evaluate,fun x => (assessed.reads x).trans (square.agrees (x,y))⟩

noncomputable def verticalBoundary (x : Bool) :
    CertifiedHomotopy covers cof (fun y => fixed (x,y)) :=
  let assessed := verticalEdge covers cof horizontal vertical square.value x
  ⟨assessed.cylinder,assessed.evaluate,fun y => (assessed.reads y).trans (square.agrees (x,y))⟩

noncomputable def centerFor (position : Bool → Bool × Bool) :
    CertifiedHomotopy covers cof (fun side => fixed (position side)) :=
  ⟨centralCylinder covers cof horizontal vertical position,square.value,fun side => square.agrees (position side)⟩

noncomputable def compareHorizontal (y : Bool) :
    CertifiedHomotopy.Comparison covers cof _
      (square.horizontalBoundary covers cof fixed y)
      (square.centerFor covers cof fixed (fun x => (x,y))) :=
  let comparison := horizontal_comparison covers cof horizontal vertical square.value y
  ⟨comparison.value,comparison.onBase,comparison.onEvaluation,comparison.onEnds⟩

noncomputable def compareVertical (x : Bool) :
    CertifiedHomotopy.Comparison covers cof _
      (square.verticalBoundary covers cof fixed x)
      (square.centerFor covers cof fixed (fun y => (x,y))) :=
  let comparison := vertical_comparison covers cof horizontal vertical square.value x
  ⟨comparison.value,comparison.onBase,comparison.onEvaluation,comparison.onEnds⟩

def fixedGraph (position : Bool × Bool) : (Global).Obj :=
  graphRoof (cof := cof) covers (fixed position).rows source.full

noncomputable def displayRoof : Position → (Global).Obj
  | .corner x y => fixedGraph covers cof fixed (x,y)
  | .horizontal y => (square.horizontalBoundary covers cof fixed y).roof covers cof _
  | .vertical x => (square.verticalBoundary covers cof fixed x).roof covers cof _
  | .center => (square.centerFor covers cof fixed (fun _ => (false,false))).roof covers cof _

noncomputable def displayArrow : ∀ {a b}, Incidence a b →
    (Global).Hom (square.displayRoof covers cof fixed a) (square.displayRoof covers cof fixed b)
  | _, _, .same position => (Global).id (square.displayRoof covers cof fixed position)
  | _, _, .cornerHorizontal x y => (square.horizontalBoundary covers cof fixed y).endpointRefinement covers cof _ x
  | _, _, .cornerVertical x y => (square.verticalBoundary covers cof fixed x).endpointRefinement covers cof _ y
  | _, _, .cornerCenter x y => (square.centerFor covers cof fixed (fun _ => (x,y))).endpointRefinement covers cof _ false
  | _, _, .horizontalCenter y => (square.compareHorizontal covers cof fixed y).roofRefinement covers cof _
  | _, _, .verticalCenter x => (square.compareVertical covers cof fixed x).roofRefinement covers cof _

/-- The full diagram of corner, edge and square roofs. Its composable
    arrows realize all eight actual corner-to-edge-to-square triangles. -/
noncomputable def diagram : Functor Incidence.category (Global) where
  obj := square.displayRoof covers cof fixed
  map := square.displayArrow covers cof fixed
  map_id _ := rfl
  map_comp first next := by
    cases first <;> cases next
    all_goals first
      | rfl
      | exact ((square.compareHorizontal covers cof fixed _).refines_endpoint covers cof _ _).symm
      | exact ((square.compareVertical covers cof fixed _).refines_endpoint covers cof _ _).symm

end MarkedSquare

end IncidenceDiagram

section Coherence

variable {target : Models} {firstH nextH firstV nextV : Cylinder covers cof source}
  (movesH : Axis covers cof firstH nextH) (movesV : Axis covers cof firstV nextV)
  (fixed : Bool × Bool → (ModelCat).Hom source target)
  (first : MarkedSquare covers cof (horizontal := firstH) (vertical := firstV) fixed)
  (next : MarkedSquare covers cof (horizontal := nextH) (vertical := nextV) fixed)
  (agrees : productMap covers cof movesH movesV ≫ₘ next.value = first.value)

set_option hygiene false in
local notation "Global" => wholeCategory covers cof source.rows target.rows sortEq

/-- The new evaluation inherits precisely the old marked corners
    from the strict equality of complete evaluation maps. -/
noncomputable def markRefinement (newEvaluation : (ModelCat).Hom (apex covers cof nextH nextV) target)
    (preserves : productMap covers cof movesH movesV ≫ₘ newEvaluation = first.value) :
    MarkedSquare covers cof (horizontal := nextH) (vertical := nextV) fixed where
  value := newEvaluation
  agrees position :=
    (congrArg (fun step => step ≫ₘ newEvaluation)
      (product_corner covers cof movesH movesV position.1 position.2)).symm.trans
      ((congrArg ((ModelCat).thenDo (corner covers cof firstH firstV position.1 position.2)) preserves).trans
        (first.agrees position))

noncomputable def horizontalChange (y : Bool) :
    CertifiedHomotopy.Comparison covers cof _
      (first.horizontalBoundary covers cof fixed y) (next.horizontalBoundary covers cof fixed y) where
  value := movesH.value
  onBase := movesH.over
  onEvaluation := (congrArg (fun arrow => arrow ≫ₘ next.value)
    (product_horizontal covers cof movesH movesV y).symm).trans
    (congrArg ((ModelCat).thenDo (alongHorizontal covers cof firstH firstV y)) agrees)
  onEnds := movesH.ends

noncomputable def verticalChange (x : Bool) :
    CertifiedHomotopy.Comparison covers cof _
      (first.verticalBoundary covers cof fixed x) (next.verticalBoundary covers cof fixed x) where
  value := movesV.value
  onBase := movesV.over
  onEvaluation := (congrArg (fun arrow => arrow ≫ₘ next.value)
    (product_vertical covers cof movesH movesV x).symm).trans
    (congrArg ((ModelCat).thenDo (alongVertical covers cof firstH firstV x)) agrees)
  onEnds := movesV.ends

noncomputable def centralChange (position : Bool → Bool × Bool) :
    CertifiedHomotopy.Comparison covers cof _
      (first.centerFor covers cof fixed position) (next.centerFor covers cof fixed position) where
  value := productMap covers cof movesH movesV
  onBase := product_over covers cof movesH movesV
  onEvaluation := agrees
  onEnds side := product_corner covers cof movesH movesV (position side).1 (position side).2

noncomputable def refinementComponent : ∀ position,
    (Global).Hom ((first.diagram covers cof fixed).obj position) ((next.diagram covers cof fixed).obj position)
  | .corner x y => (Global).id (MarkedSquare.fixedGraph covers cof fixed (x,y))
  | .horizontal y => (horizontalChange covers cof movesH movesV fixed first next agrees y).roofRefinement covers cof _
  | .vertical x => (verticalChange covers cof movesH movesV fixed first next agrees x).roofRefinement covers cof _
  | .center => (centralChange covers cof movesH movesV fixed first next agrees
      (fun _ => (false,false))).roofRefinement covers cof _

/-- The product refinement is an actual natural transformation of
    the corner-edge-square diagrams, and is the identity at each
    of the four fixed graph roofs. -/
noncomputable def incidenceRefinement :
    Transformation (first.diagram covers cof fixed) (next.diagram covers cof fixed) where
  component := refinementComponent covers cof movesH movesV fixed first next agrees
  natural arrow := by
    cases arrow with
    | same position => rfl
    | cornerHorizontal x y =>
      exact (horizontalChange covers cof movesH movesV fixed first next agrees y).refines_endpoint covers cof _ x
    | cornerVertical x y =>
      exact (verticalChange covers cof movesH movesV fixed first next agrees x).refines_endpoint covers cof _ y
    | cornerCenter x y =>
      exact (centralChange covers cof movesH movesV fixed first next agrees (fun _ => (x,y))).refines_endpoint covers cof _ false
    | horizontalCenter y =>
      have structural := product_horizontal covers cof movesH movesV y
      apply WholeHom.ext covers
      · exact congrArg (fun arrow : (ModelCat).Hom firstH.apex (apex covers cof nextH nextV) => arrow.carrier) structural
      · intro op row
        exact congrArg (fun arrow : (ModelCat).Hom firstH.apex (apex covers cof nextH nextV) =>
          arrow.rows.row (op := op) row) structural
    | verticalCenter x =>
      have structural := product_vertical covers cof movesH movesV x
      apply WholeHom.ext covers
      · exact congrArg (fun arrow : (ModelCat).Hom firstV.apex (apex covers cof nextH nextV) => arrow.carrier) structural
      · intro op row
        exact congrArg (fun arrow : (ModelCat).Hom firstV.apex (apex covers cof nextH nextV) =>
          arrow.rows.row (op := op) row) structural

theorem corner_identity (x y : Bool) :
    (incidenceRefinement covers cof movesH movesV fixed first next agrees).component (.corner x y) =
      (Global).id (MarkedSquare.fixedGraph covers cof fixed (x,y)) :=
  rfl

/-- The natural transformation realizes an actual simplicial homotopy
    in all degrees, including the comparison of the eight triangles. -/
noncomputable def simplicialComparison :
    Nerve.SimplicialHomotopy (first.diagram covers cof fixed) (next.diagram covers cof fixed) :=
  Nerve.transformationHomotopy (incidenceRefinement covers cof movesH movesV fixed first next agrees)

include agrees in
theorem horizontal_boundary_fixed (y : Bool) :
    (Quot.mk _ ((first.horizontalBoundary covers cof fixed y).endpointPath covers cof _) :
      Nerve.PathClass (Global)
        (MarkedSquare.fixedGraph covers cof fixed (false,y))
        (MarkedSquare.fixedGraph covers cof fixed (true,y))) =
    Quot.mk _ ((next.horizontalBoundary covers cof fixed y).endpointPath covers cof _) :=
  (horizontalChange covers cof movesH movesV fixed first next agrees y).endpoint_pathClass_eq covers cof _

include agrees in
theorem vertical_boundary_fixed (x : Bool) :
    (Quot.mk _ ((first.verticalBoundary covers cof fixed x).endpointPath covers cof _) :
      Nerve.PathClass (Global)
        (MarkedSquare.fixedGraph covers cof fixed (x,false))
        (MarkedSquare.fixedGraph covers cof fixed (x,true))) =
    Quot.mk _ ((next.verticalBoundary covers cof fixed x).endpointPath covers cof _) :=
  (verticalChange covers cof movesH movesV fixed first next agrees x).endpoint_pathClass_eq covers cof _

end Coherence

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FunctionalRoofCylinders.Squares.Refinement
