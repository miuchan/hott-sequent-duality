import SyntacticCwFHammockCoarseBackwardRightUnitTriangle
import SyntacticCwFHammockRightUnitPaddedTriangle
import SyntacticCwFHammockAmbientSixColumns
import SyntacticCwFHammockMovingRoofTripod

namespace SyntacticCwF.Hammock.CoarseBackwardPaddedUnit

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (compose)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)
open NatCubical.Glue.Sections.SignatureSimplicialHorn (omitVertex)
open MovingRoofs (Replacement)
open MovingSixColumns (marks node Position)
open CoarseBackwardRightUnit (pad)
open CoarseBackwardRightUnitTriangle (exterior frames)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M V W : Marking C) (data : Replacement V M)
  (covers : HypercoverSystem (D := C) V.weak)
  (keep : ∀ {A B} (f : C.Hom A B), V.weak f → W.weak f)
  (cancel : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), W.weak g → W.weak (C.thenDo f g) → W.weak f)

private abbrev J := UnrestrictedArrowSquares.category M
private abbrev A := UnrestrictedArrowSquares.target M
private abbrev E := UnrestrictedArrowSquares.source M
private abbrev Dia := DiagramHypercovers.category (C := C) (J M)
private abbrev Vd := marks (J := J M) V
private abbrev Wd := marks (J := J M) W
private abbrev H := HypercoverSystem (D := Dia M) (Vd M V).weak
private abbrev geometry : H M V := DiagramHypercovers.system V.weak covers
private abbrev idSelection := (pad M).comp (CoarseBackwardFusion.nextArrow M)

/-- The separately chosen reversal of the original coarse row. -/
def firstRoof : Cocycle (Vd M V).weak (A M) (E M) :=
  ⟨data.selected, ⟨data.cover, fun _ => trivial⟩, ⟨data.exit, fun _ => trivial⟩, data.coverMarked⟩

/-- The chosen strong reversal of the literal identity on the old
    source diagram, using original unrestricted strict squares. -/
def idRoof : Cocycle (Vd M V).weak (E M) (E M) where
  apex := (idSelection M).comp data.selected
  left := ⟨⟨fun i => data.cover.component ((idSelection M).obj i),
    fun f => data.cover.natural ((idSelection M).map f)⟩, fun _ => trivial⟩
  right := ⟨⟨fun i => data.exit.component ((idSelection M).obj i),
    fun f => data.exit.natural ((idSelection M).map f)⟩, fun _ => trivial⟩
  cover i := data.coverMarked ((idSelection M).obj i)

def graph : (Dia M).Hom (E M) (idRoof M V data).apex :=
  ⟨⟨fun i => data.graph.component ((idSelection M).obj i), fun f => data.graph.natural ((idSelection M).map f)⟩, fun _ => trivial⟩

theorem graph_left : (Dia M).thenDo (graph M V data) (idRoof M V data).left = (Dia M).id (E M) :=
  DiagramHypercovers.diagramExt (J M) fun i => data.graph_cover ((idSelection M).obj i)
theorem graph_right : (Dia M).thenDo (graph M V data) (idRoof M V data).right = (Dia M).id (E M) :=
  DiagramHypercovers.diagramExt (J M) fun i => data.graph_exit ((idSelection M).obj i)

include keep in
private theorem includesDiagram {F G : (Dia M).Obj} (f : (Dia M).Hom F G) (h : (Vd M V).weak f) : (Wd M W).weak f :=
  fun i => keep (f.component i) (h i)

include cancel in
private theorem cancelsDiagram {F G K : (Dia M).Obj} (f : (Dia M).Hom F G) (g : (Dia M).Hom G K)
    (h : (Wd M W).weak g) (both : (Wd M W).weak ((Dia M).thenDo f g)) : (Wd M W).weak f :=
  fun i => cancel (f.component i) (g.component i) (h i) (both i)

/-- Concrete padded triangle of original moving words at a right
    identity, using the original strong replacement and its graph. -/
def padded := RightUnitPaddedTriangle.fill (Vd M V) (geometry M V covers) (firstRoof M V data) (idRoof M V data)
  (graph M V data) (graph_left M V data) (graph_right M V data) (Wd M W)
  (includesDiagram M V W keep) (cancelsDiagram M W cancel)

private theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨i, bound⟩
  by_cases zero : i = 0
  · exact Or.inl (Fin.ext zero)
  by_cases one : i = 1
  · exact Or.inr (Or.inl (Fin.ext one))
  · exact Or.inr (Or.inr (Fin.ext (show i = 2 by omega)))

private abbrev composedRoof := compose (geometry M V covers) (firstRoof M V data) (idRoof M V data)
private abbrev marksA {i j : (J M).Obj} (f : (J M).Hom i j) (h : (exterior M W).weak f) : W.weak ((A M).map f) := h.1
private abbrev marksE {i j : (J M).Obj} (f : (J M).Hom i j) (h : (exterior M W).weak f) : W.weak ((E M).map f) := h.2

private theorem rowKeeps (i : Fin 3) (s : Position) {j k : (J M).Obj} (f : (J M).Hom j k) (h : (exterior M W).weak f) :
    W.weak ((node V s ((padded M V W data covers keep cancel).obj i)).map f) := by
  have first := MovingRoofComparisons.apexMarked V (A M) (E M) (exterior M W) W keep cancel (marksA M W)
    (MovingRoofTripod.family V (firstRoof M V data)) f h
  have second := MovingRoofComparisons.apexMarked V (E M) (E M) (exterior M W) W keep cancel (marksE M W)
    (MovingRoofTripod.family V (idRoof M V data)) f h
  have both := MovingRoofComparisons.apexMarked V (A M) (E M) (exterior M W) W keep cancel (marksA M W)
    (MovingRoofTripod.family V (composedRoof M V data covers)) f h
  rcases three i with rfl | rfl | rfl <;> cases s <;> first
    | exact first
    | exact second
    | exact both
    | exact marksE M W f h

/-- Attach the exact ambient vertical certificates to every moving
    vertex, leaving all phase maps untouched. -/
def scopedPhase := AmbientSixColumns.scope V W (exterior M W) (A M) (E M) (padded M V W data covers keep cancel)
  (rowKeeps M V W data covers keep cancel)

variable (X Y : C.Obj)
abbrev draw := AmbientSixColumns.framed V W (exterior M W) (A M) (E M) keep (marksA M W) (marksE M W) X Y

/-- The identity-graph insertion and the two-step binary right-unit
    route are the boundary of a single actual framed two-cell, with
    all moving strict squares and all original backward labels. -/
def fill : Simplicial.Map (simplicialProduct (frames M V W X Y) (representable 2))
    (CoarseBackwardRightUnitTriangle.targetSpace V W X Y) :=
  FramedRoofTriangles.render (draw M V W keep X Y) (scopedPhase M V W data covers keep cancel)


private abbrev shapes := AmbientSixColumns.Shapes V W (A M) (E M)

def scopeFace {n : Nat} (shape : Nerve.OrdinalMap n 2) (other : Nerve.Simplex (shapes M V W) n)
    (reads : Nerve.restrict (padded M V W data covers keep cancel) shape = other) :=
  AmbientSixColumns.scope V W (exterior M W) (A M) (E M) other fun i s {_ _} f h =>
    (congrArg (fun phase : Nerve.Simplex (shapes M V W) n => W.weak ((node V s (phase.obj i)).map f)) reads) ▸
      rowKeeps M V W data covers keep cancel (shape.value i) s f h

private theorem scopeFace_reads {n : Nat} (shape : Nerve.OrdinalMap n 2) (other : Nerve.Simplex (shapes M V W) n)
    (reads : Nerve.restrict (padded M V W data covers keep cancel) shape = other) :
    Nerve.restrict (scopedPhase M V W data covers keep cancel) shape = scopeFace M V W data covers keep cancel shape other reads := by
  cases reads
  rfl

abbrev first := RightUnitPaddedTriangle.first (Vd M V) (geometry M V covers) (firstRoof M V data) (idRoof M V data)
  (graph M V data) (graph_left M V data) (graph_right M V data) (Wd M W) (includesDiagram M V W keep) (cancelsDiagram M W cancel)
private abbrev second := RightUnitPaddedTriangle.second (Vd M V) (geometry M V covers) (firstRoof M V data) (idRoof M V data)
  (Wd M W) (includesDiagram M V W keep)
private abbrev diagonal := RightUnitPaddedTriangle.diagonal (Vd M V) (firstRoof M V data) (idRoof M V data)
  (graph M V data) (graph_left M V data) (graph_right M V data) (Wd M W) (includesDiagram M V W keep) (cancelsDiagram M W cancel)

abbrev unitSide := FramedRoofTriangles.render (draw M V W keep X Y)
  (scopeFace M V W data covers keep cancel (omitVertex (2 : Fin 3))
    (FramedRoofTriangles.side (first M V W data covers keep cancel)) (FramedRoofTriangles.triangle_first _ _))
abbrev binarySide := FramedRoofTriangles.render (draw M V W keep X Y)
  (scopeFace M V W data covers keep cancel (omitVertex (0 : Fin 3))
    (FramedRoofTriangles.side (second M V W data covers keep)) (FramedRoofTriangles.triangle_second _ _))

/-- Render the locally padded identity insertion/deletion graph
    in the original moving frame. -/
def deletionSide := FramedRoofTriangles.render (draw M V W keep X Y)
  (scopeFace M V W data covers keep cancel (omitVertex (1 : Fin 3))
    (FramedRoofTriangles.side (diagonal M V W data keep cancel))
    (RightUnitPaddedTriangle.diagonal_face (Vd M V) (geometry M V covers) (firstRoof M V data) (idRoof M V data)
      (graph M V data) (graph_left M V data) (graph_right M V data) (Wd M W) (includesDiagram M V W keep) (cancelsDiagram M W cancel)))

/-- First boundary: the direct unit refinement into the original
    chosen strong pullback. -/
theorem unit_boundary : (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (2 : Fin 3))).thenMap
    (fill M V W data covers keep cancel X Y) = unitSide M V W data covers keep cancel X Y :=
  congrArg (FramedRoofTriangles.render (draw M V W keep X Y))
    (scopeFace_reads M V W data covers keep cancel _ _ (FramedRoofTriangles.triangle_first _ _))

/-- Second boundary: the binary compression comparison with the
    separately chosen reversal of the identity. -/
theorem binary_boundary : (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (0 : Fin 3))).thenMap
    (fill M V W data covers keep cancel X Y) = binarySide M V W data covers keep cancel X Y :=
  congrArg (FramedRoofTriangles.render (draw M V W keep X Y))
    (scopeFace_reads M V W data covers keep cancel _ _ (FramedRoofTriangles.triangle_second _ _))

/-- The named original deletion edge is the exact third face of
    the binary unit comparison in the actual framed hammock. -/
theorem deletion_boundary : (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (1 : Fin 3))).thenMap
    (fill M V W data covers keep cancel X Y) = deletionSide M V W data covers keep cancel X Y :=
  congrArg (FramedRoofTriangles.render (draw M V W keep X Y)) (scopeFace_reads M V W data covers keep cancel _ _
    (RightUnitPaddedTriangle.diagonal_face (Vd M V) (geometry M V covers) (firstRoof M V data) (idRoof M V data)
      (graph M V data) (graph_left M V data) (graph_right M V data) (Wd M W) (includesDiagram M V W keep) (cancelsDiagram M W cancel)))

/-- The actual unit lift in the padded triangle has the very same
    apex components as the earlier original/normalized corridor. -/
theorem insertion_reads (i : (J M).Obj) :
    (RightUnitPaddedTriangle.insertApex (Vd M V) (geometry M V covers) (firstRoof M V data) (idRoof M V data)
      (graph M V data) (graph_left M V data)).component i = CoarseBackwardRightUnit.insert M V data covers i := rfl

end
end SyntacticCwF.Hammock.CoarseBackwardPaddedUnit
