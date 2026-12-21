import SyntacticCwFHammockCoarseBackwardRightUnit
import SyntacticCwFHammockFramedRoofNerveEdge

namespace SyntacticCwF.Hammock.CoarseBackwardRightUnitTriangle

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open OperationalHypercovers (HypercoverSystem Cocycle)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)
open NatCubical.Glue.Sections.SignatureSimplicialHorn (omitVertex)
open MovingRoofs (Replacement Move)
open CoarseBackwardRightUnit (originalSeed original pulled normalize normalizedFromSeed normalizedToPulled normalizedDirectToPulled)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M V W : Marking C) (data : Replacement V M)
  (covers : HypercoverSystem (D := C) V.weak)
  (keeps : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)
  (ambient : ∀ {A B} (f : C.Hom A B), V.weak f → W.weak f)
  (cancel : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), W.weak g →
    W.weak (C.thenDo f g) → W.weak f)

private abbrev Arrows := UnrestrictedArrowSquares.category M
private abbrev Strong := MovingRoofs.category V
private abbrev A := UnrestrictedArrowSquares.target M
private abbrev E := UnrestrictedArrowSquares.source M

/-- The vertical parameter arrows retain their original exterior
    ambient marks. No strong mark is imposed on a phase refinement. -/
def exterior : Marking (Arrows M) where
  weak s := W.weak s.target ∧ W.weak s.source
  identity _ := ⟨W.identity _, W.identity _⟩
  compose f g := ⟨W.compose f.1 g.1, W.compose f.2 g.2⟩

private def target : Functor (Strong V) C where
  obj r := r.leftEnd
  map s := s.left
  map_id _ := rfl
  map_comp _ _ := rfl
private def source : Functor (Strong V) C where
  obj r := r.rightEnd
  map s := s.right
  map_id _ := rfl
  map_comp _ _ := rfl
private def apex : Functor (Strong V) C where
  obj r := r.apex
  map s := s.apex
  map_id _ := rfl
  map_comp _ _ := rfl

private def family (F : Functor (Arrows M) (Strong V)) (left : F.comp (target V) = A M)
    (right : F.comp (source V) = E M) : MovingRoofComparisons.Family V (A M) (E M) :=
  left ▸ right ▸
    ⟨F.comp (apex V), ⟨fun i => (F.obj i).left, fun f => (F.map f).readsLeft⟩,
      ⟨fun i => (F.obj i).right, fun f => (F.map f).readsRight⟩, fun i => (F.obj i).marked⟩

private abbrev norm := (MovingRoofs.widen V M keeps).comp (normalize M V data)
private abbrev seedFamily := family M V ((originalSeed M).comp (normalize M V data)) rfl rfl
private abbrev arrowFamily := family M V ((original M V data).comp (norm M V data keeps)) rfl rfl
private abbrev pulledFamily := family M V ((pulled M V data covers).comp (norm M V data keeps)) rfl rfl

private def selectApex {F G : Functor (Arrows M) (Strong V)} (h : Transformation F G) :
    Transformation (F.comp (apex V)) (G.comp (apex V)) where
  component i := (h.component i).apex
  natural f := congrArg Move.apex (h.natural f)

private def firstMove : MovingRoofComparisons.Refinement V (A M) (E M) (seedFamily M V data) (arrowFamily M V data keeps) where
  move := selectApex M V (normalizedFromSeed M V data keeps)
  cover i := ((normalizedFromSeed M V data keeps).component i).readsLeft.trans (C.then_id _)
  exit i := ((normalizedFromSeed M V data keeps).component i).readsRight.trans (C.then_id _)
private def secondMove : MovingRoofComparisons.Refinement V (A M) (E M) (arrowFamily M V data keeps) (pulledFamily M V data covers keeps) where
  move := selectApex M V (normalizedToPulled M V data covers keeps)
  cover i := ((normalizedToPulled M V data covers keeps).component i).readsLeft.trans (C.then_id _)
  exit i := ((normalizedToPulled M V data covers keeps).component i).readsRight.trans (C.then_id _)
private def directMove : MovingRoofComparisons.Refinement V (A M) (E M) (seedFamily M V data) (pulledFamily M V data covers keeps) where
  move := selectApex M V (normalizedDirectToPulled M V data covers keeps)
  cover i := ((normalizedDirectToPulled M V data covers keeps).component i).readsLeft.trans (C.then_id _)
  exit i := ((normalizedDirectToPulled M V data covers keeps).component i).readsRight.trans (C.then_id _)

abbrev towardArrow := FramedRoofNerve.fromRefinement V (A M) (E M) (firstMove M V data keeps)
abbrev insertUnit := FramedRoofNerve.fromRefinement V (A M) (E M) (secondMove M V data covers keeps)
abbrev towardPullback := FramedRoofNerve.fromRefinement V (A M) (E M) (directMove M V data covers keeps)

/-- The actual diagonal between normalized roofs uses the original
    composed seed comparison, via the same chosen pullback. -/
theorem diagonal : (FramedRoofNerve.roofs V (A M) (E M)).thenDo (towardArrow M V data keeps)
    (insertUnit M V data covers keeps) = towardPullback M V data covers keeps := by
  apply Cocycle.Refinement.ext
  apply DiagramHypercovers.diagramExt (Arrows M)
  intro f
  exact congrArg (fun h => (h.component f).apex) (CoarseBackwardRightUnit.normalized_triangle M V data covers keeps)

variable (X Y : C.Obj)
abbrev frames := MovingRoofComparisons.contexts V (A M) (E M) (exterior M W) W (fun _ h => h.1) (fun _ h => h.2) X Y
private abbrev draw := FramedRoofNerve.framed V W (exterior M W) (A M) (E M) ambient cancel (fun _ h => h.1) (fun _ h => h.2) X Y
abbrev targetSpace := (HorizontalReplacement.horizontalSubcomplex W V X Y).domain

/-- The right-unit comparison is a literal two-dimensional simplicial
    family in arbitrary moving frames. Its diagonal is the old
    normalized seed-to-composite route of the coarse fusion. -/
def fill : Simplicial.Map (simplicialProduct (frames M V W X Y) (representable 2)) (targetSpace V W X Y) :=
  FramedRoofTriangles.render (draw M V W ambient cancel X Y)
    (FramedRoofTriangles.triangle (towardArrow M V data keeps) (insertUnit M V data covers keeps))

abbrev firstSide := FramedRoofTriangles.render (draw M V W ambient cancel X Y) (FramedRoofTriangles.side (towardArrow M V data keeps))
abbrev nextSide := FramedRoofTriangles.render (draw M V W ambient cancel X Y) (FramedRoofTriangles.side (insertUnit M V data covers keeps))
abbrev diagonalSide := FramedRoofTriangles.render (draw M V W ambient cancel X Y) (FramedRoofTriangles.side (towardPullback M V data covers keeps))

/-- The first original normalized graph is the first boundary map. -/
theorem first_boundary : (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (2 : Fin 3))).thenMap
    (fill M V W data covers keeps ambient cancel X Y) = firstSide M V W data keeps ambient cancel X Y :=
  FramedRoofTriangles.render_first (draw M V W ambient cancel X Y) (towardArrow M V data keeps) (insertUnit M V data covers keeps)

/-- The normalized insertion of the right identity is the second
    boundary map. -/
theorem second_boundary : (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (0 : Fin 3))).thenMap
    (fill M V W data covers keeps ambient cancel X Y) = nextSide M V W data covers keeps ambient cancel X Y :=
  FramedRoofTriangles.render_second (draw M V W ambient cancel X Y) (towardArrow M V data keeps) (insertUnit M V data covers keeps)

/-- The direct original chosen-pullback comparison is the diagonal
    boundary map, with literal ordinal restriction. -/
theorem diagonal_boundary : (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (1 : Fin 3))).thenMap
    (fill M V W data covers keeps ambient cancel X Y) = diagonalSide M V W data covers keeps ambient cancel X Y :=
  (FramedRoofTriangles.render_diagonal (draw M V W ambient cancel X Y) (towardArrow M V data keeps) (insertUnit M V data covers keeps)).trans
    (congrArg (fun h => FramedRoofTriangles.render (draw M V W ambient cancel X Y) (FramedRoofTriangles.side h))
      (diagonal M V data covers keeps))


abbrev firstTimed := FramedRoofNerveEdge.timedEdge V W (exterior M W) (A M) (E M) ambient cancel (fun _ h => h.1) (fun _ h => h.2)
  (seedFamily M V data) (arrowFamily M V data keeps) (firstMove M V data keeps) X Y
abbrev nextTimed := FramedRoofNerveEdge.timedEdge V W (exterior M W) (A M) (E M) ambient cancel (fun _ h => h.1) (fun _ h => h.2)
  (arrowFamily M V data keeps) (pulledFamily M V data covers keeps) (secondMove M V data covers keeps) X Y
abbrev diagonalTimed := FramedRoofNerveEdge.timedEdge V W (exterior M W) (A M) (E M) ambient cancel (fun _ h => h.1) (fun _ h => h.2)
  (seedFamily M V data) (pulledFamily M V data covers keeps) (directMove M V data covers keeps) X Y

/-- The first face is exactly the original framed normalization
    homotopy on the retagged seed-to-direct comparison. -/
theorem first_timed_boundary : (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (2 : Fin 3))).thenMap
    (fill M V W data covers keeps ambient cancel X Y) = firstTimed M V W data keeps ambient cancel X Y :=
  (first_boundary M V W data covers keeps ambient cancel X Y).trans
    (FramedRoofNerveEdge.framed_agrees V W (exterior M W) (A M) (E M) ambient cancel (fun _ h => h.1) (fun _ h => h.2)
      (seedFamily M V data) (arrowFamily M V data keeps) (firstMove M V data keeps) X Y)

/-- The second face renders the actual normalized unit insertion
    through the original timed word formula. -/
theorem second_timed_boundary : (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (0 : Fin 3))).thenMap
    (fill M V W data covers keeps ambient cancel X Y) = nextTimed M V W data covers keeps ambient cancel X Y :=
  (second_boundary M V W data covers keeps ambient cancel X Y).trans
    (FramedRoofNerveEdge.framed_agrees V W (exterior M W) (A M) (E M) ambient cancel (fun _ h => h.1) (fun _ h => h.2)
      (arrowFamily M V data keeps) (pulledFamily M V data covers keeps) (secondMove M V data covers keeps) X Y)

/-- The third face is exactly the old framed normalization
    homotopy for the literal chosen-pullback graph. -/
theorem diagonal_timed_boundary : (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (1 : Fin 3))).thenMap
    (fill M V W data covers keeps ambient cancel X Y) = diagonalTimed M V W data covers keeps ambient cancel X Y :=
  (diagonal_boundary M V W data covers keeps ambient cancel X Y).trans
    (FramedRoofNerveEdge.framed_agrees V W (exterior M W) (A M) (E M) ambient cancel (fun _ h => h.1) (fun _ h => h.2)
      (seedFamily M V data) (pulledFamily M V data covers keeps) (directMove M V data covers keeps) X Y)


abbrev originalFamily := family M V (original M V data) rfl rfl
abbrev originalPulledFamily := family M V (pulled M V data covers) rfl rfl

private def beforeNormalizing (F : Functor (Arrows M) (Strong V)) : Transformation F (F.comp (norm M V data keeps)) :=
  ⟨fun i => (MovingRoofs.unitStrong V M keeps data).component (F.obj i),
    fun f => (MovingRoofs.unitStrong V M keeps data).natural (F.map f)⟩

private def arrowUnit : MovingRoofComparisons.Refinement V (A M) (E M) (originalFamily M V data) (arrowFamily M V data keeps) where
  move := selectApex M V (beforeNormalizing M V data keeps (original M V data))
  cover i := ((beforeNormalizing M V data keeps (original M V data)).component i).readsLeft.trans (C.then_id _)
  exit i := ((beforeNormalizing M V data keeps (original M V data)).component i).readsRight.trans (C.then_id _)
private def pulledUnit : MovingRoofComparisons.Refinement V (A M) (E M)
    (originalPulledFamily M V data covers) (pulledFamily M V data covers keeps) where
  move := selectApex M V (beforeNormalizing M V data keeps (pulled M V data covers))
  cover i := ((beforeNormalizing M V data keeps (pulled M V data covers)).component i).readsLeft.trans (C.then_id _)
  exit i := ((beforeNormalizing M V data keeps (pulled M V data covers)).component i).readsRight.trans (C.then_id _)
def originalInsertion : MovingRoofComparisons.Refinement V (A M) (E M)
    (originalFamily M V data) (originalPulledFamily M V data covers) where
  move := selectApex M V (CoarseBackwardRightUnit.insertion M V data covers)
  cover i := ((CoarseBackwardRightUnit.insertion M V data covers).component i).readsLeft.trans (C.then_id _)
  exit i := ((CoarseBackwardRightUnit.insertion M V data covers).component i).readsRight.trans (C.then_id _)

abbrev normalizeArrow := FramedRoofNerve.fromRefinement V (A M) (E M) (arrowUnit M V data keeps)
abbrev normalizePulled := FramedRoofNerve.fromRefinement V (A M) (E M) (pulledUnit M V data covers keeps)
abbrev originalInsert := FramedRoofNerve.fromRefinement V (A M) (E M) (originalInsertion M V data covers)

/-- The actual square between the unnormalized and normalized unit
    insertion lifts commutes on full moving cocycles. -/
theorem insertion_square : (FramedRoofNerve.roofs V (A M) (E M)).thenDo (normalizeArrow M V data keeps)
    (insertUnit M V data covers keeps) =
    (FramedRoofNerve.roofs V (A M) (E M)).thenDo (originalInsert M V data covers)
      (normalizePulled M V data covers keeps) := by
  apply Cocycle.Refinement.ext
  apply DiagramHypercovers.diagramExt (Arrows M)
  intro f
  exact congrArg Move.apex (CoarseBackwardRightUnit.unit_square M V data covers keeps f)

/-- The normalization-first half of the original right-unit square. -/
def squareUpper : Simplicial.Map (simplicialProduct (frames M V W X Y) (representable 2)) (targetSpace V W X Y) :=
  FramedRoofTriangles.render (draw M V W ambient cancel X Y)
    (FramedRoofTriangles.triangle (normalizeArrow M V data keeps) (insertUnit M V data covers keeps))

/-- The original-insertion-first half of the right-unit square. -/
def squareLower : Simplicial.Map (simplicialProduct (frames M V W X Y) (representable 2)) (targetSpace V W X Y) :=
  FramedRoofTriangles.render (draw M V W ambient cancel X Y)
    (FramedRoofTriangles.triangle (originalInsert M V data covers) (normalizePulled M V data covers keeps))

/-- Both triangles render the same entire diagonal, so the square
    really glues in the strong-horizontal hammock subcomplex. -/
theorem square_glues :
    (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (1 : Fin 3))).thenMap
      (squareUpper M V W data covers keeps ambient cancel X Y) =
    (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (1 : Fin 3))).thenMap
      (squareLower M V W data covers keeps ambient cancel X Y) :=
  (FramedRoofTriangles.render_diagonal (draw M V W ambient cancel X Y) (normalizeArrow M V data keeps)
    (insertUnit M V data covers keeps)).trans
    ((congrArg (fun h => FramedRoofTriangles.render (draw M V W ambient cancel X Y) (FramedRoofTriangles.side h))
      (insertion_square M V data covers keeps)).trans
      (FramedRoofTriangles.render_diagonal (draw M V W ambient cancel X Y) (originalInsert M V data covers)
        (normalizePulled M V data covers keeps)).symm)

/-- The common normalized insertion side glues the normalization
    square to the right-unit seed triangle. -/
theorem square_seed_glues :
    (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (0 : Fin 3))).thenMap
      (squareUpper M V W data covers keeps ambient cancel X Y) =
    (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (0 : Fin 3))).thenMap
      (fill M V W data covers keeps ambient cancel X Y) :=
  (FramedRoofTriangles.render_second (draw M V W ambient cancel X Y) (normalizeArrow M V data keeps)
    (insertUnit M V data covers keeps)).trans (second_boundary M V W data covers keeps ambient cancel X Y).symm

/-- The original, unnormalized unit lift is a literal boundary of
    the glued diagram, with both original roof legs. -/
theorem square_lower_original :
    (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (2 : Fin 3))).thenMap
      (squareLower M V W data covers keeps ambient cancel X Y) =
    FramedRoofNerveEdge.timedEdge V W (exterior M W) (A M) (E M) ambient cancel (fun _ h => h.1) (fun _ h => h.2)
      (originalFamily M V data) (originalPulledFamily M V data covers) (originalInsertion M V data covers) X Y :=
  (FramedRoofTriangles.render_first (draw M V W ambient cancel X Y) (originalInsert M V data covers)
    (normalizePulled M V data covers keeps)).trans
    (FramedRoofNerveEdge.framed_agrees V W (exterior M W) (A M) (E M) ambient cancel (fun _ h => h.1) (fun _ h => h.2)
      (originalFamily M V data) (originalPulledFamily M V data covers) (originalInsertion M V data covers) X Y)

end
end SyntacticCwF.Hammock.CoarseBackwardRightUnitTriangle
