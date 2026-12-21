import SyntacticCwFHammockCoarseTripleSeedReadback
import SyntacticCwFHammockMovingRoofNormalization
import SyntacticCwFHammockFramedRoofNerveEdge
import SyntacticCwFHammockMovingRoofTripod

namespace SyntacticCwF.Hammock.CoarseTripleCommonSeed

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (compose reassociate)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialHorn (omitVertex)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)
open CoarseTripleCriticalPair (MarkedArrow arrowFamily chosen)
open CoarseTripleSeed (Graph merged leftGraph rightGraph)
open CoarseTripleSeedReadback (horizontal leftPair rightPair)
open MovingRoofs (Replacement)
open MovingSixColumns (marks)
open FramedRoofNerve (roofs)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V M : Marking C) (data : Replacement V M)
  (covers : HypercoverSystem (D := C) V.weak)
  (keeps : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)
  {A B D E : Functor J C}

private abbrev Dia := DiagramHypercovers.category (C := C) J
private abbrev Vd := marks (J := J) V
private abbrev Md := marks (J := J) M
abbrev system : HypercoverSystem (D := Dia (C := C) (J := J)) (Vd (J := J) V).weak :=
  DiagramHypercovers.system V.weak covers

abbrev wholeArrow {X Y : Functor J C} (f : MarkedArrow M X Y) : (Dia (C := C) (J := J)).Hom X Y :=
  ⟨f.value, fun _ => trivial⟩

/-- The original strict graph of a moving coarse arrow into its
    separately selected strong roof, in the full diagram category. -/
def graph {X Y : Functor J C} (f : MarkedArrow M X Y) : Graph (wholeArrow M f) (chosen M V data f) where
  value := ⟨⟨fun i => data.graph.component ((arrowFamily M f).obj i),
    fun h => data.graph.natural ((arrowFamily M f).map h)⟩, fun _ => trivial⟩
  left := DiagramHypercovers.diagramExt J fun i => data.graph_cover ((arrowFamily M f).obj i)
  right := DiagramHypercovers.diagramExt J fun i => data.graph_exit ((arrowFamily M f).obj i)

variable (a : MarkedArrow M B A) (b : MarkedArrow M D B) (c : MarkedArrow M E D)

abbrev firstPair := horizontal M b a
abbrev secondPair := horizontal M c b
abbrev triple := horizontal M c (firstPair M a b)
private abbrev r1 := chosen M V data a
private abbrev r2 := chosen M V data b
private abbrev r3 := chosen M V data c

/-- The original common coarse seed, before selecting or normalizing
    any strong roof. Its return is the literal identity. -/
def seed : (roofs M A E).Obj :=
  ⟨E, wholeArrow M (triple M a b c), (Dia (C := C) (J := J)).id E, (triple M a b c).marked⟩

abbrev nestedLeft := compose (system V covers) (compose (system V covers) (r1 V M data a) (r2 V M data b)) (r3 V M data c)
abbrev nestedRight := compose (system V covers) (r1 V M data a) (compose (system V covers) (r2 V M data b) (r3 V M data c))

abbrev leftSeed := leftGraph (system V covers) (graph V M data a) (graph V M data b) (graph V M data c)
private abbrev rightSeed := rightGraph (system V covers) (graph V M data a) (graph V M data b) (graph V M data c)

private def intoRoof {r : (roofs V A E).Obj} (f : (Dia (C := C) (J := J)).Hom E r.apex)
    (left : (Dia (C := C) (J := J)).thenDo f r.left = (seed M a b c).left)
    (right : (Dia (C := C) (J := J)).thenDo f r.right = (Dia (C := C) (J := J)).id E) :
    (roofs M A E).Hom (seed M a b c) ((MovingRoofNormalization.widen V M A E keeps).obj r) := ⟨f, left, right⟩

def intoLeft : (roofs M A E).Hom (seed M a b c) ((MovingRoofNormalization.widen V M A E keeps).obj (nestedLeft V M data covers a b c)) :=
  intoRoof V M keeps a b c (leftSeed V M data covers a b c).value (leftSeed V M data covers a b c).left
    (leftSeed V M data covers a b c).right

def intoRight : (roofs M A E).Hom (seed M a b c) ((MovingRoofNormalization.widen V M A E keeps).obj (nestedRight V M data covers a b c)) :=
  intoRoof V M keeps a b c (rightSeed V M data covers a b c).value
    ((rightSeed V M data covers a b c).left.trans ((Dia (C := C) (J := J)).assoc (wholeArrow M c) (wholeArrow M b) (wholeArrow M a))) (rightSeed V M data covers a b c).right

abbrev associator : (roofs V A E).Hom (nestedLeft V M data covers a b c) (nestedRight V M data covers a b c) :=
  reassociate (system V covers) (r1 V M data a) (r2 V M data b) (r3 V M data c)

/-- The old source itself gives a strict triangle into both
    parenthesized nested pullback roofs, along the chosen associator. -/
theorem triangle : (roofs M A E).thenDo (intoLeft V M data covers keeps a b c)
    ((MovingRoofNormalization.widen V M A E keeps).map (associator V M data covers a b c)) =
    intoRight V M data covers keeps a b c :=
  Cocycle.Refinement.ext _ (CoarseTripleSeed.reassociate_seed (system V covers) (graph V M data a) (graph V M data b) (graph V M data c))

/-- The two additional old binary corridor choices and their strict
    original seed maps, before normalizing the receiving roofs. -/
abbrev partialLeft := compose (system V covers) (chosen M V data (firstPair M a b)) (r3 V M data c)
abbrev partialRight := compose (system V covers) (r1 V M data a) (chosen M V data (secondPair M b c))
abbrev partialLeftSeed := merged (system V covers) (graph V M data (firstPair M a b)) (graph V M data c)
private abbrev partialRightSeed := merged (system V covers) (graph V M data a) (graph V M data (secondPair M b c))

def intoPartialLeft : (roofs M A E).Hom (seed M a b c) ((MovingRoofNormalization.widen V M A E keeps).obj (partialLeft V M data covers a b c)) :=
  intoRoof V M keeps a b c (partialLeftSeed V M data covers a b c).value (partialLeftSeed V M data covers a b c).left
    (partialLeftSeed V M data covers a b c).right

def intoPartialRight : (roofs M A E).Hom (seed M a b c) ((MovingRoofNormalization.widen V M A E keeps).obj (partialRight V M data covers a b c)) :=
  intoRoof V M keeps a b c (partialRightSeed V M data covers a b c).value
    ((partialRightSeed V M data covers a b c).left.trans ((Dia (C := C) (J := J)).assoc (wholeArrow M c) (wholeArrow M b) (wholeArrow M a)))
    (partialRightSeed V M data covers a b c).right

/-- The pointwise partial-left seed graph is precisely the existing
    original binary corridor's seed-to-composite arrow. -/
theorem partial_left_reads (i : J.Obj) :
    (intoPartialLeft V M data covers keeps a b c).value.component i =
      ((CoarseBackwardFusion.seedToComposite M V keeps data covers).component ((leftPair M a b c).obj i)).apex := rfl

/-- The pointwise partial-right seed graph is the corresponding
    existing binary corridor's original seed-to-composite arrow. -/
theorem partial_right_reads (i : J.Obj) :
    (intoPartialRight V M data covers keeps a b c).value.component i =
      ((CoarseBackwardFusion.seedToComposite M V keeps data covers).component ((rightPair M a b c).obj i)).apex := rfl

/-- Use the separately chosen direct reversal, on the same old
    source and the same strict folded coarse arrow. -/
def intoDirect : (roofs M A E).Hom (seed M a b c) ((MovingRoofNormalization.widen V M A E keeps).obj (chosen M V data (triple M a b c))) :=
  intoRoof V M keeps a b c (graph V M data (triple M a b c)).value (graph V M data (triple M a b c)).left
    (graph V M data (triple M a b c)).right

theorem direct_reads (i : J.Obj) :
    (intoDirect V M data keeps a b c).value.component i =
      ((CoarseBackwardFusion.seedToDirect M V keeps data).component ((leftPair M a b c).obj i)).apex := rfl

abbrev normalizer := MovingRoofNormalization.functor V M A E data
abbrev normLeft := (normalizer V M data (A := A) (E := E)).map (intoLeft V M data covers keeps a b c)
abbrev normRight := (normalizer V M data (A := A) (E := E)).map (intoRight V M data covers keeps a b c)
abbrev normAssoc := (normalizer V M data (A := A) (E := E)).map
  ((MovingRoofNormalization.widen V M A E keeps).map (associator V M data covers a b c))

/-- The actual normalization functor preserves the entire shared
    moving triangle, so all three strong phase maps can be rendered. -/
theorem triangle_normalized : (roofs V A E).thenDo (normLeft V M data covers keeps a b c)
    (normAssoc V M data covers keeps a b c) = normRight V M data covers keeps a b c :=
  ((normalizer V M data (A := A) (E := E)).map_comp _ _).symm.trans
    (congrArg (normalizer V M data (A := A) (E := E)).map (triangle V M data covers keeps a b c))


/-- Pointwise normalization of the left partial seed graph reads the
    exact original normalized seed-to-composite comparison. -/
theorem normalized_partial_left_reads (i : J.Obj) :
    ((normalizer V M data (A := A) (E := E)).map (intoPartialLeft V M data covers keeps a b c)).value.component i =
      ((CoarseBackwardFusion.normalizedSeedToComposite M V keeps data covers).component ((leftPair M a b c).obj i)).apex := rfl

/-- The normalized direct path from the common old seed is the
    original normalized seed-to-direct arrow. -/
theorem normalized_direct_reads (i : J.Obj) :
    ((normalizer V M data (A := A) (E := E)).map (intoDirect V M data keeps a b c)).value.component i =
      ((CoarseBackwardFusion.normalizedSeedToDirect M V keeps data).component ((leftPair M a b c).obj i)).apex := rfl

private theorem map_apex_heq {r r' s : MovingRoofs.Roof M} (source : r = r')
    (f : MovingRoofs.Move r s) (g : MovingRoofs.Move r' s)
    (left : HEq f.left g.left) (right : HEq f.right g.right) (apex : HEq f.apex g.apex) :
    HEq ((MovingRoofs.normalize V M data).map f).apex ((MovingRoofs.normalize V M data).map g).apex := by
  cases source
  have eq : f = g := MovingRoofs.Move.ext (eq_of_heq left) (eq_of_heq right) (eq_of_heq apex)
  cases eq
  rfl

/-- The original right-binary normalized seed-to-composite arrow
    coincides with the common-seed version after the already verified
    strict retag of the folded coarse arrow. -/
theorem normalized_partial_right_reads (i : J.Obj) :
    HEq (((normalizer V M data (A := A) (E := E)).map (intoPartialRight V M data covers keeps a b c)).value.component i)
      ((CoarseBackwardFusion.normalizedSeedToComposite M V keeps data covers).component ((rightPair M a b c).obj i)).apex := by
  have source := congrArg (fun F : Functor J (MovingRoofs.category M) => F.obj i)
    (CoarseTripleSeedReadback.seeds M a b c)
  exact map_apex_heq V M data source (MovingRoofNormalization.refinement M A E (intoPartialRight V M data covers keeps a b c) |>.component i)
    ((CoarseBackwardFusion.seedToComposite M V keeps data covers).component ((rightPair M a b c).obj i)) HEq.rfl HEq.rfl
    (heq_of_eq (partial_right_reads V M data covers keeps a b c i))


abbrev leftUnit := (MovingRoofNormalization.unit V M A E data keeps).component (nestedLeft V M data covers a b c)
abbrev rightUnit := (MovingRoofNormalization.unit V M A E data keeps).component (nestedRight V M data covers a b c)

/-- The two original normalization units and the actual chosen
    associator give a strict square of moving strong roofs. -/
theorem unit_square : (roofs V A E).thenDo (leftUnit V M data covers keeps a b c) (normAssoc V M data covers keeps a b c) =
    (roofs V A E).thenDo (associator V M data covers a b c) (rightUnit V M data covers keeps a b c) :=
  ((MovingRoofNormalization.unit V M A E data keeps).natural (associator V M data covers a b c)).symm

section Framed
variable (W : Marking C) (K : Marking J)
  (includeMark : ∀ {X Y} (f : C.Hom X Y), V.weak f → W.weak f)
  (cancel : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), W.weak g → W.weak (C.thenDo f g) → W.weak f)
  (markA : ∀ {i j} (f : J.Hom i j), K.weak f → W.weak (A.map f))
  (markE : ∀ {i j} (f : J.Hom i j), K.weak f → W.weak (E.map f))
  (X Y : C.Obj)

private abbrev draw := FramedRoofNerve.framed V W K A E includeMark cancel markA markE X Y
abbrev frames := MovingRoofComparisons.contexts V A E K W markA markE X Y

/-- The common normalized seed and chosen nested associator form an
    actual framed two-simplex of the strong-horizontal subcomplex. -/
def fill : Simplicial.Map (simplicialProduct (frames V W K markA markE X Y) (representable 2))
    (HorizontalReplacement.horizontalSubcomplex W V X Y).domain :=
  FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y)
    (FramedRoofTriangles.triangle (normLeft V M data covers keeps a b c) (normAssoc V M data covers keeps a b c))

/-- The third face uses exactly the other nested original source
    graph, through the same normalizer on moving diagrams. -/
theorem diagonal_boundary : (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
    (fill V M data covers keeps a b c W K includeMark cancel markA markE X Y) =
    FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y)
      (FramedRoofTriangles.side (normRight V M data covers keeps a b c)) :=
  (FramedRoofTriangles.render_diagonal (draw V W K includeMark cancel markA markE X Y)
    (normLeft V M data covers keeps a b c) (normAssoc V M data covers keeps a b c)).trans
    (congrArg (fun h => FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y) (FramedRoofTriangles.side h))
      (triangle_normalized V M data covers keeps a b c))


/-- The normalization-first triangle of the natural associator
    square, with the original normalized associator as one edge. -/
def squareUpper : Simplicial.Map (simplicialProduct (frames V W K markA markE X Y) (representable 2))
    (HorizontalReplacement.horizontalSubcomplex W V X Y).domain :=
  FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y)
    (FramedRoofTriangles.triangle (leftUnit V M data covers keeps a b c) (normAssoc V M data covers keeps a b c))

/-- The associator-first triangle starts with the original nested
    strong pullback roofs, prior to normalization. -/
def squareLower : Simplicial.Map (simplicialProduct (frames V W K markA markE X Y) (representable 2))
    (HorizontalReplacement.horizontalSubcomplex W V X Y).domain :=
  FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y)
    (FramedRoofTriangles.triangle (associator V M data covers a b c) (rightUnit V M data covers keeps a b c))

/-- The two associator square triangles glue along the literal
    common diagonal in the actual framed hammock. -/
theorem square_glues : (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
    (squareUpper V M data covers keeps a b c W K includeMark cancel markA markE X Y) =
    (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
      (squareLower V M data covers keeps a b c W K includeMark cancel markA markE X Y) :=
  (FramedRoofTriangles.render_diagonal (draw V W K includeMark cancel markA markE X Y)
    (leftUnit V M data covers keeps a b c) (normAssoc V M data covers keeps a b c)).trans
    ((congrArg (fun h => FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y) (FramedRoofTriangles.side h))
      (unit_square V M data covers keeps a b c)).trans (FramedRoofTriangles.render_diagonal
        (draw V W K includeMark cancel markA markE X Y) (associator V M data covers a b c) (rightUnit V M data covers keeps a b c)).symm)

/-- The normalized associator is the same full boundary in the
    common seed triangle and the original associator square. -/
theorem square_seed_glues : (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (0 : Fin 3))).thenMap
    (squareUpper V M data covers keeps a b c W K includeMark cancel markA markE X Y) =
    (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (0 : Fin 3))).thenMap
      (fill V M data covers keeps a b c W K includeMark cancel markA markE X Y) :=
  (FramedRoofTriangles.render_second (draw V W K includeMark cancel markA markE X Y)
    (leftUnit V M data covers keeps a b c) (normAssoc V M data covers keeps a b c)).trans
    (FramedRoofTriangles.render_second (draw V W K includeMark cancel markA markE X Y)
      (normLeft V M data covers keeps a b c) (normAssoc V M data covers keeps a b c)).symm

/-- On the unnormalized boundary, the actual chosen nested associator
    agrees with the previous independently rendered moving-roof
    associator, not just its endpoints. -/
theorem square_original_boundary :
    (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
      (squareLower V M data covers keeps a b c W K includeMark cancel markA markE X Y) =
    FramedRoofNerveEdge.timedEdge V W K A E includeMark cancel markA markE
      (MovingRoofTripod.left V covers (r1 V M data a) (r2 V M data b) (r3 V M data c))
      (MovingRoofTripod.right V covers (r1 V M data a) (r2 V M data b) (r3 V M data c))
      (MovingRoofTripod.comparison V covers (r1 V M data a) (r2 V M data b) (r3 V M data c)) X Y :=
  (FramedRoofTriangles.render_first (draw V W K includeMark cancel markA markE X Y)
    (associator V M data covers a b c) (rightUnit V M data covers keeps a b c)).trans
    (FramedRoofNerveEdge.framed_agrees V W K A E includeMark cancel markA markE
      (MovingRoofTripod.left V covers (r1 V M data a) (r2 V M data b) (r3 V M data c))
      (MovingRoofTripod.right V covers (r1 V M data a) (r2 V M data b) (r3 V M data c))
      (MovingRoofTripod.comparison V covers (r1 V M data a) (r2 V M data b) (r3 V M data c)) X Y)

end Framed
end
end SyntacticCwF.Hammock.CoarseTripleCommonSeed
