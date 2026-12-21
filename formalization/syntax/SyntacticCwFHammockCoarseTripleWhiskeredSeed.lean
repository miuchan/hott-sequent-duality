import SyntacticCwFHammockRightWhiskeredSeed

namespace SyntacticCwF.Hammock.CoarseTripleWhiskeredSeed

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialHorn (omitVertex)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)
open CoarseTripleCriticalPair (MarkedArrow chosen)
open CoarseTripleCommonSeed (wholeArrow system firstPair normalizer)
open FramedRoofNerve (roofs)
open MovingSixColumns (marks)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V M : Marking C) (data : MovingRoofs.Replacement V M)
  (covers : HypercoverSystem (D := C) V.weak) (keeps : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  {A B D E : Functor J C}
  (a : MarkedArrow M B A) (b : MarkedArrow M D B) (c : MarkedArrow M E D)

private abbrev Dia := DiagramHypercovers.category (C := C) J
private abbrev Vd := marks (J := J) V
private abbrev Md := marks (J := J) M

include keeps in
private theorem inside {X Y : (Dia (C := C) (J := J)).Obj} (f : (Dia (C := C) (J := J)).Hom X Y) (mark : (Vd (J := J) V).weak f) :
    (Md (J := J) M).weak f := fun i => keeps (f.component i) (mark i)

private abbrev folded := wholeArrow M (firstPair M a b)
private abbrev foldedMark := (firstPair M a b).marked
private abbrev lastRoof := chosen M V data c
private abbrev lastGraph := CoarseTripleCommonSeed.graph V M data c
private abbrev pairGraph := CoarseTripleCommonSeed.graph V M data (firstPair M a b)
private abbrev nestedGraph := CoarseTripleSeed.merged (system V covers) (CoarseTripleCommonSeed.graph V M data a) (CoarseTripleCommonSeed.graph V M data b)

/-- The same original right-whiskered coarse seed for the selected
    inner reversal and the composite of the two inner reversals. -/
abbrev middle := RightWhiskeredSeed.middle (Vd (J := J) V) (Md (J := J) M) (inside V M keeps)
  (folded M a b) (foldedMark M a b) (lastRoof V M data c)

private abbrev seed := CoarseTripleCommonSeed.seed M a b c

def intoMiddle : (roofs M A E).Hom (seed M a b c) (middle V M data keeps a b c) :=
  let graph := RightWhiskeredSeed.middleGraph (Vd (J := J) V) (Md (J := J) M) (inside V M keeps)
    (folded M a b) (foldedMark M a b) (lastRoof V M data c) (lastGraph V M data c)
  ⟨graph.value, graph.left, graph.right⟩

abbrev toPartial := RightWhiskeredSeed.intoComposite (Vd (J := J) V) (Md (J := J) M) (system V covers) (inside V M keeps)
  (folded M a b) (foldedMark M a b) (lastRoof V M data c) (pairGraph V M data a b)
abbrev toNested := RightWhiskeredSeed.intoComposite (Vd (J := J) V) (Md (J := J) M) (system V covers) (inside V M keeps)
  (folded M a b) (foldedMark M a b) (lastRoof V M data c) (nestedGraph V M data covers a b)

/-- This is the same original seed-to-composite graph as the old
    partial-left binary corridor, in the entire moving diagram. -/
theorem partial_triangle : (roofs M A E).thenDo (intoMiddle V M data keeps a b c) (toPartial V M data covers keeps a b c) =
    CoarseTripleCommonSeed.intoPartialLeft V M data covers keeps a b c :=
  Cocycle.Refinement.ext _ (RightWhiskeredSeed.reads_seed (Vd (J := J) V) (system V covers)
    (folded M a b) (lastRoof V M data c) (pairGraph V M data a b) (lastGraph V M data c))

/-- In the other triangle the same original seed reads the actual
    nested graph, with no change to the last strong roof. -/
theorem nested_triangle : (roofs M A E).thenDo (intoMiddle V M data keeps a b c) (toNested V M data covers keeps a b c) =
    CoarseTripleCommonSeed.intoLeft V M data covers keeps a b c :=
  Cocycle.Refinement.ext _ (RightWhiskeredSeed.reads_seed (Vd (J := J) V) (system V covers)
    (folded M a b) (lastRoof V M data c) (nestedGraph V M data covers a b) (lastGraph V M data c))

abbrev normMiddle := (normalizer V M data (A := A) (E := E)).map (intoMiddle V M data keeps a b c)
abbrev normPartial := (normalizer V M data (A := A) (E := E)).map (toPartial V M data covers keeps a b c)
abbrev normNested := (normalizer V M data (A := A) (E := E)).map (toNested V M data covers keeps a b c)

private theorem partial_normalized : (roofs V A E).thenDo (normMiddle V M data keeps a b c) (normPartial V M data covers keeps a b c) =
    (normalizer V M data (A := A) (E := E)).map (CoarseTripleCommonSeed.intoPartialLeft V M data covers keeps a b c) :=
  ((normalizer V M data (A := A) (E := E)).map_comp _ _).symm.trans
    (congrArg (normalizer V M data (A := A) (E := E)).map (partial_triangle V M data covers keeps a b c))

private theorem nested_normalized : (roofs V A E).thenDo (normMiddle V M data keeps a b c) (normNested V M data covers keeps a b c) =
    CoarseTripleCommonSeed.normLeft V M data covers keeps a b c :=
  ((normalizer V M data (A := A) (E := E)).map_comp _ _).symm.trans
    (congrArg (normalizer V M data (A := A) (E := E)).map (nested_triangle V M data covers keeps a b c))

section Framed
variable (W : Marking C) (K : Marking J)
  (includeMark : ∀ {X Y} (f : C.Hom X Y), V.weak f → W.weak f)
  (cancel : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), W.weak g → W.weak (C.thenDo f g) → W.weak f)
  (markA : ∀ {i j} (f : J.Hom i j), K.weak f → W.weak (A.map f))
  (markE : ∀ {i j} (f : J.Hom i j), K.weak f → W.weak (E.map f))
  (X Y : C.Obj)

private abbrev draw := FramedRoofNerve.framed V W K A E includeMark cancel markA markE X Y
private abbrev frames := CoarseTripleCommonSeed.frames V W K markA markE X Y

/-- The right-whiskered seed-to-partial triangle in the actual framed
    strong subcomplex, with the original selected first fused roof. -/
def partialFill : Simplicial.Map (simplicialProduct (frames V W K markA markE X Y) (representable 2))
    (HorizontalReplacement.horizontalSubcomplex W V X Y).domain :=
  FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y)
    (FramedRoofTriangles.triangle (normMiddle V M data keeps a b c) (normPartial V M data covers keeps a b c))

/-- The same right-whiskered seed followed by the nested choice. -/
def nestedFill : Simplicial.Map (simplicialProduct (frames V W K markA markE X Y) (representable 2))
    (HorizontalReplacement.horizontalSubcomplex W V X Y).domain :=
  FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y)
    (FramedRoofTriangles.triangle (normMiddle V M data keeps a b c) (normNested V M data covers keeps a b c))

/-- Both filled triangles have exactly the same original normalized
    moving seed-to-middle face. -/
theorem middle_glues : (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
    (partialFill V M data covers keeps a b c W K includeMark cancel markA markE X Y) =
    (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
      (nestedFill V M data covers keeps a b c W K includeMark cancel markA markE X Y) :=
  (FramedRoofTriangles.render_first (draw V W K includeMark cancel markA markE X Y)
    (normMiddle V M data keeps a b c) (normPartial V M data covers keeps a b c)).trans
    (FramedRoofTriangles.render_first (draw V W K includeMark cancel markA markE X Y)
      (normMiddle V M data keeps a b c) (normNested V M data covers keeps a b c)).symm

/-- The diagonal is the old left partial corridor's normalized
    seed-to-composite map, with its pointwise original reads. -/
theorem partial_boundary : (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
    (partialFill V M data covers keeps a b c W K includeMark cancel markA markE X Y) =
    FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y)
      (FramedRoofTriangles.side ((normalizer V M data (A := A) (E := E)).map (CoarseTripleCommonSeed.intoPartialLeft V M data covers keeps a b c))) :=
  (FramedRoofTriangles.render_diagonal (draw V W K includeMark cancel markA markE X Y)
    (normMiddle V M data keeps a b c) (normPartial V M data covers keeps a b c)).trans
      (congrArg (fun f => FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y) (FramedRoofTriangles.side f))
        (partial_normalized V M data covers keeps a b c))

/-- The other diagonal glues literally to the common nested seed
    triangle, completing the right-whiskered half of the old
    partial-left corridor comparison. -/
theorem nested_glues : (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
    (nestedFill V M data covers keeps a b c W K includeMark cancel markA markE X Y) =
    (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
      (CoarseTripleCommonSeed.fill V M data covers keeps a b c W K includeMark cancel markA markE X Y) :=
  (FramedRoofTriangles.render_diagonal (draw V W K includeMark cancel markA markE X Y)
    (normMiddle V M data keeps a b c) (normNested V M data covers keeps a b c)).trans
    ((congrArg (fun f => FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y) (FramedRoofTriangles.side f))
      (nested_normalized V M data covers keeps a b c)).trans
      (FramedRoofTriangles.render_first (draw V W K includeMark cancel markA markE X Y)
        (CoarseTripleCommonSeed.normLeft V M data covers keeps a b c)
        (CoarseTripleCommonSeed.normAssoc V M data covers keeps a b c)).symm)

end Framed
end
end SyntacticCwF.Hammock.CoarseTripleWhiskeredSeed
