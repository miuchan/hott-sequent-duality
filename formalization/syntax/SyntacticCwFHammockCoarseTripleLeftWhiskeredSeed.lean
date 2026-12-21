import SyntacticCwFHammockLeftWhiskeredSeed

namespace SyntacticCwF.Hammock.CoarseTripleLeftWhiskeredSeed

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialHorn (omitVertex)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)
open CoarseTripleCriticalPair (MarkedArrow chosen arrowFamily)
open CoarseTripleCommonSeed (wholeArrow system secondPair normalizer)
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

private abbrev folded := wholeArrow M (secondPair M b c)
private abbrev firstRoof := chosen M V data a
private abbrev firstGraph := CoarseTripleCommonSeed.graph V M data a
private abbrev pairGraph := CoarseTripleCommonSeed.graph V M data (secondPair M b c)
private abbrev nestedGraph := CoarseTripleSeed.merged (system V covers) (CoarseTripleCommonSeed.graph V M data b) (CoarseTripleCommonSeed.graph V M data c)

/-- The chosen return of the original first reversal preserves the
    strong mark at every parameter row. -/
theorem returnMark : (Vd (J := J) V).weak (firstRoof V M data a).right :=
  fun i => data.exitMarked ((arrowFamily M a).obj i)

def swappedPullback := LeftWhiskeredSeed.raw (Vd (J := J) V) (system V covers) (folded M b c) (firstRoof V M data a) (returnMark V M data a)

variable (projectionMarked : (Md (J := J) M).weak (swappedPullback V M data covers a b c).right)

/-- The same coarse left-whiskered middle for the chosen second
    fused roof and the composite of the two final roofs. -/
abbrev middle := LeftWhiskeredSeed.middle (Vd (J := J) V) (Md (J := J) M) (system V covers) (inside V M keeps)
  (folded M b c) (firstRoof V M data a) (returnMark V M data a) projectionMarked

private abbrev seed := CoarseTripleCommonSeed.seed M a b c

def intoMiddle : (roofs M A E).Hom (seed M a b c) (middle V M data covers keeps a b c projectionMarked) :=
  let graph := LeftWhiskeredSeed.middleGraph (Vd (J := J) V) (Md (J := J) M) (system V covers) (inside V M keeps)
    (folded M b c) (firstRoof V M data a) (returnMark V M data a) (firstGraph V M data a) projectionMarked
  ⟨graph.value, graph.left.trans ((Dia (C := C) (J := J)).assoc (wholeArrow M c) (wholeArrow M b) (wholeArrow M a)), graph.right⟩

abbrev toPartial := LeftWhiskeredSeed.intoComposite (Vd (J := J) V) (Md (J := J) M) (system V covers) (inside V M keeps)
  (folded M b c) (firstRoof V M data a) (returnMark V M data a) (pairGraph V M data b c) projectionMarked
abbrev toNested := LeftWhiskeredSeed.intoComposite (Vd (J := J) V) (Md (J := J) M) (system V covers) (inside V M keeps)
  (folded M b c) (firstRoof V M data a) (returnMark V M data a) (nestedGraph V M data covers b c) projectionMarked

/-- The original right partial-binary graph goes through the
    shared left-whiskered coarse source. -/
theorem partial_triangle : (roofs M A E).thenDo (intoMiddle V M data covers keeps a b c projectionMarked)
    (toPartial V M data covers keeps a b c projectionMarked) = CoarseTripleCommonSeed.intoPartialRight V M data covers keeps a b c :=
  Cocycle.Refinement.ext _ (LeftWhiskeredSeed.reads_seed (Vd (J := J) V) (system V covers)
    (folded M b c) (firstRoof V M data a) (returnMark V M data a) (firstGraph V M data a) (pairGraph V M data b c))

/-- The right nested graph reads the same source via the actual
    swapped middle and the original first strong roof. -/
theorem nested_triangle : (roofs M A E).thenDo (intoMiddle V M data covers keeps a b c projectionMarked)
    (toNested V M data covers keeps a b c projectionMarked) = CoarseTripleCommonSeed.intoRight V M data covers keeps a b c :=
  Cocycle.Refinement.ext _ (LeftWhiskeredSeed.reads_seed (Vd (J := J) V) (system V covers)
    (folded M b c) (firstRoof V M data a) (returnMark V M data a) (firstGraph V M data a) (nestedGraph V M data covers b c))

abbrev normMiddle := (normalizer V M data (A := A) (E := E)).map (intoMiddle V M data covers keeps a b c projectionMarked)
abbrev normPartial := (normalizer V M data (A := A) (E := E)).map (toPartial V M data covers keeps a b c projectionMarked)
abbrev normNested := (normalizer V M data (A := A) (E := E)).map (toNested V M data covers keeps a b c projectionMarked)

private theorem partial_normalized : (roofs V A E).thenDo (normMiddle V M data covers keeps a b c projectionMarked)
    (normPartial V M data covers keeps a b c projectionMarked) =
    (normalizer V M data (A := A) (E := E)).map (CoarseTripleCommonSeed.intoPartialRight V M data covers keeps a b c) :=
  ((normalizer V M data (A := A) (E := E)).map_comp _ _).symm.trans
    (congrArg (normalizer V M data (A := A) (E := E)).map (partial_triangle V M data covers keeps a b c projectionMarked))

private theorem nested_normalized : (roofs V A E).thenDo (normMiddle V M data covers keeps a b c projectionMarked)
    (normNested V M data covers keeps a b c projectionMarked) = CoarseTripleCommonSeed.normRight V M data covers keeps a b c :=
  ((normalizer V M data (A := A) (E := E)).map_comp _ _).symm.trans
    (congrArg (normalizer V M data (A := A) (E := E)).map (nested_triangle V M data covers keeps a b c projectionMarked))

section Framed
variable (W : Marking C) (K : Marking J)
  (includeMark : ∀ {X Y} (f : C.Hom X Y), V.weak f → W.weak f)
  (cancel : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), W.weak g → W.weak (C.thenDo f g) → W.weak f)
  (markA : ∀ {i j} (f : J.Hom i j), K.weak f → W.weak (A.map f))
  (markE : ∀ {i j} (f : J.Hom i j), K.weak f → W.weak (E.map f))
  (X Y : C.Obj)

private abbrev draw := FramedRoofNerve.framed V W K A E includeMark cancel markA markE X Y
private abbrev frames := CoarseTripleCommonSeed.frames V W K markA markE X Y

/-- The left-whiskered seed-to-partial triangle in the actual framed
    strong subcomplex, with the original selected second fused roof. -/
def partialFill : Simplicial.Map (simplicialProduct (frames V W K markA markE X Y) (representable 2))
    (HorizontalReplacement.horizontalSubcomplex W V X Y).domain :=
  FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y)
    (FramedRoofTriangles.triangle (normMiddle V M data covers keeps a b c projectionMarked) (normPartial V M data covers keeps a b c projectionMarked))

/-- The same left-whiskered seed followed by the nested choice. -/
def nestedFill : Simplicial.Map (simplicialProduct (frames V W K markA markE X Y) (representable 2))
    (HorizontalReplacement.horizontalSubcomplex W V X Y).domain :=
  FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y)
    (FramedRoofTriangles.triangle (normMiddle V M data covers keeps a b c projectionMarked) (normNested V M data covers keeps a b c projectionMarked))

/-- Both filled triangles have exactly the same original normalized
    moving seed-to-middle face. -/
theorem middle_glues : (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
    (partialFill V M data covers keeps a b c projectionMarked W K includeMark cancel markA markE X Y) =
    (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
      (nestedFill V M data covers keeps a b c projectionMarked W K includeMark cancel markA markE X Y) :=
  (FramedRoofTriangles.render_first (draw V W K includeMark cancel markA markE X Y)
    (normMiddle V M data covers keeps a b c projectionMarked) (normPartial V M data covers keeps a b c projectionMarked)).trans
    (FramedRoofTriangles.render_first (draw V W K includeMark cancel markA markE X Y)
      (normMiddle V M data covers keeps a b c projectionMarked) (normNested V M data covers keeps a b c projectionMarked)).symm

/-- The diagonal is the old right partial corridor's normalized
    seed-to-composite map, with its pointwise original reads. -/
theorem partial_boundary : (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
    (partialFill V M data covers keeps a b c projectionMarked W K includeMark cancel markA markE X Y) =
    FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y)
      (FramedRoofTriangles.side ((normalizer V M data (A := A) (E := E)).map (CoarseTripleCommonSeed.intoPartialRight V M data covers keeps a b c))) :=
  (FramedRoofTriangles.render_diagonal (draw V W K includeMark cancel markA markE X Y)
    (normMiddle V M data covers keeps a b c projectionMarked) (normPartial V M data covers keeps a b c projectionMarked)).trans
      (congrArg (fun f => FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y) (FramedRoofTriangles.side f))
        (partial_normalized V M data covers keeps a b c projectionMarked))


/-- The other diagonal meets the actual right nested seed boundary,
    completing the left-whiskered comparison in the same frames. -/
theorem nested_glues : (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
    (nestedFill V M data covers keeps a b c projectionMarked W K includeMark cancel markA markE X Y) =
    (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
      (CoarseTripleCommonSeed.fill V M data covers keeps a b c W K includeMark cancel markA markE X Y) :=
  (FramedRoofTriangles.render_diagonal (draw V W K includeMark cancel markA markE X Y)
    (normMiddle V M data covers keeps a b c projectionMarked) (normNested V M data covers keeps a b c projectionMarked)).trans
    ((congrArg (fun f => FramedRoofTriangles.render (draw V W K includeMark cancel markA markE X Y) (FramedRoofTriangles.side f))
      (nested_normalized V M data covers keeps a b c projectionMarked)).trans
      (CoarseTripleCommonSeed.diagonal_boundary V M data covers keeps a b c W K includeMark cancel markA markE X Y).symm)

end Framed
end
end SyntacticCwF.Hammock.CoarseTripleLeftWhiskeredSeed
