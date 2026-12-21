import SyntacticCwFHammockCoarseBackwardFusion
import SyntacticCwFHammockMovingRoofComparisons

namespace SyntacticCwF.Hammock.CoarseFusionComparison

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open OperationalHypercovers (HypercoverSystem)
open NatCubical.Glue.Sections.SignatureSimplicialHomotopyCategory (Zigzag)
open CoarseBackwardFusion (Pair Square direct normalizedDirect normalizedSeed normalizedComposite composite
  directToNormalized normalizedSeedToDirect normalizedSeedToComposite compositeToNormalized)
open MovingRoofs (Replacement Roof Move)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (coarse strong ambient : Marking C)
  (keepCoarse : ∀ {A B} (f : C.Hom A B), strong.weak f → coarse.weak f)
  (keepAmbient : ∀ {A B} (f : C.Hom A B), strong.weak f → ambient.weak f)
  (cancel : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), ambient.weak g →
    ambient.weak (C.thenDo f g) → ambient.weak f)
  (data : Replacement strong coarse) (covers : HypercoverSystem (D := C) strong.weak)

private abbrev Pairs := CoarseBackwardFusion.category coarse
private abbrev Strong := MovingRoofs.category strong

def incoming : Functor (Pairs coarse) C where
  obj a := a.incoming
  map f := f.incoming
  map_id _ := rfl
  map_comp _ _ := rfl

def outgoing : Functor (Pairs coarse) C where
  obj a := a.outgoing
  map f := f.outgoing
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Only the actual exterior changes need to be ambient marks to
    render the fusion corridor. Its internal apex marks will be
    derived from the strong covers. -/
def exteriorMarks : Marking (Pairs coarse) where
  weak s := ambient.weak s.incoming ∧ ambient.weak s.outgoing
  identity _ := ⟨ambient.identity _, ambient.identity _⟩
  compose first next := ⟨ambient.compose first.1 next.1, ambient.compose first.2 next.2⟩

private def projectLeft : Functor (Strong strong) C where
  obj f := f.leftEnd
  map s := s.left
  map_id _ := rfl
  map_comp _ _ := rfl

private def projectRight : Functor (Strong strong) C where
  obj f := f.rightEnd
  map s := s.right
  map_id _ := rfl
  map_comp _ _ := rfl

private def projectApex : Functor (Strong strong) C where
  obj f := f.apex
  map s := s.apex
  map_id _ := rfl
  map_comp _ _ := rfl

private def rawFamily (F : Functor (Pairs coarse) (Strong strong)) :
    MovingRoofComparisons.Family strong (F.comp (projectLeft strong)) (F.comp (projectRight strong)) where
  apex := F.comp (projectApex strong)
  cover := ⟨fun i => (F.obj i).left, fun s => (F.map s).readsLeft⟩
  exit := ⟨fun i => (F.obj i).right, fun s => (F.map s).readsRight⟩
  strong i := (F.obj i).marked

private def family (F : Functor (Pairs coarse) (Strong strong))
    (left : F.comp (projectLeft strong) = incoming coarse)
    (right : F.comp (projectRight strong) = outgoing coarse) :
    MovingRoofComparisons.Family strong (incoming coarse) (outgoing coarse) :=
  left ▸ right ▸ rawFamily coarse strong F

abbrev directFamily := family coarse strong (direct coarse strong data) rfl rfl
abbrev compositeFamily := family coarse strong (composite coarse strong data covers) rfl rfl
private abbrev normDirect := family coarse strong (normalizedDirect coarse strong keepCoarse data) rfl rfl
private abbrev normSeed := family coarse strong (normalizedSeed coarse strong data) rfl rfl
private abbrev normComposite := family coarse strong (normalizedComposite coarse strong keepCoarse data covers) rfl rfl

private def apexMove {F G : Functor (Pairs coarse) (Strong strong)} (theta : Transformation F G) :
    Transformation (F.comp (projectApex strong)) (G.comp (projectApex strong)) where
  component i := (theta.component i).apex
  natural h := congrArg Move.apex (theta.natural h)

private def firstRefinement : MovingRoofComparisons.Refinement strong (incoming coarse) (outgoing coarse)
    (directFamily coarse strong data) (normDirect coarse strong keepCoarse data) where
  move := apexMove coarse strong (directToNormalized coarse strong keepCoarse data)
  cover i := ((directToNormalized coarse strong keepCoarse data).component i).readsLeft.trans (C.then_id _)
  exit i := ((directToNormalized coarse strong keepCoarse data).component i).readsRight.trans (C.then_id _)

private def secondRefinement : MovingRoofComparisons.Refinement strong (incoming coarse) (outgoing coarse)
    (normSeed coarse strong data) (normDirect coarse strong keepCoarse data) where
  move := apexMove coarse strong (normalizedSeedToDirect coarse strong keepCoarse data)
  cover i := ((normalizedSeedToDirect coarse strong keepCoarse data).component i).readsLeft.trans (C.then_id _)
  exit i := ((normalizedSeedToDirect coarse strong keepCoarse data).component i).readsRight.trans (C.then_id _)

private def thirdRefinement : MovingRoofComparisons.Refinement strong (incoming coarse) (outgoing coarse)
    (normSeed coarse strong data) (normComposite coarse strong keepCoarse data covers) where
  move := apexMove coarse strong (normalizedSeedToComposite coarse strong keepCoarse data covers)
  cover i := ((normalizedSeedToComposite coarse strong keepCoarse data covers).component i).readsLeft.trans (C.then_id _)
  exit i := ((normalizedSeedToComposite coarse strong keepCoarse data covers).component i).readsRight.trans (C.then_id _)

private def fourthRefinement : MovingRoofComparisons.Refinement strong (incoming coarse) (outgoing coarse)
    (compositeFamily coarse strong data covers) (normComposite coarse strong keepCoarse data covers) where
  move := apexMove coarse strong (compositeToNormalized coarse strong keepCoarse data covers)
  cover i := ((compositeToNormalized coarse strong keepCoarse data covers).component i).readsLeft.trans (C.then_id _)
  exit i := ((compositeToNormalized coarse strong keepCoarse data covers).component i).readsRight.trans (C.then_id _)

variable (A B : C.Obj)

abbrev movingContexts :=
  MovingRoofComparisons.contexts strong (incoming coarse) (outgoing coarse) (exteriorMarks coarse ambient)
    ambient (fun _ h => h.1) (fun _ h => h.2) A B

abbrev rendered :=
  MovingRoofComparisons.framed strong (incoming coarse) (outgoing coarse) (exteriorMarks coarse ambient)
    ambient keepAmbient cancel (fun _ h => h.1) (fun _ h => h.2) A B

private abbrev renderComparison {first next : MovingRoofComparisons.Family strong (incoming coarse) (outgoing coarse)}
    (h : MovingRoofComparisons.Refinement strong (incoming coarse) (outgoing coarse) first next) :=
  MovingRoofComparisons.framedComparison strong (incoming coarse) (outgoing coarse) (exteriorMarks coarse ambient)
    ambient keepAmbient cancel (fun _ h => h.1) (fun _ h => h.2) first next h A B

include keepCoarse in
/-- The actual coarse-backward fusion is implemented by a four-step
    simplicial zigzag in the stronger-horizontal subcomplex, with
    arbitrary original moving contexts and ambient-marked exterior
    vertical changes. -/
theorem fusionComparison :
    Zigzag (rendered coarse strong ambient keepAmbient cancel A B (directFamily coarse strong data))
      (rendered coarse strong ambient keepAmbient cancel A B (compositeFamily coarse strong data covers)) :=
  .trans (.forward (renderComparison coarse strong ambient keepAmbient cancel A B
      (firstRefinement coarse strong keepCoarse data)))
    (.trans (.backward (renderComparison coarse strong ambient keepAmbient cancel A B
        (secondRefinement coarse strong keepCoarse data)))
      (.trans (.forward (renderComparison coarse strong ambient keepAmbient cancel A B
          (thirdRefinement coarse strong keepCoarse data covers)))
        (.backward (renderComparison coarse strong ambient keepAmbient cancel A B
          (fourthRefinement coarse strong keepCoarse data covers)))))

end
end SyntacticCwF.Hammock.CoarseFusionComparison
