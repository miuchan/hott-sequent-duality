import SyntacticCwFHammockCoarseTripleCommonSeed

namespace SyntacticCwF.Hammock.CoarseTripleCoherentGluing

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (HypercoverSystem)
open NatCubical.Glue.Sections.SignatureSimplicialHorn (omitVertex)
open CoarseTripleCriticalPair (MarkedArrow aRoof bRoof cRoof pentagonRows)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V M W : Marking C) (data : MovingRoofs.Replacement V M)
  (covers : HypercoverSystem (D := C) V.weak) (keeps : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  {A B D E : Functor J C}
  (a : MarkedArrow M B A) (b : MarkedArrow M D B) (c : MarkedArrow M E D)
  (K : Marking J) (includeMark : ∀ {X Y} (f : C.Hom X Y), V.weak f → W.weak f)
  (cancelRight : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), W.weak g → W.weak (C.thenDo f g) → W.weak f)
  (cancelLeft : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), W.weak f → W.weak (C.thenDo f g) → W.weak g)
  (markA : ∀ {i j} (f : J.Hom i j), K.weak f → W.weak (A.map f))
  (markE : ∀ {i j} (f : J.Hom i j), K.weak f → W.weak (E.map f))
  (X Y : C.Obj)

abbrev frames := CoarseTripleCommonSeed.frames V W K markA markE X Y

/-- The central triangle of the actual binary overlap pentagon for
    three moving original coarse arrows. -/
abbrev pentagonCenter := CompressionCriticalPair.fillCenter V W K covers (aRoof M V data a) (bRoof M V data b) (cRoof M V data c)
  includeMark (pentagonRows M V W data covers K includeMark cancelRight cancelLeft a b c markA) markA markE X Y

/-- The raw binary overlap and the shared normalized seed diagram
    meet along exactly the same original chosen pullback associator
    as simplicial maps on arbitrary moving frames. -/
theorem pentagon_square_glues :
    (FramedRoofTriangles.faceInput (X := frames V W K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
      (CoarseTripleCommonSeed.squareLower V M data covers keeps a b c W K includeMark cancelRight markA markE X Y) =
    (CompressionPolygonFaces.faceInput (X := frames V W K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
      (pentagonCenter V M W data covers a b c K includeMark cancelRight cancelLeft markA markE X Y) :=
  (CoarseTripleCommonSeed.square_original_boundary V M data covers keeps a b c W K includeMark cancelRight markA markE X Y).trans
    (CompressionCriticalPairBoundary.rotate_boundary V W K covers (aRoof M V data a) (bRoof M V data b) (cRoof M V data c)
      includeMark (pentagonRows M V W data covers K includeMark cancelRight cancelLeft a b c markA) markA markE X Y cancelRight).symm

end
end SyntacticCwF.Hammock.CoarseTripleCoherentGluing
