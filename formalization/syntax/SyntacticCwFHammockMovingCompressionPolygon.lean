import SyntacticCwFHammockTripleCompressionPolygon
import SyntacticCwFHammockMovingSixColumns

namespace SyntacticCwF.Hammock.MovingCompressionPolygon

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (compose)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open DiagramHypercovers (system)
open MovingSixColumns (marks node Position)
open TripleCompressionPolygon (polygon polygon_marked stages)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V M : Marking C) (K : Marking J)
  (covers : HypercoverSystem (D := C) V.weak) {A B D E : Functor J C}
local infixr:70 " ≫ " => C.thenDo

private abbrev Selected := @(marks (J := J) V).weak
variable (a : Cocycle (Selected V) A B) (b : Cocycle (Selected V) B D) (c : Cocycle (Selected V) D E)
  (keep : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  (cancel : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), M.weak g → M.weak (C.thenDo f g) → M.weak f)

private abbrev H := system (J := J) V.weak covers
private abbrev data := polygon (marks (J := J) V) (H V covers) a b c
private abbrev AB := compose (H (J := J) V covers) a b
private abbrev BC := compose (H (J := J) V covers) b c

include keep cancel in
private theorem apexMark {P Q : Functor J C} (roof : Cocycle (Selected V) P Q)
    (keepP : ∀ {i j} (f : J.Hom i j), K.weak f → M.weak (P.map f))
    {i j : J.Obj} (f : J.Hom i j) (marked : K.weak f) : M.weak (roof.apex.map f) := by
  have square := roof.left.natural f
  have source := M.compose (keep _ (roof.cover i)) (keepP f marked)
  exact cancel _ _ (keep _ (roof.cover j)) (square.symm ▸ source)

variable (markA : ∀ {i j} (f : J.Hom i j), K.weak f → M.weak (A.map f))
  (markB : ∀ {i j} (f : J.Hom i j), K.weak f → M.weak (B.map f))
  (markD : ∀ {i j} (f : J.Hom i j), K.weak f → M.weak (D.map f))
  (markE : ∀ {i j} (f : J.Hom i j), K.weak f → M.weak (E.map f))

include keep cancel markA markB markD in
theorem keepsRow (i : stages.{u}.Obj) (s : Position) {X Y : J.Obj} (f : J.Hom X Y) (h : K.weak f) :
    M.weak ((node V s ((data V covers a b c).obj i)).map f) := by
  have aMark := apexMark V M K keep cancel a markA f h
  have bMark := apexMark V M K keep cancel b markB f h
  have cMark := apexMark V M K keep cancel c markD f h
  have abMark := apexMark V M K keep cancel (AB V covers a b) markA f h
  have bcMark := apexMark V M K keep cancel (BC V covers b c) markB f h
  have leftMark := apexMark V M K keep cancel (compose (H V covers) (AB V covers a b) c) markA f h
  have rightMark := apexMark V M K keep cancel (compose (H V covers) a (BC V covers b c)) markA f h
  obtain ⟨i⟩ := i
  cases i <;> cases s
  all_goals first
    | exact aMark
    | exact bMark
    | exact cMark
    | exact abMark
    | exact bcMark
    | exact leftMark
    | exact rightMark
    | exact markB f h
    | exact markD f h

variable (X Y : C.Obj)

/-- The actual six-column overlap pentagon, rendered into the
    stronger-horizontal subcomplex in arbitrary original moving
    exterior frames. This single simplicial map includes every
    triangular face and their common diagonals. -/
def framed : Simplicial.Map (simplicialProduct
    (MovingRoofComparisons.contexts V A E K M markA markE X Y) (Simplicial.nerve stages.{u}))
    (HorizontalReplacement.horizontalSubcomplex M V X Y).domain :=
  MovingSixColumns.framed V M K (data V covers a b c) keep (polygon_marked (marks (J := J) V) (H V covers) a b c)
    (keepsRow V M K covers a b c keep cancel markA markB markD) markA markE X Y

end
end SyntacticCwF.Hammock.MovingCompressionPolygon
