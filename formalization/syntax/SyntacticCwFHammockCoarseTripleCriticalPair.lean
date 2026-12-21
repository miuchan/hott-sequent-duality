import SyntacticCwFHammockCompressionCriticalPairBoundary
import SyntacticCwFHammockMovingRoofs

namespace SyntacticCwF.Hammock.CoarseTripleCriticalPair

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open MovingRoofs (Replacement)
open MovingSixColumns (marks)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (coarse strong ambient : Marking C)
  (data : Replacement strong coarse) (covers : HypercoverSystem (D := C) strong.weak)
  {A B D E : Functor J C}
local infixr:70 " ≫ " => C.thenDo

/-- An arbitrary strict family of original coarse arrows, retaining
    the original source and target squares of all parameter maps. -/
structure MarkedArrow (source target : Functor J C) where
  value : Transformation source target
  marked : ∀ i, coarse.weak (value.component i)

def arrowFamily {source target : Functor J C} (f : MarkedArrow coarse source target) :
    Functor J (UnrestrictedArrowSquares.category coarse) where
  obj i := ⟨source.obj i, target.obj i, f.value.component i, f.marked i⟩
  map g := ⟨source.map g, target.map g, (f.value.natural g).symm⟩
  map_id i := UnrestrictedArrowSquares.Square.ext coarse (source.map_id i) (target.map_id i)
  map_comp f g := UnrestrictedArrowSquares.Square.ext coarse (source.map_comp f g) (target.map_comp f g)

private abbrev W := @(marks (J := J) strong).weak

/-- Choose the original strong denominator and return on each row,
    with all strict moving sides induced by the same replacement. -/
def chosen {source target : Functor J C} (f : MarkedArrow coarse source target) : Cocycle (W strong) target source where
  apex := (arrowFamily coarse f).comp data.selected
  left := ⟨⟨fun i => data.cover.component ((arrowFamily coarse f).obj i),
    fun g => data.cover.natural ((arrowFamily coarse f).map g)⟩, fun _ => trivial⟩
  right := ⟨⟨fun i => data.exit.component ((arrowFamily coarse f).obj i),
    fun g => data.exit.natural ((arrowFamily coarse f).map g)⟩, fun _ => trivial⟩
  cover i := data.coverMarked ((arrowFamily coarse f).obj i)

private theorem chosenExit {source target : Functor J C} (f : MarkedArrow coarse source target) (i : J.Obj) :
    strong.weak ((chosen coarse strong data f).right.component i) := data.exitMarked ((arrowFamily coarse f).obj i)

variable (K : Marking J) (keep : ∀ {X Y} (f : C.Hom X Y), strong.weak f → ambient.weak f)
  (cancelRight : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), ambient.weak g → ambient.weak (C.thenDo f g) → ambient.weak f)
  (cancelLeft : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), ambient.weak f → ambient.weak (C.thenDo f g) → ambient.weak g)

include data keep cancelRight cancelLeft in
private theorem nextCut {source target : Functor J C} (name : MarkedArrow coarse source target)
    (targetMarked : ∀ {i j} (f : J.Hom i j), K.weak f → ambient.weak (target.map f))
    {i j : J.Obj} (f : J.Hom i j) (mark : K.weak f) : ambient.weak (source.map f) := by
  let r := chosen coarse strong data name
  have mapped : ambient.weak (r.apex.map f) := cancelRight _ _ (keep _ (r.cover j))
    ((r.left.natural f).symm ▸ ambient.compose (keep _ (r.cover i)) (targetMarked f mark))
  exact cancelLeft _ _ (keep _ (chosenExit coarse strong data name i))
    (r.right.natural f ▸ ambient.compose mapped (keep _ (chosenExit coarse strong data name j)))

variable (a : MarkedArrow coarse B A) (b : MarkedArrow coarse D B) (c : MarkedArrow coarse E D)
  (markA : ∀ {i j} (f : J.Hom i j), K.weak f → ambient.weak (A.map f))
  (markE : ∀ {i j} (f : J.Hom i j), K.weak f → ambient.weak (E.map f))

abbrev aRoof := chosen coarse strong data a
abbrev bRoof := chosen coarse strong data b
abbrev cRoof := chosen coarse strong data c

include coarse strong data keep cancelRight cancelLeft a b markA in
/-- Internal ambient marks are consequences of the original moving
    exterior marking. No marking restriction is put on the coarse
    side squares themselves. -/
theorem internalRows {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) :
    ambient.weak (B.map f) ∧ ambient.weak (D.map f) := by
  have first := nextCut coarse strong ambient data K keep cancelRight cancelLeft a markA f h
  exact ⟨first, nextCut coarse strong ambient data K keep cancelRight cancelLeft b
    (nextCut coarse strong ambient data K keep cancelRight cancelLeft a markA) f h⟩

abbrev rowMarks {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) :=
  internalRows coarse strong ambient data K keep cancelRight cancelLeft a b markA f h

abbrev pentagonRows := MovingCompressionPolygon.keepsRow strong ambient K covers (aRoof coarse strong data a)
  (bRoof coarse strong data b) (cRoof coarse strong data c) keep cancelRight markA
  (fun f h => (rowMarks coarse strong ambient data K keep cancelRight cancelLeft a b markA f h).1)
  (fun f h => (rowMarks coarse strong ambient data K keep cancelRight cancelLeft a b markA f h).2)

variable (X Y : C.Obj)

/-- The actual filled overlap for a moving triple of original coarse
    arrows, after choosing their original strong replacement roofs.
    Both interior exterior cuts are automatically ambient-marked. -/
def framed : Simplicial.Map (simplicialProduct
    (CompressionCriticalPair.frames strong ambient K markA markE X Y)
    (Simplicial.nerve TripleCompressionPolygon.stages.{u}))
    (CompressionCriticalPair.into strong ambient X Y) :=
  CompressionCriticalPair.polygon strong ambient K covers (aRoof coarse strong data a) (bRoof coarse strong data b)
    (cRoof coarse strong data c) keep
    (pentagonRows coarse strong ambient data covers K keep cancelRight cancelLeft a b c markA) markA markE X Y

end
end SyntacticCwF.Hammock.CoarseTripleCriticalPair
