import SyntacticCwFHammockDiagramHypercovers
import SyntacticCwFHammockMovingRoofComparisons

namespace SyntacticCwF.Hammock.MovingRoofTripod

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (HypercoverSystem Cocycle)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (compose reassociate)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open DiagramHypercovers (pointwise system)
open MovingRoofComparisons (Family Refinement)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (strong : Marking C) (covers : HypercoverSystem (D := C) strong.weak)
private abbrev Diag := DiagramHypercovers.category (C := C) J
private abbrev marked := @pointwise C J strong.weak

variable {A B D E : (Diag (C := C) (J := J)).Obj}
  (a : Cocycle (marked (J := J) strong) A B) (b : Cocycle (marked (J := J) strong) B D)
  (c : Cocycle (marked (J := J) strong) D E)

/-- Read a strict roof in the pointwise diagram category as a family
    of actual roofs over its two literally prescribed exterior diagrams. -/
def family {X Y : (Diag (C := C) (J := J)).Obj} (roof : Cocycle (marked (J := J) strong) X Y) : Family strong X Y where
  apex := roof.apex
  cover := roof.left.toTransformation
  exit := roof.right.toTransformation
  strong := roof.cover

abbrev left := family strong (compose (system strong.weak covers) (compose (system strong.weak covers) a b) c)
abbrev right := family strong (compose (system strong.weak covers) a (compose (system strong.weak covers) b c))

/-- Change the bracketing by the exact actual diagram associator,
    retaining the original two triangles and every strict row square. -/
def comparison : Refinement strong A E (left strong covers a b c) (right strong covers a b c) where
  move := (reassociate (system strong.weak covers) a b c).value.toTransformation
  cover i := congrArg (fun m => m.component i) (reassociate (system strong.weak covers) a b c).left
  exit i := congrArg (fun m => m.component i) (reassociate (system strong.weak covers) a b c).right

variable (K : Marking J) (M : Marking C)
  (keep : ∀ {X Y} (f : C.Hom X Y), strong.weak f → M.weak f)
  (cancel : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), M.weak g → M.weak (C.thenDo f g) → M.weak f)
  (leftMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (A.map f))
  (rightMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (E.map f))
  (X Y : C.Obj)

/-- The actual strong moving pullback bracketings have a framed
    simplicial homotopy in every degree, with arbitrary original
    exterior parameter arrows allowed by the marked frame. -/
def framedAssociator : Simplicial.Homotopy
    (MovingRoofComparisons.framed strong A E K M keep cancel leftMarked rightMarked X Y (left strong covers a b c))
    (MovingRoofComparisons.framed strong A E K M keep cancel leftMarked rightMarked X Y (right strong covers a b c)) :=
  MovingRoofComparisons.framedComparison strong A E K M keep cancel leftMarked rightMarked
    (left strong covers a b c) (right strong covers a b c) (comparison strong covers a b c) X Y

end
end SyntacticCwF.Hammock.MovingRoofTripod
