import SyntacticCwFHammockForwardFactorSweep
import SyntacticCwFHammockMovingRoofComparisons

namespace SyntacticCwF.Hammock.ForwardFactorSweep

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open SignatureSimplicialRealization (Simplicial)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (V W : Marking C)
  (F : MovingRoofs.Replacement V W)
  (keeps : ∀ {a b : (UnrestrictedArrowSquares.category W).Obj}
    (q : (UnrestrictedArrowSquares.category W).Hom a b), (squares V W).weak q → V.weak (F.selected.map q))
  (X Y : C.Obj)

abbrev frames :=
  MovingRoofComparisons.contexts V (UnrestrictedArrowSquares.source W) (UnrestrictedArrowSquares.target W)
    (squares V W) V (fun _ mark => mark.1) (fun _ mark => mark.2) X Y

private abbrev Frame (n : Nat) := (frames V W X Y).grade n

private abbrev frame {n : Nat} (c : Frame V W X Y n) :=
  MovingRoofComparisons.framedWord V (UnrestrictedArrowSquares.source W) (UnrestrictedArrowSquares.target W)
    (squares V W) V (fun _ mark => mark.1) (fun _ mark => mark.2) X Y c

private theorem frame_congr {n : Nat} (c : Frame V W X Y n)
    {before next : Word (Column.marking V n) (source V W c.core) (target V W c.core)}
    (same : Word.reduce before = Word.reduce next) :
    Word.reduce (frame V W X Y c before) = Word.reduce (frame V W X Y c next) := by
  have middle := (Word.reduce_append_left before c.following).symm.trans
    ((congrArg (fun r => Word.reduce (r.val.append c.following)) same).trans
      (Word.reduce_append_left next c.following))
  exact (Word.reduce_append_right c.preceding _).symm.trans
    ((congrArg (fun r => Word.reduce (c.preceding.append r.val)) middle).trans
      (Word.reduce_append_right c.preceding _))

private theorem frame_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) (c : Frame V W X Y n)
    (middle : Word (Column.marking V n) (source V W c.core) (target V W c.core)) :
    (restriction V shape).map (Word.reduce (frame V W X Y c middle)) =
    Word.reduce (frame V W X Y ((frames V W X Y).restrict shape c)
      (middle.map (Column.marking V m) (Column.restrictFunctor V shape) (fun _ m => Column.restrict_marked shape m))) :=
  (restrict_word V shape (frame V W X Y c middle)).trans
    (congrArg Word.reduce (MovingRoofComparisons.framed_restrict V
      (UnrestrictedArrowSquares.source W) (UnrestrictedArrowSquares.target W)
      (squares V W) V (fun _ mark => mark.1) (fun _ mark => mark.2) X Y shape c middle))

/-- The original forward arrow in an arbitrary original marked frame. -/
def framedOriginal : Simplicial.Map (frames V W X Y) (mappingSpace V X Y) where
  apply c := Word.reduce (frame V W X Y c (original V W c.core))
  natural shape c := (frame_restrict V W X Y shape c (original V W c.core)).symm

/-- The reinserted original two-leg roof in the same frame. -/
def framedRoof : Simplicial.Map (frames V W X Y) (mappingSpace V X Y) where
  apply c := Word.reduce (frame V W X Y c (roof V W F keeps c.core))
  natural shape c := (frame_restrict V W X Y shape c (roof V W F keeps c.core)).symm

/-- Replace a forward arrow anywhere in an original reduced hammock
    by its marked two-leg roof, using an actual simplicial homotopy
    on the space of chosen occurrences and moving marked frames. -/
def framedHomotopy : Simplicial.Homotopy (framedOriginal V W X Y) (framedRoof V W F keeps X Y) where
  value c time := Word.reduce (frame V W X Y c (atTime V W F keeps c.core time))
  zero c := frame_congr V W X Y c (zero V W F keeps c.core)
  one c := frame_congr V W X Y c (one V W F keeps c.core)
  natural shape c time := ((frame_restrict V W X Y shape c _).trans
    (congrArg (fun w => Word.reduce (frame V W X Y ((frames V W X Y).restrict shape c) w))
      (atTime_restrict V W F keeps c.core time shape))).symm

end
end SyntacticCwF.Hammock.ForwardFactorSweep

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFactorSweep

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SyntacticCwF.Hammock

universe u
noncomputable section

/-- The original fixed-span hammock forward replacement is a whole
    simplicial homotopy in arbitrary moving originally marked frames. -/
abbrev framedHomotopy {K : Context.{u}} {ends : Bool → Model K} (X Y : ReedySpan ends) :=
  ForwardFactorSweep.framedHomotopy (SignatureNativeFixedSpanHammockEntrance.originalMarks ends)
    (SignatureNativeFixedSpanMappingPaths.allWeak ends)
    (SignatureNativeFixedSpanMovingRoofReplacement.replacement ends) (keeps ends) X Y

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFactorSweep
