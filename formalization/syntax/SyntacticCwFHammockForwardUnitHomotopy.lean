import SyntacticCwFHammockForwardFactorHomotopy

namespace SyntacticCwF.Hammock.ForwardUnitHomotopy

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open NatCubical.SimpleFunctions (ReductionPath)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (V W : Marking C) (X Y : C.Obj)

private def identities : Functor C (UnrestrictedArrowSquares.category W) where
  obj x := ⟨x, x, C.id x, W.identity x⟩
  map f := ⟨f, f, (C.id_then f).trans (C.then_id f).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Original exterior contexts with a common moving column on both
    sides of the forward unit. -/
abbrev frames :=
  MovingRoofComparisons.contexts V (Nerve.identity C) (Nerve.identity C) V V
    (fun _ mark => mark) (fun _ mark => mark) X Y

/-- Insert the literal identity transformation of the retained moving
    column. Every vertical comparison remains the original one. -/
def insert : Simplicial.Map (frames V X Y) (ForwardFactorSweep.frames V W X Y) where
  apply x := ⟨Column.mapColumn (ForwardFactorSweep.squares V W) (identities W) (fun _ h => ⟨h,h⟩) x.core,
    x.preceding, x.following, x.precedingStrong, x.followingStrong⟩
  natural _ _ := rfl

/-- Delete the original forward identity before reducing. The two
    exterior words are concatenated at their original common column. -/
def deleted : Simplicial.Map (frames V X Y) (mappingSpace V X Y) where
  apply x := Word.reduce (x.preceding.append x.following)
  natural shape x :=
    (congrArg Word.reduce (Word.map_append (Column.marking V _) (Column.restrictFunctor V shape)
      (fun _ mark => Column.restrict_marked shape mark) x.preceding x.following)).symm.trans
      (restrict_word V shape (x.preceding.append x.following)).symm

/-- The initial face reads the actual forward identity deletion, in
    every grade and in every arbitrary originally marked frame. -/
theorem reads :
    (insert V W X Y).thenMap (ForwardFactorSweep.framedOriginal V W X Y) = deleted V X Y := by
  apply Simplicial.Map.ext
  intro n x
  exact Word.reduce_eq_of_steps (.single ((Word.Step.drop .forward x.following).append_left x.preceding))

variable (F : MovingRoofs.Replacement V W)
  (keeps : ∀ {a b : (UnrestrictedArrowSquares.category W).Obj}
    (q : (UnrestrictedArrowSquares.category W).Hom a b), (ForwardFactorSweep.squares V W).weak q →
      V.weak (F.selected.map q))

/-- An all-grade original hammock homotopy comparing the deleted
    unit with the two original marked legs of its selected roof.
    The existing marked return, rather than the graph, supplies
    the vertical crossing map. -/
def homotopy :
    Simplicial.Homotopy (deleted V X Y) ((insert V W X Y).thenMap (ForwardFactorSweep.framedRoof V W F keeps X Y)) :=
  (reads V W X Y) ▸ SignatureSimplicialHomotopyCategory.Homotopy.precompose
    (ForwardFactorSweep.framedHomotopy V W F keeps X Y) (insert V W X Y)

end
end SyntacticCwF.Hammock.ForwardUnitHomotopy

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFactorSweep

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SyntacticCwF.Hammock

universe u
noncomputable section

/-- Actual original all-grade unit coherence for the selected fixed
    Reedy span mapping-path roofs. -/
abbrev unitHomotopy {K : Context.{u}} {ends : Bool → Model K} (X Y : ReedySpan ends) :=
  ForwardUnitHomotopy.homotopy (SignatureNativeFixedSpanHammockEntrance.originalMarks ends)
    (SignatureNativeFixedSpanMappingPaths.allWeak ends) X Y
    (SignatureNativeFixedSpanMovingRoofReplacement.replacement ends) (keeps ends)

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFactorSweep
