import SyntacticCwFHammockMappingSpaces
import SyntacticCwFHoTTJudgmentalHammockRoofWords
import SyntacticCwFHoTTJudgmentalFibrantSliceRoofReplacement

namespace SyntacticCwF.Hammock.RoofWords

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C)
  (V : ∀ {A B : C.Obj}, C.Hom A B → Prop) {X Y : C.Obj}

/-- The reduction map from the nerve of actual roofs into the reduced
    hammock mapping space. The roofs retain their original denominators. -/
noncomputable def toHammock (refinementMarked : ∀ {first next : Cocycle (D := C) V X Y},
    (move : Cocycle.Refinement V first next) → M.weak move.value)
    (denominatorMarked : ∀ {A B : C.Obj} (f : C.Hom A B), V f → M.weak f) :
    Simplicial.Map (Simplicial.nerve (Cocycle.category V X Y)) (mappingSpace M X Y) where
  apply simplex := Word.reduce (word M V refinementMarked denominatorMarked simplex)
  natural shape simplex :=
    (congrArg Word.reduce (word_restrict M V refinementMarked denominatorMarked simplex shape)).symm.trans
      (restrict_word M shape (word M V refinementMarked denominatorMarked simplex)).symm

end SyntacticCwF.Hammock.RoofWords

namespace SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords

open SyntacticCwF.Hammock (mappingSpace)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

variable (X Y : TelescopeContext)

noncomputable def weakToHammock :
    Simplicial.Map (Simplicial.nerve (WeakRoofReplacement.weakRoofs X Y)) (mappingSpace contextualMarking X Y) :=
  Hammock.RoofWords.toHammock contextualMarking (fun {_ _} f => Weak f)
    WeakRoofReplacement.refinement_weak (fun _ weak => weak)

noncomputable def acyclicToHammock :
    Simplicial.Map (Simplicial.nerve (strictRoofCategory X Y)) (mappingSpace contextualMarking X Y) :=
  Hammock.RoofWords.toHammock contextualMarking RoofDenominator acyclicRefinement_marked
    (fun _ marked => WeakUnderPullback.weak marked.2)

theorem acyclicToHammock_include :
    (Simplicial.nerveMap (WeakRoofReplacement.includeAcyclic X Y)).thenMap (weakToHammock X Y) =
      acyclicToHammock X Y := rfl

variable {B : TelescopeContext} (A P : FibrantSlice.Object B)

/-- The same simplicial comparison in the actual fibrant slice, with
    no change to the base or target. -/
noncomputable def sliceAcyclicToHammock :
    Simplicial.Map (Simplicial.nerve (sliceAcyclicRoofs A P)) (mappingSpace (sliceMarking B) A P) :=
  Hammock.RoofWords.toHammock (sliceMarking B) (fun {_ _} f => FibrantSlice.Marked f)
    sliceAcyclicRefinement_marked (fun _ marked => marked.2)

noncomputable def sliceWeakToHammock :
    Simplicial.Map (Simplicial.nerve (sliceWeakRoofs A P)) (mappingSpace (sliceMarking B) A P) :=
  Hammock.RoofWords.toHammock (sliceMarking B) (fun {_ _} f => FibrantSlice.Weak f)
    sliceWeakRefinement_marked (fun _ weak => weak)

/-- For the derived-section problem the starting object is literally
    the terminal object of the fibrant slice. -/
noncomputable def sectionToHammock (P : FibrantSlice.Object B) :
    Simplicial.Map (Simplicial.nerve (sliceAcyclicRoofs (FibrantSlice.terminal B) P))
      (mappingSpace (sliceMarking B) (FibrantSlice.terminal B) P) :=
  sliceAcyclicToHammock (FibrantSlice.terminal B) P

open FibrantSlice.SectionRoofReplacement

/-- The functional roof map reads the same roof after its already
    displayed left leg has been marked acyclic. -/
noncomputable def functionalSectionToHammock (P : FibrantSlice.Object B) :
    Simplicial.Map (Simplicial.nerve (functionalSections P)) (mappingSpace (sliceMarking B) (FibrantSlice.terminal B) P) :=
  (Simplicial.nerveMap (functionalAcyclic P)).thenMap (sectionToHammock P)

/-- Functional replacement changes the entrance into the hammock by
    an actual simplicial homotopy along the original graph refinements. -/
noncomputable def sectionReplacementHomotopy (P : FibrantSlice.Object B) :
    Simplicial.Homotopy (sectionToHammock P)
      ((Simplicial.nerveMap (replaceAcyclic P)).thenMap (functionalSectionToHammock P)) where
  value roof time := (sectionToHammock P).apply ((acyclicHomotopy P).value roof time)
  zero roof := congrArg (sectionToHammock P).apply ((acyclicHomotopy P).atZero roof)
  one roof := congrArg (sectionToHammock P).apply ((acyclicHomotopy P).atOne roof)
  natural shape roof time := (congrArg (sectionToHammock P).apply ((acyclicHomotopy P).natural roof time shape)).trans
    ((sectionToHammock P).natural shape ((acyclicHomotopy P).value roof time))

/-- The graph of a strict section uses the actual identity denominator
    and its original arrow in the slice. -/
def graphSection {P : FibrantSlice.Object B} (f : FibrantSlice.Arrow (FibrantSlice.terminal B) P) :
    (acyclicSections P).Obj :=
  ⟨FibrantSlice.terminal B, (FibrantSlice.category B).id (FibrantSlice.terminal B), f,
    FibrantSlice.marked_identity (FibrantSlice.terminal B)⟩

/-- The strict graph section determines the same point as its original
    forward arrow in the reduced hammock mapping space. -/
theorem graphSection_reads {P : FibrantSlice.Object B} (f : FibrantSlice.Arrow (FibrantSlice.terminal B) P) :
    (Simplicial.vertex (graphSection f)).thenMap (sectionToHammock P) = Hammock.forward (sliceMarking B) f := by
  apply Simplicial.Map.ext
  intro n point
  let marking := sliceMarking B
  let source := Hammock.Column.constant marking n (FibrantSlice.terminal B)
  let word := Hammock.forwardWord marking n f
  change Hammock.Word.reduce (.cons .backward (Hammock.Edge.identity (Hammock.Column.marking marking n) .backward source) word) =
    Hammock.Word.reduce word
  exact Hammock.Word.reduce_eq_of_steps (.single (.drop .backward word))

end SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords
