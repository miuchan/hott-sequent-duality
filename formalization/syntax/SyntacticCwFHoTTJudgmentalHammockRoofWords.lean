import SyntacticCwFHammockRoofWords
import SyntacticCwFHoTTJudgmentalWeakRoofReplacement
import SyntacticCwFHoTTJudgmentalFibrantSlice

namespace SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords

open SyntacticCwF.Hammock (Marking Column Word)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

/-- Vertical hammock arrows are actual contextual weak equivalences. -/
def contextualMarking : Marking category where
  weak := Weak
  identity X := actualContextualPathObjects.weak_of_iso
    ⟨category.id X, category.id_then _, category.id_then _⟩
  compose {_ _ _ f g} first next := (weak_two_of_three f g).1 first next

variable {X Y : TelescopeContext} {m n : Nat}

/-- A contextual weak roof simplex enters the hammock as precisely
    its two original legs and its original apex chain. -/
def weakWord (s : Nerve.Simplex (WeakRoofReplacement.weakRoofs X Y) n) :
    Word (Column.marking contextualMarking n) (Column.constant contextualMarking n X) (Column.constant contextualMarking n Y) :=
  Hammock.RoofWords.word contextualMarking (fun {_ _} f => Weak f)
    WeakRoofReplacement.refinement_weak (fun _ weak => weak) s

theorem weakWord_restrict (s : Nerve.Simplex (WeakRoofReplacement.weakRoofs X Y) n) (shape : Nerve.OrdinalMap m n) :
    (weakWord s).map (Column.marking contextualMarking m) (Column.restrictFunctor contextualMarking shape)
      (fun _ weak => Column.restrict_marked shape weak) = weakWord (Nerve.restrict s shape) :=
  Hammock.RoofWords.word_restrict contextualMarking (fun {_ _} f => Weak f)
    WeakRoofReplacement.refinement_weak (fun _ weak => weak) s shape

/-- The strict triangles of an acyclic roof refinement and the weak
    denominators force the original apex arrow to be weak. -/
theorem acyclicRefinement_marked {first next : Cocycle (D := category) RoofDenominator X Y}
    (move : Cocycle.Refinement (D := category) RoofDenominator first next) : Weak move.value := by
  have left : comp move.value next.left = first.left := move.left
  exact (weak_two_of_three move.value next.left).2.2 (WeakUnderPullback.weak next.cover.2)
    (left.symm ▸ WeakUnderPullback.weak first.cover.2)

/-- The original acyclic-display roof nerve maps to exactly the
    same two-column words, with no replacement of its denominators. -/
def acyclicWord (s : Nerve.Simplex (strictRoofCategory X Y) n) :
    Word (Column.marking contextualMarking n) (Column.constant contextualMarking n X) (Column.constant contextualMarking n Y) :=
  Hammock.RoofWords.word contextualMarking RoofDenominator acyclicRefinement_marked
    (fun _ marked => WeakUnderPullback.weak marked.2) s

theorem acyclicWord_restrict (s : Nerve.Simplex (strictRoofCategory X Y) n) (shape : Nerve.OrdinalMap m n) :
    (acyclicWord s).map (Column.marking contextualMarking m) (Column.restrictFunctor contextualMarking shape)
      (fun _ weak => Column.restrict_marked shape weak) = acyclicWord (Nerve.restrict s shape) :=
  Hammock.RoofWords.word_restrict contextualMarking RoofDenominator acyclicRefinement_marked
    (fun _ marked => WeakUnderPullback.weak marked.2) s shape

/-- Reclassifying a displayed acyclic denominator as a contextual
    weak equivalence preserves the entire word literally. -/
theorem acyclicWord_include (s : Nerve.Simplex (strictRoofCategory X Y) n) :
    weakWord (Nerve.map (WeakRoofReplacement.includeAcyclic X Y) s) = acyclicWord s := rfl

variable {B : TelescopeContext} {A P : FibrantSlice.Object B}

/-- In a fibrant slice the hammock marking is the actual inherited
    contextual weak equivalence, with its original over-base map. -/
def sliceMarking (B : TelescopeContext) : Marking (FibrantSlice.category B) where
  weak := FibrantSlice.Weak
  identity X := (FibrantSlice.marked_identity X).2
  compose {_ _ _ f g} first next := (weak_two_of_three f.value g.value).1 first next

abbrev sliceWeakRoofs (A P : FibrantSlice.Object B) : SortCategory :=
  Cocycle.category (D := FibrantSlice.category B) (fun {_ _} f => FibrantSlice.Weak f) A P

abbrev sliceAcyclicRoofs (A P : FibrantSlice.Object B) : SortCategory :=
  Cocycle.category (D := FibrantSlice.category B) (fun {_ _} f => FibrantSlice.Marked f) A P

theorem sliceWeakRefinement_marked
    {first next : Cocycle (D := FibrantSlice.category B) (fun {_ _} f => FibrantSlice.Weak f) A P}
    (move : (sliceWeakRoofs A P).Hom first next) : FibrantSlice.Weak move.value := by
  have left : comp move.value.value next.left.value = first.left.value := congrArg FibrantSlice.Arrow.value move.left
  exact (weak_two_of_three move.value.value next.left.value).2.2 next.cover (left.symm ▸ first.cover)

theorem sliceAcyclicRefinement_marked
    {first next : Cocycle (D := FibrantSlice.category B) (fun {_ _} f => FibrantSlice.Marked f) A P}
    (move : (sliceAcyclicRoofs A P).Hom first next) : FibrantSlice.Weak move.value := by
  have left : comp move.value.value next.left.value = first.left.value := congrArg FibrantSlice.Arrow.value move.left
  exact (weak_two_of_three move.value.value next.left.value).2.2 next.cover.2 (left.symm ▸ first.cover.2)

/-- The weak roof entrance in any actual fibrant slice, keeping the
    over-base equations on all original columns. -/
def sliceWeakWord (s : Nerve.Simplex (sliceWeakRoofs A P) n) :
    Word (Column.marking (sliceMarking B) n) (Column.constant (sliceMarking B) n A) (Column.constant (sliceMarking B) n P) :=
  Hammock.RoofWords.word (sliceMarking B) (fun {_ _} f => FibrantSlice.Weak f)
    sliceWeakRefinement_marked (fun _ weak => weak) s

theorem sliceWeakWord_restrict (s : Nerve.Simplex (sliceWeakRoofs A P) n) (shape : Nerve.OrdinalMap m n) :
    (sliceWeakWord s).map (Column.marking (sliceMarking B) m) (Column.restrictFunctor (sliceMarking B) shape)
      (fun _ weak => Column.restrict_marked shape weak) = sliceWeakWord (Nerve.restrict s shape) :=
  Hammock.RoofWords.word_restrict (sliceMarking B) (fun {_ _} f => FibrantSlice.Weak f)
    sliceWeakRefinement_marked (fun _ weak => weak) s shape

/-- Acyclic displayed roofs in any actual fibrant slice use the same
    literal two-column entrance. At the terminal source these are
    the original strict section roofs. -/
def sliceAcyclicWord (s : Nerve.Simplex (sliceAcyclicRoofs A P) n) :
    Word (Column.marking (sliceMarking B) n) (Column.constant (sliceMarking B) n A) (Column.constant (sliceMarking B) n P) :=
  Hammock.RoofWords.word (sliceMarking B) (fun {_ _} f => FibrantSlice.Marked f)
    sliceAcyclicRefinement_marked (fun _ marked => marked.2) s

theorem sliceAcyclicWord_restrict (s : Nerve.Simplex (sliceAcyclicRoofs A P) n) (shape : Nerve.OrdinalMap m n) :
    (sliceAcyclicWord s).map (Column.marking (sliceMarking B) m) (Column.restrictFunctor (sliceMarking B) shape)
      (fun _ weak => Column.restrict_marked shape weak) = sliceAcyclicWord (Nerve.restrict s shape) :=
  Hammock.RoofWords.word_restrict (sliceMarking B) (fun {_ _} f => FibrantSlice.Marked f)
    sliceAcyclicRefinement_marked (fun _ marked => marked.2) s shape

end SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords
