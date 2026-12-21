import SyntacticCwFHammockRoofComposition
import SyntacticCwFHoTTJudgmentalHammockRoofWords

namespace SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords

open SyntacticCwF.Hammock
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (compose)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

variable {X Y Z : TelescopeContext}
  (a : Cocycle (D := category) RoofDenominator X Y)
  (b : Cocycle (D := category) RoofDenominator Y Z)

/-- The original contextual acyclic-display roof as a reduced hammock vertex. -/
noncomputable def acyclicVertex {A C : TelescopeContext} (roof : Cocycle (D := category) RoofDenominator A C) :
    Grade contextualMarking 0 A C :=
  Word.reduce (acyclicWord (RoofComposition.roofVertex roof))

/-- The actual pullback comparison one-simplex for the two original
    contextual acyclic roofs. -/
noncomputable def contextualCompositionEdge : Grade contextualMarking 1 X Z :=
  RoofComposition.compositionEdge contextualMarking sectionHypercoverSystem
    (fun _ marked => WeakUnderPullback.weak marked.2) a b

theorem contextualCompositionEdge_zero :
    (restriction contextualMarking (Nerve.constantTime 0 false)).map (contextualCompositionEdge a b) =
      acyclicVertex (compose sectionHypercoverSystem a b) := by
  let accept {A C : TelescopeContext} (f : Arrow A C) (marked : RoofDenominator f) : contextualMarking.weak f :=
    WeakUnderPullback.weak marked.2
  exact (RoofComposition.compositionEdge_zero contextualMarking sectionHypercoverSystem accept a b).trans
    (congrArg Word.reduce (RoofComposition.constantRoofWord_vertex contextualMarking accept
      (compose sectionHypercoverSystem a b) acyclicRefinement_marked))

theorem contextualCompositionEdge_one :
    (restriction contextualMarking (Nerve.constantTime 0 true)).map (contextualCompositionEdge a b) =
      (degree contextualMarking 0).thenDo (a := X) (b := Y) (c := Z) (acyclicVertex a) (acyclicVertex b) :=
  RoofComposition.compositionEdge_one contextualMarking sectionHypercoverSystem
    (fun _ marked => WeakUnderPullback.weak marked.2) a b

variable {B : TelescopeContext} {E F G : FibrantSlice.Object B}
  (first : Cocycle (D := FibrantSlice.category B) (fun {_ _} f => FibrantSlice.Marked f) E F)
  (next : Cocycle (D := FibrantSlice.category B) (fun {_ _} f => FibrantSlice.Marked f) F G)

/-- The original slice acyclic-display roof as a reduced hammock vertex. -/
noncomputable def sliceAcyclicVertex {A C : FibrantSlice.Object B}
    (roof : Cocycle (D := FibrantSlice.category B) (fun {_ _} f => FibrantSlice.Marked f) A C) :
    Grade (sliceMarking B) 0 A C :=
  Word.reduce (sliceAcyclicWord (RoofComposition.roofVertex roof))

/-- The same comparison over a fixed base retains the two original
    slice arrows and the chosen displayed pullback in that slice. -/
noncomputable def sliceCompositionEdge : Grade (sliceMarking B) 1 E G :=
  RoofComposition.compositionEdge (sliceMarking B) (FibrantSlice.hypercovers B) (fun _ marked => marked.2) first next

theorem sliceCompositionEdge_zero :
    (restriction (sliceMarking B) (Nerve.constantTime 0 false)).map (sliceCompositionEdge first next) =
      sliceAcyclicVertex (compose (FibrantSlice.hypercovers B) first next) :=
  RoofComposition.compositionEdge_zero (sliceMarking B) (FibrantSlice.hypercovers B)
    (fun _ marked => marked.2) first next

theorem sliceCompositionEdge_one :
    (restriction (sliceMarking B) (Nerve.constantTime 0 true)).map (sliceCompositionEdge first next) =
      (degree (sliceMarking B) 0).thenDo (a := E) (b := F) (c := G) (sliceAcyclicVertex first) (sliceAcyclicVertex next) :=
  RoofComposition.compositionEdge_one (sliceMarking B) (FibrantSlice.hypercovers B)
    (fun _ marked => marked.2) first next

end SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords
