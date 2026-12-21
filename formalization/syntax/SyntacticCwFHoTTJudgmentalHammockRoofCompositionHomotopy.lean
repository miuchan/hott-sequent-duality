import SyntacticCwFHammockRoofCompositionHomotopy
import SyntacticCwFHoTTJudgmentalHammockComparison

namespace SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords

open SyntacticCwF.Hammock (composition simplicialProduct)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

private def pairMap {A B C D : Simplicial} (f : Simplicial.Map A B) (g : Simplicial.Map C D) :
    Simplicial.Map (simplicialProduct A C) (simplicialProduct B D) where
  apply pair := (f.apply pair.1, g.apply pair.2)
  natural shape pair := Prod.ext (f.natural shape pair.1) (g.natural shape pair.2)

/-- The simplicial map given by the original chosen acyclic span
    pullback, with its strictly induced refinement on each pair. -/
def composeRoofNerves {D : SortCategory.{0,0}} {W : ∀ {A B : D.Obj}, D.Hom A B → Prop}
    (system : HypercoverSystem (D := D) W) (A B C : D.Obj) :
    Simplicial.Map
      (simplicialProduct (Simplicial.nerve (Cocycle.category W A B)) (Simplicial.nerve (Cocycle.category W B C)))
      (Simplicial.nerve (Cocycle.category W A C)) where
  apply roofs := Nerve.map (Hammock.RoofComposition.composed system)
    (Hammock.RoofComposition.pairSimplex roofs.1 roofs.2)
  natural _ _ := rfl

/-- On the actual contextual acyclic display roofs the original
    hammock entrances carry chosen pullback composition to hammock
    concatenation by the strict time-interleaved homotopy in every degree. -/
noncomputable def contextualCompositionHomotopy (X Y Z : TelescopeContext) :
    Simplicial.Homotopy
      ((composeRoofNerves sectionHypercoverSystem X Y Z).thenMap (acyclicToHammock X Z))
      ((pairMap (acyclicToHammock X Y) (acyclicToHammock Y Z)).thenMap (composition contextualMarking X Y Z)) :=
  Hammock.RoofComposition.compositionHomotopy
    (X := X) (Y := Y) (Z := Z) contextualMarking sectionHypercoverSystem
    (fun _ marked => WeakUnderPullback.weak marked.2) acyclicRefinement_marked

/-- The same homotopy over a fixed base uses precisely the actual
    fibrant-slice pullback and the original slice roof entrances. -/
noncomputable def sliceCompositionHomotopy {B : TelescopeContext} (A D E : FibrantSlice.Object B) :
    Simplicial.Homotopy
      ((composeRoofNerves (FibrantSlice.hypercovers B) A D E).thenMap (sliceAcyclicToHammock A E))
      ((pairMap (sliceAcyclicToHammock A D) (sliceAcyclicToHammock D E)).thenMap
        (composition (sliceMarking B) A D E)) :=
  Hammock.RoofComposition.compositionHomotopy
    (X := A) (Y := D) (Z := E) (sliceMarking B) (FibrantSlice.hypercovers B)
    (fun _ marked => marked.2) sliceAcyclicRefinement_marked

end SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords
