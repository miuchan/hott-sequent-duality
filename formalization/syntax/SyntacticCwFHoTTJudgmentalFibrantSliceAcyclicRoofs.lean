import SyntacticCwFHoTTJudgmentalFibrantSliceFunctionalCofinality
import SyntacticCwFHoTTJudgmentalHammockComparison
import CubicalSignatureSimplicialFibrantReduction

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.FunctionalReplacement

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

variable {B : TelescopeContext} (X Y : Object B)

/-- The original acyclic-display roof in the slice retains its strict
    legs and over-base equations when its denominator is read as weak. -/
def includeAcyclic : Functor (HammockRoofWords.sliceAcyclicRoofs X Y) (weakRoofs X Y) where
  obj roof := ⟨roof.apex, roof.left, roof.right, roof.cover.2⟩
  map f := ⟨f.value, f.left, f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Functional roofs already have actual acyclic-display left legs. -/
noncomputable def functionalAcyclic :
    Functor (functionalRoofs X Y) (HammockRoofWords.sliceAcyclicRoofs X Y) where
  obj roof := ⟨roof.val.apex, roof.val.left, roof.val.right, functionalMarked roof⟩
  map f := ⟨f.value, f.left, f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def replaceAcyclic : Functor (weakRoofs X Y) (HammockRoofWords.sliceAcyclicRoofs X Y) :=
  (replace X Y).comp (functionalAcyclic X Y)

/-- The replacement enters the actual acyclic roof category with
    the original graph refinement in every simplex. -/
noncomputable def acyclicUnit :
    Transformation (Nerve.identity (HammockRoofWords.sliceAcyclicRoofs X Y))
      ((includeAcyclic X Y).comp (replaceAcyclic X Y)) where
  component roof :=
    let graph := (weakUnit X Y).component ((includeAcyclic X Y).obj roof)
    ⟨graph.value, graph.left, graph.right⟩
  natural move := Cocycle.Refinement.ext (D := category B) (fun {_ _} f => Marked f)
    (congrArg (fun f => f.value) ((weakUnit X Y).natural ((includeAcyclic X Y).map move)))

/-- With arbitrary endpoints, the actual acyclic-display roof entrance
    into all weak roofs is inverted by native realization. -/
noncomputable def realizedAcyclicInclusionInverse :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (includeAcyclic X Y))) := by
  let r := nativeRealization.nerveFunctor
  let read := includeAcyclic X Y
  let replace := replaceAcyclic X Y
  exact ⟨r.map replace,
    (r.map_comp read replace).symm.trans
      ((nativeRealization.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (acyclicUnit X Y)))).symm.trans
        (r.map_id _)),
    (r.map_comp replace read).symm.trans
      ((nativeRealization.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (weakUnit X Y)))).symm.trans
        (r.map_id _))⟩

/-- The weak and acyclic entrances use literally the same original
    two-column hammock, also after reduction and restriction. -/
theorem acyclicToHammock_include :
    (Simplicial.nerveMap (includeAcyclic X Y)).thenMap (HammockRoofWords.sliceWeakToHammock X Y) =
      HammockRoofWords.sliceAcyclicToHammock X Y := rfl

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.FunctionalReplacement
