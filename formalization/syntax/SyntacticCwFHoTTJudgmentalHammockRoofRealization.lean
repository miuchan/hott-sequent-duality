import SyntacticCwFHoTTJudgmentalHammockComparison
import SyntacticCwFHoTTJudgmentalAcyclicRoofReplacement
import CubicalSignatureLocalizationTransformations

namespace SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.InvertibleSquare
  (bottom)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

universe v w

noncomputable section

variable {T : SortCategory.{v,w}} (eval : Realization.{0,v,w} T)

private def fromNerveHomotopies {A B : SortCategory.{0,0}} (f : Functor A B) (g : Functor B A)
    (atA : Nerve.SimplicialHomotopy (Nerve.identity A) (f.comp g))
    (atB : Nerve.SimplicialHomotopy (Nerve.identity B) (g.comp f)) :
    Inverse (eval.functor.map (Simplicial.nerveMap f)) where
  inv := eval.functor.map (Simplicial.nerveMap g)
  forward_inv := (eval.functor.map_comp _ _).symm.trans
    ((eval.homotopy (Simplicial.nerveHomotopy atA)).symm.trans
      (eval.functor.map_id _))
  inv_forward := (eval.functor.map_comp _ _).symm.trans
    ((eval.homotopy (Simplicial.nerveHomotopy atB)).symm.trans
      (eval.functor.map_id _))

private theorem compareAlong {A B Z : Simplicial.{0}} {inclusion : Simplicial.Map A B}
    {weak : Simplicial.Map B Z} {strict : Simplicial.Map A Z}
    (same : inclusion.thenMap weak = strict) (change : Inverse (eval.functor.map inclusion)) :
    Nonempty (Inverse (eval.functor.map strict)) ↔ Nonempty (Inverse (eval.functor.map weak)) := by
  have exactSquare : T.thenDo (eval.functor.map strict) (T.id _) =
      T.thenDo (eval.functor.map inclusion) (eval.functor.map weak) :=
    (T.then_id _).trans ((congrArg eval.functor.map same.symm).trans (eval.functor.map_comp _ _))
  constructor
  · rintro ⟨strictInv⟩
    exact ⟨bottom exactSquare change ⟨T.id _, T.id_then _, T.id_then _⟩ strictInv⟩
  · rintro ⟨weakInv⟩
    exact ⟨(congrArg eval.functor.map same) ▸ eval.composed change weakInv⟩

/-- Acyclic-display and arbitrary weak roofs have equivalent realized
    nerves via their actual inclusion and chosen joint factorization. -/
def realizedAcyclicInclusion (X Y : TelescopeContext) :
    Inverse (eval.functor.map (Simplicial.nerveMap (WeakRoofReplacement.includeAcyclic X Y))) :=
  fromNerveHomotopies eval _ _ (WeakRoofReplacement.acyclic_to_replacedAcyclic X Y)
    (WeakRoofReplacement.weak_to_replacedAcyclic X Y)

theorem realizedRoofComparison_iff (X Y : TelescopeContext) :
    Nonempty (Inverse (eval.functor.map (acyclicToHammock X Y))) ↔
      Nonempty (Inverse (eval.functor.map (weakToHammock X Y))) :=
  compareAlong eval (acyclicToHammock_include X Y) (realizedAcyclicInclusion eval X Y)

open FibrantSlice.SectionRoofReplacement

/-- Under the original section comparison, passing to functional
    sections preserves the exact question of inversion. -/
theorem realizedSectionComparison_iff {B : TelescopeContext} (P : FibrantSlice.Object B) :
    Nonempty (Inverse (eval.functor.map (functionalSectionToHammock P))) ↔
      Nonempty (Inverse (eval.functor.map (sectionToHammock P))) :=
  compareAlong eval rfl
    (fromNerveHomotopies eval (functionalAcyclic P) (replaceAcyclic P)
      (functionalAcyclicHomotopy P) (acyclicHomotopy P))

end
end SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords
