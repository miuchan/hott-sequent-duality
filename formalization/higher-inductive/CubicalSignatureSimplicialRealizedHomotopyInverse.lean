import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureSimplicialRealizedHomotopyInverse

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialRealization.Simplicial (Homotopy)
open SignatureSimplicialKanHomotopyCategory (complete completeMap)
open SignatureSimplicialHomotopyCategory (homClass homClass_eq_iff)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialKanFibrationInversion (zigzagHasHomotopy)

universe u

/-- An inverse on the actual horn-completed simplicial sets, with
    ordinary simplicial homotopies defined in every degree. -/
structure HomotopyInverse {A B : Simplicial.{u}} (f : Simplicial.Map A B) where
  back : Simplicial.Map B A
  left : Homotopy (f.thenMap back) (Simplicial.Map.identity A)
  right : Homotopy (back.thenMap f) (Simplicial.Map.identity B)

/-- Realized inversion gives a genuine inverse map and two single
    simplicial homotopies of the chosen completion maps. -/
noncomputable def ofRealized {A B : Simplicial.{u}} (f : Simplicial.Map A B)
    (inverse : Inverse (nativeRealization.functor.map f)) : HomotopyInverse (completeMap f) := by
  let back := Classical.choose (Quotient.exists_rep inverse.inv)
  have name := Classical.choose_spec (Quotient.exists_rep inverse.inv)
  have left := inverse.forward_inv
  have right := inverse.inv_forward
  change SignatureSimplicialHomotopyCategory.compose (homClass (completeMap f)) inverse.inv =
    homClass (Simplicial.Map.identity (complete A).val) at left
  change SignatureSimplicialHomotopyCategory.compose inverse.inv (homClass (completeMap f)) =
    homClass (Simplicial.Map.identity (complete B).val) at right
  rw [← name] at left right
  exact ⟨back, Classical.choice (zigzagHasHomotopy (K := complete A) (homClass_eq_iff.mp left)),
    Classical.choice (zigzagHasHomotopy (K := complete B) (homClass_eq_iff.mp right))⟩

end NatCubical.Glue.Sections.SignatureSimplicialRealizedHomotopyInverse
