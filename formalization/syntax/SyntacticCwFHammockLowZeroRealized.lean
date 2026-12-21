import SyntacticCwFHammockLowZeroLeft
import CubicalSignatureSimplicialFibrantReduction

namespace SyntacticCwF.Hammock.LowCompression.ZeroLeft

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

universe u

namespace WithTail

variable {C : SortCategory.{u,u}} (M : Marking C) {l : Nat} (suffix : Fin l → Direction) {X Y : C.Obj}

/-- The original zero-left insertion becomes invertible after native realization.
The inverse realizes the original compression functor. -/
noncomputable def realizedInverse :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (insertion M suffix (X := X) (Y := Y)))) where
  inv := nativeRealization.functor.map (Simplicial.nerveMap (compression M suffix))
  forward_inv :=
    (nativeRealization.functor.map_comp (Simplicial.nerveMap (insertion M suffix)) (Simplicial.nerveMap (compression M suffix))).symm.trans
      ((congrArg (fun F => nativeRealization.functor.map (Simplicial.nerveMap F)) (insertion_compression M suffix)).trans
        (nativeRealization.functor.map_id (Simplicial.nerve (shortCategory M suffix X Y))))
  inv_forward :=
    (nativeRealization.functor.map_comp (Simplicial.nerveMap (compression M suffix)) (Simplicial.nerveMap (insertion M suffix))).symm.trans
      ((nativeRealization.homotopy (Simplicial.nerveHomotopy (compressionHomotopy M suffix))).trans
        (nativeRealization.functor.map_id (Simplicial.nerve (longCategory M suffix X Y))))

end WithTail

variable {C : SortCategory.{u,u}} (M : Marking C) (l : Nat) {X Y : C.Obj}

/-- The forward-only instance of the zero-left comparison. -/
noncomputable def realizedInverse :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (insertion M l (X := X) (Y := Y)))) :=
  WithTail.realizedInverse M (fun _ : Fin l => .forward)

end SyntacticCwF.Hammock.LowCompression.ZeroLeft
