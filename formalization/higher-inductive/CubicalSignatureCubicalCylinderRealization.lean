import CubicalSignatureCubicalElementPushout
import CubicalSignatureNativePrefixSliceTestHomotopies

namespace NatCubical.Glue.Sections.SignatureCubicalCylinderRealization

open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureCubicalElementPushout (elementMap Weak)
open SignatureCubicalElements (Substitution Arrow)

universe u

noncomputable section

variable {A B X : Context.{u}} {p : Map A X} {q : Map B X} (motion : RelativeMapHomotopy p q)

/-- A whole cubical line acts on its original cube substitution by
    lifting that substitution and leaving the new time axis unchanged. -/
def line : Functor (SignatureCubicalElements.category A) (SignatureCubicalElements.category B) where
  obj a := ⟨a.1+1, motion.line a.2⟩
  map {a _b} f := ⟨f.sub.lift, (show SignatureCubicalElements.restrict B (motion.line a.2) f.sub.lift =
      motion.line (SignatureCubicalElements.restrict A a.2 f.sub) from
        Quot.inductionOn f.sub (motion.natural a.2)).trans (congrArg motion.line f.reads)⟩
  map_id a := Arrow.ext (Substitution.lift_id a.1)
  map_comp f g := Arrow.ext (Substitution.lift_comp f.sub g.sub)

def endAt (side : Bool) : Transformation (line motion) (SignatureCubicalElements.map (motion.atEnd side).value) where
  component a := ⟨Substitution.close a.1 side, rfl⟩
  natural f := Arrow.ext (Substitution.lift_close f.sub side)

private abbrev eval := nativeRealization.functor

/-- Both signed evaluations of the actual cubical line have equal
    realized arrows. The zigzag comes from the two close substitutions. -/
theorem endpoints : eval.map (elementMap (motion.atEnd false).value) =
    eval.map (elementMap (motion.atEnd true).value) :=
  (nativeRealization.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (endAt motion false)))).symm.trans
    (nativeRealization.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (endAt motion true))))

/-- A genuine cubical homotopy inverse in any result slice is weak for
    the native realization of cubical elements. -/
def realizedInverse {f : SignatureNativePrefixSliceTestHomotopies.overMap p q}
    (inverse : SignatureNativePrefixSliceTestHomotopies.Inverse p q f) :
    Inverse (eval.map (elementMap f.val)) where
  inv := eval.map (elementMap inverse.back.val)
  forward_inv := (eval.map_comp (elementMap f.val) (elementMap inverse.back.val)).symm.trans
    ((congrArg (fun m => eval.map (elementMap m)) inverse.source_lower.symm).trans
      ((endpoints inverse.source).trans
        ((congrArg (fun m => eval.map (elementMap m)) inverse.source_upper).trans
          ((congrArg eval.map (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id A))).trans
            (eval.map_id _)))))
  inv_forward := (eval.map_comp (elementMap inverse.back.val) (elementMap f.val)).symm.trans
    ((congrArg (fun m => eval.map (elementMap m)) inverse.target_lower.symm).trans
      ((endpoints inverse.target).trans
        ((congrArg (fun m => eval.map (elementMap m)) inverse.target_upper).trans
          ((congrArg eval.map (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id B))).trans
            (eval.map_id _)))))

theorem weakPushoutLaws : SignatureNativePrefixRecursiveCellAcyclic.Laws Weak.{u} where
  cancelLeft first next firstWeak whole := by
    let C := SignatureSimplicialKanHomotopyCategory.category
    have square : C.thenDo (eval.map (elementMap (first.thenMap next))) (C.id _) =
        C.thenDo (eval.map (elementMap first)) (eval.map (elementMap next)) :=
      (C.then_id _).trans (eval.map_comp (elementMap first) (elementMap next))
    exact ⟨GuardedCarrierReflection.InvertibleSquare.bottom square (Classical.choice firstWeak)
      ⟨_, C.id_then _, C.id_then _⟩ (Classical.choice whole)⟩
  pushout actual mono weak := SignatureCubicalElementPushout.weakPushout _ _ actual mono weak

end
end NatCubical.Glue.Sections.SignatureCubicalCylinderRealization
