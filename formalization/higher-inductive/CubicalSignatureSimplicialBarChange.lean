import CubicalSignatureSimplicialBarLocality

namespace NatCubical.Glue.Sections.SignatureSimplicialBarChange

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open GuardedCarrierReflection.LocalizedEquivalence (postcomp)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram mapping pre post transformation_ext)
open SignatureSimplicialRepresentableBar (diagram restrict toLast)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u
noncomputable section

variable {A D C : SortCategory.{u,u}}

/-- Change the indexing category of a represented bar, retaining
    the last represented arrow unchanged. -/
def reindex (I : Functor A D) (P : Functor D C) :
    Transformation (diagram (I.comp P)) (diagram P) where
  component _ := ⟨fun x => ⟨x.1.comp I, x.2⟩, fun _ _ => rfl⟩
  natural _ := rfl

variable {P Q : Functor D C} (change : Transformation P Q)

/-- A natural change of representing objects acts contravariantly on
    the strict represented bar. -/
def names : Transformation (diagram Q) (diagram P) where
  component _ := ⟨fun x => ⟨x.1, C.thenDo (change.component (x.1.obj (Fin.last _))) x.2⟩,
    fun a x => Sigma.ext rfl (heq_of_eq ((C.assoc _ _ _).symm.trans
      ((congrArg (fun f => C.thenDo f x.2) (change.natural (x.1.map (toLast a))).symm).trans
        (C.assoc _ _ _))))⟩
  natural _ := Simplicial.Map.ext fun _ => Sigma.ext rfl (heq_of_eq (C.assoc _ _ _).symm)

private theorem compareChange (H : Diagram.{u,u} C) :
    (pre (G := H) (names change)).thenMap (SignatureSimplicialBarMapping.compare Q H) =
      (SignatureSimplicialBarMapping.compare P H).thenMap (post (postcomp change H)) := by
  apply Simplicial.Map.ext
  intro n t
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro m x
  have naturality := congrArg (fun v => v.apply (⟨x.1.1, P.map x.1.2⟩, x.2)) (t.natural (change.component Y))
  exact (congrArg (fun h => (t.component (Q.obj Y)).apply (⟨x.1.1, h⟩, x.2))
    (change.natural x.1.2).symm).trans naturality

/-- If each change of represented object is inverted by the
    coefficients, it is inverted on the entire simplicial mapping
    object of natural maps out of the represented bar. -/
def namesInverse (H : Diagram.{u,u} C)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ i, Inverse (nativeRealization.functor.map (H.map (change.component i)))) :
    Inverse (nativeRealization.functor.map (pre (G := H) (names change))) := by
  let R := nativeRealization.functor
  let p := SignatureSimplicialBarMapping.compare P H
  let q := SignatureSimplicialBarMapping.compare Q H
  let pIso := SignatureSimplicialBarMapping.compareInverse P H
  let qIso := SignatureSimplicialBarMapping.compareInverse Q H
  have square := (R.map_comp (pre (G := H) (names change)) q).symm.trans
    ((congrArg R.map (compareChange change H)).trans (R.map_comp p (post (postcomp change H))))
  exact InvertibleSquare.top square
    (nativeRealization.strictInverse p pIso.inv pIso.forward_inv pIso.inv_forward)
    (nativeRealization.strictInverse q qIso.inv qIso.forward_inv qIso.inv_forward)
    (SignatureSimplicialBarLocality.postInverse (Nerve.identity D) (postcomp change H)
      (fun d => kan (P.obj d)) (fun d => kan (Q.obj d)) locality)

end
end NatCubical.Glue.Sections.SignatureSimplicialBarChange
