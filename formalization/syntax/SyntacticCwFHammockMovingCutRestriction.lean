import SyntacticCwFHammockMovingCutLocality
import CubicalSignatureSimplicialWeightRestriction
import CubicalSignatureSimplicialBarWeight

namespace SyntacticCwF.Hammock.MovingCutRestriction

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram pre pre_comp preInverse transformation_ext)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialWeightSkeleta (restrictTo intoSubobject)
open SignatureSimplicialFiltrationLifting (Lifts)
open SignatureSimplicialFibrantReduction (nativeRealization)
open MovingCutDiagram

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

private abbrev W := SignatureSimplicialBarWeight.weight (apexDomains M X)

/-- The actual identity-tail simplices form a shape subobject. -/
def identityShapes : Subobject (W M X).shapes where
  holds q := ∃ s : Nerve.Simplex (cuts M X) _, s.comp (identityTail M X) = q
  restrict a q h := by
    obtain ⟨s, same⟩ := h
    exact ⟨Nerve.restrict s a, congrArg (fun t => Nerve.restrict t a) same⟩

private def toWeight : Transformation (cutBar M X) (restrictTo (W M X) (identityShapes M X)) where
  component Y := ⟨fun x => ⟨((includeIdentity M X).component Y).apply x, ⟨x.1, rfl⟩⟩,
    fun a x => Subtype.ext (((includeIdentity M X).component Y).natural a x)⟩
  natural f := Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun t => t.apply x) ((includeIdentity M X).natural f))

private theorem toWeight_mono (Y : C.Obj) (n : Nat) :
    Function.Injective (((toWeight M X).component Y).apply (n := n)) := by
  rintro ⟨a, tail⟩ ⟨b, other⟩ s
  have chain : a = b := congrArg (fun q => q.val.1.comp (forget M X)) s
  subst b
  have same : (⟨a.comp (identityTail M X), tail⟩ : SignatureSimplicialRepresentableBar.Simplex (apexDomains M X) Y n) =
      ⟨a.comp (identityTail M X), other⟩ := congrArg Subtype.val s
  injection same with base reads
  exact Sigma.ext rfl (heq_of_eq reads)

private theorem toWeight_onto (Y : C.Obj) (n : Nat) :
    Function.Surjective (((toWeight M X).component Y).apply (n := n)) := by
  rintro ⟨⟨chain, arrow⟩, ⟨named, same⟩⟩
  change named.comp (identityTail M X) = chain at same
  subst chain
  exact ⟨⟨named, arrow⟩, rfl⟩

private def toWeightInverse (Y : C.Obj) : Inverse (E := Simplicial.category) ((toWeight M X).component Y) := by
  let f := (toWeight M X).component Y
  let name {n : Nat} (x : ((restrictTo (W M X) (identityShapes M X)).obj Y).grade n) :=
    Classical.choose (toWeight_onto M X Y n x)
  have reads {n : Nat} (x : ((restrictTo (W M X) (identityShapes M X)).obj Y).grade n) :
      f.apply (name x) = x := Classical.choose_spec (toWeight_onto M X Y n x)
  refine ⟨⟨name, fun a x => toWeight_mono M X Y _ ?_⟩,
    Simplicial.Map.ext fun x => toWeight_mono M X Y _ (reads (f.apply x)), Simplicial.Map.ext fun x => reads x⟩
  exact (reads _).trans ((f.natural a (name x)).trans (congrArg (((restrictTo (W M X) (identityShapes M X)).obj Y).restrict a) (reads x))).symm

/-- The actual moving identity-tail inclusion is a shape inclusion
    with its represented arrows unchanged, so graph restriction has Kan
    lifts with the entire given identity-tail diagram fixed. -/
def preIdentityKan (H : Diagram.{u,u} C)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y))) :
    SignatureSimplicialHorn.Kan (pre (G := H) (includeIdentity M X)) := by
  let r := pre (G := H) (intoSubobject (W M X) (identityShapes M X))
  let chart := pre (G := H) (toWeight M X)
  let inv : Inverse (E := Simplicial.category) chart := preInverse (toWeight M X) (toWeightInverse M X)
  have compares : r.thenMap chart = pre (G := H) (includeIdentity M X) :=
    pre_comp (G := H) (toWeight M X) (intoSubobject (W M X) (identityShapes M X))
  have along : r = (pre (G := H) (includeIdentity M X)).thenMap inv.inv :=
    (congrArg r.thenMap inv.forward_inv).symm.trans (congrArg (fun a => a.thenMap inv.inv) compares)
  exact fun horn => Lifts.acrossIso (SignatureSimplicialWeightRestriction.preKan (W M X) (identityShapes M X) H kan horn)
    (Simplicial.Map.identity _) (Simplicial.Map.identity _) inv.inv chart rfl inv.inv_forward along compares.symm

/-- For local coefficients the exact identity-tail restriction is
    a trivial fibration, so the whole forward chart can be prescribed. -/
def preIdentityTrivial (H : Diagram.{u,u} C)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f → Inverse (nativeRealization.functor.map (H.map f))) :
    SignatureSimplicialTrivialExtension.Trivial (pre (G := H) (includeIdentity M X)) :=
  fun {_ _} i inc => SignatureSimplicialFibrationRecognition.trivialOfInverted _
    (preIdentityKan M X H kan) (MovingCutLocality.includeIdentityInverse M X H kan locality) i inc

end
end SyntacticCwF.Hammock.MovingCutRestriction
