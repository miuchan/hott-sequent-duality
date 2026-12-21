import CubicalSignatureSimplicialDiagramMapping
import CubicalSignatureSimplicialFunctorialHornCompletion
import CubicalSignatureSimplicialNamedHomotopyFibre

namespace NatCubical.Glue.Sections.SignatureSimplicialDiagramCompletion

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open GuardedCarrierReflection.LocalizedEquivalence (compose postcomp)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialFunctorialHornCompletion (completeStrict completeStrict_reads strictCompletion)
open SignatureSimplicialKanHomotopyCategory renaming unit → completionUnit
open SignatureSimplicialNamedHomotopyFibre (targetInverse)

universe u
noncomputable section

private def forgetKan : Functor SignatureSimplicialKanHomotopyCategory.simplicial.{u} Simplicial.category.{u} :=
  ⟨Subtype.val, fun f => f, fun _ => rfl, fun _ _ => rfl⟩

variable {C : SortCategory.{u,u}} (F : Diagram.{u,u} C)

/-- Complete a strict diagram objectwise using the chosen functorial
    horn completion, with its original strict target changes. -/
def completed : Diagram.{u,u} C := F.comp (strictCompletion.comp forgetKan)

def kan (Y : C.Obj) : SignatureSimplicialHorn.Kan (Simplicial.point ((completed F).obj Y)) :=
  Classical.choice (SignatureSimplicialKanHomotopyCategory.complete (F.obj Y)).property

def unit : Transformation F (completed F) :=
  ⟨fun _ => completionUnit _, fun f => (completeStrict_reads (F.map f)).symm⟩

variable {F} {G : Diagram.{u,u} C}

def map (t : Transformation F G) : Transformation (completed F) (completed G) :=
  postcomp t (strictCompletion.comp forgetKan)

theorem natural (t : Transformation F G) : compose (unit F) (map t) = compose t (unit G) :=
  transformation_ext fun Y => completeStrict_reads (t.component Y)

private abbrev R := nativeRealization.functor
private abbrev K := SignatureSimplicialKanHomotopyCategory.category

/-- The actual induced map between functorial completions inherits
    any realized inverse of the original simplicial map. -/
def completeInverse {A B : Simplicial.{u}} (f : Simplicial.Map A B) (inv : Inverse (R.map f)) :
    Inverse (R.map (completeStrict f)) := by
  have square : K.thenDo (R.map f) (R.map (completionUnit B)) =
      K.thenDo (R.map (completionUnit A)) (R.map (completeStrict f)) :=
    (R.map_comp _ _).symm.trans ((congrArg R.map (completeStrict_reads f).symm).trans (R.map_comp _ _))
  exact InvertibleSquare.bottom square targetInverse targetInverse inv

end
end NatCubical.Glue.Sections.SignatureSimplicialDiagramCompletion
