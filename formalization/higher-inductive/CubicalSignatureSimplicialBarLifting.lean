import CubicalSignatureSimplicialBarWeight
import CubicalSignatureSimplicialWeightLifting

namespace NatCubical.Glue.Sections.SignatureSimplicialBarLifting

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram tensor mapping post reparametrize)
open SignatureSimplicialRepresentableBar (diagram)
open SignatureSimplicialBarWeight (weight)
open SignatureSimplicialBoundaryProduct (Subobject box)
open SignatureSimplicialFiltrationLifting (Lifts)
open SignatureSimplicialTrivialExtension (Trivial)

universe u
noncomputable section

variable {D C : SortCategory.{u,u}} (P : Functor D C)
  {F G : Diagram.{u,u} C} (map : Transformation F G)
  {K : Simplicial.{u}} (A : Subobject K)
  (cellLifts : ∀ n Y, Lifts (box n A).include_ (map.component Y))
  (top : Transformation (tensor (diagram P) A.domain) F)
  (bottom : Transformation (tensor (diagram P) K) G)

abbrev Agrees := SignatureSimplicialWeightLifting.Agrees (weight P) map A top bottom
abbrev State (n : Nat) := SignatureSimplicialWeightLifting.State (weight P) map A top bottom n

variable (agrees : Agrees P map A top bottom)

/-- The represented bar lifts natural maps using the actual weighted
    skeleta and the original parameter inclusion. -/
def extension : Transformation (tensor (diagram P) K) F :=
  SignatureSimplicialWeightLifting.extension (weight P) map A (fun {n} x => cellLifts n (SignatureSimplicialWeightSkeleta.lastSource (weight P) x)) top bottom agrees

theorem extension_top : compose (reparametrize (diagram P) A.include_) (extension P map A cellLifts top bottom agrees) = top :=
  SignatureSimplicialWeightLifting.extension_top (weight P) map A (fun {n} x => cellLifts n (SignatureSimplicialWeightSkeleta.lastSource (weight P) x)) top bottom agrees

theorem extension_bottom : compose (extension P map A cellLifts top bottom agrees) map = bottom :=
  SignatureSimplicialWeightLifting.extension_bottom (weight P) map A (fun {n} x => cellLifts n (SignatureSimplicialWeightSkeleta.lastSource (weight P) x)) top bottom agrees

/-- Mapping out of the bar preserves actual pointwise trivial
    fibrations. -/
def postTrivial (trivial : ∀ Y, Trivial (map.component Y)) : Trivial (post (F := diagram P) map) :=
  SignatureSimplicialWeightLifting.postTrivial (weight P) map trivial

def postKan (kan : ∀ Y, SignatureSimplicialHorn.Kan (map.component Y)) :
    SignatureSimplicialHorn.Kan (post (F := diagram P) map) :=
  SignatureSimplicialWeightLifting.postKan (weight P) map kan

def mappingKan (H : Diagram.{u,u} C) (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y))) :
    SignatureSimplicialHorn.Kan (Simplicial.point (mapping (diagram P) H)) :=
  SignatureSimplicialWeightLifting.mappingKan (weight P) H kan

end
end NatCubical.Glue.Sections.SignatureSimplicialBarLifting
