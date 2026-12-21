import CubicalSignatureSimplicialHorn
import CubicalSignatureSimplicialBoundaryProductLifting

namespace NatCubical.Glue.Sections.SignatureSimplicialHornProductReduction

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Lifts)
open SignatureSimplicialHorn (Shape simplex subobject inclusion)
open SignatureSimplicialBoundaryProduct (Subobject box)
open SignatureSimplicialBoundaryProductLifting (TestBasis boundaryProductFromBasis)
open SignatureSimplicialReedyComparison (TestClass Against OrdinaryRules)

universe u v w

noncomputable section

/-- The tests are the actual maps with liftings against every ordinary
    horn. Their structure is used only through genuine chosen fillers. -/
abbrev KanTests : TestClass.{u} := fun test => Nonempty (SignatureSimplicialHorn.Kan test)

def hornBasis : TestBasis KanTests.{u} where
  label := ULift.{u} Shape
  simplex label := simplex label.down
  subobject label := subobject label.down
  detects _ fill := ⟨fun horn => fill ⟨horn⟩⟩

def inclusionLifts (horn : Shape) : Against KanTests (inclusion.{u} horn) := fun {_ _} _ mark =>
  (Classical.choice mark) horn

/-- Only the standard boundary by standard horn boxes need to be
    checked. The statement includes all degrees and all chosen Kan tests. -/
abbrev BasicProducts := ∀ (n : Nat) (horn : Shape) {E T : Simplicial.{u}} (test : Simplicial.Map E T),
  SignatureSimplicialHorn.Kan test → Lifts (box n (subobject horn)).include_ test

def boundaryProduct (basic : BasicProducts.{u}) {X : Simplicial.{u}} (n : Nat) (C : Subobject X)
    (lifts : Against KanTests C.include_) : Against KanTests (box n C).include_ :=
  boundaryProductFromBasis hornBasis (fun n label {_ _} test marked => basic n label.down test (Classical.choice marked)) n C lifts

def basicFromBoundaryProduct
    (product : ∀ {X : Simplicial.{u}} (n : Nat) (C : Subobject X), Against KanTests C.include_ → Against KanTests (box n C).include_) :
    BasicProducts.{u} := fun n horn {_ _} test kan => product n (subobject horn) (inclusionLifts horn) test ⟨kan⟩

variable {D : SortCategory.{v,w}} (evaluation : Functor Simplicial.category.{u} D)

/-- Assemble the ordinary rules using the reduced standard horn tests
    for the only pushout-product hypothesis. -/
def ordinaryRules (fromLifts : ∀ {A B : Simplicial.{u}} (f : Simplicial.Map A B),
      Against KanTests f → Inverse (evaluation.map f))
    (fromInverse : ∀ {A B : Simplicial.{u}} (f : Simplicial.Map A B),
      (∀ n, Function.Injective (f.apply (n := n))) → Inverse (evaluation.map f) → Against KanTests f)
    (basic : BasicProducts.{u}) : OrdinaryRules evaluation where
  tests := KanTests
  inverseFromLifts := fromLifts
  liftsFromInverseMono := fromInverse
  boundaryProduct := boundaryProduct basic

end
end NatCubical.Glue.Sections.SignatureSimplicialHornProductReduction
