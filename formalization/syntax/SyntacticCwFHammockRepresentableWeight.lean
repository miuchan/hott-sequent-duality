import SyntacticCwFHammockGeneratorIndex
import CubicalSignatureSimplicialRepresentableWeight
import CubicalSignatureSimplicialWeightVertex
import SyntacticCwFHammockDerivedRoofEntrance

namespace SyntacticCwF.Hammock.RepresentableWeight

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (transformation_ext)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureSimplicialRepresentableWeight (Weight space)
open RepresentableDegrees (read write read_write write_read read_post read_restrict write_restrict)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

private abbrev shapes := GeneratorIndex.shapes M X

/-- Keep the actual generator and its ordinal operator, including
    the equality of the restricted indexing simplices. -/
def asGenerator : Functor (SignatureSimplicialLastVertex.category (shapes M X)) (GeneratorIndex.category M X) where
  obj x := ⟨x.rank, x.value⟩
  map a := GeneratorIndex.arrow M X (SignatureSimplicialLastVertex.shape (shapes M X) a)
    (SignatureSimplicialLastVertex.shape_reads (shapes M X) a)
  map_id _ := GeneratorIndex.arrow_ext M X rfl
  map_comp _ _ := GeneratorIndex.arrow_ext M X rfl

/-- The complete reduced hammock diagram has a weight of original
    represented objects with invertible degeneracy changes. -/
def weight : Weight C where
  shapes := shapes M X
  sources := (asGenerator M X).comp (GeneratorIndex.domains M X)
  degeneracy a onto := GeneratorIndex.degeneracyInverse M X ((asGenerator M X).map a) onto

/-- The actual single hammock is strictly the weighted diagram at its
    original receiving object. -/
def chart (Y : C.Obj) : Simplicial.Map (mappingSpace M X Y) (space (weight M X) Y) :=
  ⟨read M X, read_restrict M X⟩

def chartInverse (Y : C.Obj) : Inverse (E := Simplicial.category) (chart M X Y) := by
  let back : Simplicial.Map (space (weight M X) Y) (mappingSpace M X Y) :=
    ⟨write M X, fun a x => by
      obtain ⟨g, f⟩ := x
      exact (write_restrict M X a g f).symm⟩
  exact ⟨back, Simplicial.Map.ext (write_read M X), Simplicial.Map.ext (read_write M X)⟩

/-- The chart acts by the original right-hand arrow in every target
    change. -/
def comparison : Transformation (DerivedRoofEntrance.hammockDiagram M X)
    (SignatureSimplicialRepresentableWeight.diagram (weight M X)) where
  component := chart M X
  natural f := Simplicial.Map.ext (fun w => read_post M X w f)

/-- The empty prefix has its starting object as the represented domain. -/
def emptyGenerator (n : Nat) : RepresentableDegrees.Generator M X n :=
  ⟨Column.constant M n X, ⟨⟨.nil _, Word.nil_reduced _⟩, fun impossible => by cases impossible⟩⟩

private theorem readForward {Y : C.Obj} {n : Nat} (f : C.Hom X Y) :
    read M X ((forward M f).apply (n := n) PUnit.unit) = ⟨emptyGenerator M X n, f⟩ := by
  have same : RepresentableDegrees.nameLast M (A := Column.constant M n X) f = Column.constantHom M n f :=
    Column.hom_ext fun _ => C.id_then f
  have names : write M X ⟨emptyGenerator M X n, f⟩ = (forward M f).apply (n := n) PUnit.unit :=
    congrArg (fun g => Word.reduce (.cons .forward g (.nil _))) same
  exact (congrArg (read M X) names).symm.trans (read_write M X _)

/-- The actual unreplaced forward graph of the strict representable. -/
def forwardGraph : Transformation (homDiagram X) (DerivedRoofEntrance.hammockDiagram M X) where
  component _ := ⟨fun f => (forward M f).apply PUnit.unit, fun a f => (forward M f).natural a PUnit.unit⟩
  natural f := Simplicial.Map.ext fun g => (forward_comp M g f).symm

/-- The original forward graph is precisely the represented cell of
    the empty zero-dimensional prefix. -/
theorem graphReads : compose (forwardGraph M X) (comparison M X) =
    SignatureSimplicialWeightVertex.summand (weight M X) (emptyGenerator M X 0) := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n f
  let a := SignatureSimplicialWeightVertex.zeroOrdinal n
  have reads : (chart M X Y).apply ((forward M f).apply (n := 0) PUnit.unit) =
      ⟨emptyGenerator M X 0, f⟩ := readForward M X f
  change (chart M X Y).apply ((forward M f).apply (n := n) PUnit.unit) =
    (space (weight M X) Y).restrict a ⟨emptyGenerator M X 0, f⟩
  exact (congrArg (chart M X Y).apply ((forward M f).natural a PUnit.unit)).trans
    (((chart M X Y).natural a ((forward M f).apply (n := 0) PUnit.unit)).trans
      (congrArg ((space (weight M X) Y).restrict a) reads))

end
end SyntacticCwF.Hammock.RepresentableWeight
