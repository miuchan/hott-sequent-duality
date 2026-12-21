import CubicalSignatureNativeSignedSpanGlueNaturality
import CubicalSignatureNativeSignedSpanGlueMarkedNaturality
import CubicalSignatureNativeNonSingletonEndpointUniformExample

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueNaturalityExample

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked category hypercovers)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeNonSingletonEndpointUniformExample (labels labelContraction different_labels)
open SignatureNativeSignedSpanGlueNaturality (SectionedSpan Move realize mapLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)

noncomputable section

variable (A : Context.{0})

abbrev ends : Bool → Model A := fun _ => unitFamily A

private def unitPoint : Map A (unitFamily A).family.total := ⟨fun point => ⟨point, PUnit.unit⟩, fun _ _ => rfl⟩

private theorem unitPoint_retract (point : (unitFamily A).family.total.At d) :
    (unitPoint A).apply point.1 = point := by
  obtain ⟨parameter, fibre⟩ := point
  cases fibre
  rfl

def collapse : Arrow (labels A) (unitFamily A) :=
  ⟨(labels A).family.projection.thenMap (unitPoint A), fun _ => rfl⟩

theorem collapse_marked : Marked (collapse A) :=
  ⟨UniformFillers.retract (larger := (labels A).family.projection) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := (unitFamily A).family.projection
    backBase := unitPoint A
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel _ := rfl
    baseCancel := unitPoint_retract A } ((labelContraction A).toUniformFillers (labels A).kan)⟩

private def sectionArrow : Arrow (unitFamily A) (labels A) :=
  ⟨(unitFamily A).family.projection.thenMap (labelContraction A).centre, fun _ => rfl⟩

private theorem split : (sectionArrow A).thenFamily (collapse A) = (category A).id (unitFamily A) :=
  FamilyMap.equal_of_value_eq (unitPoint_retract A)

def source : SectionedSpan (ends A) where
  span := ⟨labels A, fun _ => collapse A, fun _ => collapse_marked A⟩
  sections _ := sectionArrow A
  split _ := split A

def target : SectionedSpan (ends A) where
  span := ⟨unitFamily A, fun _ => (category A).id (unitFamily A), fun _ => (hypercovers A).identities _⟩
  sections _ := (category A).id (unitFamily A)
  split _ := (category A).id_then _

/-- The full Boolean vertex-table span strictly refines the singleton
    span, retaining their chosen signed sections. -/
def refinement : Move (ends A) (source A) (target A) :=
  ⟨⟨collapse A, fun _ => (category A).then_id _⟩, fun _ => split A⟩

theorem not_invertible (point : A.At 0) : ¬ Nonempty (Inverse (E := category A) (collapse A)) := by
  rintro ⟨inverse⟩
  let zero : (labels A).family.total.At 0 := ⟨point, fun _ => false⟩
  let one : (labels A).family.total.At 0 := ⟨point, fun _ => true⟩
  have zeroRead := congrArg (fun arrow : Arrow (labels A) (labels A) => arrow.value.apply zero) inverse.forward_inv
  have oneRead := congrArg (fun arrow : Arrow (labels A) (labels A) => arrow.value.apply one) inverse.forward_inv
  exact different_labels point (zeroRead.symm.trans oneRead)

/-- The induced strict signed line map applies to this genuinely
    noninvertible marked span refinement. -/
def realizedRefinement : SignatureNativeFixedCodeLineTransport.Move (ends A) (realize (source A)) (realize (target A)) :=
  mapLine (refinement A)

theorem realizedRefinement_marked : Marked (realizedRefinement A).whole :=
  SignatureNativeSignedSpanGlueMarkedNaturality.map_marked (refinement A) (collapse_marked A)

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueNaturalityExample
