import CubicalSignatureNativeRigidProfileRows
import CubicalSignatureNativeLocalSystemMonodromy
import CubicalSignatureNativeSetProfileRows
import CubicalSignatureNativeHammockComponentComparison

namespace NatCubical.Glue.Sections.SignatureNativeRigidLocalSystemComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape external)
open SignatureNativePrefixCodeLineModels (Model)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeRigidProfileModels (RigidEndpoints evaluated)
open SignatureNativeRigidProfileRows (LowerFills originalHammockInverse)
open SignatureNativeVerticalEndpointRigidity (ofWeakenSurjective)
open SignatureNativeCodeLineTableMatching (matchingIso)
open SignatureNativeFixedCodeLineRealization (realize)
open SignatureNativeCodeLineFixedFibre (install fixedEnds)
open SignatureNativeLocalSystemMonodromy (base cover rigid noConstantChart)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open SignatureSimplicialFibrantReduction (nativeRealization)
open BrownDenominators (UniformFillers)
open SyntacticCwF.Hammock

universe u

noncomputable section

section General

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (E : RigidEndpoints S)
  (fills : LowerFills E)

private abbrev ends := evaluated E

/-- The original full reduced hammock comparison in the notation
of the general native transport map. -/
def nativeHammockInverse (X Y : Model (ends E)) :
    Inverse (nativeRealization.functor.map (SignatureNativeHammockComponentComparison.map (ends E) X Y)) :=
  originalHammockInverse E fills X Y

include fills in
/-- The original moving transport with rigid endpoints has its
realized inverse on all mapping spaces and its existing native
essential surjectivity on components. -/
theorem nativeComparison :
    (∀ X Y : Model (ends E), Nonempty
      (Inverse (nativeRealization.functor.map (SignatureNativeHammockComponentComparison.map (ends E) X Y)))) ∧
    (∀ X : JointSpan (ends E), ∃ Y : Model (ends E),
      ∃ f : (Components.category (SignatureNativeMarkedTransportRowLifts.spanMarks (ends E))).Hom
        X ((SignatureNativeHammockComponentComparison.componentMap (ends E)).obj Y), Nonempty (Inverse f)) :=
  ⟨fun X Y => ⟨nativeHammockInverse E fills X Y⟩,
    SignatureNativeHammockComponentComparison.essentiallySurjective (ends E)⟩

/-- Previous literal set displays are a special case of rigidity
with the very same earlier actions and chosen operations. -/
def ofSets (D : SignatureNativeSetProfileModels.SetEndpoints S) : RigidEndpoints S where
  entries := SignatureNativeSetProfileModels.evaluated D
  rigid X side := ofWeakenSurjective ((SignatureNativeSetTransportProfiles.discrete (S.space X) (D.payload X side)).family)
    (fun _ v => ⟨v, rfl⟩)

theorem ofSets_lowerFills (D : SignatureNativeSetProfileModels.SetEndpoints S) :
    LowerFills (ofSets D) = SignatureNativeSetProfileRows.LowerFills D :=
  rfl

end General

section Example

variable {K : Context.{u}} (P : Prefix K)

private abbrev arity := external P.paths (base.{u})

/-- Both interpreted endpoints are the actual native double cover.
Their arity and nontrivial monodromy are retained above every
model of any original prefix. -/
def monodromy : RigidEndpoints (arity P) where
  entries _ := {
    family _ := cover
    change _ := FamilyMap.identityFamily _
    map_id _ := rfl
    map_comp _ _ := rfl }
  rigid _ _ := rigid

def monodromyLowerFills : LowerFills (monodromy P) := fun f _ =>
  let arrow := (monodromy P).change false f
  let chart := matchingIso arrow (FamilyMap.identityLift (cover.{u}).family.projection)
  UniformFillers.retract (larger := Map.identityMap _) {
    intoDomain := chart.forward
    backDomain := chart.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := chart.forward_backward
    domainCancel := chart.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity _ Cofibrations.original)

/-- The native moving category really contains signed code lines
with these monodromic endpoints over every earlier model. -/
def monodromyLine (X : P.models.Obj) : Model (evaluated (monodromy P)) :=
  let ends := fixedEnds (evaluated (monodromy P)) X
  let D := SignatureNativeUniverseRoofs.category (base.{u})
  let id := D.id cover
  install (evaluated (monodromy P)) X
    (realize ends id ⟨id, D.id_then _, D.id_then _⟩)

theorem monodromy_noConstantChart (X : P.models.Obj) (side : Bool) (D : Type u) :
    ¬ ∃ f : SignatureNativeUniverseRoofs.Arrow
        ((evaluated (monodromy P) side).family X) (SignatureNativeSetTransportProfiles.discrete base D),
      Function.Injective (@f.value.apply 0) :=
  noConstantChart D

end Example

end
end NatCubical.Glue.Sections.SignatureNativeRigidLocalSystemComparison
