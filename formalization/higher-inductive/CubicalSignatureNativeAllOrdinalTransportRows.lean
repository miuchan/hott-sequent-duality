import CubicalSignatureNativeOrdinalTransportComma
import CubicalSignatureNativeMarkedTransportRowReduction

namespace NatCubical.Glue.Sections.SignatureNativeAllOrdinalTransportRows

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeMarkedTransportRowReduction (onRows spanProjection)
open SignatureMarkedRowFibreReduction (fibre onStrictFibre)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse Transformation)
open GuardedCarrierReflection RoofNerves
open SignatureCocycleNerveInitiality (Contraction)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u

noncomputable section

private def identityComma {D : SortCategory.{u,u}} (x : D.Obj) :
    Contraction (MarkedComma.category (Nerve.identity D) x) :=
  ⟨⟨x, D.id x⟩, .reverse (.step (Nerve.transformationHomotopy {
    component y := ⟨y.route, D.id_then _⟩
    natural f := Subtype.ext ((D.id_then _).trans f.property.symm) }))⟩

private def inverseOfCommaPoints {A D : SortCategory.{u,u}} (F : Functor A D)
    (points : ∀ x, Inverse (nativeRealization.roofPoint (MarkedComma.category F x))) :
    Inverse (nativeRealization.nerveFunctor.map F) := by
  let change : Transformation F (F.comp (Nerve.identity D)) :=
    ⟨fun x => D.id (F.obj x), fun _ => (D.then_id _).trans (D.id_then _).symm⟩
  let C := SignatureSimplicialKanHomotopyCategory.category
  apply SignatureRelativeQuillenRealization.realizedInverse F (Nerve.identity D) F change nativeRealization
  intro x
  let row := MarkedComma.replace F x F change
  exact InvertibleSquare.top ((nativeRealization.pointNaturality row).trans (C.then_id _).symm)
    (points x) (nativeRealization.nervePoint (identityComma x))
    ⟨C.id _, C.id_then _, C.id_then _⟩

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  {n : Nat}

private abbrev transportOf (old : Nerve.Simplex P.models n) :=
  onStrictFibre (spanProjection ends (Nerve.ordinal n)) (onRows ends (Nerve.ordinal n)) old

private def atObject {old : Nerve.Simplex P.models n}
    (X : (fibre (spanProjection ends (Nerve.ordinal n)) old).Obj) :
    Inverse (nativeRealization.roofPoint (MarkedComma.category (transportOf ends old) X)) := by
  rcases X with ⟨diagram, held⟩
  cases held
  exact SignatureNativeOrdinalTransportComma.realizedComma diagram

/-- The native transport is inverted on the whole strict fibre of
every original earlier ordinal diagram. Its horizontal earlier maps
can be arbitrary. No endpoint filling assumption is used here. -/
def realizedStrictFibre (old : Nerve.Simplex P.models n) :
    Inverse (nativeRealization.nerveFunctor.map (transportOf ends old)) :=
  inverseOfCommaPoints (transportOf ends old) (atObject ends)

/-- Relative endpoint fillers on marked vertical arrows suffice
for inversion on every complete earlier-marked classification row.
The arbitrary horizontal arrows need no corresponding fillers. -/
def realizedRow (fills : RelativeEndpointFills ends) (n : Nat) :
    Inverse (nativeRealization.nerveFunctor.map (onRows ends (Nerve.ordinal n))) :=
  SignatureNativeMarkedTransportRowReduction.realizedRow ends (Nerve.ordinal n) fills (realizedStrictFibre ends)

end
end NatCubical.Glue.Sections.SignatureNativeAllOrdinalTransportRows
