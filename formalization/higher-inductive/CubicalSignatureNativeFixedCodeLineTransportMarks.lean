import CubicalSignatureNativeFixedCodeLineHypercovers
import CubicalSignatureNativeEndpointSpanHypercovers
import CubicalSignatureNativeOrdinaryPathUniformity
import CubicalSignatureGraphRoofPostcomparison

namespace NatCubical.Glue.Sections.SignatureNativeFixedCodeLineTransportMarks

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Arrow Marked Model)
open SignatureNativeFixedCodeLineTransport (Line Move category spans spansOf transportSpan transportMove)
open SignatureNativeLinePathSpans (model trajectory map_trajectory nameMap_trajectory)
open SignatureNativeOrdinaryPathUniformity (pathUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (applyPaths)
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u

noncomputable section

section WholeLifts

variable {B K : Context.{u}} (line : NaturalTypeLine B K) {source target : Model K} (arrow : Arrow source target)

private abbrev readSource := trajectory line source
private abbrev readTarget := trajectory line target
private abbrev move := SignatureNativeLinePathSpans.map line arrow
private abbrev lifted := (applyPaths arrow.value).pullback (readTarget line (target := target))

private def pack : Map (model line source).family.total (lifted line arrow) where
  apply point := ⟨((move line arrow).value.apply point, (readSource line (source := source)).apply point),
    (map_trajectory line arrow point).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((move line arrow).value.natural point sub)
    ((readSource line (source := source)).natural point sub))

private abbrev payload := (applyPaths arrow.value).pullbackForget (readTarget line (target := target))

private abbrev parameter := ((applyPaths arrow.value).pullbackProjection (readTarget line (target := target))).thenMap
    (model line target).family.projection

private theorem payload_over {d : Nat} (point : (lifted line arrow).At d) :
    ((payload line arrow).apply point).1 = line.line ((parameter line arrow).apply point) :=
  (arrow.over point.val.2).symm.trans (congrArg target.family.projection.apply point.property)

private def unpack : Map (lifted line arrow) (model line source).family.total :=
  (SignatureNativeLinePathSpans.nameMap line source
    (parameter line arrow) (payload line arrow) (payload_over line arrow)).value

private theorem unpack_reads {d : Nat} (point : (lifted line arrow).At d) :
    (readSource line (source := source)).apply ((unpack line arrow).apply point) = point.val.2 :=
  nameMap_trajectory line source (parameter line arrow) (payload line arrow) (payload_over line arrow) point

/-- Postcomposition on the actual small family of lifts of a named
    natural base line preserves every original uniform marking. -/
def mapUniform (cover : UniformFillers (over := arrow.value) Cofibrations.original) :
    UniformFillers (over := (move line arrow).value) Cofibrations.original :=
  UniformFillers.retract (larger := (applyPaths arrow.value).pullbackProjection (readTarget line (target := target))) {
    intoDomain := pack line arrow
    backDomain := unpack line arrow
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := by
      intro d point
      apply SignatureNativeLinePathSpans.ext line target (first := (move line arrow).value.apply ((unpack line arrow).apply point))
        (next := point.val.1) rfl
      exact (map_trajectory line arrow ((unpack line arrow).apply point)).trans
        ((congrArg arrow.value.apply (unpack_reads line arrow point)).trans point.property)
    domainCancel := fun point => SignatureNativeLinePathSpans.ext line source
      (first := (unpack line arrow).apply ((pack line arrow).apply point)) (next := point) rfl (unpack_reads line arrow _)
    baseCancel := fun _ => rfl } ((pathUniform arrow.value cover).pullback (readTarget line (target := target)))

end WholeLifts

/-- The signed transport functor preserves the stated marks on its
    actual apex arrows. It uses the given whole-line filling operation. -/
theorem transportMove_marked {A : Context.{u}} {ends : Bool → Model A} {X Y : Line ends}
    (f : Move ends X Y) (cover : Marked f.whole) : Marked (transportMove ends f).value :=
  ⟨mapUniform (SignatureNativeCodeLineTransportSpans.clock A) f.whole (Classical.choice cover)⟩

section Relative

variable {A : Context.{u}} (ends : Bool → Model A)

private abbrev lineMarks := @SignatureNativeFixedCodeLineHypercovers.marks A ends
private abbrev spanMarks := @SignatureNativeEndpointSpanHypercovers.marks A ends

open GuardedCarrierReflection.Localization (descend includeMaps inverts)

/-- Transport descends through the original signed marks to the actual
    localization of two-legged spans. -/
def localized : Functor (GuardedCarrierReflection.Localization.category (D := category ends) (lineMarks ends))
    (GuardedCarrierReflection.Localization.category (D := spans ends) (spanMarks ends)) :=
  descend (lineMarks ends) ((spansOf ends).comp (includeMaps (D := spans ends) (spanMarks ends)))
    (fun f marked => inverts (D := spans ends) (spanMarks ends) ((spansOf ends).map f) (transportMove_marked f marked))

/-- Transport of an entire actual signed roof retains both triangles,
    and therefore acts on its nerve in every simplicial degree. -/
def roofs (X Y : Line ends) :
    Functor (Cocycle.category (D := category ends) (lineMarks ends) X Y)
      (Cocycle.category (D := spans ends) (spanMarks ends) (transportSpan ends X) (transportSpan ends Y)) :=
  SignatureGraphRoofPostcomparison.render (spansOf ends) (lineMarks ends) (spanMarks ends)
    (fun f marked => transportMove_marked f marked) X Y

end Relative

end
end NatCubical.Glue.Sections.SignatureNativeFixedCodeLineTransportMarks
