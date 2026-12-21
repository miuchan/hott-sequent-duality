import CubicalSignatureNativeFixedTransportRoofEquivalence
import CubicalSignatureNativeFixedCodeLineRealization
import CubicalSignatureRoofPostLocalization

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineTransportComponent

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove Line)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeEndpointSpanReedyReplacement (joint)
open SignatureNativeReedyEndpointSpans (transport transportRoofs)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Inverse Transformation)
open RoofNerves
open GuardedCarrierReflection.Localization (inverts)
open SignatureCocycleNerveInitiality (Contraction constant)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (move : Arrow (ends false) (ends true))
  (inverse : Inverse (E := SignatureNativeUniverseRoofs.category A) move)

private abbrev Native := SignatureNativeUniverseRoofs.category A

/-- The literal fixed graph of the prescribed transport has its actual
lower display as apex and the two original endpoint maps. -/
def graphSpan : EndpointSpan ends where
  apex := ends false
  leg
    | false => (Native (A := A)).id (ends false)
    | true => move
  cover
    | false => Marked.identity (ends false)
    | true => Marked.ofInverse inverse

def GraphCompatible (span : EndpointSpan ends) : Prop :=
  (span.leg false).thenFamily move = span.leg true

theorem compatible_of_map {S T : EndpointSpan ends} (f : SpanMove ends S T)
    (check : GraphCompatible move T) : GraphCompatible move S := by
  change ((S.leg false).thenFamily move) = S.leg true
  rw [← f.commutes false, ← f.commutes true]
  exact ((Native (A := A)).assoc f.value (T.leg false) move).trans (congrArg f.value.thenFamily check)

variable (kan : Kan Cofibrations.original (joint (graphSpan move inverse)).value)

def graph : ReedySpan ends := ⟨graphSpan move inverse, kan⟩

private abbrev D := category ends
private abbrev marks {X Y : ReedySpan ends} (f : SpanMove ends X.span Y.span) : Prop :=
  SignatureNativeReedyEndpointSpans.marks ends (X := X) (Y := Y) f
private abbrev covers := SignatureNativeReedyEndpointSpans.hypercovers ends

variable {S : ReedySpan ends}

/-- Any graph-compatible span collapses to the literal graph. Its map
is the actual marked lower endpoint projection. -/
def collapse (agrees : GraphCompatible move S.span) : (D (ends := ends)).Hom S (graph move inverse kan) where
  value := S.span.leg false
  commutes
    | false => (Native (A := A)).then_id _
    | true => agrees

theorem collapse_marked (agrees : GraphCompatible move S.span) : marks (collapse move inverse kan agrees) :=
  S.span.cover false

theorem collapse_unique (any : (D (ends := ends)).Hom S (graph move inverse kan))
    (other : (D (ends := ends)).Hom S (graph move inverse kan)) : any = other :=
  SpanMove.ext ends
    (((Native (A := A)).then_id any.value).symm.trans
      ((any.commutes false).trans ((other.commutes false).symm.trans ((Native (A := A)).then_id other.value))))

private abbrev roofs (source target : ReedySpan ends) := Cocycle.category (D := D (ends := ends)) marks source target

variable (source : ReedySpan ends) (agrees : GraphCompatible move source.span)

private def center : (roofs source (graph move inverse kan)).Obj :=
  ⟨source, (D (ends := ends)).id source, collapse move inverse kan agrees, (covers (ends := ends)).identities source⟩

private def toCenter :
    Transformation (Nerve.identity (roofs source (graph move inverse kan)))
      (constant _ _ (center move inverse kan source agrees)) where
  component roof := ⟨roof.left, (D (ends := ends)).then_id roof.left,
    collapse_unique move inverse kan ((D (ends := ends)).thenDo roof.left (collapse move inverse kan agrees)) roof.right⟩
  natural t := Cocycle.Refinement.ext (D := D (ends := ends)) marks
    (t.left.trans ((D (ends := ends)).then_id _).symm)

/-- On an exact fixed-transport component, every roof to the graph has
the canonical terminal refinement with its original marked left leg. -/
def graphContraction : Contraction (roofs source (graph move inverse kan)) :=
  ⟨center move inverse kan source agrees, .step (Nerve.transformationHomotopy (toCenter move inverse kan source agrees))⟩

private abbrev realized := nativeRealization.{u+1}

/-- Changing the target from the literal graph to any model in its
component uses its actual marked collapse and the verified chosen
roof pullbacks, in every degree. -/
def realizedSpan (target : ReedySpan ends) (targetAgrees : GraphCompatible move target.span) :
    Inverse (realized.roofPoint (roofs source target)) := by
  let compare := collapse move inverse kan targetAgrees
  let cover := collapse_marked move inverse kan targetAgrees
  let invert := inverts (D := D (ends := ends)) marks compare cover
  let changed := SignatureRoofPostLocalization.ofInverse (C := D (ends := ends)) marks source covers compare invert
  exact realized.retractPoint (realized.nervePoint (graphContraction move inverse kan source agrees))
    (SignatureMarkedRoofTargetChange.post (C := D (ends := ends)) marks source compare) changed.back changed.before

omit source agrees in
/-- The actual original fixed signed lines in this transport component
have contractible realized outgoing marked roofs. The graph assumption
is on the original endpoint transport, not a replacement line. -/
def realizedLine (X Y : Line ends)
    (first : GraphCompatible move ((transport ends).obj X).span)
    (next : GraphCompatible move ((transport ends).obj Y).span) :=
  realized.pointAlong (transportRoofs ends X Y) (SignatureNativeFixedTransportRoofEquivalence.roofInverse ends X Y)
    (realizedSpan move inverse kan ((transport ends).obj X) first ((transport ends).obj Y) next)

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineTransportComponent
