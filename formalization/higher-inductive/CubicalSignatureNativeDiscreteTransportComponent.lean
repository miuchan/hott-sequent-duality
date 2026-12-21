import CubicalSignatureNativeCodeLineTransportComponent
import CubicalSignatureNativeCheckedTwoPointsFree

namespace NatCubical.Glue.Sections.SignatureNativeDiscreteTransportComponent

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeCheckedTwoPointsFree (labels label)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove Line transportSpan transportMove)
open SignatureNativeCodeLineTransportComponent (GraphCompatible graphSpan realizedLine)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair endpointProjection joint joint_coordinate endpointPair_ext)
open SignatureNativeFixedCodeLineRealization (realize sectionArrow section_reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {A : Context.{u}}

abbrev ends (A : Context.{u}) : Bool → Model A := fun _ => labels A

def permute (twist bit : Bool) : Bool := if twist then !bit else bit

def permutation (A : Context.{u}) (twist : Bool) : Arrow (labels A) (labels A) :=
  ⟨⟨fun point => ⟨point.1, ⟨permute twist point.2.down⟩⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private theorem twice (twist bit : Bool) : permute twist (permute twist bit) = bit := by
  cases twist <;> cases bit <;> rfl

def permutationInverse (A : Context.{u}) (twist : Bool) :
    Inverse (E := SignatureNativeUniverseRoofs.category A) (permutation A twist) := by
  have both : (permutation A twist).thenFamily (permutation A twist) =
      (SignatureNativeUniverseRoofs.category A).id (labels A) := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    exact Sigma.ext rfl (heq_of_eq (congrArg ULift.up (twice twist point.2.down)))
  exact ⟨permutation A twist, both, both⟩

private abbrev pair := endpointPair (ends A)
private abbrev projection := (endpointProjection (ends := ends A) false).value

variable (twist : Bool)

private abbrev graph := graphSpan (ends := ends A) (permutation A twist) (permutationInverse A twist)
private abbrev drawn := (joint (graph (A := A) twist)).value

private theorem drawn_injective {d : Nat} : Function.Injective (@(drawn (A := A) twist).apply d) :=
  fun _ _ same => congrArg (projection (A := A)).apply same

private theorem compose_over {d : Nat} (box : Box (drawn (A := A) twist) d) :
    (drawn twist).apply ((projection (A := A)).apply box.upper) = box.upper := by
  have lower := congrArg (fun point : (pair (A := A)).family.total.At d => point.2.1) box.capAt
  have upper := congrArg (fun point : (pair (A := A)).family.total.At d => point.2.2) box.capAt
  change box.cap.2 = box.upper.2.1 at lower
  change (ULift.up (permute twist box.cap.2.down)) = box.upper.2.2 at upper
  apply endpointPair_ext (ends := ends A)
  · rfl
  · refine (congrArg (fun arrow => arrow.value.apply ((projection (A := A)).apply box.upper))
        (joint_coordinate (graph (A := A) twist) true)).trans ?_
    exact Sigma.ext rfl (heq_of_eq
      ((congrArg (fun bit : ULift Bool => ULift.up (permute twist bit.down)) lower).symm.trans upper))

/-- The actual graph of either Boolean permutation is Kan, because
the original cap forces both discrete labels of the whole base line. -/
def graphKan : Kan Cofibrations.original (joint (graph (A := A) twist)).value where
  compose box _ := (projection (A := A)).apply box.upper
  atUpper box _ := compose_over twist box
  natural box _ sub := ((projection (A := A)).natural box.upper sub).trans
    (congrArg (projection (A := A)).apply (Box.end_restrict box.parameter sub true))
  full box _ active := by
    apply drawn_injective twist
    have visible := box.sideAt CubeSub.identity active
    rw [cube_lift_identity, (pair (A := A)).family.total.identity] at visible
    exact (compose_over twist box).trans
      (((drawn (A := A) twist).natural (box.side.value CubeSub.identity active) (CubeSub.close true)).symm.trans
        (congrArg (fun line => (pair (A := A)).family.total.restrict line (CubeSub.close true)) visible)).symm

section Components

variable (span : EndpointSpan (ends A))

private abbrev contraction (side : Bool) := (Classical.choice (span.cover side)).contractedFibres

private def bitAt (side : Bool) {d : Nat} (point : span.apex.family.total.At d) : Bool :=
  ((span.leg side).value.apply point).2.down

/-- A discrete endpoint bit is constant on each connected marked
fibre of the other endpoint projection, in every degree. -/
private theorem withCentre (side other : Bool) {d : Nat} (point : span.apex.family.total.At d) :
    bitAt span other point =
      bitAt span other ((contraction span side).centre.apply ((span.leg side).value.apply point)) := by
  let line := (contraction span side).line point
  have closeReads (endSide : Bool) : bitAt span other (span.apex.family.total.restrict line (CubeSub.close endSide)) =
      bitAt span other line :=
    (congrArg (fun cube : (labels A).family.total.At d => cube.2.down) ((span.leg other).value.natural line (CubeSub.close endSide))).symm
  exact ((congrArg (bitAt span other) ((contraction span side).upper point)).symm.trans (closeReads true)).trans
    ((closeReads false).symm.trans (congrArg (bitAt span other) ((contraction span side).lower point)))

private theorem sameBitOfFibre (side other : Bool) {d : Nat} (left right : span.apex.family.total.At d)
    (same : (span.leg side).value.apply left = (span.leg side).value.apply right) :
    bitAt span other left = bitAt span other right :=
  (withCentre span side other left).trans
    ((congrArg (fun base => bitAt span other ((contraction span side).centre.apply base)) same).trans
      (withCentre span side other right).symm)

private def sampled (point : A.At 0) (bit : Bool) : span.apex.family.total.At 0 :=
  (contraction span false).centre.apply ((label A bit).apply point)

private theorem sampled_lower (point : A.At 0) (bit : Bool) :
    (span.leg false).value.apply (sampled span point bit) = (label A bit).apply point :=
  (contraction span false).sectionAt _

def transportBit (point : A.At 0) : Bool := bitAt span true (sampled span point false)

private theorem sampled_base (point : A.At 0) (bit : Bool) :
    ((span.leg true).value.apply (sampled span point bit)).1 = point :=
  ((span.leg true).over (sampled span point bit)).trans
    (((span.leg false).over (sampled span point bit)).symm.trans (congrArg Sigma.fst (sampled_lower span point bit)))

private theorem sample_injective (point : A.At 0) :
    Function.Injective (fun bit => bitAt span true (sampled span point bit)) := by
  intro first next same
  have concrete : (span.leg true).value.apply (sampled span point first) = (span.leg true).value.apply (sampled span point next) :=
    Sigma.ext ((sampled_base span point first).trans (sampled_base span point next).symm)
      (heq_of_eq (congrArg ULift.up same))
  have low := sameBitOfFibre span true false (sampled span point first) (sampled span point next) concrete
  exact (congrArg (fun cube : (labels A).family.total.At 0 => cube.2.down) (sampled_lower span point first)).symm.trans
    (low.trans (congrArg (fun cube : (labels A).family.total.At 0 => cube.2.down) (sampled_lower span point next)))

private theorem sampled_permutation (point : A.At 0) (bits : transportBit span point = twist) (bit : Bool) :
    bitAt span true (sampled span point bit) = permute twist bit := by
  cases bit with
  | false => cases twist <;> exact bits
  | true =>
    cases value : bitAt span true (sampled span point true) <;> cases twist
    · exact Bool.noConfusion (sample_injective span point (bits.trans value.symm))
    · rfl
    · rfl
    · exact Bool.noConfusion (sample_injective span point (bits.trans value.symm))

private theorem atVertex (point : span.apex.family.total.At 0)
    (coherent : ∀ x, transportBit span x = twist) :
    bitAt span true point = permute twist (bitAt span false point) := by
  let lower := (span.leg false).value.apply point
  have reads := sameBitOfFibre span false true point (sampled span lower.1 lower.2.down)
    (sampled_lower span lower.1 lower.2.down).symm
  exact reads.trans (sampled_permutation twist span lower.1 (coherent lower.1) lower.2.down)

private theorem atCube {d : Nat} (point : span.apex.family.total.At d)
    (coherent : ∀ x, transportBit span x = twist) :
    bitAt span true point = permute twist (bitAt span false point) := by
  let vertex : CubeSub d 0 := fun _ => .bottom
  have keeps (side : Bool) : bitAt span side (span.apex.family.total.restrict point vertex) = bitAt span side point :=
    (congrArg (fun cube : (labels A).family.total.At 0 => cube.2.down) ((span.leg side).value.natural point vertex)).symm
  exact (keeps true).symm.trans
    ((atVertex twist span (span.apex.family.total.restrict point vertex) coherent).trans (congrArg (permute twist) (keeps false)))

/-- The exact graph component is determined by the transport of the
false label on actual base vertices. A marked fibre contraction and
Boolean injectivity recover the other label and every higher cube. -/
theorem graphCompatible_iff :
    GraphCompatible (ends := ends A) (permutation A twist) span ↔ ∀ point, transportBit span point = twist := by
  constructor
  · intro agrees point
    have high := congrArg (fun map => (map.value.apply (sampled span point false)).2.down) agrees
    have low := congrArg (fun cube : (labels A).family.total.At 0 => cube.2.down) (sampled_lower span point false)
    change permute twist (bitAt span false (sampled span point false)) = transportBit span point at high
    exact high.symm.trans ((congrArg (permute twist) low).trans (by cases twist <;> rfl))
  · intro checked
    apply FamilyMap.equal_of_value_eq
    intro d point
    exact Sigma.ext (((span.leg false).over point).trans ((span.leg true).over point).symm)
      (heq_of_eq (congrArg ULift.up (atCube twist span point checked).symm))

end Components

/-- Every original signed refinement preserves the detected transport
at each base vertex. An arbitrary whole lift computes the same bit as
the chosen centre of the marked lower fibre. -/
theorem span_transport_natural {first next : EndpointSpan (ends A)}
    (f : SpanMove (ends A) first next) (point : A.At 0) :
    transportBit first point = transportBit next point := by
  let p := sampled first point false
  let q := f.value.value.apply p
  have lower : (next.leg false).value.apply q = (first.leg false).value.apply p :=
    congrArg (fun arrow => arrow.value.apply p) (f.commutes false)
  have upper : (next.leg true).value.apply q = (first.leg true).value.apply p :=
    congrArg (fun arrow => arrow.value.apply p) (f.commutes true)
  have equalLower := lower.trans ((sampled_lower first point false).trans (sampled_lower next point false).symm)
  exact (congrArg (fun cube : (labels A).family.total.At 0 => cube.2.down) upper).symm.trans
    (sameBitOfFibre next false true q (sampled next point false) equalLower)

/-- Keep the actual chosen Kan line and both signed endpoint equations
of the prescribed Boolean permutation. -/
def line (A : Context.{u}) (twist : Bool) : Line (ends A) :=
  realize (ends A) (permutation A twist) (permutationInverse A twist)

private abbrev lineSpan (Y : Line (ends A)) := transportSpan (ends A) Y

private theorem sourceCompatibility : GraphCompatible (ends := ends A) (permutation A twist)
    (lineSpan (line A twist)) := by
  let span := lineSpan (line A twist)
  let sectionMap := sectionArrow (ends A) (permutation A twist) (permutationInverse A twist)
  apply FamilyMap.equal_of_value_eq
  intro d point
  let lower := (span.leg false).value.apply point
  let chosen := sectionMap.value.apply lower
  have sameLower : (span.leg false).value.apply chosen = lower :=
    congrArg (fun map => map.value.apply lower)
      (section_reads (ends A) (permutation A twist) (permutationInverse A twist) false)
  have chosenUpper : (span.leg true).value.apply chosen = (permutation A twist).value.apply lower :=
    congrArg (fun map => map.value.apply lower)
      (section_reads (ends A) (permutation A twist) (permutationInverse A twist) true)
  have sameBit := sameBitOfFibre span false true point chosen sameLower.symm
  refine Sigma.ext ((span.leg false).over point |>.trans ((span.leg true).over point).symm) ?_
  exact heq_of_eq (congrArg ULift.up
    (sameBit.trans (congrArg (fun cube : (labels A).family.total.At d => cube.2.down) chosenUpper)).symm)

theorem line_transport (point : A.At 0) :
    transportBit (lineSpan (line A twist)) point = twist :=
  (graphCompatible_iff twist _).mp (sourceCompatibility (A := A) twist) point

/-- Even a single original marked roof forces equality of this
transport invariant. No roof can cross distinct detected components. -/
theorem detected_of_roof (Y : Line (ends A))
    (roof : Cocycle (D := SignatureNativeFixedCodeLineTransport.category (ends A))
      SignatureNativeFixedCodeLineHypercovers.marks (line A twist) Y)
    (point : A.At 0) : transportBit (lineSpan Y) point = twist :=
  (span_transport_natural (transportMove (ends A) roof.right) point).symm.trans
    ((span_transport_natural (transportMove (ends A) roof.left) point).trans (line_transport twist point))

/-- The actual signed line is homotopy initial for original marked
roofs in its measured transport component. No higher graph
compatibility witness is needed from the target. -/
def componentRoofs (Y : Line (ends A))
    (detected : ∀ point, transportBit (lineSpan Y) point = twist) :=
  realizedLine (permutation A twist) (permutationInverse A twist) (graphKan twist) (line A twist) Y
    (sourceCompatibility twist) ((graphCompatible_iff twist _).mpr detected)

end
end NatCubical.Glue.Sections.SignatureNativeDiscreteTransportComponent
