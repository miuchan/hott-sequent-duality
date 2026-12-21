import CubicalSignatureNativeTransportJointKan
import CubicalSignatureNativeFixedCodeLineTransportMarks
import CubicalSignatureNativeEndpointSpanReedyFunctor

namespace NatCubical.Glue.Sections.SignatureNativeReedyEndpointSpans

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (SpanMove Line category spansOf transportSpan)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan joint_commutes)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback HypercoverSystem Cocycle)
open RoofLocalization (Functor)

universe u

noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A)

private abbrev reedy := SignatureNativeEndpointSpanReedyFunctor.category ends

abbrev marks {X Y : ReedySpan ends} (f : SpanMove ends X.span Y.span) : Prop :=
  SignatureNativeEndpointSpanHypercovers.marks f

section Pullbacks

variable {X Y T : ReedySpan ends} (a : (reedy ends).Hom X T) (b : (reedy ends).Hom Y T) (covered : marks ends b)

private abbrev before := SignatureNativeEndpointSpanHypercovers.pullback a b (Classical.choice covered)

private abbrev fromPullback := SignatureNativeEndpointSpanHypercovers.pullback_marked a b (Classical.choice covered)

private def pullbackApex : ReedySpan ends where
  span := (before ends a b covered).apex
  kan := joint_commutes (before ends a b covered).left ▸
    DependentSum.composedKan X.kan (Classical.choice (fromPullback ends a b covered)).kan

/-- Pulling back an original mark retains joint fibrancy, so the actual
    span pullback also computes the strict pullback of Reedy spans. -/
def pullback : Pullback (D := reedy ends) a b where
  apex := pullbackApex ends a b covered
  left := (before ends a b covered).left
  right := (before ends a b covered).right
  square := (before ends a b covered).square
  lift p q same := (before ends a b covered).lift p q same
  lift_left p q same := (before ends a b covered).lift_left p q same
  lift_right p q same := (before ends a b covered).lift_right p q same
  unique p q same f left right := (before ends a b covered).unique p q same f left right

end Pullbacks

def hypercovers : HypercoverSystem (D := reedy ends) (marks ends) where
  identities X := (SignatureNativeEndpointSpanHypercovers.hypercovers ends).identities X.span
  composition := (SignatureNativeEndpointSpanHypercovers.hypercovers ends).composition
  isomorphisms inverse := inverse.elim fun inv =>
    (SignatureNativeEndpointSpanHypercovers.hypercovers ends).isomorphisms
      ⟨⟨inv.inv, inv.forward_inv, inv.inv_forward⟩⟩
  baseChange a b covered := ⟨pullback ends a b covered, fromPullback ends a b covered⟩

/-- Transport lands in jointly fibrant spans on the original endpoint
    pair, using the Kan operation of both endpoint evaluations. -/
def transport : Functor (category ends) (reedy ends) where
  obj X := ⟨transportSpan ends X, SignatureNativeTransportJointKan.jointKan X⟩
  map f := (spansOf ends).map f
  map_id X := (spansOf ends).map_id X
  map_comp f g := (spansOf ends).map_comp f g

def transportRoofs (X Y : Line ends) :
    Functor (Cocycle.category (D := category ends) SignatureNativeFixedCodeLineHypercovers.marks X Y)
      (Cocycle.category (D := reedy ends) (marks ends) ((transport ends).obj X) ((transport ends).obj Y)) :=
  SignatureGraphRoofPostcomparison.render (transport ends) SignatureNativeFixedCodeLineHypercovers.marks (marks ends)
    (fun f marked => SignatureNativeFixedCodeLineTransportMarks.transportMove_marked f marked) X Y

end
end NatCubical.Glue.Sections.SignatureNativeReedyEndpointSpans
