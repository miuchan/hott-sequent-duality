import CubicalSignatureNativeStrongSpanHammockSaturation
import CubicalSignatureNativeCartesianEndpointJointMarks
import CubicalSignatureNativeHammockComponentComparison
import CubicalSignatureNativeTransportJointUniform
import SyntacticCwFHammockComponentActions

namespace NatCubical.Glue.Sections.SignatureNativeJointSpanComponents

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeCartesianEndpointJointMarks (EndpointCartesian)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SyntacticCwF.Hammock

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
abbrev joint := SignatureNativeJointSpanMatching.marks ends
abbrev original := SignatureNativeMarkedTransportRowLifts.spanMarks ends

theorem keep {X Y : JointSpan ends} (f : (spans ends).Hom X Y) :
    (joint ends).weak f → (original ends).weak f :=
  SignatureNativeStrongSpanHammockSaturation.widen ends f

/-- The literal map of unsaturated reduced hammocks is induced by
the identity on the original varying span category. -/
abbrev onHammocks (X Y : JointSpan ends) :=
  mapMappingSpace (original ends) (Nerve.identity (spans ends)) (keep ends) X Y

theorem onForward {X Y : JointSpan ends} (f : (spans ends).Hom X Y) :
    (forward (joint ends) f).thenMap (onHammocks ends X Y) = forward (original ends) f :=
  mapMappingSpace_forward (joint ends) (original ends) (Nerve.identity (spans ends)) (keep ends) f

abbrev onComponents : Functor (Components.category (joint ends)) (Components.category (original ends)) :=
  Components.mapComponents (joint ends) (original ends) (Nerve.identity (spans ends)) (keep ends)

theorem onComponents_graph :
    (Components.inclusion (joint ends)).comp (onComponents ends) = Components.inclusion (original ends) :=
  Components.mapComponents_graph (joint ends) (original ends) (Nerve.identity (spans ends)) (keep ends)

theorem onComponentClass {X Y : JointSpan ends} (point : Grade (joint ends) 0 X Y) :
    (onComponents ends).map (Components.classOf point) =
      Components.classOf ((onHammocks ends X Y).apply point) := rfl

private abbrev lines := SignatureNativeMarkedTransportRowLifts.lineMarks ends

private theorem keepTransport {X Y : Model ends} (f : Arrow X Y) (mark : (lines ends).weak f) :
    (joint ends).weak ((transport ends).map f) :=
  SignatureNativeTransportJointUniform.marked f mark

abbrev toJointHammocks (X Y : Model ends) :=
  mapMappingSpace (joint ends) (transport ends) (keepTransport ends) X Y

/-- Transport followed by enlargement is exactly the previously
defined transport on the original reduced hammock mapping spaces. -/
theorem transport_reads (X Y : Model ends) :
    (toJointHammocks ends X Y).thenMap
      (onHammocks ends ((transport ends).obj X) ((transport ends).obj Y)) =
      SignatureNativeHammockComponentComparison.map ends X Y :=
  mapMappingSpace_comp (joint ends) (transport ends) (keepTransport ends)
    (original ends) (Nerve.identity (spans ends)) (keep ends) X Y

private theorem inverted (fills : RelativeEndpointFills ends) {X Y : JointSpan ends}
    (f : (spans ends).Hom X Y) (mark : (original ends).weak f) :
    Nonempty (Inverse ((Components.inclusion (joint ends)).map f)) :=
  ⟨SignatureNativeStrongSpanHammockSaturation.originalInverse ends fills f mark⟩

/-- Evaluate each original hammock component in the joint component
localization by the actual inverses of its originally marked arrows. -/
def backComponents (fills : RelativeEndpointFills ends) :
    Functor (Components.category (original ends)) (Components.category (joint ends)) :=
  MarkingComparison.backward (joint ends) (original ends) (inverted ends fills)

theorem backComponents_graph (fills : RelativeEndpointFills ends) :
    (Components.inclusion (original ends)).comp (backComponents ends fills) = Components.inclusion (joint ends) :=
  MarkingComparison.backward_graph (joint ends) (original ends) (inverted ends fills)

theorem forward_back (fills : RelativeEndpointFills ends) :
    (onComponents ends).comp (backComponents ends fills) = Nerve.identity (Components.category (joint ends)) :=
  MarkingComparison.forward_backward (joint ends) (original ends) (keep ends) (inverted ends fills)

theorem back_forward (fills : RelativeEndpointFills ends) :
    (backComponents ends fills).comp (onComponents ends) = Nerve.identity (Components.category (original ends)) :=
  MarkingComparison.backward_forward (joint ends) (original ends) (keep ends) (inverted ends fills)

private theorem read_same {A D : PrincipalMatching.SortCategory.{u+1,u+1}}
    {F G : Functor A D} (same : F = G) {a b : A.Obj} (f : A.Hom a b) : HEq (F.map f) (G.map f) := by
  cases same
  rfl

/-- A bijection on the components of the actual, unsaturated
mapping spaces, induced by the literal widening on all degrees. -/
theorem componentBijection (fills : RelativeEndpointFills ends) (X Y : JointSpan ends) :
    Function.Injective (Components.mapClasses (onHammocks ends X Y)) ∧
    Function.Surjective (Components.mapClasses (onHammocks ends X Y)) := by
  let f := (onComponents ends).map (a := X) (b := Y)
  let g := (backComponents ends fills).map (a := X) (b := Y)
  have left (point : (Components.category (joint ends)).Hom X Y) : g (f point) = point :=
    eq_of_heq (read_same (forward_back ends fills) point)
  have right (point : (Components.category (original ends)).Hom X Y) : f (g point) = point :=
    eq_of_heq (read_same (back_forward ends fills) point)
  constructor
  · intro a b eq
    exact (left a).symm.trans ((congrArg g eq).trans (left b))
  · intro point
    exact ⟨g point, right point⟩

section Cartesian

variable (lifts : EndpointCartesian ends)

include lifts in
theorem keepBack {X Y : JointSpan ends} (f : (spans ends).Hom X Y) (mark : (original ends).weak f) :
    (joint ends).weak f := by
  have same := SignatureNativeCartesianEndpointJointMarks.marks_eq ends lifts
  exact Eq.mp (congrArg (fun M : Marking (spans ends) => M.weak f) same) mark

abbrev backHammocks (X Y : JointSpan ends) :=
  mapMappingSpace (joint ends) (Nerve.identity (spans ends)) (keepBack ends lifts) X Y

/-- With Cartesian endpoint changes the two markings coincide.
Their comparison has a strict inverse on the original reduced
mapping spaces, without a separate relative filler assumption. -/
def cartesianHammockInverse (X Y : JointSpan ends) :
    Inverse (E := Simplicial.category) (onHammocks ends X Y) where
  inv := backHammocks ends lifts X Y
  forward_inv :=
    (mapMappingSpace_comp (original ends) (Nerve.identity (spans ends)) (keep ends)
      (joint ends) (Nerve.identity (spans ends)) (keepBack ends lifts) X Y).trans
      (mapMappingSpace_identity (joint ends) X Y)
  inv_forward :=
    (mapMappingSpace_comp (joint ends) (Nerve.identity (spans ends)) (keepBack ends lifts)
      (original ends) (Nerve.identity (spans ends)) (keep ends) X Y).trans
      (mapMappingSpace_identity (original ends) X Y)

abbrev cartesianBackComponents :=
  Components.mapComponents (original ends) (joint ends) (Nerve.identity (spans ends)) (keepBack ends lifts)

/-- When both presentations apply, the simplicial inverse induces
the very same component functor as evaluation by relative fillers. -/
theorem cartesianBack_agrees (fills : RelativeEndpointFills ends) :
    cartesianBackComponents ends lifts = backComponents ends fills := by
  obtain ⟨_, _, unique⟩ := Components.universal (original ends) (Components.inclusion (joint ends))
    (inverted ends fills)
  have reads : (Components.inclusion (original ends)).comp (cartesianBackComponents ends lifts) =
      Components.inclusion (joint ends) :=
    Components.mapComponents_graph (original ends) (joint ends) (Nerve.identity (spans ends)) (keepBack ends lifts)
  exact (unique _ reads).trans (unique _ (backComponents_graph ends fills)).symm

end Cartesian

end
end NatCubical.Glue.Sections.SignatureNativeJointSpanComponents
