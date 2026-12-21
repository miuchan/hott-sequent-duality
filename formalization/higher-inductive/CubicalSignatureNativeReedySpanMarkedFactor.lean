import CubicalSignatureNativeTargetMappingPaths
import CubicalSignatureNativeReedyEndpointSpans
import CubicalSignatureLocalizationTransformations
import CubicalSignatureRoofPostLocalization

namespace NatCubical.Glue.Sections.SignatureNativeReedySpanMarkedFactor

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove)
open SignatureNativeEndpointSpanReedyReplacement (joint joint_coordinate endpointProjection)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category joint_commutes)
open SignatureNativeUniverseMappingPaths (triples last graph graph_last)
open SignatureNativeRelativeMappingPathContraction (QuasiInverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open GuardedCarrierReflection.Localization (MarkedFactor includeMaps)
open RoofLocalization (Inverse)

universe u

noncomputable section

namespace NativePullback

open SignatureNativeUniverseRoofs (literal pack unpack pack_unpack unpack_pack toRight)

variable {A : Context.{u}} {X Y Z : Model A} (a : Arrow X Z) (b : Arrow Y Z)

private def swap : Map (literal a b) (literal b a) where
  apply point := ⟨(point.val.2, point.val.1), point.property.symm⟩
  natural _ _ := rfl

private def rightUniform (first : UniformFillers (over := a.value) Cofibrations.original)
    (second : UniformFillers (over := b.value) Cofibrations.original) :
    UniformFillers (over := (toRight a b second).value) Cofibrations.original :=
  UniformFillers.retract (larger := a.value.pullbackProjection b.value)
    { intoDomain := (pack a b).thenMap (swap a b)
      backDomain := (swap b a).thenMap (unpack a b)
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare := fun _ => rfl
      backSquare := fun point => congrArg (fun value : (literal a b).At _ => value.val.2)
        (pack_unpack a b ((swap b a).apply point))
      domainCancel := fun point => unpack_pack a b point
      baseCancel := fun _ => rfl }
    (first.pullback b.value)

end NativePullback

variable {A : Context.{u}} {ends : Bool → Model A} {S T : ReedySpan ends}
  (f : (category ends).Hom S T)

private abbrev X := S.span.apex
private abbrev p := joint S.span
private abbrev q := joint T.span
private abbrev idX := (SignatureNativeUniverseRoofs.category A).id (X (S := S))
private abbrev idSquare : (idX (S := S)).thenFamily (p (S := S)) = p (S := S) := FamilyMap.equal_of_value_eq fun _ => rfl

private abbrev projectSource : Arrow (triples (idX (S := S))) (triples (p (S := S))) :=
  SignatureNativeTargetMappingPaths.map (p (S := S)) (idSquare (S := S))

private abbrev projectTarget : Arrow (triples f.value) (triples (p (S := S))) :=
  SignatureNativeTargetMappingPaths.map (q (T := T)) (joint_commutes f)

private abbrev sourceUniform : UniformFillers (over := (projectSource (S := S)).value) Cofibrations.original :=
  SignatureNativeTargetMappingPaths.mapUniform (p (S := S)) (idSquare (S := S)) S.kan

private abbrev targetUniform : UniformFillers (over := (projectTarget f).value) Cofibrations.original :=
  SignatureNativeTargetMappingPaths.mapUniform (q (T := T)) (joint_commutes f) T.kan

private abbrev combined := SignatureNativeUniverseRoofs.chosenPullback (projectSource (S := S))
  (projectTarget f) (targetUniform f)

private abbrev upperUniform : UniformFillers (over := (last (idX (S := S))).value) Cofibrations.original :=
  (QuasiInverse.ofUniform (f := idX (S := S)) (UniformFillers.identity (X (S := S)).family.total _)).lastUniform

private abbrev leftApex := (combined f).left.thenFamily (last (idX (S := S)))
private abbrev rightApex := (combined f).right.thenFamily (last f.value)

private def leftUniform : UniformFillers (over := (leftApex f).value) Cofibrations.original :=
  (SignatureNativeUniverseRoofs.pullbackUniform (projectSource (S := S)) (projectTarget f) (targetUniform f)).compose
    (upperUniform (S := S))

private def rightUniform (uniform : UniformFillers (over := (last f.value).value) Cofibrations.original) :
    UniformFillers (over := (rightApex f).value) Cofibrations.original :=
  (NativePullback.rightUniform (projectSource (S := S)) (projectTarget f) (sourceUniform (S := S)) (targetUniform f)).compose uniform

private theorem projectedEnds : (leftApex f).thenFamily (p (S := S)) = (rightApex f).thenFamily (q (T := T)) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  have sourceRead := congrArg (fun map => map.value.apply ((combined f).left.value.apply point))
    (SignatureNativeTargetMappingPaths.map_last (p (S := S)) (idSquare (S := S)))
  have targetRead := congrArg (fun map => map.value.apply ((combined f).right.value.apply point))
    (SignatureNativeTargetMappingPaths.map_last (q (T := T)) (joint_commutes f))
  have agrees := congrArg (fun map => map.value.apply point) (combined f).square
  exact sourceRead.symm.trans ((congrArg (last (p (S := S))).value.apply agrees).trans targetRead)

private def apexSpan : EndpointSpan ends where
  apex := (combined f).apex
  leg side := (leftApex f).thenFamily (S.span.leg side)
  cover side := Marked.thenMap ⟨leftUniform f⟩ (S.span.cover side)

private def leftMove : SpanMove ends (apexSpan f) S.span := ⟨leftApex f, fun _ => rfl⟩

private def rightMove : SpanMove ends (apexSpan f) T.span where
  value := rightApex f
  commutes side := FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun map => map.value.apply ((rightApex f).value.apply point))
      (joint_coordinate T.span side)).symm.trans
      ((congrArg (endpointProjection (ends := ends) side).value.apply
        (congrArg (fun map => map.value.apply point) (projectedEnds f)).symm).trans
        (congrArg (fun map => map.value.apply ((leftApex f).value.apply point)) (joint_coordinate S.span side)))

private def middle : ReedySpan ends where
  span := apexSpan f
  kan := joint_commutes (leftMove f) ▸ DependentSum.composedKan S.kan (leftUniform f).kan

private theorem graphsAgree :
    (graph (idX (S := S))).thenFamily (projectSource (S := S)) = (graph f.value).thenFamily (projectTarget f) :=
  (SignatureNativeTargetMappingPaths.map_graph (p (S := S)) (idSquare (S := S))).trans
    (SignatureNativeTargetMappingPaths.map_graph (q (T := T)) (joint_commutes f)).symm

private abbrev graphApex := (combined f).lift (graph (idX (S := S))) (graph f.value) (graphsAgree f)

private theorem graph_left : (graphApex f).thenFamily (leftApex f) = idX (S := S) :=
  (congrArg (fun map => map.thenFamily (last (idX (S := S))))
    ((combined f).lift_left (graph (idX (S := S))) (graph f.value) (graphsAgree f))).trans (graph_last _)

private theorem graph_right : (graphApex f).thenFamily (rightApex f) = f.value :=
  (congrArg (fun map => map.thenFamily (last f.value))
    ((combined f).lift_right (graph (idX (S := S))) (graph f.value) (graphsAgree f))).trans (graph_last _)

private def graphMove : SpanMove ends S.span (apexSpan f) where
  value := graphApex f
  commutes side := congrArg (fun map => map.thenFamily (S.span.leg side)) (graph_left f)

/-- Synchronize the two complete paths over their actual common joint
    endpoint trajectory. This factors the original map through two
    original marked arrows in the Reedy span category. -/
def markedFactor (uniform : UniformFillers (over := (last f.value).value) Cofibrations.original) :
    MarkedFactor (C := category ends) (SignatureNativeReedyEndpointSpans.marks ends) f :=
  ⟨middle f, graphMove f, leftMove f, rightMove f,
    SpanMove.ext ends (graph_left f), SpanMove.ext ends (graph_right f),
    ⟨leftUniform f⟩, ⟨rightUniform f uniform⟩⟩

/-- Expose the original two-track cone, including its two complete
    paths to the common endpoint pair. -/
abbrev synchronization := combined f

abbrev sourceTrack (S : ReedySpan ends) := projectSource (S := S)

abbrev targetTrack := projectTarget f

theorem graph_source (uniform : UniformFillers (over := (last f.value).value) Cofibrations.original) :
    ((markedFactor f uniform).graph.value.value).thenMap ((synchronization f).left.value) =
      (graph (idX (S := S))).value :=
  congrArg FamilyMap.value ((combined f).lift_left (graph (idX (S := S))) (graph f.value) (graphsAgree f))

theorem graph_target (uniform : UniformFillers (over := (last f.value).value) Cofibrations.original) :
    ((markedFactor f uniform).graph.value.value).thenMap ((synchronization f).right.value) =
      (graph f.value).value :=
  congrArg FamilyMap.value ((combined f).lift_right (graph (idX (S := S))) (graph f.value) (graphsAgree f))

/-- An ambient mapping-path mark inverts the actual Reedy map
    while retaining both original endpoints. -/
def inverse (uniform : UniformFillers (over := (last f.value).value) Cofibrations.original) :
    Inverse ((includeMaps (D := category ends) (SignatureNativeReedyEndpointSpans.marks ends)).map f) :=
  (markedFactor f uniform).inverse

def roofInverse (uniform : UniformFillers (over := (last f.value).value) Cofibrations.original)
    (source : ReedySpan ends) :=
  SignatureRoofPostLocalization.ofInverse (C := category ends) (SignatureNativeReedyEndpointSpans.marks ends) source
    (SignatureNativeReedyEndpointSpans.hypercovers ends) f (inverse f uniform)

/-- Either triangle of a strict span refinement has uniformly marked
    legs and supplies the required ambient right projection lifts. -/
def ambientLastUniform : UniformFillers (over := (last f.value).value) Cofibrations.original :=
  (QuasiInverse.ofUniformTriangle (f := f.value) (g := T.span.leg false)
    ((f.commutes false).symm ▸ Classical.choice (S.span.cover false))
    (Classical.choice (T.span.cover false))).lastUniform

/-- Every strict refinement between jointly fibrant spans is inverted
    by localization at the original uniform marks. -/
def refinementInverse :
    Inverse ((includeMaps (D := category ends) (SignatureNativeReedyEndpointSpans.marks ends)).map f) :=
  inverse f (ambientLastUniform f)

def refinementRoofInverse (source : ReedySpan ends) :=
  roofInverse f (ambientLastUniform f) source

end
end NatCubical.Glue.Sections.SignatureNativeReedySpanMarkedFactor
