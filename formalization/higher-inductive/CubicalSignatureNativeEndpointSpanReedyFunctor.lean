import CubicalSignatureNativeEndpointSpanReedyReplacement
import CubicalSignatureNativeSourceMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeEndpointSpanReedyFunctor

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Marked)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove spans)
open SignatureNativeEndpointSpanReedyReplacement (joint joint_ext joint_coordinate jointKan replacement endpointProjection unit)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open GuardedCarrierReflection.Localization (includeMaps inverts descend)

universe u

noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A)

/-- A span with jointly fibrant endpoint evaluation. Refinements
    still use the actual endpoint diagrams. -/
structure ReedySpan where
  span : EndpointSpan ends
  kan : Kan Cofibrations.original (joint span).value

def category : SortCategory where
  Obj := ReedySpan ends
  Hom first next := SpanMove ends first.span next.span
  id X := (spans ends).id X.span
  thenDo first next := (spans ends).thenDo first next
  id_then f := (spans ends).id_then f
  then_id f := (spans ends).then_id f
  assoc f g h := (spans ends).assoc f g h

def forget : Functor (category ends) (spans ends) where
  obj X := X.span
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable {ends} {S T U : EndpointSpan ends} (move : SpanMove ends S T)

theorem joint_commutes : move.value.thenFamily (joint T) = joint S := by
  apply joint_ext
  · exact (congrArg move.value.thenFamily (joint_coordinate T false)).trans
      ((move.commutes false).trans (joint_coordinate S false).symm)
  · exact (congrArg move.value.thenFamily (joint_coordinate T true)).trans
      ((move.commutes true).trans (joint_coordinate S true).symm)

/-- Reedy replacement changes only the original source in a
    refinement. The entire paired target path stays fixed. -/
def mapReplacement : SpanMove ends (replacement S) (replacement T) where
  value := SignatureNativeSourceMappingPaths.map move.value (joint_commutes move)
  commutes side := congrArg (fun map => map.thenFamily (endpointProjection side))
    (SignatureNativeSourceMappingPaths.map_last move.value (joint_commutes move))

theorem mapReplacement_marked (marked : Marked move.value) : Marked (mapReplacement move).value :=
  ⟨SignatureNativeSourceMappingPaths.mapUniform move.value (joint_commutes move) (Classical.choice marked)⟩

/-- The replacement is a functor on all strict span refinements and
    lands in the jointly fibrant span category. -/
def replace (ends : Bool → Model A) : Functor (spans ends) (category ends) where
  obj S := ⟨replacement S, jointKan S⟩
  map := mapReplacement
  map_id S := SpanMove.ext ends (SignatureNativeSourceMappingPaths.map_id (joint_commutes ((spans ends).id S)))
  map_comp f g := SpanMove.ext ends
    (SignatureNativeSourceMappingPaths.map_comp f.value (joint_commutes f) g.value (joint_commutes g)
      (joint_commutes ((spans ends).thenDo f g))).symm

/-- The graph into the replacement is a natural strict refinement.
    Naturality uses the exact, constant target path of the graph. -/
def unitTransformation (ends : Bool → Model A) :
    Transformation (RoofNerves.Nerve.identity (spans ends)) ((replace ends).comp (forget ends)) where
  component := unit
  natural arrow := SpanMove.ext ends (SignatureNativeSourceMappingPaths.map_graph arrow.value (joint_commutes arrow)).symm

/-- Both sides still localize at original uniform marks. This gives
    a comparison functor without any claim that the unit is inverted. -/
def localizedReplace (ends : Bool → Model A) :
    Functor (GuardedCarrierReflection.Localization.category (D := spans ends)
      (fun {S T} (map : SpanMove ends S T) => Marked map.value))
      (GuardedCarrierReflection.Localization.category (D := category ends)
        (fun {S T} (map : SpanMove ends S.span T.span) => Marked map.value)) :=
  let marks := fun {S T : ReedySpan ends} (map : SpanMove ends S.span T.span) => Marked map.value
  let target := includeMaps (D := category ends) marks
  descend _ ((replace ends).comp target) (fun f marked => inverts (D := category ends) marks
    ((replace ends).map f) (mapReplacement_marked f marked))

end
end NatCubical.Glue.Sections.SignatureNativeEndpointSpanReedyFunctor
