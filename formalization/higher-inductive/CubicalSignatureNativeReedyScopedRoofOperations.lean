import CubicalSignatureNativeReedyScopedLower
import CubicalSignatureNativeReedyRoofAugmentedProfile
import CubicalSignatureNativeRoofProfileBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeReedyScopedRoofOperations

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeRoofExteriorProfiles (category Profile index move carriers profiles requests)
open SignatureNativeRelativeReedyReplacement (Entry freeRelative)
open SignatureNativeReedyRoofBoundaryKan (start complete)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeReedyAugmentedProfile (Case forget augment augment_forget)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (bound : ∀ i, shape.rank i < cut+extra)

local notation "Raw" => complete arity cell shape cut extra

private def transportKept {i : shape.Node} (hit : shape.rank i < cut)
    {value : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) i}
    (same : value = (start arity cell shape cut).entry i hit) :
    Kan Cofibrations.original (value.over.thenMap (index arity cell (shape.sort i))) := by
  subst value
  exact (shape.sort i).apex.family.kan

abbrev keptKan := @transportKept

theorem transportKept_heq {i : shape.Node} (hit : shape.rank i < cut)
    {value : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) i}
    (same : value = (start arity cell shape cut).entry i hit) :
    HEq (transportKept arity cell shape cut hit same) (shape.sort i).apex.family.kan := by
  subst value
  rfl

private def transportAnchor {i j : shape.Node} (edge : shape.Edge i j) (hit : shape.rank j < cut)
    {value : Entry shape (carriers arity cell X Y) (profiles arity cell X Y) (requests arity cell X Y) j}
    (same : value = (start arity cell shape cut).entry j hit) : Kan Cofibrations.original
      ((value.over.pullbackProjection (move arity cell (shape.arrow edge))).thenMap (index arity cell (shape.sort i))) := by
  subst value
  exact SignatureNativeRoofProfileBaseChange.chosen arity cell (shape.arrow edge)

variable (i : shape.Node) (state : Case (complete arity cell shape cut extra) assoc bound cut i)

abbrev parameter := (forget Raw assoc bound cut i state).thenMap (index arity cell (shape.sort i))

/-- The augmented parameter obtains its actual old operation from the
    retained anchor, from the original boundary carrier, or from the
    ordinary exterior pair when the boundary is absent. -/
def parameterKan : Kan Cofibrations.original (parameter arity cell shape assoc cut extra bound i state) := by
  cases state with
  | kept hit =>
    exact transportKept arity cell shape cut hit
      (SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (start arity cell shape cut) extra i hit)
  | absent _ => exact SignatureNativeRoofExteriorProfiles.kan arity cell (shape.sort i)
  | anchored cone =>
    exact transportAnchor arity cell shape cut cone.anchor.2 cone.present
      (SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (start arity cell shape cut) extra cone.anchor.1 cone.present)

variable (thin : ∀ {j k : shape.Node}, Subsingleton (shape.Edge j k)) (interior : cut ≤ shape.rank i)

/-- At an interior vertex the scoped lower-path solver lifts the
    actual chosen augmented operation. No boundary preservation of
    arbitrary chosen boxes is required. -/
def chosen : Kan Cofibrations.original ((augment Raw assoc bound cut i state).thenMap
    (parameter arity cell shape assoc cut extra bound i state)) :=
  SignatureNativeReedyScopedLower.chosen Raw assoc bound cut (@thin) i interior state
    (fun j later => SignatureNativeReedyBoundaryCompletion.interiorKan freeRelative (start arity cell shape cut) extra j (bound j) later)
    extra (bound i) (parameter arity cell shape assoc cut extra bound i state)
    (parameterKan arity cell shape assoc cut extra bound i state)

theorem chosen_reads : (augment Raw assoc bound cut i state).thenMap (parameter arity cell shape assoc cut extra bound i state) =
    ((Raw).entry i (bound i)).over.thenMap (index arity cell (shape.sort i)) :=
  congrArg (fun map => map.thenMap (index arity cell (shape.sort i))) (augment_forget Raw assoc bound cut i state)

end
end NatCubical.Glue.Sections.SignatureNativeReedyScopedRoofOperations
