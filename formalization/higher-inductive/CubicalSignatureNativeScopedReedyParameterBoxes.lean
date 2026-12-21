import CubicalSignatureNativeScopedReedyAnchorFilling

namespace NatCubical.Glue.Sections.SignatureNativeScopedReedyParameterBoxes

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeReedyScopedRoofOperations (parameter parameterKan)
open SignatureNativeReedyAugmentedProfile (Case)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofDiagram (augmented_box)
open SignatureNativeScopedReedyRoofComposition (ParameterFillingAgrees)
open SignatureNativeScopedReedyAnchorFilling (moveAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (bound : ∀ i, shape.rank i < cut+extra)

local notation "Raw" => complete arity cell shape cut extra
local notation "Input" => SignatureNativeReedyRoofAugmentedProfile.inputOver arity cell shape cut extra bound

variable {i j : shape.Node} (edge : shape.Edge i j)

variable (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))

local notation "Kind" => SignatureNativeReedyRoofAugmentedProfile.kind arity cell shape assoc cut extra bound coverage
local notation "Projection" => SignatureNativeReedyRoofAugmentedProfile.augmentCase arity cell shape assoc cut extra bound

/-- Read a single full filler response through an exact box equality. -/
theorem fill_retag {A B C E : Context.{u}} {source : Map A C} {target : Map B E} {base : Map C E}
    (move : FamilyMap source target base) (firstKan : Kan Cofibrations.original source)
    (secondKan : Kan Cofibrations.original target)
    {d : Nat} {first next : Box source d} (same : first = next)
    (a : Cofibrations.original.allows first.extent) (b : Cofibrations.original.allows next.extent)
    (preserves : move.value.apply (firstKan.cchmFilling.fill next b) = secondKan.cchmFilling.fill (move.mapBox next) b) :
    move.value.apply (firstKan.cchmFilling.fill first a) = secondKan.cchmFilling.fill (move.mapBox first) a := by
  cases same
  exact preserves

/-- Local preservation of the projected whole filler in the two
    verified cases gives agreement on the actual original raw box. -/
theorem of_cases {source : Case Raw assoc bound cut i} {target : Case Raw assoc bound cut j}
    (sourceCase : Kind i = source) (targetCase : Kind j = target)
    {d : Nat} (box : Box (Input i) d) (ok : Cofibrations.original.allows box.extent)
    (agrees :
      let m := moveAt arity cell shape assoc cut extra bound edge source target
      let projected := (Projection i source).mapBox box
      m.value.apply ((parameterKan arity cell shape assoc cut extra bound i source).cchmFilling.fill projected ok) =
        (parameterKan arity cell shape assoc cut extra bound j target).cchmFilling.fill (m.mapBox projected) ok) :
    ParameterFillingAgrees arity cell shape assoc cut extra bound coverage edge box ok := by
  subst source
  subst target
  exact agrees.trans ((parameterKan arity cell shape assoc cut extra bound j (Kind j)).cchmFilling.fill_equal
    (augmented_box arity cell shape assoc cut extra bound coverage edge box) ok ok)

end
end NatCubical.Glue.Sections.SignatureNativeScopedReedyParameterBoxes
