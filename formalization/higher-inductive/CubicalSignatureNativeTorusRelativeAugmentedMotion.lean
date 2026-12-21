import CubicalSignatureNativeTorusRelativeReedyMotionReadback
import CubicalSignatureNativeReedyAugmentedMotion
import CubicalSignatureNativeReedyRoofAugmentedProfile

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeAugmentedMotion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase entry)
open SignatureNativeReedyRoofAugmentedProfile (kind augment)
open SignatureNativeReedyAugmentedMotion (promote promote_line promote_end promote_kept promote_kind_heq)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))
  (input : BrownDiagramMatching.Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (assoc : Assoc input) (cut extra : Nat)
  (boundaryLeft : ∀ j, input.rank j < cut →
    (input.sort j).left.display.value.Preserves (input.sort j).apex.family.kan (geometric site host converts X).family.kan)
  (boundaryRight : ∀ j, input.rank j < cut →
    (input.sort j).right.display.value.Preserves (input.sort j).apex.family.kan (geometric site host converts Y).family.kan)
  (boundaryEdges : ∀ {j k : input.Node} (edge : input.Edge j k), input.rank j < cut →
    (input.arrow edge).value.display.value.Preserves (input.sort j).apex.family.kan (input.sort k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, input.Edge j k))
  (bound : ∀ i, input.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ input.rank i → BoundaryCase site.input Globular.{u} input assoc cut extra i (bound i))
  (checks : ∀ i, input.rank i < cut → ChecksJ site host converts (input.sort i).apex)

local notation "NodeEntry" => entry site.input Globular input cut extra bound
local notation "Raw" => complete site.input Globular input cut extra
local notation "Name" => SignatureNativeTorusRelativeReedyMotionReadback.name site host converts X Y input cut extra bound
local notation "OldLine" => SignatureNativeTorusRelativeReedyMotionReadback.line site host converts X Y input assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks
local notation "OldKept" => SignatureNativeTorusRelativeReedyMotionReadback.kept_constant site host converts X Y input assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks
local notation "Kind" => kind site.input Globular input assoc cut extra bound coverage
local notation "Augment" => augment site.input Globular input assoc cut extra bound coverage

private theorem held {i j : input.Node} (edge : input.Edge i j) (hit : input.rank j < cut) {d : Nat}
    (point : (Product Globular.{u} (site.input.space (input.sort i).apex.old)).At d) :
    ((Raw).move edge (bound i) (bound j)).apply ((OldLine i).line point) =
      (NodeEntry j).total.restrict (((Raw).move edge (bound i) (bound j)).apply ((Name i).apply point)) CubeSub.weaken :=
  (SignatureNativeTorusRelativeReedyMotionReadback.constant_along site host converts X Y input assoc cut extra
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks edge hit point).trans
    (congrArg (fun value => (NodeEntry j).total.restrict value CubeSub.weaken)
      (congrArg (fun map => map.apply point)
        (SignatureNativeTorusRelativeReedyMotionReadback.name_natural site host converts X Y input cut extra bound edge)).symm)

local notation "Held" => held site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks

/-- The actual raw relative name motion over the whole augmented
    profile, including its chosen reached boundary anchor. -/
def line (i : input.Node) : RelativeMapHomotopy ((Name i).thenMap (Augment i).value) (Augment i).value :=
  promote Raw assoc bound cut (Name i) (OldLine i) (fun hit {_} point => OldKept i hit point)
    (fun {_} edge hit {_} point => Held edge hit point) (Kind i)

local notation "Line" => line site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks

/-- The complete raw motion is unchanged by adding the anchored constraint. -/
theorem line_reads (i : input.Node) {d : Nat}
    (point : (Product Globular.{u} (site.input.space (input.sort i).apex.old)).At d) :
    (Line i).line point = (OldLine i).line point :=
  promote_line Raw assoc bound cut (Name i) (OldLine i) (fun hit {_} point => OldKept i hit point)
    (fun {_} edge hit {_} point => Held edge hit point) (Kind i) point

/-- Both endpoints keep the original raw name values literally. -/
theorem endpoints (i : input.Node) (side : Bool) :
    ((Line i).atEnd side).value = ((OldLine i).atEnd side).value :=
  promote_end Raw assoc bound cut (Name i) (OldLine i) (fun hit {_} point => OldKept i hit point)
    (fun {_} edge hit {_} point => Held edge hit point) (Kind i) side

/-- The original complete raw name is the lower endpoint. -/
theorem starts (i : input.Node) : ((Line i).atEnd false).value = Name i :=
  (promote_end Raw assoc bound cut (Name i) (OldLine i) (fun hit {_} point => OldKept i hit point)
    (fun {_} edge hit {_} point => Held edge hit point) (Kind i) false).trans
    (SignatureNativeTorusRelativeReedyMotionReadback.starts site host converts X Y input assoc cut extra boundaryLeft boundaryRight
      (@boundaryEdges) smallArity smallSlots bound coverage checks i)

/-- The original raw names project to a strict diagram of names in the
    augmented profiles. -/
theorem name_natural {i j : input.Node} (edge : input.Edge i j) :
    ((Name i).thenMap (Augment i).value).thenMap
        (SignatureNativeReedyRoofAugmentedProfile.move site.input Globular.{u} input assoc cut extra bound coverage edge) =
      (tensor (Map.identityMap Globular.{u}) (site.input.change (input.arrow edge).value.old)).thenMap
        ((Name j).thenMap (Augment j).value) :=
  (congrArg (Name i).thenMap
    (SignatureNativeReedyRoofAugmentedProfile.augment_move site.input Globular.{u} input assoc cut extra bound coverage edge)).trans
      (congrArg (fun map => map.thenMap (Augment j).value)
        (SignatureNativeTorusRelativeReedyMotionReadback.name_natural site host converts X Y input cut extra bound edge))

/-- The augmented motions retain each original raw strict refinement
    in every cubical degree. -/
theorem natural {i j : input.Node} (edge : input.Edge i j) {d : Nat}
    (point : (Product Globular.{u} (site.input.space (input.sort i).apex.old)).At d) :
    ((Raw).move edge (bound i) (bound j)).apply ((Line i).line point) =
      (Line j).line ((tensor (Map.identityMap Globular.{u}) (site.input.change (input.arrow edge).value.old)).apply point) :=
  (congrArg ((Raw).move edge (bound i) (bound j)).apply
    (line_reads site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage checks i point)).trans
    ((SignatureNativeTorusRelativeReedyMotionReadback.natural site host converts X Y input assoc cut extra boundaryLeft boundaryRight
      (@boundaryEdges) smallArity smallSlots bound coverage checks edge point).trans
      (line_reads site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
        smallArity smallSlots bound coverage checks j _).symm)

/-- Read the exact fixed line in the entire raw carrier at a kept vertex. -/
theorem kept_constant (i : input.Node) (hit : input.rank i < cut) {d : Nat}
    (point : (Product Globular.{u} (site.input.space (input.sort i).apex.old)).At d) :
    (Line i).line point = (NodeEntry i).total.restrict ((Name i).apply point) CubeSub.weaken :=
  (line_reads site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
    smallArity smallSlots bound coverage checks i point).trans (OldKept i hit point)

/-- At a kept vertex the whole line is strictly stationary in the
    entire unchanged raw carrier, not just in its exterior coordinates. -/
theorem kept_whole (i : input.Node) (hit : input.rank i < cut) : HEq (Line i)
    (RelativeMapHomotopy.stationary (show FamilyMap ((Name i).thenMap (Map.identityMap (NodeEntry i).total))
      (Map.identityMap (NodeEntry i).total) (Map.identityMap _) from ⟨Name i, fun _ => rfl⟩)) :=
  (promote_kind_heq Raw assoc bound cut (Name i) (OldLine i) (fun h {_} p => OldKept i h p)
    (fun {_} edge h {_} p => Held edge h p)
    (SignatureNativeReedyRoofAugmentedProfile.kept site.input Globular.{u} input assoc cut extra bound coverage i hit)).trans
    (heq_of_eq (promote_kept Raw assoc bound cut (Name i) (OldLine i) (fun h {_} p => OldKept i h p)
      (fun {_} edge h {_} p => Held edge h p) hit))

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeAugmentedMotion
