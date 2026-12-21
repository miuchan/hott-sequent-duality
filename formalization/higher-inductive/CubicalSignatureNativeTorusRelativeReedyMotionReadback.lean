import CubicalSignatureNativeRelativeProfileMotionReadback
import CubicalSignatureNativeRelativeReedyProfileSelection
import CubicalSignatureNativeRelativeRoofRawName

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeReedyMotionReadback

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
open SignatureNativeTorusMotionCharts (swap)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase entry)
open SignatureNativeRelativeReedyRoofDiagram (rendering rawMove)
open SignatureNativeRelativeReedyProfileSelection (normalized fixed_line)
open SignatureNativeReedyRoofBoundaryKan (start complete)
open SignatureNativeRelativeReedyReplacement (Entry freeRelative)
open SignatureNativeRoofExteriorProfiles (carriers profiles requests)
open SignatureNativeRelativeProfileMotionReadback (rawName constant_at)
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
local notation "Render" => rendering site.input Globular input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage
local notation "Norm" => normalized site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks

abbrev name (i : input.Node) := rawName site (R := input.sort i) (NodeEntry i).unit

private abbrev row (i : input.Node) := (Norm).rows.row i (bound i)

private abbrev held (i : input.Node) := (Norm).fixesProfile i (bound i)

local notation "Row" => row site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks
local notation "Held" => held site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks

/-- The actual selected line in the original raw completion, stationary
    over the paired exterior profile. -/
def line (i : input.Node) :
    RelativeMapHomotopy
      ((name site host converts X Y input cut extra bound i).thenMap (NodeEntry i).over) (NodeEntry i).over :=
  SignatureNativeRelativeProfileMotionReadback.physical site host converts (Render i)
    (Row i).line
    (Held i)

local notation "LineAt" => line site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks

theorem starts (i : input.Node) :
    ((LineAt i).atEnd false).value = name site host converts X Y input cut extra bound i :=
  SignatureNativeRelativeProfileMotionReadback.starts site host converts (Render i)
    (Row i).line
    (Held i)
    (Row i).starts

/-- Whole stationary lines commute with the original raw refinement
    maps, including the last cubical dimension. -/
theorem natural {i j : input.Node} (edge : input.Edge i j)
    {d : Nat} (point : (Product Globular.{u} (site.input.space (input.sort i).apex.old)).At d) :
    ((Raw).move edge (bound i) (bound j)).apply
      ((LineAt i).line point) =
    (LineAt j).line
      ((tensor (Map.identityMap Globular.{u}) (site.input.change (input.arrow edge).value.old)).apply point) :=
  SignatureNativeRelativeProfileMotionReadback.physical_natural site host converts (Render i)
    (Row i).line
    (Held i)
    (Render j) (input.arrow edge) (rawMove site.input Globular.{u} input cut extra bound edge)
    (Row j).line
    (Held j)
    ((Norm).rows.natural edge (bound i)) point

/-- Boundary rows are literally constant in the raw completion chart. -/
theorem kept_constant (i : input.Node) (hit : input.rank i < cut)
    {d : Nat} (point : (Product Globular.{u} (site.input.space (input.sort i).apex.old)).At d) :
    (LineAt i).line point =
    (NodeEntry i).total.restrict ((name site host converts X Y input cut extra bound i).apply point) CubeSub.weaken :=
  constant_at site host converts (Render i)
    (Row i).line
    (Held i)
    (fixed_line site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots
      bound coverage checks i hit) point

private theorem name_entry_read {i : input.Node}
    {before after : Entry input (carriers site.input Globular.{u} (geometric site host converts X) (geometric site host converts Y))
      (profiles site.input Globular.{u} (geometric site host converts X) (geometric site host converts Y))
      (requests site.input Globular.{u} (geometric site host converts X) (geometric site host converts Y)) i}
    (same : before = after) :
    HEq (rawName site (R := input.sort i) before.unit) (rawName site (R := input.sort i) after.unit) := by
  cases same
  rfl

/-- The fixed raw name at a retained vertex is the unchanged original name. -/
theorem kept_name (i : input.Node) (hit : input.rank i < cut) :
    HEq (name site host converts X Y input cut extra bound i) (swap.thenMap (input.sort i).apex.name.value) :=
  name_entry_read site host converts X Y input
    (SignatureNativeReedyBoundaryCompletion.boundary_entry freeRelative (start site.input Globular.{u} input cut) extra i hit)


/-- The raw seed reads commute with every edge. -/
theorem name_natural {i j : input.Node} (edge : input.Edge i j) :
    (name site host converts X Y input cut extra bound i).thenMap ((Raw).move edge (bound i) (bound j)) =
      (tensor (Map.identityMap Globular.{u}) (site.input.change (input.arrow edge).value.old)).thenMap
        (name site host converts X Y input cut extra bound j) :=
  SignatureNativeRelativeRoofRawName.natural site.input Globular.{u} (NodeEntry i).unit (NodeEntry j).unit
    (input.arrow edge) (rawMove site.input Globular.{u} input cut extra bound edge)

/-- Every original edge to the retained boundary holds its complete
    raw name fixed during the interior motion. -/
theorem constant_along {i j : input.Node} (edge : input.Edge i j) (hit : input.rank j < cut)
    {d : Nat} (point : (Product Globular.{u} (site.input.space (input.sort i).apex.old)).At d) :
    ((Raw).move edge (bound i) (bound j)).apply ((LineAt i).line point) =
      (NodeEntry j).total.restrict
        ((name site host converts X Y input cut extra bound j).apply
          ((tensor (Map.identityMap Globular.{u}) (site.input.change (input.arrow edge).value.old)).apply point)) CubeSub.weaken :=
  (natural site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots
    bound coverage checks edge point).trans
    (kept_constant site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound
      coverage checks j hit _)

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeReedyMotionReadback
