import CubicalSignatureNativeTorusRelativeStationaryUpperEdges

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeStationaryUpperPreserves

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
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeReedyAugmentedProfile (augment_forget)
open SignatureNativeReedyRoofAugmentedProfile (kind)
open SignatureNativeRelativeReedyStationaryCharts (retagRender_roof)
open SignatureNativeRelativeStationaryRoof (lower_roof)
open SignatureNativeTorusRelativeStationaryUpperView (vertexAt shown upper)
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
set_option maxHeartbeats 1300000
set_option quotPrecheck false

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

local notation "Raw" => complete site.input Globular input cut extra
local notation "Display" => SignatureNativeRelativeReedyRoofDiagram.rendering site.input Globular input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage
local notation "Kind" => kind site.input Globular input assoc cut extra bound coverage
local notation "Node" => vertexAt site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks
local notation "Shown" => shown site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
  smallArity smallSlots bound coverage checks
local notation "CompletedRoof" => SignatureNativeRelativeReedyRoofDiagram.roof site.input Globular input assoc cut extra
  boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage

private theorem lower (i : input.Node) : (Node i).ends false = CompletedRoof i :=
  let n := Node i
  (lower_roof site.input Globular.{u} n.over n.profile n.render n.line n.starts).trans
    (retagRender_roof site.input Globular.{u} (augment_forget Raw assoc bound cut i (Kind i)).symm (Display i))

private def leftKeeps (R : (Roofs site (geometric site host converts X) (geometric site host converts Y)).Obj) : Prop :=
  R.left.display.value.Preserves R.apex.family.kan (geometric site host converts X).family.kan

private def rightKeeps (R : (Roofs site (geometric site host converts X) (geometric site host converts Y)).Obj) : Prop :=
  R.right.display.value.Preserves R.apex.family.kan (geometric site host converts Y).family.kan


private theorem transferLeft {R S : (Roofs site (geometric site host converts X) (geometric site host converts Y)).Obj}
    (same : R = S) (keeps : leftKeeps site host converts X Y R) : leftKeeps site host converts X Y S := by
  cases same
  intro d box allowed
  exact keeps box allowed

private theorem transferRight {R S : (Roofs site (geometric site host converts X) (geometric site host converts Y)).Obj}
    (same : R = S) (keeps : rightKeeps site host converts X Y R) : rightKeeps site host converts X Y S := by
  cases same
  intro d box allowed
  exact keeps box allowed

/-- The selected upper left leg retains the actual chosen operations. -/
theorem left_preserves (i : input.Node) : (Shown i).left.display.value.Preserves
    (Shown i).apex.family.kan (geometric site host converts X).family.kan := by
  have low : leftKeeps site host converts X Y ((Node i).ends false) := by
    intro d box allowed
    exact transferLeft site host converts X Y
      (lower site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
        smallArity smallSlots bound coverage checks i).symm
      (SignatureNativeRelativeReedyRoofDiagram.left_preserves site.input Globular.{u} input assoc cut extra
        boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i) box allowed
  have high : leftKeeps site host converts X Y ((Node i).ends true) := by
    intro d box allowed
    exact low box allowed
  intro d box allowed
  exact transferLeft site host converts X Y
    (upper site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage checks i) high box allowed

/-- The selected upper right leg retains the actual chosen operations. -/
theorem right_preserves (i : input.Node) : (Shown i).right.display.value.Preserves
    (Shown i).apex.family.kan (geometric site host converts Y).family.kan := by
  have low : rightKeeps site host converts X Y ((Node i).ends false) := by
    intro d box allowed
    exact transferRight site host converts X Y
      (lower site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
        smallArity smallSlots bound coverage checks i).symm
      (SignatureNativeRelativeReedyRoofDiagram.right_preserves site.input Globular.{u} input assoc cut extra
        boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage i) box allowed
  have high : rightKeeps site host converts X Y ((Node i).ends true) := by
    intro d box allowed
    exact low box allowed
  intro d box allowed
  exact transferRight site host converts X Y
    (upper site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges)
      smallArity smallSlots bound coverage checks i) high box allowed

section Transfer

variable {X Y}

private theorem transfer {A B A' B' : (Roofs site (geometric site host converts X) (geometric site host converts Y)).Obj}
    (first : A = A') (next : B = B')
    (before : (Roofs site (geometric site host converts X) (geometric site host converts Y)).Hom A B)
    (after : (Roofs site (geometric site host converts X) (geometric site host converts Y)).Hom A' B')
    (same : HEq before after) (keeps : before.value.display.value.Preserves A.apex.family.kan B.apex.family.kan) :
    after.value.display.value.Preserves A'.apex.family.kan B'.apex.family.kan := by
  cases first
  cases next
  cases same
  intro d box allowed
  exact keeps box allowed

end Transfer

/-- Every selected upper refinement preserves the actual chosen operations
    at its source and target. -/
theorem refinement_preserves {i j : input.Node} (e : input.Edge i j) :
    (SignatureNativeTorusRelativeStationaryUpperEdges.shownRefinement site host converts X Y input assoc cut extra
      boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks e).value.display.value.Preserves
      (Shown i).apex.family.kan (Shown j).apex.family.kan := by
  let step := SignatureNativeTorusRelativeStationaryUpperEdges.actualEdge site host converts X Y input assoc cut extra
    boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks e
  intro d box allowed
  exact transfer site host converts
    (upper site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks i)
    (upper site host converts X Y input assoc cut extra boundaryLeft boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks j)
    (step.endpoints true) _
    (SignatureNativeTorusRelativeStationaryUpperEdges.upper_refinement site host converts X Y input assoc cut extra boundaryLeft
      boundaryRight (@boundaryEdges) smallArity smallSlots bound coverage checks e) (step.endpoints_preserves true) box allowed

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeStationaryUpperPreserves
