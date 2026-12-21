import CubicalSignatureNativeTorusRelativeRecordedFlagImage
import CubicalSignatureNativeTorusPreservingFlagComparison

namespace NatCubical.Glue.Sections.SignatureNativeTorusPreservingFlagImage

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureSubdivisionBoundaryAnchor (Flag OnBoundary inverseShape)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedHomotopyZigzags (SimplicialZigzag)
open PrincipalMatching (SortCategory)
open SignatureNativeTorusRelativeRecordedFlagImage (upper_eq input_to_recorded)

universe u
noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false

private abbrev D := @SignatureNativeCheckedTorusFifthStrict.Native.diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))
  {V : Type (u+1)} (precedes : V → V → Prop) (boundary : V → Bool)
  (input : Functor (SignatureSubdivisionBoundaryAnchor.category precedes)
    (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (cut extra : Nat) (boundaryBound : ∀ i : Flag precedes, OnBoundary boundary i → i.vertices.length < cut)
  (lengthBound : ∀ i : Flag precedes, i.vertices.length < extra)


variable (boundaryLeft : ∀ j : Flag precedes, OnBoundary boundary j →
    (input.obj j).left.display.value.Preserves (input.obj j).apex.family.kan (geometric site host converts X).family.kan)
  (boundaryRight : ∀ j : Flag precedes, OnBoundary boundary j →
    (input.obj j).right.display.value.Preserves (input.obj j).apex.family.kan (geometric site host converts Y).family.kan)
  (boundaryEdges : ∀ {j k : Flag precedes} (edge : (inverseShape precedes).Edge j k), OnBoundary boundary j →
    (input.map ((inverseShape precedes).arrow edge)).value.display.value.Preserves
      (input.obj j).apex.family.kan (input.obj k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (checks : ∀ i : Flag precedes, OnBoundary boundary i → ChecksJ site host converts (input.obj i).apex)


private abbrev view := SignatureNativeCheckedTorusRecordedRoofView.geometric site host converts X Y

private abbrev forgetting := SignatureNativeTorusPreservingFlagComparison.forget_reads site host converts X Y
  precedes boundary input cut extra boundaryBound lengthBound boundaryLeft boundaryRight (@boundaryEdges) smallArity checks

private abbrev throughGeometry := congrArg (fun F => F.comp (view site host converts X Y))
  (forgetting site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
    boundaryLeft boundaryRight (@boundaryEdges) smallArity checks)

/-- The actual preserving native upper diagram renders the stationary
    upper diagram on every flag and refinement. -/
abbrev reads := (throughGeometry site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
    boundaryLeft boundaryRight (@boundaryEdges) smallArity checks).trans
  (upper_eq site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
    boundaryLeft boundaryRight (@boundaryEdges) smallArity checks).symm

private theorem retagComparison {J C : SortCategory} {input first next : Functor J C} (same : first = next)
    (paths : SimplicialZigzag input first) : SimplicialZigzag input next := by
  cases same
  exact paths

/-- The whole input is related to the preserving native output by the same
    simplicial zigzag after strict forgetting and rendering. -/
abbrev homotopy := retagComparison
  (throughGeometry site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
    boundaryLeft boundaryRight (@boundaryEdges) smallArity checks).symm
  (input_to_recorded site host converts X Y precedes boundary input cut extra boundaryBound lengthBound
    boundaryLeft boundaryRight (@boundaryEdges) smallArity checks)

end
end NatCubical.Glue.Sections.SignatureNativeTorusPreservingFlagImage
