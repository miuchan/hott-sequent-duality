import CubicalSignatureNativeGuardedStationaryMatchingRetract
import CubicalSignatureNativeNonSingletonEndpointUniformExample
import CubicalSignatureNativePrefixBoundaryGeometry
import CubicalSignatureNativeGuardedCompletedCommaTerminal
import CubicalSignatureNativeGuardedReedyRoofComparison
import CubicalSignatureNativeGuardedRealizedRoofProjection
import CubicalSignatureCubicalElementRealization

namespace NatCubical.Glue.Sections.SignatureNativeGuardedStationaryAdjacentObstruction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite freshEndpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativePrefixEndpointTotals (ofExact)
open SignatureNativePrefixEndpointPathNames (ofExactPaths)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof TerminalFibres terminalArrow legMap jointMap)
open SignatureNativeGuardedChoiceProjection (Strict stationaryFunctor)
open SignatureNativeGuardedRefinementChoices (matching)
open SignatureNativeGuardedStationaryMatchingRetract (reflectJoint)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeNonSingletonEndpointUniformExample
  (withLabels withUnit collapse collapse_marked selectFalse selectFalse_no_relative_uniform unitContraction)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)
open OperationalHypercovers (Cocycle)
open SignatureCocycleNerveInitiality (Contraction)
open PrincipalMatching (SortCategory)
open SignatureSimplicialRealization (Realization)

universe v w

noncomputable section

private abbrev base : Context.{0} := onePoint.{1}
private abbrev original := Prefix.native base
private abbrev scope := Scope.empty base

private def site : Site original.paths scope where
  input := external original.paths base
  generated := .fixed base
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

private abbrev old := original.adjoinUniverse site.input
private abbrev entry := freshEndpoint site
private theorem exactPaths : ExactPaths entry := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
private abbrev motion := ofExact entry exactPaths
private abbrev names := ofExactPaths entry exactPaths
private abbrev face := SignatureNativePrefixBoundarySystems.empty base

private def rule : Rule entry motion where
  profile := base
  input := (freshSite site).input
  parameter := (freshSite site).parameter
  face := face
  result := Morphism.id _
  boundary := {
    map _ := ⟨fun point => (Extent.empty_elim point.property).elim, fun point _ => (Extent.empty_elim point.property).elim⟩
    natural _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim
    preserves _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim }
  describes := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim)

private abbrev seed := original.terminal.obj
private abbrev unit := withUnit site seed
private abbrev labels := withLabels site seed

private def centre : Model rule where
  old := unit
  value := (unitContraction base).centre
  over := rfl
  onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

def first : EarlierRoof (old := old) (rule := rule) centre centre := ⟨unit, old.models.id unit, old.models.id unit, old.identityMarked unit⟩
def next : EarlierRoof (old := old) (rule := rule) centre centre := ⟨labels, collapse site seed, collapse site seed, collapse_marked site seed⟩

private theorem collapse_select : old.models.thenDo (selectFalse site seed) (collapse site seed) = old.models.id unit := by
  apply SignatureNativePrefixUniverseModels.Arrow.ext
  · exact original.models.id_then _
  · apply Map.equal_of_apply_eq
    rintro d ⟨point, tag⟩
    cases tag
    rfl

/-- Both left legs are original marks. The refinement includes one
    selected label in the other apex while retaining both strict legs. -/
def adjacent : Cocycle.Refinement old.Marked first next := ⟨selectFalse site seed, collapse_select, collapse_select⟩

private abbrev stationary := stationaryFunctor (old := old) (rule := rule) centre centre

private def supported : old.Supported (freshSite site).input :=
  original.universe_weaken_supported (original.generated_supported site.generated)

private def outputSupport : EndpointSupport old entry :=
  original.universe_total_supported (original.generated_supported site.generated)

private def markedOutput {X : old.models.Obj} (f : old.models.Hom X centre.old) (cover : old.Marked f) :
    UniformFillers (over := legMap centre f) Cofibrations.original := Classical.choice cover.2

/-- This original adjacent pair satisfies the geometric requirements
    for each of its completed vertex choices, including the selected
    result contraction at the fixed target and the original marks. -/
def vertexFills (roof : EarlierRoof (old := old) (rule := rule) centre centre) :
    UniformFillers (over := jointMap (old := old) (rule := rule) centre centre (stationary.obj roof)) Cofibrations.original :=
  SignatureNativeGuardedStationaryChoices.jointUniform (old := old) (rule := rule) supported outputSupport centre centre names markedOutput
    (unitContraction base) roof

/-- Stationary completion does not repair the actual adjacent joint
    comparison, even though both completed vertex spaces have uniform
    joint fills. The requested true label is absent from the original
    strict refinement. -/
theorem missing_adjacent :
    ¬ Nonempty (UniformFillers (over := matching (stationary.map adjacent)) Cofibrations.original) := by
  rintro ⟨completed⟩
  exact selectFalse_no_relative_uniform site seed PUnit.unit ⟨reflectJoint (old := old) (rule := rule) centre centre adjacent completed⟩

private def terminalFibres : TerminalFibres rule old.terminal.obj :=
  TerminalFibres.ofInverse rule old.terminal.obj (unitContraction base).centre rfl
    (Map.equal_of_apply_eq fun ⟨point, value⟩ => by cases value; rfl)

private theorem terminalMarked : old.Marked (terminalArrow rule old.terminal terminalFibres centre).old := by
  change old.Marked (old.terminal.arrow old.terminal.obj)
  exact (old.terminal.unique (old.models.id old.terminal.obj)) ▸ old.identityMarked old.terminal.obj

/-- The full strict guarded nerve in the same example does contract.
    The obstructed stationary adjacency is a failure of the uniform
    filling criterion, even when the actual strict outgoing nerve to
    this target is contractible. -/
def strictRoofContraction : Contraction (Strict (old := old) (rule := rule) centre centre) :=
  SignatureNativeGuardedCompletedCommaTerminal.contractionAtTerminal supported outputSupport centre centre terminalFibres terminalMarked

theorem strict_contraction_without_stationary_fills :
    Nonempty (Contraction (Strict (old := old) (rule := rule) centre centre)) ∧
    ¬ Nonempty (UniformFillers (over := matching (stationary.map adjacent)) Cofibrations.original) :=
  ⟨⟨strictRoofContraction⟩, missing_adjacent⟩

open SignatureNativeRoofResolutionGeometry (Geometry universeStep)
open SignatureNativePrefixPathSquareAction (Square)
open SignatureNativeGeneratedPathSquares (Compatible)

private def geometry : Geometry old := universeStep (SignatureNativeRoofResolutionGeometry.native base) site.generated

private theorem sourceSquare {X Y U V : old.models.Obj} {f : old.models.Hom X Y} {g : old.models.Hom U V}
    (square : Square old f g) : Compatible f g square.target (geometry.square.map square) rule.input :=
  geometry.square.generatedMotion square (freshSite site).generated

private theorem outputSquare {X Y U V : old.models.Obj} {f : old.models.Hom X Y} {g : old.models.Hom U V}
    (square : Square old f g) : Compatible f g square.target (geometry.square.map square)
    (SignatureNativePrefixEndpointTotals.total entry motion) :=
  SignatureNativePrefixUniversePathSquareAction.declared_motion
    (SignatureNativeRoofResolutionGeometry.native base).square site.generated square

/-- The false-selection example satisfies the resolved lifting test
    over actual marked jointly fibrant earlier simplices in every
    ordinal degree. -/
def resolvedProjection (length : Nat) :=
  SignatureNativeGuardedReedyRoofComparison.completedProjection (P := old) (rule := rule) centre centre names supported outputSupport
    (fun _ mark => Classical.choice mark.2) (unitContraction base) length

/-- Every marked-inclusion comma in every exterior rank has its
    original strict contraction for this same example. -/
def resolvedGuardedComma (rank : Nat) :=
  SignatureNativeGuardedReedyRoofComparison.guardedComma centre centre names terminalFibres supported outputSupport
    geometry sourceSquare outputSquare rank

/-- The new comparison inverts the actual forgetful functor even in
    this example where the original stationary adjacency fails. -/
def resolvedNerveInverse {T : SortCategory.{v,w}} (eval : Realization.{1,v,w} T) :=
  SignatureNativeGuardedRealizedRoofProjection.realizedInverse (P := old) (rule := rule)
    centre centre names terminalFibres supported outputSupport
    geometry (SignatureCubicalElementRealization.canonical eval) sourceSquare outputSquare
    (fun _ mark => Classical.choice mark.2) (unitContraction base)

end
end NatCubical.Glue.Sections.SignatureNativeGuardedStationaryAdjacentObstruction
