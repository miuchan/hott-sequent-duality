import CubicalSignatureNativePathArityRealization
import CubicalSignatureNativePrefixPathCompatibilityExample
import CubicalSignatureNativeCheckedArityUniformityObstruction

namespace NatCubical.Glue.Sections.SignatureNativeReachedPathArity

open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativePrefixExpressions (Morphism indices totals)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixPathCompatibility (withPath request observe parts observationMatchingUniform includeStrict)
open SignatureNativePrefixGeneratedUniformity (Native Requirements markedArity)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite)
open SignatureNativePrefixCodeLineUnitPullbacks (unitEndpoint unit_ext)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativeStructuralEndpointPullbacks (Structural)
open SignatureNativeCheckedArityTransport (UniformArity realizedOfUniform)
open SignatureNativeVaryingEndpointSemantics (structuralDiagram)
open SignatureNativeCompatibilityWeakEquivalenceObstruction
  (declaration endpoint sourceModel targetModel collapse collapse_marked source_empty)
open SignatureNativePathArityRealization (toPoint comparison comparisonInverse changeInverse)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeVaryingEndpointRealization (elementMap elements realizedEndpointCone)
open NatCubical.Glue.Sections.SignatureSimplicialKanRealization (evaluation)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialZeroBoundary (cancelDiscrete)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)

noncomputable section

private abbrev old := declaration.next
private abbrev input := withPath (endpoint false) (endpoint true)

private def formed : Generated old.paths input :=
  .compatible (request (endpoint false) (endpoint true)) (observe (totals old.paths))
    (.products (parts (indices old.paths) (indices old.paths)) fun
      | ⟨false⟩ => .index
      | ⟨true⟩ => .index)
    (.paths .total)
    (.products (fun _ => totals old.paths) fun _ => .total)

private def readPoint : Morphism input (SignatureNativePrefixExpressions.external old.paths onePoint.{1}) where
  map X := toPoint (input.space X)
  natural _ := rfl
  preserves _ := rfl

/-- A generated lexical site over the same guarded declarations, retaining
    the full witness of compatibility between their actual named endpoints. -/
def pathSite : Site old.paths (Scope.empty onePoint.{1}) where
  input := input
  generated := formed
  parameter := readPoint
  chart X := readPoint.map X
  over _ := rfl

private abbrev baseFill {X Y : old.models.Obj} {f : old.models.Hom X Y} (mark : old.Marked f) :=
  Native.ofMarked f (old.coreMarked mark)

private def totalFill {X Y : old.models.Obj} {f : old.models.Hom X Y} (mark : old.Marked f) :
    UniformFillers (over := (totals old.paths).change f) Cofibrations.original :=
  let base := baseFill mark
  base.relative.compose (base.index.pullback (old.carrier.obj Y).projection.value)

/-- Each generated requirement of the new site is produced by the actual
    mark, including the relative lift at its signed endpoint observation. -/
def requirements {X Y : old.models.Obj} (f : old.models.Hom X Y) (mark : old.Marked f) :
    Requirements f pathSite.generated :=
  .inl ⟨(fun | ⟨false⟩ => PUnit.unit | ⟨true⟩ => PUnit.unit), observationMatchingUniform f (totalFill mark)⟩

theorem arityUniform : UniformArity (P := old) pathSite.input :=
  fun f mark => ⟨markedArity f pathSite.generated (requirements f mark) (old.coreMarked mark)⟩

private abbrev next := old.adjoinUniverse pathSite.input

/-- The well-formed fresh variable reached at the new path-valued site. -/
def reachedCode (host : Host.{0}) : CodeDerivation (P := next) host (freshSite pathSite) (.variable 0) :=
  .fresh pathSite

/-- Its original chosen pullbacks, endpoint section and terminal proof
    are still produced by the checked structural compiler. -/
def reachedDiagram (host : Host.{0}) := structuralDiagram (reachedCode host) (show Structural (reachedCode host) from trivial)

/-- The result still holds after actual universe installation: every mark
    acts uniformly on the fresh site's reached arity. -/
theorem reachedArityUniform : UniformArity (P := next) (freshSite pathSite).input :=
  fun f mark => arityUniform f.old mark.1

private def targetCommon : UniformFillers (over := toPoint ((totals old.paths).space targetModel)) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap onePoint.{1}) {
    intoDomain := toPoint _
    backDomain := ⟨fun _ => ⟨PUnit.unit, PUnit.unit⟩, fun _ _ => rfl⟩
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel := by
      intro d point
      rcases point with ⟨⟨⟨⟩, ⟨⟩⟩⟩
      rfl
    baseCancel _ := rfl } (UniformFillers.identity _ Cofibrations.original)

private def sourceCommon : UniformFillers (over := toPoint ((totals old.paths).space sourceModel)) Cofibrations.original :=
  (totalFill collapse_marked).compose targetCommon

/-- Both models of the actual collapse compute the signed completed Kan
    pullback using their original endpoint names. -/
def sourceComparisonInverse :
    Inverse (evaluation.map (comparison (endpoint false) (endpoint true) sourceModel)) :=
  comparisonInverse _ _ _ sourceCommon

def targetComparisonInverse :
    Inverse (evaluation.map (comparison (endpoint false) (endpoint true) targetModel)) :=
  comparisonInverse _ _ _ targetCommon

/-- The actual guarded collapse is inverted on the new reached arity. -/
def collapseInverse :
    Inverse (evaluation.map (elementMap (pathSite.input.change collapse))) :=
  changeInverse _ _ collapse (baseFill collapse_marked).index (baseFill collapse_marked).index (totalFill collapse_marked)

/-- After retaining the new arity, all actual marked cones of the checked
    fresh endpoint compare to completed Kan pullbacks. -/
def reachedConeInverse (host : Host.{0}) {L R D : next.models.Obj}
    (f : next.models.Hom L D) (g : next.models.Hom R D) (mark : next.Marked g) :
    Inverse (evaluation.map (realizedEndpointCone (reachedDiagram host) f g mark)) :=
  realizedOfUniform (reachedDiagram host) f g mark reachedArityUniform

private def liftedCollapse := interpretedArrow (unitEndpoint pathSite.input) collapse

private def liftedCartesian : ((unitEndpoint pathSite.input).change collapse).Lift where
  lift point _ _ := ⟨point, PUnit.unit⟩
  lift_parameter _ _ _ := rfl
  lift_value _ _ reads := unit_ext reads.symm
  ext same _ := unit_ext same

private theorem liftedMarked : next.Marked liftedCollapse :=
  ⟨collapse_marked, ⟨SignatureNativePrefixCartesianEndpoints.matchingUniform _ _ liftedCartesian⟩⟩

/-- The same native collapse after the actual fresh universe installation
    is marked and inverted on its reached arity. -/
def reachedCollapseInverse :
    Inverse (evaluation.map (elementMap ((freshSite pathSite).input.change liftedCollapse))) :=
  SignatureCubicalElements.inverse ((freshSite pathSite).input.change liftedCollapse)
    (Classical.choice (reachedArityUniform liftedCollapse liftedMarked)).contractedFibres
    NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction.nativeRealization

/-- At the original source, adjoining the whole compatible path changes
    the realised arity. Two discrete labels separate the repaired source
    even after completion while agreeing on the empty strict source. -/
theorem sourceStrictComparison_not_inverted :
    ¬ Nonempty (Inverse (evaluation.map (elementMap ((includeStrict (endpoint false) (endpoint true)).map sourceModel)))) := by
  rintro ⟨inverted⟩
  let label0 : Simplicial.Map (elements (input.space sourceModel)) (Simplicial.constant (ULift.{1} Bool)) :=
    ⟨fun _ => ⟨false⟩, fun _ _ => rfl⟩
  let label1 : Simplicial.Map (elements (input.space sourceModel)) (Simplicial.constant (ULift.{1} Bool)) :=
    ⟨fun _ => ⟨true⟩, fun _ _ => rfl⟩
  let arrow := elementMap ((includeStrict (endpoint false) (endpoint true)).map sourceModel)
  have agrees : arrow.thenMap label0 = arrow.thenMap label1 :=
    Simplicial.Map.ext fun point => (source_empty (point.obj 0).2).elim
  have equal := cancelDiscrete arrow inverted agrees
  let point := SignatureNativePrefixPathCompatibilityExample.sourcePoint 0
  let vertex : (elements (input.space sourceModel)).grade 0 :=
    (Simplicial.vertex (D := SignatureCubicalElements.category (input.space sourceModel)) ⟨0, point⟩).apply (n := 0) PUnit.unit
  exact Bool.noConfusion (congrArg (fun map => (map.apply vertex).down) equal)

end
end NatCubical.Glue.Sections.SignatureNativeReachedPathArity
