import CubicalSignatureNativeCheckedArityTransport
import CubicalSignatureNativePrefixCompatibilityUniformityObstruction
import CubicalSignatureNativePrefixCodeLineUnitPullbacks
import CubicalSignatureSimplicialZeroBoundary

namespace NatCubical.Glue.Sections.SignatureNativeCheckedArityUniformityObstruction

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureKaposiKovacsSyntax (Scope Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (external Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite)
open SignatureNativeCompatibilityWeakEquivalenceObstruction
  (declaration compatibility generated collapse collapse_marked change_not_uniform sourceModel targetModel source_empty target_inhabited)
open SignatureNativePrefixCodeLineUnitPullbacks (unitEndpoint unit_ext)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativeCheckedArityTransport (UniformArity)
open SignatureNativePrefixGeneratedUniformity (Requirements markedArity)
open SignatureNativeVaryingEndpointSemantics (structuralDiagram)
open SignatureNativeStructuralEndpointPullbacks (Structural)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)

universe u

noncomputable section

private abbrev old := declaration.next
private abbrev unitContext : Context.{0} := onePoint.{1}
private abbrev scope := Scope.empty unitContext

private def unitRead : Morphism compatibility (external old.paths unitContext) where
  map _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  natural _ := rfl
  preserves _ := rfl

/-- The actual empty-to-inhabited compatibility input has a legitimate
    chart in the original empty lexical scope. -/
def obstructedSite : Site old.paths scope where
  input := compatibility
  generated := generated
  parameter := unitRead
  chart X := unitRead.map X
  over _ := rfl

private abbrev next := old.adjoinUniverse obstructedSite.input
private abbrev endpoint := unitEndpoint compatibility

/-- Retain the actual marked collapse through a fresh universe with unit
    chosen families. The new relative matching map is Cartesian. -/
def liftedCollapse := interpretedArrow endpoint collapse

private def liftedCartesian : (endpoint.change collapse).Lift where
  lift point _ _ := ⟨point, PUnit.unit⟩
  lift_parameter _ _ _ := rfl
  lift_value _ _ reads := unit_ext reads.symm
  ext same _ := unit_ext same

theorem liftedMarked : next.Marked liftedCollapse :=
  ⟨collapse_marked, ⟨SignatureNativePrefixCartesianEndpoints.matchingUniform endpoint collapse liftedCartesian⟩⟩

/-- An actual checked fresh endpoint, not an opaque host interpretation. -/
def reachedCode (host : Host.{0}) : CodeDerivation (P := next) host (freshSite obstructedSite) (.variable 0) :=
  .fresh obstructedSite

theorem structuralReached (host : Host.{0}) : Structural (reachedCode host) := trivial

/-- The marked endpoint section, terminal and literal matching-cone proofs
    are still generated for this originally checked fresh variable. -/
def reachedDiagram (host : Host.{0}) := structuralDiagram (reachedCode host) (structuralReached host)

/-- Uniformity is impossible for the original checked input arity, not
    just for a chosen derivation of generated-arity requirements. -/
theorem reachedArity_not_uniform : ¬ UniformArity (P := next) (freshSite obstructedSite).input :=
  fun all => change_not_uniform (all liftedCollapse liftedMarked)

private theorem generatedTestsGiveUniform {B : Context.{u}} {P : Prefix B} {S : SignatureNativePrefixExpressions.Shape P.paths}
    {X Y : P.models.Obj} (f : P.models.Hom X Y) (mark : P.Marked f)
    (formed : SignatureNativePrefixExactExpressions.Generated P.paths S) :
    Nonempty (Requirements f formed) → Nonempty (UniformFillers (over := S.change f) Cofibrations.original) := by
  rintro ⟨evidence⟩
  exact ⟨markedArity f formed evidence (P.coreMarked mark)⟩

/-- Consequently neither orientation of a generated compatibility can
    supply the required lift for this marked arrow at the actual checked site. -/
theorem reachedRequirements_fail : ¬ Nonempty (Requirements liftedCollapse (freshSite obstructedSite).generated) :=
  fun available => change_not_uniform
    (generatedTestsGiveUniform (P := next) liftedCollapse liftedMarked (freshSite obstructedSite).generated available)


open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialKanRealization (evaluation)
open NatCubical.Glue.Sections.SignatureSimplicialZeroBoundary (cancelDiscrete)
open SignatureNativeVaryingEndpointRealization (elements elementMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

/-- The reached arity fails even the native realized weak-equivalence test.
    Two discrete labels on the inhabited target agree on the empty source;
    cancellation under an inverse would make the labels equal at a vertex. -/
theorem reachedArity_not_inverted :
    ¬ Nonempty (Inverse (evaluation.map (elementMap ((freshSite obstructedSite).input.change liftedCollapse)))) := by
  rintro ⟨inverted⟩
  let label0 : Simplicial.Map (elements (compatibility.space targetModel)) (Simplicial.constant (ULift.{1} Bool)) :=
    ⟨fun _ => ⟨false⟩, fun _ _ => rfl⟩
  let label1 : Simplicial.Map (elements (compatibility.space targetModel)) (Simplicial.constant (ULift.{1} Bool)) :=
    ⟨fun _ => ⟨true⟩, fun _ _ => rfl⟩
  let arrow := elementMap (compatibility.change collapse)
  have agrees : arrow.thenMap label0 = arrow.thenMap label1 :=
    Simplicial.Map.ext fun point => (source_empty (point.obj 0).2).elim
  have equal := cancelDiscrete arrow inverted agrees
  let vertex : (elements (compatibility.space targetModel)).grade 0 :=
    (Simplicial.vertex (D := SignatureCubicalElements.category (compatibility.space targetModel)) ⟨0, target_inhabited 0⟩).apply (n := 0) PUnit.unit
  exact Bool.noConfusion (congrArg (fun map => (map.apply vertex).down) equal)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedArityUniformityObstruction
