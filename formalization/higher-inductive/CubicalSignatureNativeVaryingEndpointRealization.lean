import CubicalSignatureNativeVaryingEndpointSemantics
import CubicalSignatureNativePrefixGeneratedUniformity
import CubicalSignatureCubicalElements
import CubicalSignatureSimplicialCompletedPullback
import CubicalSignatureSimplicialFibrationRecognition
import CubicalSignatureSimplicialTrivialInversion

namespace NatCubical.Glue.Sections.SignatureNativeVaryingEndpointRealization

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixGeneratedUniformity (Requirements markedArity)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixUniverseMatchingComposition (totalUniform)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeVaryingEndpointSemantics (DiagramData sectionFunctor structuralDiagram)
open SignatureNativeStructuralEndpointPullbacks (Structural)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open NatCubical.Glue.Sections.SignatureSimplicialKanRealization (evaluation)
open NatCubical.Glue.Sections.SignatureSimplicialDependentSections (pullback right left)
open NatCubical.Glue.Sections.SignatureSimplicialCompletedPullback (completedPullback completedFibration intoRestriction realizedCompletedPullback)
open NatCubical.Glue.Sections.SignatureSimplicialKanHomotopyCategory (completeMap completeMap_reads unit)
open NatCubical.Glue.Sections.SignatureSimplicialTrivialExtension (pullbackTrivial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrationRecognition (trivialOfInverted)

universe u

noncomputable section

/-- The actual simplicial nerve of the original cubical elements. -/
abbrev elements (A : Context.{u}) := Simplicial.nerve (SignatureCubicalElements.category A)

abbrev elementMap {A B : Context.{u}} (f : Map A B) : Simplicial.Map (elements A) (elements B) :=
  Simplicial.nerveMap (SignatureCubicalElements.map f)

variable {P X Y Z : Context.{u}} {a : Map X Z} {b : Map Y Z} {l : Map P X} {r : Map P Y}
  (cone : TotalPullback a b l r) (uniform : UniformFillers (over := b) Cofibrations.original)

/-- The native pullback projection has the original uniform lifts,
    using the exact pairing and unpairing of the selected endpoint cone. -/
def coneUniform : UniformFillers (over := l) Cofibrations.original :=
  UniformFillers.retract (larger := b.pullbackProjection a) {
    intoDomain := TotalPullback.pair l r cone.square
    backDomain := cone.unpack
    intoBase := Map.identityMap X
    backBase := Map.identityMap X
    intoSquare _ := rfl
    backSquare point := congrArg (fun map => map.apply point) cone.unpack_left
    domainCancel := cone.unpack_pair
    baseCancel _ := rfl } (uniform.pullback a)

private abbrev replacement := SignatureSimplicialHornCompletion.right (elementMap b)
private abbrev entered := SignatureSimplicialHornCompletion.left (elementMap b)
private abbrev replacementKan := SignatureSimplicialHornCompletion.right_kan (elementMap b)

include uniform in
private def replacementInverse : Inverse (evaluation.map (replacement (b := b))) := by
  let initial := entered (b := b)
  let map := replacement (b := b)
  let T := SignatureSimplicialKanHomotopyCategory.category
  let first := SignatureSimplicialCompletionInversion.inverseFromLifts initial
    SignatureSimplicialHornGridAttachment.basicProducts (fun test witness =>
      SignatureSimplicialHornCompletion.left_lifts (elementMap b) test (Classical.choice witness))
  let actual : Inverse (evaluation.map (elementMap b)) :=
    SignatureCubicalElements.inverse b uniform.contractedFibres nativeRealization
  have reads : T.thenDo (evaluation.map (elementMap b)) (T.id _) =
      T.thenDo (evaluation.map initial) (evaluation.map map) :=
    (T.then_id _).trans ((congrArg evaluation.map (SignatureSimplicialHornCompletion.factorizes (elementMap b)).symm).trans
      (evaluation.map_comp initial map))
  exact GuardedCarrierReflection.InvertibleSquare.bottom reads first ⟨T.id _, T.id_then _, T.id_then _⟩ actual

include cone in
private theorem squareAfterElements : (elementMap l).thenMap (elementMap a) =
    (elementMap r).thenMap (elementMap b) := congrArg elementMap cone.square

/-- The original two legs into the actual slice pullback after the right
    leg has been relatively horn-completed. -/
def intoSlicePullback : Simplicial.Map (elements P) (pullback (replacement (b := b)) (elementMap a)) where
  apply point :=
    ⟨((entered (b := b)).apply ((elementMap r).apply point), (elementMap l).apply point),
      (congrArg (fun map => map.apply ((elementMap r).apply point))
        (SignatureSimplicialHornCompletion.factorizes (elementMap b))).trans
        (congrArg (fun map => map.apply point) (squareAfterElements cone)).symm⟩
  natural shape point := Subtype.ext (Prod.ext (((elementMap r).thenMap (entered (b := b))).natural shape point)
    ((elementMap l).natural shape point))

/-- The actual native endpoint cone compares to the completed Kan
    pullback, with the original two legs determining the comparison. -/
abbrev derivedCorner := completedPullback (replacement (b := b)) (elementMap a) (replacementKan (b := b))

private abbrev completedInclusion : Simplicial.Map (pullback (replacement (b := b)) (elementMap a))
    (derivedCorner (a := a) (b := b)) :=
  (intoRestriction (replacement (b := b)) (elementMap a) (completedFibration (replacement (b := b)) (replacementKan (b := b)))
    (unit (elements X)) (completeMap (elementMap a)) (completeMap_reads (elementMap a)).symm).thenMap
      (left (right (completedFibration (replacement (b := b)) (replacementKan (b := b))).projection (completeMap (elementMap a)))
        (unit (elements X)))

def realizeCone : Simplicial.Map (elements P) (derivedCorner (a := a) (b := b)) :=
  (intoSlicePullback cone).thenMap (completedInclusion (a := a) (b := b))

include uniform in
/-- For a literal native endpoint pullback along a uniform original map,
    this actual simplicial comparison is inverted by native Kan completion. -/
def realizeConeInverse : Inverse (evaluation.map (realizeCone cone)) := by
  let q := replacement (b := b)
  let projection := right q (elementMap a)
  let T := SignatureSimplicialKanHomotopyCategory.category
  let qTrivial : SignatureSimplicialTrivialExtension.Trivial q := trivialOfInverted q (replacementKan (b := b)) (replacementInverse uniform)
  let projectionInverse := SignatureSimplicialTrivialInversion.inverseInRealization projection nativeRealization
    (pullbackTrivial q (elementMap a) qTrivial)
  let original := SignatureCubicalElements.inverse l (coneUniform cone uniform).contractedFibres nativeRealization
  have square : T.thenDo (evaluation.map (intoSlicePullback cone)) (evaluation.map projection) =
      T.thenDo (evaluation.map (Simplicial.Map.identity (elements P))) (evaluation.map (elementMap l)) :=
    (evaluation.map_comp (intoSlicePullback cone) projection).symm.trans
      ((evaluation.map_id (elements P)).symm ▸ (T.id_then (evaluation.map (elementMap l))).symm)
  let restricted := GuardedCarrierReflection.InvertibleSquare.top square
    (nativeRealization.strictInverse (Simplicial.Map.identity (elements P)) (Simplicial.Map.identity _) rfl rfl)
    projectionInverse original
  exact nativeRealization.composed restricted (realizedCompletedPullback q (elementMap a) (replacementKan (b := b)))

section Endpoint

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {entry : Endpoint S}
  (data : DiagramData (P := old) entry) {L R D : old.models.Obj} (f : old.models.Hom L D) (g : old.models.Hom R D)
  (mark : old.Marked g)

/-- At a marked prefix cone, the total map on the interpreted endpoint
    is uniform as soon as the evaluated arity map is uniform. Its
    matching lift comes from the checked structural endpoint itself. -/
def markedEndpointTotal (base : UniformFillers (over := S.change g) Cofibrations.original) :
    UniformFillers (over := (entry.change g).value) Cofibrations.original :=
  totalUniform ((sectionFunctor entry).map g) base (Classical.choice (data.marked g mark))

/-- The actual varying endpoint cone, realized as the strict pullback of
    its relatively completed simplicial model over the completed base. -/
abbrev realizedEndpointCone := realizeCone (EndpointSupport.marked old data.totals f g mark)

/-- Run the original checked arity grammar on the same marked map, then
    interpret its actual structural endpoint cone in the completed pullback. -/
def markedEndpointConeInverse (generated : Generated old.paths S) (tests : Requirements g generated) :
    Inverse (evaluation.map (realizedEndpointCone data f g mark)) :=
  realizeConeInverse (EndpointSupport.marked old data.totals f g mark)
    (markedEndpointTotal data g mark (markedArity g generated tests (old.coreMarked mark)))

end Endpoint
end
end NatCubical.Glue.Sections.SignatureNativeVaryingEndpointRealization
