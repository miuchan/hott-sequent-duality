import CubicalLexicalKanReplay
import CubicalLexicalPathReplayIdentity

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.OrdinaryReplayIdentity

open BoundSides (Dimension)
open DependentKan (Exterior)
open DependentPaths (Ambient)
open FormationCompiler (Comparison Derivation)
open LexicalSubstitution (Geometry)
open MixedSubstitution (liftDimension liftDimension_identity)
open Russell.UATransport (intervalProduct)

section FaceIdentity

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {written : LexicalSubstitution count scope.dimensionCount count scope.dimensionCount}
variable (declarations : VariableDeclarations scope) (geometry : Geometry scope scope written)

private def faceContext (first next : Face context) (pulled : next = first.pull geometry.map) : SubstitutionContext :=
  ⟨.face scope first, .face scope next, written, geometry.underFaceOf first next pulled,
    declarations.faceExtension first, declarations.faceExtension next⟩

private theorem faceMap_identity (map : geometry.map = Map.identityMap context) (face : Face context)
    (pulled : face = face.pull geometry.map) :
    (geometry.underFaceOf face face pulled).map = Map.identityMap face.context :=
  Map.equal_of_apply_eq fun site => Subtype.ext (congrArg (fun action : Map context context => action.apply site.val) map)

private theorem faceContext_admissible (syntaxEq : written = LexicalSubstitution.identity)
    (map : geometry.map = Map.identityMap context) (first next : Face context) (same : next = first)
    (pulled : next = first.pull geometry.map) : Admissible (faceContext declarations geometry first next pulled) := by
  subst next
  exact .same (.face scope first) (declarations.faceExtension first) written
    (geometry.underFaceOf first first pulled) syntaxEq (faceMap_identity geometry map first pulled)

private theorem writtenGuard_identity (syntaxEq : written = LexicalSubstitution.identity)
    (guard : Dimension scope.dimensionCount) :
    (WrittenFace.ofScoped scope (guard.subst written.dimension)).interpret = (WrittenFace.ofScoped scope guard).interpret := by
  subst written
  exact congrArg (fun word => (WrittenFace.ofScoped scope word).interpret) (Dimension.subst_identity guard)

/-- Identity substitution is closed under the actual interpreted
written face, with the same variable declarations. -/
theorem writtenFace_admissible (ctx : SubstitutionContext) (allowed : Admissible ctx)
    (guard : Dimension ctx.source.dimensionCount) : Admissible (ctx.writtenFaceBinder guard) := by
  cases allowed with
  | same scope declarations written geometry syntaxEq mapEq =>
    let first := (WrittenFace.ofScoped scope guard).interpret
    let next := (WrittenFace.ofScoped scope (guard.subst written.dimension)).interpret
    have same : next.face = first.face := congrArg Exterior.face (writtenGuard_identity (scope := scope) syntaxEq guard)
    have pulled : next.face = first.face.pull geometry.map := congrArg Exterior.face (geometry.writtenFace guard)
    exact faceContext_admissible declarations geometry syntaxEq mapEq first.face next.face same pulled

private theorem alignmentExpected {ctx : SubstitutionContext} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
    {comparison : Comparison next.type first.type ctx.geometry.map} (aligned : Aligned ctx first next comparison) :
    HEq first next := by
  cases aligned
  rfl

private theorem alignmentValueMap {ctx : SubstitutionContext} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
    {comparison : Comparison next.type first.type ctx.geometry.map} (aligned : Aligned ctx first next comparison) :
    HEq comparison.map.value (Map.identityMap first.type.family.total) := by
  cases aligned
  rename_i fixed
  exact heq_of_eq (Map.equal_of_apply_eq fixed)

private theorem alignedLiteralWall (map : geometry.map = Map.identityMap context)
    (family : Ambient context) (form : Derivation _ family) (first next : Exterior context) (same : next = first)
    (pull : next.face = first.face.pull geometry.map)
    (comparison : Comparison (family.reindex next.includeInterval) (family.reindex first.includeInterval)
      (faceContext declarations geometry first.face next.face pull).dimensionBinder.geometry.map)
    (projects : ∀ {d} (member : (family.reindex next.includeInterval).family.total.At d),
      (family.family.reindexFamilyMap first.includeInterval).value.apply (comparison.map.value.apply member) =
        (family.family.reindexFamilyMap next.includeInterval).value.apply member) :
    Aligned (faceContext declarations geometry first.face next.face pull).dimensionBinder
      ⟨_, .pull form first.includeInterval⟩ ⟨_, .pull form next.includeInterval⟩ comparison := by
  subst next
  let layer := geometry.underFaceOf first.face first.face pull
  let wallScope := Telescope.dimension (.face scope first.face)
  let wallGoal : ExpectedType (intervalProduct first.face.context) := ⟨_, .pull form first.includeInterval⟩
  have wallMap : layer.underDimension.map = Map.identityMap (intervalProduct first.face.context) :=
    (congrArg liftDimension (faceMap_identity geometry map first.face pull)).trans (liftDimension_identity _)
  have fixed : Fixed comparison := by
    intro d member
    apply (family.family.reindexLift first.includeInterval).ext
    · exact (comparison.map.over member).trans (congrArg (fun nextMap => nextMap.apply member.1) wallMap)
    · exact projects member
  exact .same wallScope (declarations.faceExtension first.face).dimensionExtension written.dimensionBinder
    layer.underDimension wallGoal comparison wallMap fixed

end FaceIdentity

set_option maxHeartbeats 700000 in
private theorem wall_align (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {firstFamily : Ambient ctx.old} {nextFamily : Ambient ctx.new}
    (firstForm : Derivation _ firstFamily) (nextForm : Derivation _ nextFamily)
    (comparison : Comparison nextFamily firstFamily ctx.dimensionBinder.geometry.map)
    (ambientAligned : Aligned ctx.dimensionBinder ⟨firstFamily, firstForm⟩ ⟨nextFamily, nextForm⟩ comparison)
    (guard : Dimension ctx.source.dimensionCount) :
    Aligned ((ctx.writtenFaceBinder guard).dimensionBinder)
      ⟨_, .pull firstForm (sourceWallExterior ctx guard).includeInterval⟩
      ⟨_, .pull nextForm (targetWallExterior ctx guard).includeInterval⟩ (wallSideComparison ctx comparison guard) := by
  cases allowed with
  | same scope declarations written geometry syntaxEq mapEq =>
    let site := sameContext scope declarations written geometry
    have expectedEq : (⟨firstFamily, firstForm⟩ : ExpectedType (intervalProduct _)) = ⟨nextFamily, nextForm⟩ :=
      eq_of_heq (alignmentExpected ambientAligned)
    obtain ⟨types, forms⟩ := (ExpectedType.mk.injEq ..).mp expectedEq
    subst nextFamily
    cases eq_of_heq forms
    let first := sourceWallExterior site guard
    let next := targetWallExterior site guard
    have same : next = first := writtenGuard_identity (scope := scope) syntaxEq guard
    have pulled : next.face = first.face.pull geometry.map := congrArg Exterior.face (geometry.writtenFace guard)
    have fixed : Fixed comparison := fun value =>
      congrArg (fun map => map.apply value) (eq_of_heq (alignmentValueMap ambientAligned))
    let side := wallSideComparison site comparison guard
    refine alignedLiteralWall declarations geometry mapEq firstFamily firstForm first next same pulled side ?_
    intro d value
    exact (@wallSideComparison_projects site firstFamily firstFamily comparison d guard value).trans (fixed _)

/-- Actual lexical whole-wall alignment for the arbitrary-host
identity policy, including the fresh composition dimension. -/
theorem kanWalls : KanWallReplayRules Admissible Aligned where
  admit ctx allowed guard := dimension_admissible _ (writtenFace_admissible ctx allowed guard)
  align := wall_align

private theorem identityWallOrder {context : Presheaf.{0}} {n m : Nat} {change : Map context context}
    (map : change = Map.identityMap context) {first : Fin n → Exterior context} {next : Fin m → Exterior context}
    (order : WallOrder change first next) : HEq next first := by
  rcases order with ⟨arity, shape⟩
  subst m
  change next = (fun row => (first row).pull change) at shape
  apply heq_of_eq
  refine shape.trans (funext fun row => ?_)
  subst change
  exact ExteriorReadback.same_of_holds (fun {_} _ => Iff.rfl)

private theorem boundaryAtEqualWalls (host : LexicalHost) {context : Presheaf.{0}} {family : Ambient context}
    {n m : Nat} {first : Fin n → Exterior context} {next : Fin m → Exterior context}
    (arity : n = m) (same : HEq next first) {test : DependentKan.BoundaryCheck first family}
    (offered : host.kanBoundary first family = some test) :
    ∃ nextTest : DependentKan.BoundaryCheck next family, host.kanBoundary next family = some nextTest := by
  subst m
  have exactFaces := eq_of_heq same
  subst next
  exact ⟨test, offered⟩

/-- For the same host, identity replay asks for exactly the same
boundary test. Rows are matched in their checked order and the ambient
alignment identifies its literal expected formation. -/
theorem kanBoundary (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {firstFamily : Ambient ctx.old} {nextFamily : Ambient ctx.new}
    {firstForm : Derivation _ firstFamily} {nextForm : Derivation _ nextFamily}
    {comparison : Comparison nextFamily firstFamily ctx.dimensionBinder.geometry.map}
    {written : LexicalWalls ctx.n ctx.source.dimensionCount} {first : WallReadings ctx.source firstForm}
    (moved : RecheckedKanWalls host ctx nextForm comparison written first)
    {test : DependentKan.BoundaryCheck (wallExteriors first) firstFamily}
    (ambientAligned : Aligned ctx.dimensionBinder ⟨firstFamily, firstForm⟩ ⟨nextFamily, nextForm⟩ comparison)
    (offered : host.kanBoundary (wallExteriors first) firstFamily = some test) :
    ∃ nextTest : DependentKan.BoundaryCheck (wallExteriors moved.reading) nextFamily,
      host.kanBoundary (wallExteriors moved.reading) nextFamily = some nextTest := by
  cases allowed with
  | same scope declarations writtenSub geometry syntaxEq mapEq =>
    have expectedEq : (⟨firstFamily, firstForm⟩ : ExpectedType (intervalProduct _)) = ⟨nextFamily, nextForm⟩ :=
      eq_of_heq (alignmentExpected ambientAligned)
    have families : firstFamily = nextFamily := congrArg ExpectedType.type expectedEq
    subst nextFamily
    exact boundaryAtEqualWalls host moved.order.arity (identityWallOrder mapEq moved.order) offered

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.OrdinaryReplayIdentity
