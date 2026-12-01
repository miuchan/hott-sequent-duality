import CubicalLexicalOrdinaryReplayIdentity
import CubicalLexicalPathReplay
import CubicalLexicalReplayContext

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.OrdinaryReplayIdentity

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open BoundSides (Dimension)
open ExpectedType (StandardPathHead)
open DependentPaths (Ambient Endpoints line endpointSite endpointComparison endpointComparison_projects
  formPath declaredPathComparison declaredPathComparison_value)
open MixedSubstitution (liftDimension liftDimension_identity)

variable {context : Presheaf.{0}} {scope : Telescope context count}

private def identityComparison (type : Small context) {change : Map context context}
    (identity : change = Map.identityMap context) : Comparison type type change :=
  identity.symm ▸ ⟨FamilyMap.identityFamily type.family.projection,
    FamilyMap.identityLift type.family.projection, FamilyMap.identity_preserves type.kan⟩

private theorem identityComparison_fixed (type : Small context) {change : Map context context}
    (identity : change = Map.identityMap context) : Fixed (identityComparison type identity) := by
  subst change
  exact fun _ => rfl

theorem alignedMap {ctx : SubstitutionContext} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
    {comparison : Comparison next.type first.type ctx.geometry.map} (aligned : Aligned ctx first next comparison) :
    HEq comparison.map.value (Map.identityMap first.type.family.total) := by
  cases aligned
  rename_i fixed
  exact heq_of_eq (Map.equal_of_apply_eq fixed)

private theorem dimensionMap {change : Map context context} (identity : change = Map.identityMap context) :
    liftDimension change = Map.identityMap (Russell.UATransport.intervalProduct context) :=
  (congrArg liftDimension identity).trans (liftDimension_identity context)

/-- The identity policy is closed under the actual interval binder. -/
theorem dimension_admissible (ctx : SubstitutionContext) (allowed : Admissible ctx) : Admissible ctx.dimensionBinder := by
  cases allowed with
  | same scope declarations written geometry syntaxEq mapEq =>
    exact .same (.dimension scope) declarations.dimensionExtension written.dimensionBinder geometry.underDimension
      ((congrArg LexicalSubstitution.dimensionBinder syntaxEq).trans LexicalSubstitution.dimensionBinder_identity)
      (dimensionMap mapEq)

private theorem endpointFixed {family : Ambient context} {change : Map context context}
    (mapEq : change = Map.identityMap context) (ambient : Comparison family family (liftDimension change))
    (ambientFixed : Fixed ambient) (side : Bool) : Fixed (endpointComparison change ambient side) := by
  intro d value
  let endpoint := endpointComparison change ambient side
  apply (family.family.reindexLift (endpointSite context side)).ext
  · exact (endpoint.map.over value).trans (congrArg (fun map => map.apply value.1) mapEq)
  · exact (endpointComparison_projects change ambient side value).trans (ambientFixed _)

private theorem fixedSection {type : Small context} {change : Map context context}
    (mapEq : change = Map.identityMap context) (comparison : Comparison type type change) (fixed : Fixed comparison)
    (member : Section type) : Section.Compares comparison member member := by
  intro d atSite
  exact (fixed _).trans (congrArg (fun map => member.member.apply (map.apply atSite)) mapEq.symm)

private theorem declaredPathFixed {family : Ambient context} {change : Map context context}
    (mapEq : change = Map.identityMap context) (ambient : Comparison family family (liftDimension change))
    (ambientFixed : Fixed ambient) (ends : Endpoints family)
    (same : ∀ side, Section.Compares (endpointComparison change ambient side) (ends side) (ends side)) :
    Fixed (declaredPathComparison change ambient ends ends same) := by
  intro d value
  let comparison := declaredPathComparison change ambient ends ends same
  have indices : (comparison.map.value.apply value).1 = value.1 :=
    (comparison.map.over value).trans (congrArg (fun map => map.apply value.1) mapEq)
  exact Sigma.ext indices (PathLine.Member.heq_value indices
    ((declaredPathComparison_value change ambient ends ends same value).trans (ambientFixed _)))

private theorem endpointsFromLine {family : Ambient context} {first next : Endpoints family}
    (same : line first = line next) : first = next := by
  funext side
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  apply (family.family.reindexLift (endpointSite context side)).ext
  · exact ((first side).indexed site).trans ((next side).indexed site).symm
  · exact congrArg (fun (data : PathLine context family.family.projection) => (data.endpoint side).apply site) same

private inductive PathPieces (context : Presheaf.{0})
  | head {ambientContext : Presheaf.{0}} {family : Small ambientContext}
      (form : Derivation ambientContext family) (data : PathLine context family.family.projection)

private def pathPieces : {type : Small context} → Derivation context type → Option (PathPieces context)
  | _, .path form data => some (.head form data)
  | _, _ => none

private theorem formedHeads_eq {first next : Ambient context}
    (form : Derivation _ first) (nextForm : Derivation _ next) (ends : Endpoints first) (nextEnds : Endpoints next)
    (same : (⟨_, formPath form ends⟩ : ExpectedType context) = ⟨_, formPath nextForm nextEnds⟩) :
    HEq (StandardPathHead.formed form ends) (StandardPathHead.formed nextForm nextEnds) := by
  have picked := congrArg (fun (expected : ExpectedType context) => pathPieces expected.form) same
  change some (PathPieces.head form (line ends)) = some (PathPieces.head nextForm (line nextEnds)) at picked
  have heads := Option.some.inj picked
  injection heads with _ typeEq formEq lineEq
  subst next
  have sameForm := eq_of_heq formEq
  have sameEnds := endpointsFromLine (eq_of_heq lineEq)
  subst nextForm
  subst nextEnds
  exact HEq.rfl

private theorem heads_eq {left right : ExpectedType context}
    (first : StandardPathHead left) (next : StandardPathHead right) (same : left = right) : HEq first next := by
  cases first
  cases next
  exact formedHeads_eq _ _ _ _ same

/-- A canonical head is determined by its expected formation. Equal
expected formations and agreement on head availability therefore give
literal equality of the complete lexical type readings. -/
theorem typeReading_eq_of_presence {first next : TypeReading context}
    (same : first.expected = next.expected) (present : first.canonicalPath.isSome = next.canonicalPath.isSome) :
    first = next := by
  cases first with
  | mk firstExpected firstHead =>
    cases next with
    | mk nextExpected nextHead =>
      change firstExpected = nextExpected at same
      subst nextExpected
      cases firstHead <;> cases nextHead
      · rfl
      · cases present
      · cases present
      · rename_i first next
        exact congrArg (fun head => TypeReading.mk firstExpected (some head)) (eq_of_heq (heads_eq first next rfl))


/-- An actual Path introduction replays under identity for an arbitrary
host when its source and target request the same type reading, including
its optional canonical Path head, and the source query offered a test. -/
theorem pathIntroduction (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
    (comparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map)
    {family : Ambient ctx.old} {form : Derivation _ family} {ends : Endpoints family}
    {site : IntroductionSite goal.expected ⟨_, formPath form ends⟩}
    (aligned : Aligned ctx goal.expected nextGoal.expected comparison) (sameGoal : HEq goal nextGoal)
    (selected : choosePath host goal = some ⟨_, site, .formed form ends⟩)
    {test : DependentPaths.BoundaryCheck family} (offered : host.pathBoundary family = some test) :
    ∃ across : PathAbstractionAcross host ctx comparison form ends site,
      Aligned ctx.dimensionBinder ⟨family, form⟩ ⟨across.nextFamily, across.nextForm⟩ across.ambient := by
  cases allowed with
  | same scope declarations written geometry syntaxEq mapEq =>
    have goalEq := eq_of_heq sameGoal
    subst nextGoal
    have fixedMap : comparison.map.value = Map.identityMap goal.expected.type.family.total := eq_of_heq (alignedMap aligned)
    let movedMap := dimensionMap mapEq
    let ambient := identityComparison family movedMap
    have ambientFixed : Fixed ambient := identityComparison_fixed _ movedMap
    have endpoints : ∀ side, Section.Compares (endpointComparison geometry.map ambient side) (ends side) (ends side) :=
      fun side => fixedSection mapEq _ (endpointFixed mapEq ambient ambientFixed side) (ends side)
    let pathCmp := declaredPathComparison geometry.map ambient ends ends endpoints
    have pathFixed : Fixed pathCmp := declaredPathFixed mapEq ambient ambientFixed ends endpoints
    have finish : IntroductionComparison (sameContext scope declarations written geometry) site site pathCmp comparison := by
      intro d value
      exact (congrArg (fun map => map.apply (site.conversion.forward.value.apply value)) fixedMap).trans
        (congrArg site.conversion.forward.value.apply (pathFixed value)).symm
    refine ⟨⟨family, form, ends, site, selected, ambient, endpoints, test, offered, finish⟩, ?_⟩
    exact .same (.dimension scope) declarations.dimensionExtension written.dimensionBinder geometry.underDimension
      ⟨family, form⟩ ambient movedMap (fun value => ambientFixed value)

theorem alignedExpected {ctx : SubstitutionContext} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
    {comparison : Comparison next.type first.type ctx.geometry.map} (aligned : Aligned ctx first next comparison) :
    HEq first next := by
  cases aligned
  rfl

/-- It suffices that the source and target both carry a canonical Path
witness or both omit it. The witness itself is determined by formation. -/
theorem pathIntroduction_of_presence (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
    (comparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map)
    {family : Ambient ctx.old} {form : Derivation _ family} {ends : Endpoints family}
    {site : IntroductionSite goal.expected ⟨_, formPath form ends⟩}
    (aligned : Aligned ctx goal.expected nextGoal.expected comparison)
    (present : goal.canonicalPath.isSome = nextGoal.canonicalPath.isSome)
    (selected : choosePath host goal = some ⟨_, site, .formed form ends⟩)
    {test : DependentPaths.BoundaryCheck family} (offered : host.pathBoundary family = some test) :
    ∃ across : PathAbstractionAcross host ctx comparison form ends site,
      Aligned ctx.dimensionBinder ⟨family, form⟩ ⟨across.nextFamily, across.nextForm⟩ across.ambient := by
  cases allowed with
  | same scope declarations written geometry syntaxEq mapEq =>
    have same := typeReading_eq_of_presence (eq_of_heq (alignedExpected aligned)) present
    exact pathIntroduction host _ (.same scope declarations written geometry syntaxEq mapEq)
      comparison aligned (heq_of_eq same) selected offered

/-- Restrict an actual aligned ambient family to either endpoint. -/
theorem endpoint (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {original : Ambient ctx.old} {next : Ambient ctx.new}
    (form : Derivation _ original) (nextForm : Derivation _ next)
    (families : Comparison next original ctx.dimensionBinder.geometry.map) (side : Bool)
    (aligned : Aligned ctx.dimensionBinder ⟨original, form⟩ ⟨next, nextForm⟩ families) :
    Aligned ctx ⟨_, .pull form (endpointSite ctx.old side)⟩ ⟨_, .pull nextForm (endpointSite ctx.new side)⟩
      (endpointComparison ctx.geometry.map families side) := by
  cases allowed with
  | same scope declarations written geometry syntaxEq mapEq =>
    have same : (⟨original, form⟩ : ExpectedType (Russell.UATransport.intervalProduct _)) = ⟨next, nextForm⟩ :=
      eq_of_heq (alignedExpected aligned)
    injection same with typeEq formEq
    subst next
    have sameForm := eq_of_heq formEq
    subst nextForm
    have familyMapEq : families.map.value = Map.identityMap original.family.total := eq_of_heq (alignedMap aligned)
    have fixed : Fixed families := fun value => congrArg (fun map => map.apply value) familyMapEq
    exact .same scope declarations written geometry ⟨_, .pull form (endpointSite _ side)⟩
      (endpointComparison geometry.map families side) mapEq (endpointFixed mapEq families fixed side)

/-- Align the formed Path under identity using the actual two recursively
compared endpoint sections. -/
theorem pathFormation (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {original : Ambient ctx.old} {next : Ambient ctx.new}
    (form : Derivation _ original) (nextForm : Derivation _ next)
    (families : Comparison next original ctx.dimensionBinder.geometry.map)
    (first : Endpoints original) (last : Endpoints next)
    (ends : ∀ side, Section.Compares (endpointComparison ctx.geometry.map families side) (first side) (last side))
    (aligned : Aligned ctx.dimensionBinder ⟨original, form⟩ ⟨next, nextForm⟩ families) :
    Aligned ctx ⟨_, formPath form first⟩ ⟨_, formPath nextForm last⟩
      (declaredPathComparison ctx.geometry.map families first last ends) := by
  cases allowed with
  | same scope declarations written geometry syntaxEq mapEq =>
    have same : (⟨original, form⟩ : ExpectedType (Russell.UATransport.intervalProduct _)) = ⟨next, nextForm⟩ :=
      eq_of_heq (alignedExpected aligned)
    injection same with typeEq formEq
    subst next
    have sameForm := eq_of_heq formEq
    subst nextForm
    have familyMapEq : families.map.value = Map.identityMap original.family.total := eq_of_heq (alignedMap aligned)
    have fixed : Fixed families := fun value => congrArg (fun map => map.apply value) familyMapEq
    have endpointsEq : last = first := by
      funext side
      apply section_eq_of_member
      apply Map.equal_of_apply_eq
      intro d point
      exact ((endpointFixed mapEq families fixed side ((last side).member.apply point)).symm.trans (ends side point)).trans
        (congrArg (fun map => (first side).member.apply (map.apply point)) mapEq)
    subst last
    exact .same scope declarations written geometry ⟨_, formPath form first⟩
      (declaredPathComparison geometry.map families first first ends) mapEq
      (declaredPathFixed mapEq families fixed first ends)

/-- Every actual Path application whose checked operand replays under
identity has compatible selected heads. No standard-line assumption is
needed, even when the checker uses the rebuilt head. -/
theorem pathApplication (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {written : ctx.SourceTerm} {operand result : SurfaceReading ctx.source}
    (original : Synthesizes host ctx.source ctx.sourceDecls written operand)
    (moved : RecheckedSynthesis host ctx written operand) (position : Dimension ctx.source.dimensionCount)
    (selected : operand.pathApplyScoped position = some result) :
    ∃ (first : PathApplicationHead ctx.source) (next : PathApplicationHead ctx.target),
      first.applyExact position = result ∧
      moved.reading.pathApplyScoped (position.subst ctx.written.dimension) =
        some (next.applyExact (position.subst ctx.written.dimension)) ∧ Nonempty (PathApplicationAcross ctx first next) := by
  cases allowed with
  | same scope declarations sigma geometry syntaxEq mapEq =>
    subst sigma
    have checked := moved.accepts
    change synthesizeWithDeclarations host scope declarations (written.subst LexicalSubstitution.identity) = some moved.reading at checked
    have writtenEq := LexicalTerm.subst_identity (show LexicalTerm _ scope.dimensionCount from written)
    have accepted := (synthesize_iff host scope declarations written operand).mpr original
    have same := Option.some.inj (checked.symm.trans
      ((congrArg (synthesizeWithDeclarations host scope declarations) writtenEq).trans accepted))
    obtain ⟨head, exactResult, _⟩ := PathApplicationHead.selected_of_success operand position selected
    refine ⟨head, head, exactResult, ?_, ?_⟩
    · change moved.reading.pathApplyScoped (position.subst BoundSides.CubeSub.identity) =
        some (head.applyExact (position.subst BoundSides.CubeSub.identity))
      have replaced := Dimension.subst_identity (show Dimension scope.dimensionCount from position)
      exact (congrArg (fun point => moved.reading.pathApplyScoped point) replaced).trans
        ((congrArg (fun (reading : SurfaceReading scope) => reading.pathApplyScoped position) same).trans
          (selected.trans (congrArg some (exactResult.symm.trans (congrArg head.applyExact replaced).symm))))
    · let ambient := identityComparison head.family (rfl : Map.identityMap head.lineContext = Map.identityMap head.lineContext)
      refine ⟨PathApplicationAcross.fromPointwise (Map.identityMap head.lineContext) ambient ?_ ?_ ?_⟩
      · intro d site
        exact congrArg (fun map => head.line.line (map.apply site)) mapEq.symm
      · intro side d site
        exact congrArg (fun map => (head.line.endpoint side).apply (map.apply site)) mapEq.symm
      · intro d site
        exact congrArg (fun map => (head.member.member.apply (map.apply site)).2.value) mapEq.symm

namespace SignedPathExample

open PresheafNat (terminal fibrantNat)
open LexicalSubstitution (Geometry)

private def numeral : Map context fibrantNat.family.total :=
  ⟨fun _ => ⟨(), (7 : Nat)⟩, fun _ _ => rfl⟩

private def constantLine (context : Presheaf.{0}) : PathLine context fibrantNat.family.projection where
  line _ := ()
  natural _ _ := rfl
  endpoint _ := numeral
  endpoint_at _ _ := rfl

private def constantPath (context : Presheaf.{0}) : Section ((constantLine context).fibrant fibrantNat.kan) where
  member := ⟨fun site => ⟨site, ⟨⟨(), (7 : Nat)⟩, rfl, fun _ => rfl⟩⟩,
    fun _ _ => Sigma.ext rfl (PathLine.Member.heq_value rfl rfl)⟩
  indexed _ := rfl

private def constantHead (scope : Telescope context count) : PathApplicationHead scope :=
  ⟨terminal, fibrantNat, .given fibrantNat, constantLine context, constantPath context,
    .given (.path (.given fibrantNat) (constantLine context)) (constantPath context), rfl⟩

private def host : LexicalHost where
  conversions := ⟨fun _ _ => none⟩
  typeName _ _ := none
  termName scope label := if label = 0 then some (SurfaceReading.ofDecorated (constantHead scope).term) else none
  pathHead _ := none
  pathBoundary _ := none
  glueBoundary _ := none
  kanBoundary _ _ := none

private abbrev target := Telescope.dimension (Telescope.empty terminal)
private def negative : Dimension target.dimensionCount := .literal ⟨0, by decide⟩ false
private def geometry := Geometry.singleDimension target negative
private def ctx : SubstitutionContext := ⟨.dimension target, target, .singleDimension negative, geometry,
  VariableDeclarations.default _, VariableDeclarations.default _⟩

private def positive : Dimension ctx.source.dimensionCount := .literal ⟨0, by decide⟩ true
private def first := constantHead ctx.source
private def next := constantHead ctx.target
private def initial : ctx.SourceTerm := .pathApply (.name 0) positive

private def comparison : PathApplicationAcross ctx first next :=
  PathApplicationAcross.fromPointwise (Map.identityMap terminal) (identityComparison fibrantNat rfl)
    (fun _ => rfl) (by intro side d site; rfl) (fun _ => rfl)

/-- Specialization really reverses the newly bound coordinate. Both
checkers select the native noncanonical line in the terminal ambient
and their actual application sections compare in the selected fibres. -/
theorem checked_noncanonical_signed_application :
    positive.subst ctx.written.dimension = negative ∧
    synthesizeWithDeclarations host ctx.source ctx.sourceDecls initial = some (first.applyExact positive) ∧
    synthesizeWithDeclarations host ctx.target ctx.targetDecls (initial.subst ctx.written) = some (next.applyExact negative) ∧
    Section.Compares (comparison.selected positive) (first.applyExact positive).member (next.applyExact negative).member := by
  have firstRule : Synthesizes host ctx.source ctx.sourceDecls initial (first.applyExact positive) :=
    .pathApply (.name rfl) (first.visible positive)
  have targetRule : Synthesizes host ctx.target ctx.targetDecls (initial.subst ctx.written) (next.applyExact negative) :=
    .pathApply (.name rfl) (next.visible negative)
  exact ⟨rfl, (synthesize_iff host _ _ _ _).mpr firstRule, (synthesize_iff host _ _ _ _).mpr targetRule,
    comparison.application_compares positive⟩

end SignedPathExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.OrdinaryReplayIdentity
