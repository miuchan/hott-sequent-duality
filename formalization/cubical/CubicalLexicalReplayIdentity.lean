import CubicalLexicalReplay
import CubicalLexicalPathReplayIdentity
import CubicalLexicalGlueReplayIdentity
import CubicalLexicalKanReplayIdentity

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.CubicalReplayIdentity

open ScheduledRussellProducts (Small Former)
open FormationCompiler (Comparison Derivation)
open LexicalSubstitution (Geometry)
open OrdinaryReplayIdentity (Admissible Aligned Fixed alignedExpected alignedMap sameContext piFixed sigmaFixed)

theorem face_admissible (ctx : SubstitutionContext) (allowed : Admissible ctx) (face : Face ctx.old) :
    Admissible (ctx.faceBinder face) := by
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    cases geometry with
    | mk map code coordinates =>
      change map = Map.identityMap _ at mapEq
      subst map
      exact .same (.face scope face) (decl.faceExtension face) sigma
        ((sameContext scope decl sigma ⟨_, code, coordinates⟩).faceBinder face).geometry
        syntaxEq (Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

theorem typeName (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {label : Nat} {original : ExpectedType ctx.old} (declared : host.typeName ctx.source label = some original) :
    ∃ (next : ExpectedType ctx.new) (compares : Comparison next.type original.type ctx.geometry.map),
      host.typeName ctx.target label = some next ∧ Aligned ctx original next compares := by
  obtain ⟨⟨next, comparison, aligned⟩⟩ := OrdinaryReplayIdentity.alignGoal ctx allowed original
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    have same : original = next := eq_of_heq (alignedExpected aligned)
    exact ⟨next, comparison, declared.trans (congrArg some same), aligned⟩

theorem binderFormation (ctx : SubstitutionContext) (allowed : Admissible ctx)
    (kind : Former) {domain : Small ctx.old} {nextDomain : Small ctx.new}
    {body : Small domain.family.total} {nextBody : Small nextDomain.family.total}
    {head : Derivation ctx.old domain} {nextHead : Derivation ctx.new nextDomain}
    {tail : Derivation _ body} {nextTail : Derivation _ nextBody}
    (domains : Comparison nextDomain domain ctx.geometry.map)
    (bodies : Comparison nextBody body domains.map.value)
    (domainAligned : Aligned ctx ⟨domain, head⟩ ⟨nextDomain, nextHead⟩ domains)
    (bodyAligned : Aligned (ctx.termBinder head nextHead domains) ⟨body, tail⟩ ⟨nextBody, nextTail⟩ bodies) :
    Aligned ctx (binderExpected kind head tail) (binderExpected kind nextHead nextTail)
      (binderComparison kind domains bodies) := by
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    have domainEq : (⟨domain, head⟩ : ExpectedType _) = ⟨nextDomain, nextHead⟩ :=
      eq_of_heq (alignedExpected domainAligned)
    injection domainEq with typeEq formEq
    subst nextDomain
    have sameHead := eq_of_heq formEq
    subst nextHead
    have bodyEq : (⟨body, tail⟩ : ExpectedType _) = ⟨nextBody, nextTail⟩ :=
      eq_of_heq (alignedExpected bodyAligned)
    injection bodyEq with tailTypeEq tailFormEq
    subst nextBody
    have sameTail := eq_of_heq tailFormEq
    subst nextTail
    have fixedDomain : Fixed domains := fun value =>
      congrArg (fun map => map.apply value) (eq_of_heq (alignedMap domainAligned))
    have fixedBody : Fixed bodies := fun value =>
      congrArg (fun map => map.apply value) (eq_of_heq (alignedMap bodyAligned))
    cases kind with
    | pi => exact .same scope decl sigma geometry _ _ mapEq (piFixed domains mapEq fixedDomain bodies fixedBody)
    | sigma => exact .same scope decl sigma geometry _ _ mapEq (sigmaFixed domains mapEq fixedDomain bodies fixedBody)

/-- Every local premise of cubical replay is satisfied by identity
substitution in any fixed host. Only the context map and written
substitution are fixed, so the code of the geometry is unrestricted. -/
def rules (host : LexicalHost) : CubicalReplayRules host host where
  toReplayRules := (OrdinaryReplayIdentity.rules host).toReplayRules
  dimension := OrdinaryReplayIdentity.dimension_admissible
  face := face_admissible
  typeName := typeName host
  binderFormation := binderFormation
  endpoint := OrdinaryReplayIdentity.endpoint
  pathFormation := OrdinaryReplayIdentity.pathFormation
  pathIntroduction := by
    intro ctx allowed goal nextGoal comparison family form ends site test aligned metadata selected offered
    exact OrdinaryReplayIdentity.pathIntroduction_of_presence host ctx allowed comparison aligned metadata selected offered
  pathApplication := OrdinaryReplayIdentity.pathApplication host
  glueIntroduction := OrdinaryReplayIdentity.glueIntroduction host
  unglue := OrdinaryReplayIdentity.unglue host
  walls := OrdinaryReplayIdentity.kanWalls
  kanBoundary := OrdinaryReplayIdentity.kanBoundary host

/-- Formation replay under identity returns the original literal
reading, with its original Path witness and formation. -/
theorem formation_exact (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {written : LexicalType ctx.n ctx.source.dimensionCount} {original : TypeReading ctx.old}
    (formed : Forms host ctx.source ctx.sourceDecls written original) :
    ∃ moved : RecheckedFormation host ctx.target ctx.targetDecls (written.subst ctx.written)
        original.expected.type ctx.geometry.map, HEq moved.reading original := by
  obtain ⟨moved, _, _⟩ := recheckCubicalFormation (rules host) ctx allowed formed
  refine ⟨moved, ?_⟩
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    subst sigma
    have target := moved.accepts
    change inferTypeWithDeclarations host scope decl (written.subst LexicalSubstitution.identity) =
      some moved.reading at target
    have words := LexicalType.subst_identity (show LexicalType _ scope.dimensionCount from written)
    have reads := (congrArg (inferTypeWithDeclarations host scope decl) words).trans
      ((inferType_iff host _ _ _ _).mpr formed)
    exact heq_of_eq (Option.some.inj (target.symm.trans reads))

/-- Synthesis replay under identity returns the original literal
typed reading and hence its original decorated rule tree. -/
theorem synthesis_exact (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {written : ctx.SourceTerm} {original : SurfaceReading ctx.source}
    (synthesized : Synthesizes host ctx.source ctx.sourceDecls written original) :
    ∃ moved : RecheckedSynthesis host ctx written original, HEq moved.reading original := by
  obtain ⟨moved⟩ := recheckSynthesis (rules host) ctx allowed synthesized
  refine ⟨moved, ?_⟩
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    subst sigma
    have target := moved.accepts
    change synthesizeWithDeclarations host scope decl (written.subst LexicalSubstitution.identity) =
      some moved.reading at target
    have words := LexicalTerm.subst_identity (show LexicalTerm _ scope.dimensionCount from written)
    have reads := (congrArg (synthesizeWithDeclarations host scope decl) words).trans
      ((synthesize_iff host _ _ _ _).mpr synthesized)
    exact heq_of_eq (Option.some.inj (target.symm.trans reads))

/-- The checked occurrence itself is recovered under identity when
its requested type reads align and carry the same Path metadata. -/
theorem checking_exact (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {written : ctx.SourceTerm} {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
    {original : SurfaceAt ctx.source goal.expected.form}
    (checked : Checks host ctx.source ctx.sourceDecls written goal original)
    (comparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map)
    (aligned : Aligned ctx goal.expected nextGoal.expected comparison)
    (metadata : goal.canonicalPath.isSome = nextGoal.canonicalPath.isSome) :
    ∃ next : SurfaceAt ctx.target nextGoal.expected.form,
      checkWithDeclarations host ctx.target ctx.targetDecls (written.subst ctx.written) nextGoal = some next ∧
      HEq next original := by
  obtain ⟨next, accepted, _⟩ := recheckTerm (rules host) ctx allowed checked comparison aligned metadata
  refine ⟨next, accepted, ?_⟩
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    subst sigma
    have goalEq : goal = nextGoal :=
      OrdinaryReplayIdentity.typeReading_eq_of_presence (eq_of_heq (alignedExpected aligned)) metadata
    subst nextGoal
    change checkWithDeclarations host scope decl (written.subst LexicalSubstitution.identity) goal = some next at accepted
    have words := LexicalTerm.subst_identity (show LexicalTerm _ scope.dimensionCount from written)
    have reads := (congrArg (fun term => checkWithDeclarations host scope decl term goal) words).trans
      ((check_iff host _ _ _ _ _).mpr checked)
    exact heq_of_eq (Option.some.inj (accepted.symm.trans reads))

/-- An entire ordered wall table is recovered under identity, down
to the decorated section of each independently checked wall. -/
theorem walls_exact (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {original : DependentPaths.Ambient ctx.old} {next : DependentPaths.Ambient ctx.new}
    (originalForm : Derivation _ original) (nextForm : Derivation _ next)
    (comparison : Comparison next original ctx.dimensionBinder.geometry.map)
    (aligned : Aligned ctx.dimensionBinder ⟨original, originalForm⟩ ⟨next, nextForm⟩ comparison)
    {walls : LexicalWalls ctx.n ctx.source.dimensionCount} {reading : WallReadings ctx.source originalForm}
    (checked : ChecksWalls host ctx.source ctx.sourceDecls originalForm walls reading) :
    ∃ moved : RecheckedKanWalls host ctx nextForm comparison walls reading, HEq moved.reading reading := by
  obtain ⟨moved⟩ := recheckWallFamily (rules host) ctx allowed originalForm nextForm comparison aligned checked
  refine ⟨moved, ?_⟩
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    subst sigma
    have goalEq : (⟨original, originalForm⟩ : ExpectedType _) = ⟨next, nextForm⟩ :=
      eq_of_heq (alignedExpected aligned)
    injection goalEq with typeEq formEq
    subst next
    have forms := eq_of_heq formEq
    subst nextForm
    have words := LexicalWalls.subst_identity (show LexicalWalls _ scope.dimensionCount from walls)
    have reads := (congrArg (checkWallsWithDeclarations host scope decl originalForm) words).trans
      ((checkWalls_iff host _ _ _ _ _).mpr checked)
    exact heq_of_eq (Option.some.inj (moved.accepts.symm.trans reads))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.CubicalReplayIdentity
