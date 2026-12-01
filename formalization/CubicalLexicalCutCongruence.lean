import CubicalLexicalReplay
import CubicalLexicalBetaCongruence
import CubicalLexicalCheckedBeta
import CubicalSurfaceDependentBaseChange

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open LexicalSubstitution (Geometry)

private theorem section_agreement {old new : Presheaf.{0}} {change : Map new old}
    {source : Small old} {target : Small new} (comparison : Comparison target source change)
    (original : Section source) {first next : Section target}
    (firstAgrees : Section.Compares comparison original first)
    (nextAgrees : Section.Compares comparison original next) : first = next :=
  section_eq_of_member ((Section.recover_unique comparison (original.along change) first firstAgrees).trans
    (Section.recover_unique comparison (original.along change) next nextAgrees).symm)

-- Two different written substitutions may denote the same actual
-- telescope map. Keep that map equality separate from either syntax.
private def along {old new : Presheaf.{0}} {source : Telescope old n} {target : Telescope new m}
    {written : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
    (geometry : Geometry source target written)
    (sourceDecls : VariableDeclarations source) (targetDecls : VariableDeclarations target) : SubstitutionContext :=
  ⟨source, target, written, geometry, sourceDecls, targetDecls⟩

private theorem compares_cast {old new : Presheaf.{0}} {first next : Map new old}
    (same : first = next) {oldType : Small old} {newType : Small new}
    (comparison : Comparison newType oldType first) (source : Section oldType) (target : Section newType) :
    Section.Compares (same ▸ comparison : Comparison newType oldType next) source target ↔
      Section.Compares comparison source target := by
  subst next
  rfl

/-- Rechecking two replacements that denote the same telescope map
gives the same literal target reading at the compared expected
formation. The two substituted expressions can be different syntax. -/
theorem recheckSubstitutionsAgree {sourceHost targetHost : LexicalHost}
    (rules : CubicalReplayRules sourceHost targetHost)
    {old new : Presheaf.{0}} {source : Telescope old n} {target : Telescope new m}
    (sourceDecls : VariableDeclarations source) (targetDecls : VariableDeclarations target)
    {first next : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
    (firstGeometry : Geometry source target first) (nextGeometry : Geometry source target next)
    (sameMap : firstGeometry.map = nextGeometry.map)
    (firstAllowed : rules.admissible (along firstGeometry sourceDecls targetDecls))
    (nextAllowed : rules.admissible (along nextGeometry sourceDecls targetDecls))
    {written : LexicalTerm n source.dimensionCount} {goal : TypeReading old} {expected : TypeReading new}
    {original : SurfaceAt source goal.expected.form}
    (checked : Checks sourceHost source sourceDecls written goal original)
    (comparison : Comparison expected.expected.type goal.expected.type firstGeometry.map)
    (firstAligned : rules.aligned (along firstGeometry sourceDecls targetDecls) goal.expected expected.expected comparison)
    (nextAligned : rules.aligned (along nextGeometry sourceDecls targetDecls) goal.expected expected.expected
      (sameMap ▸ comparison : Comparison expected.expected.type goal.expected.type nextGeometry.map))
    (metadata : goal.canonicalPath.isSome = expected.canonicalPath.isSome) :
    ∃ one two : SurfaceAt target expected.expected.form,
      checkWithDeclarations targetHost target targetDecls (written.subst first) expected = some one ∧
      checkWithDeclarations targetHost target targetDecls (written.subst next) expected = some two ∧
      one.term.inferredMember = two.term.inferredMember := by
  obtain ⟨one, oneAt, oneAgrees⟩ := recheckTerm rules (along firstGeometry sourceDecls targetDecls)
    firstAllowed checked comparison firstAligned metadata
  obtain ⟨two, twoAt, twoAgrees⟩ := recheckTerm rules (along nextGeometry sourceDecls targetDecls)
    nextAllowed checked (sameMap ▸ comparison : Comparison expected.expected.type goal.expected.type nextGeometry.map)
    nextAligned metadata
  have twoInFirst : Section.Compares comparison original.member two.member :=
    (compares_cast sameMap comparison original.member two.member).mp twoAgrees
  have sections := section_agreement comparison original.member oneAgrees twoInFirst
  exact ⟨one, two, oneAt, twoAt, one.literalReading.trans ((congrArg
    (fun member => InferredMember.mk _ member expected.expected.form) sections).trans two.literalReading.symm)⟩

/-- In particular, two lexical argument words representing the same
actual checked section give the same selected result in any checked
body for which both cuts can replay. -/
theorem recheckSingleTermCutsAgree {sourceHost targetHost : LexicalHost}
    (rules : CubicalReplayRules sourceHost targetHost)
    {context : Presheaf.{0}} {scope : Telescope context count} (decls : VariableDeclarations scope)
    {domain : Small context} (head : Derivation context domain)
    {bodyType : Small domain.family.total} (tail : Derivation _ bodyType)
    {body : LexicalTerm (count + 1) scope.dimensionCount}
    {inside : SurfaceAt (.term scope domain) tail}
    (bodyAt : Checks sourceHost (.term scope domain) (decls.termExtension head) body ⟨⟨_, tail⟩, none⟩ inside)
    (first next : LexicalTerm count scope.dimensionCount) (argument : Section domain)
    (firstAllowed : rules.admissible (SubstitutionContext.singleTerm decls head first argument))
    (nextAllowed : rules.admissible (SubstitutionContext.singleTerm decls head next argument))
    (firstAligned : rules.aligned (SubstitutionContext.singleTerm decls head first argument)
      ⟨_, tail⟩ ⟨_, .pull tail argument.member⟩ (Comparison.canonical bodyType argument.member))
    (nextAligned : rules.aligned (SubstitutionContext.singleTerm decls head next argument)
      ⟨_, tail⟩ ⟨_, .pull tail argument.member⟩ (Comparison.canonical bodyType argument.member)) :
    let expected : TypeReading context := ⟨⟨_, .pull tail argument.member⟩, none⟩
    ∃ one two : SurfaceAt scope expected.expected.form,
      checkWithDeclarations targetHost scope decls (body.subst (.singleTerm first)) expected = some one ∧
      checkWithDeclarations targetHost scope decls (body.subst (.singleTerm next)) expected = some two ∧
      one.term.inferredMember = two.term.inferredMember := by
  exact recheckSubstitutionsAgree rules (decls.termExtension head) decls (Geometry.singleTerm scope first argument)
    (Geometry.singleTerm scope next argument) rfl firstAllowed nextAllowed bodyAt
    (Comparison.canonical bodyType argument.member) firstAligned nextAligned rfl


/-- Beta congruence of the two written cuts and agreement of their
checked readings, proved from the respective syntactic and Cartesian
premises. The body can use the variable beneath cubical binders. -/
theorem recheckBetaEquivalentCuts {sourceHost targetHost : LexicalHost}
    (rules : CubicalReplayRules sourceHost targetHost)
    {context : Presheaf.{0}} {scope : Telescope context count} (decls : VariableDeclarations scope)
    {domain : Small context} (head : Derivation context domain)
    {bodyType : Small domain.family.total} (tail : Derivation _ bodyType)
    {body : LexicalTerm (count + 1) scope.dimensionCount}
    {inside : SurfaceAt (.term scope domain) tail}
    (bodyAt : Checks sourceHost (.term scope domain) (decls.termExtension head) body ⟨⟨_, tail⟩, none⟩ inside)
    (first next : LexicalTerm count scope.dimensionCount) (argument : Section domain)
    (converted : first.BetaConvertible next)
    (firstAllowed : rules.admissible (SubstitutionContext.singleTerm decls head first argument))
    (nextAllowed : rules.admissible (SubstitutionContext.singleTerm decls head next argument))
    (firstAligned : rules.aligned (SubstitutionContext.singleTerm decls head first argument)
      ⟨_, tail⟩ ⟨_, .pull tail argument.member⟩ (Comparison.canonical bodyType argument.member))
    (nextAligned : rules.aligned (SubstitutionContext.singleTerm decls head next argument)
      ⟨_, tail⟩ ⟨_, .pull tail argument.member⟩ (Comparison.canonical bodyType argument.member)) :
    let expected : TypeReading context := ⟨⟨_, .pull tail argument.member⟩, none⟩
    (body.subst (.singleTerm first)).BetaConvertible (body.subst (.singleTerm next)) ∧
    ∃ one two : SurfaceAt scope expected.expected.form,
      checkWithDeclarations targetHost scope decls (body.subst (.singleTerm first)) expected = some one ∧
      checkWithDeclarations targetHost scope decls (body.subst (.singleTerm next)) expected = some two ∧
      one.term.inferredMember = two.term.inferredMember :=
  ⟨converted.singleTerm_congr body, recheckSingleTermCutsAgree rules decls head tail bodyAt
    first next argument firstAllowed nextAllowed firstAligned nextAligned⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
