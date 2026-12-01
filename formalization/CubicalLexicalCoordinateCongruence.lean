import CubicalLexicalDimensionAssignment
import CubicalLexicalCutCongruence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open BoundSides (Dimension CubeSub)
open FormationCompiler (Comparison)
open NeutralSpines (DimensionCode)
open DependentPaths (Interval coordinate scopedPosition)

/-- Equality of the two written words in the free De Morgan
coordinate algebra. -/
def CoordinateEquation (first next : Dimension d) : Prop :=
  ∀ valuation, first.erase.eval valuation = next.erase.eval valuation

namespace CoordinateEquation

theorem subst {first next : Dimension d} (same : CoordinateEquation first next) (sigma : CubeSub d e) :
    CoordinateEquation (first.subst sigma) (next.subst sigma) :=
  fun valuation =>
    (show CubeEquivalent (fun _ : Fin 1 => first) (fun _ : Fin 1 => next) from fun _ => same).after sigma 0 valuation

theorem coordinate_eq {first next : Dimension d} (same : CoordinateEquation first next) :
    coordinate first = coordinate next :=
  Quot.sound (show CubeEquivalent (fun _ : Fin 1 => first) (fun _ : Fin 1 => next) from fun _ => same)

theorem scoped_eq {context : Presheaf.{0}} (scope : Telescope context count)
    {first next : Dimension scope.dimensionCount} (same : CoordinateEquation first next) :
    scopedPosition scope first = scopedPosition scope next :=
  Map.equal_of_apply_eq (fun site => (same.subst (scope.dimensionSub site)).coordinate_eq)

theorem assignment_map_eq {ctx : SubstitutionContext} {first next : Dimension ctx.target.dimensionCount}
    (same : CoordinateEquation first next) :
    (ctx.assignDimension first).geometry.map = (ctx.assignDimension next).geometry.map :=
  congrArg (MixedSubstitution.pairDimension ctx.geometry.map) (same.scoped_eq ctx.target)

private theorem exterior_eq_of_tests {context : Presheaf.{0}} (first next : DependentKan.Exterior context)
    (same : ∀ {d} (site : context.At d), first.test.exposed site = next.test.exposed site) : first = next := by
  cases first with
  | mk firstFace firstTest firstForm =>
    cases next with
    | mk nextFace nextTest nextForm =>
      have holds : @firstFace.holds = @nextFace.holds := by
        funext d site
        exact propext ((firstTest.exposed_iff site).symm.trans
          ((Iff.of_eq (congrArg (fun bit => bit = true) (same site))).trans (nextTest.exposed_iff site)))
      have faces : firstFace = nextFace := by
        cases firstFace
        cases nextFace
        cases holds
        rfl
      subst nextFace
      have expose : ∀ {d} (site : context.At d), firstTest.exposed site = nextTest.exposed site := same
      cases firstTest with
      | mk firstRead firstExact =>
        cases nextTest with
        | mk nextRead nextExact =>
          have tests : @firstRead = @nextRead := by
            funext d site
            exact expose site
          subst nextRead
          rfl

/-- A De Morgan equation preserves the complete interpreted exterior
and its exact boundary test in the actual mixed telescope. -/
theorem exterior_eq {context : Presheaf.{0}} (scope : Telescope context count)
    {first next : Dimension scope.dimensionCount} (same : CoordinateEquation first next) :
    (WrittenFace.ofScoped scope first).interpret = (WrittenFace.ofScoped scope next).interpret := by
  rw [WrittenFace.interpret_scoped, WrittenFace.interpret_scoped]
  apply exterior_eq_of_tests
  intro d site
  change (scope.quoteExpression site first).val.erase.holds [] =
    (scope.quoteExpression site next).val.erase.holds []
  change (DimensionCode.ofExpression (first.subst (scope.dimensionSub site))).val.erase.eval
      ([].contains : CCHMGeometry.Literal → Bool) =
    (DimensionCode.ofExpression (next.subst (scope.dimensionSub site))).val.erase.eval
      ([].contains : CCHMGeometry.Literal → Bool)
  rw [DimensionCode.ofExpression_eval, DimensionCode.ofExpression_eval]
  exact same.subst (scope.dimensionSub site) _

/-- Path application at equivalent words gives the same literal
dependent reading, including when its operand's head is rebuilt. -/
theorem path_reading_eq {context : Presheaf.{0}} {scope : Telescope context count}
    (operand : SurfaceReading scope)
    {first next : Dimension scope.dimensionCount} (same : CoordinateEquation first next) :
    (operand.pathApplyScoped first).map SurfaceReading.inferredMember =
      (operand.pathApplyScoped next).map SurfaceReading.inferredMember := by
  let prior := operand.inferredMember.restore scope
  have firstAt := operand.pathApplyScoped_recheck first (prior := prior) rfl
  have nextAt := operand.pathApplyScoped_recheck next (prior := prior) rfl
  have positions : (WrittenPosition.ofScoped scope first).interpret =
      (WrittenPosition.ofScoped scope next).interpret := by
    rw [WrittenPosition.interpret_scoped, WrittenPosition.interpret_scoped]
    exact same.scoped_eq scope
  have native : prior.pathApply first = prior.pathApply next := by
    rw [← Typed.pathApplyWritten_scoped prior first, ← Typed.pathApplyWritten_scoped prior next]
    unfold Typed.pathApplyWritten
    rw [positions]
  exact firstAt.trans ((congrArg (Option.map Typed.inferredMember) native).trans nextAt.symm)

theorem lexical_application_reading_eq {context : Presheaf.{0}} {scope : Telescope context count}
    (host : LexicalHost) (decls : VariableDeclarations scope)
    (operand : LexicalTerm count scope.dimensionCount) {first next : Dimension scope.dimensionCount}
    (same : CoordinateEquation first next) :
    (synthesizeWithDeclarations host scope decls (.pathApply operand first)).map SurfaceReading.inferredMember =
      (synthesizeWithDeclarations host scope decls (.pathApply operand next)).map SurfaceReading.inferredMember := by
  rw [synthesizeWithDeclarations, synthesizeWithDeclarations]
  cases synthesizeWithDeclarations host scope decls operand with
  | none => rfl
  | some reading => exact same.path_reading_eq reading

/-- Two equivalent words can replace the new dimension throughout an
arbitrary checked body. When both substitutions meet the local replay
conditions, the checker returns the same complete target reading. -/
theorem recheck_assignments {sourceHost targetHost : LexicalHost}
    (rules : CubicalReplayRules sourceHost targetHost)
    (ctx : SubstitutionContext) {first next : Dimension ctx.target.dimensionCount}
    (same : CoordinateEquation first next)
    (firstAllowed : rules.admissible (ctx.assignDimension first))
    (nextAllowed : rules.admissible (ctx.assignDimension next))
    {body : LexicalTerm ctx.n (ctx.source.dimensionCount + 1)}
    {goal : TypeReading ctx.dimensionBinder.old} {expected : TypeReading ctx.new}
    {original : SurfaceAt (.dimension ctx.source) goal.expected.form}
    (checked : Checks sourceHost (.dimension ctx.source) ctx.sourceDecls.dimensionExtension body goal original)
    (comparison : Comparison expected.expected.type goal.expected.type (ctx.assignDimension first).geometry.map)
    (firstAligned : rules.aligned (ctx.assignDimension first) goal.expected expected.expected comparison)
    (nextAligned : rules.aligned (ctx.assignDimension next) goal.expected expected.expected
      (same.assignment_map_eq (ctx := ctx) ▸ comparison :
        Comparison expected.expected.type goal.expected.type (ctx.assignDimension next).geometry.map))
    (metadata : goal.canonicalPath.isSome = expected.canonicalPath.isSome) :
    ∃ one two : SurfaceAt ctx.target expected.expected.form,
      checkWithDeclarations targetHost ctx.target ctx.targetDecls (body.subst (ctx.written.assignDimension first))
        expected = some one ∧
      checkWithDeclarations targetHost ctx.target ctx.targetDecls (body.subst (ctx.written.assignDimension next))
        expected = some two ∧
      one.term.inferredMember = two.term.inferredMember :=
  recheckSubstitutionsAgree rules ctx.sourceDecls.dimensionExtension ctx.targetDecls
    (ctx.geometry.assignDimension first) (ctx.geometry.assignDimension next) (same.assignment_map_eq (ctx := ctx))
    firstAllowed nextAllowed checked comparison firstAligned nextAligned metadata

end CoordinateEquation

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
