import CubicalLexicalOrdinarySubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open DependentPaths (Ambient BoundaryMatches endpointSite)
open LexicalSubstitution (Geometry)

variable {context : Presheaf.{0}} {scope : Telescope context count}

namespace SubstitutionContext

def singleTerm (declarations : VariableDeclarations scope)
    {domain : Small context} (head : Derivation context domain)
    (code : LexicalTerm count scope.dimensionCount) (argument : Section domain) : SubstitutionContext :=
  ⟨.term scope domain, scope, .singleTerm code, Geometry.singleTerm scope code argument,
    declarations.termExtension head, declarations⟩

def singleDimension (declarations : VariableDeclarations scope)
    (position : BoundSides.Dimension scope.dimensionCount) : SubstitutionContext :=
  ⟨.dimension scope, scope, .singleDimension position, Geometry.singleDimension scope position,
    declarations.dimensionExtension, declarations⟩

end SubstitutionContext

section Product

variable {host targetHost : LexicalHost} {declarations : VariableDeclarations scope}
variable {head : TypeReading context} {tail : TypeReading head.expected.type.family.total}
variable {domain : LexicalType count scope.dimensionCount} {codomain : LexicalType (count + 1) scope.dimensionCount}
variable {body : LexicalTerm (count + 1) scope.dimensionCount} {operand : LexicalTerm count scope.dimensionCount}
variable {inside : SurfaceAt (.term scope head.expected.type) tail.expected.form} {argument : SurfaceAt scope head.expected.form}

/-- A direct annotated product beta contraction with an ordinary
checked body. Replay checks the written substituted body at the actual
selected codomain and identifies its complete reading with the redex. -/
theorem checkedLambdaBeta (rules : OrdinaryReplayRules host targetHost)
    (domainAt : Forms host scope declarations domain head)
    (codomainAt : Forms host (.term scope head.expected.type) (declarations.termExtension head.expected.form) codomain tail)
    (bodyAt : Checks host (.term scope head.expected.type) (declarations.termExtension head.expected.form)
      body ⟨tail.expected, none⟩ inside)
    (argumentAt : Checks host scope declarations operand ⟨head.expected, none⟩ argument)
    (ordinary : ordinaryTerm body)
    (allowed : rules.admissible (SubstitutionContext.singleTerm declarations head.expected.form operand argument.member))
    (aligned : rules.aligned (SubstitutionContext.singleTerm declarations head.expected.form operand argument.member)
      tail.expected ⟨_, .pull tail.expected.form argument.member.member⟩
      (Comparison.canonical tail.expected.type argument.member.member)) :
    ∃ (redex : SurfaceReading scope)
      (reduct : SurfaceAt scope (.pull tail.expected.form argument.member.member)),
      synthesizeWithDeclarations host scope declarations (.apply (.annotate (.pi domain codomain) (.lambda body)) operand) =
        some redex ∧
      checkWithDeclarations targetHost scope declarations (body.subst (.singleTerm operand))
        ⟨⟨_, .pull tail.expected.form argument.member.member⟩, none⟩ = some reduct ∧
      redex.inferredMember = reduct.term.inferredMember := by
  let ctx := SubstitutionContext.singleTerm declarations head.expected.form operand argument.member
  let selected : TypeReading context := ⟨⟨_, .pull tail.expected.form argument.member.member⟩, none⟩
  let comparison := Comparison.canonical tail.expected.type argument.member.member
  obtain ⟨reduct, checked, agrees⟩ := recheckOrdinaryTerm rules ctx allowed (nextGoal := selected)
    bodyAt ordinary comparison aligned
  obtain ⟨redex, synthesized, exactRedex⟩ := lexical_lambda_beta domainAt codomainAt bodyAt argumentAt
  exact ⟨redex, reduct, synthesized, checked,
    exactRedex.trans (checked_pull_reading tail.expected.form inside argument.member.member reduct agrees).symm⟩

end Product

section Path

variable {host targetHost : LexicalHost} {declarations : VariableDeclarations scope}

/-- A direct annotated Path beta contraction with an ordinary checked
body, including at a signed endpoint. The two sides have the same
literal selected formation after semantic comparison. -/
theorem checkedPathBeta (rules : OrdinaryReplayRules host targetHost)
    {ambient : TypeReading (Russell.UATransport.intervalProduct context)}
    {family : LexicalType count (scope.dimensionCount + 1)}
    {lower upper : LexicalTerm count scope.dimensionCount}
    {body : LexicalTerm count (scope.dimensionCount + 1)}
    {low : SurfaceAt scope (.pull ambient.expected.form (endpointSite context false))}
    {high : SurfaceAt scope (.pull ambient.expected.form (endpointSite context true))}
    {inside : SurfaceAt (.dimension scope) ambient.expected.form}
    {boundary : DependentPaths.BoundaryCheck ambient.expected.type}
    (formed : Forms host (.dimension scope) declarations.dimensionExtension family ambient)
    (lowerAt : Checks host scope declarations lower ⟨⟨_, .pull ambient.expected.form (endpointSite context false)⟩, none⟩ low)
    (upperAt : Checks host scope declarations upper ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, none⟩ high)
    (bodyAt : Checks host (.dimension scope) declarations.dimensionExtension body ⟨ambient.expected, none⟩ inside)
    (available : host.pathBoundary ambient.expected.type = some boundary)
    (fits : BoundaryMatches inside.member (checkedEndpoints ambient.expected.form low high))
    (position : BoundSides.Dimension scope.dimensionCount)
    (ordinary : ordinaryTerm body)
    (allowed : rules.admissible (SubstitutionContext.singleDimension declarations position))
    (aligned : let change := (Geometry.singleDimension scope position).map
      rules.aligned (SubstitutionContext.singleDimension declarations position) ambient.expected
        ⟨_, .pull ambient.expected.form change⟩ (Comparison.canonical ambient.expected.type change)) :
    let change := (Geometry.singleDimension scope position).map
    ∃ (redex : SurfaceReading scope) (reduct : SurfaceAt scope (.pull ambient.expected.form change)),
      synthesizeWithDeclarations host scope declarations (.pathApply (.annotate (.path family lower upper)
        (.pathAbstract body)) position) = some redex ∧
      checkWithDeclarations targetHost scope declarations (body.subst (.singleDimension position))
        ⟨⟨_, .pull ambient.expected.form change⟩, none⟩ = some reduct ∧
      redex.inferredMember = reduct.term.inferredMember := by
  let ctx := SubstitutionContext.singleDimension declarations position
  let change := ctx.geometry.map
  let selected : TypeReading context := ⟨⟨_, .pull ambient.expected.form change⟩, none⟩
  let comparison := Comparison.canonical ambient.expected.type change
  obtain ⟨reduct, checked, agrees⟩ := recheckOrdinaryTerm rules ctx allowed (nextGoal := selected)
    bodyAt ordinary comparison aligned
  obtain ⟨redex, synthesized, exactRedex⟩ := lexical_path_beta formed lowerAt upperAt bodyAt available fits position
  exact ⟨redex, reduct, synthesized, checked,
    exactRedex.trans (checked_pull_reading ambient.expected.form inside change reduct agrees).symm⟩

end Path

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
