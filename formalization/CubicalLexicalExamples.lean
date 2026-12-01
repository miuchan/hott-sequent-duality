import CubicalLexicalReadback
import CubicalParameterPathConfluenceObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.Examples

open PresheafNat (terminal fibrantNat)
open FormationCompiler (Derivation)

private abbrev scope := Telescope.empty terminal

private def terminalMap (context : Presheaf.{0}) : Map context terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private def natIn (context : Presheaf.{0}) : ExpectedType context :=
  ⟨fibrantNat.reindex (terminalMap context), .pull (.given fibrantNat) (terminalMap context)⟩

private def noQueries : LexicalHost where
  conversions := ⟨fun _ _ => none⟩
  typeName {context} {_count} _ label := if label = 0 then some (natIn context) else none
  termName _ _ := none
  pathHead _ := none
  pathBoundary _ := none
  glueBoundary _ := none
  kanBoundary _ _ := none

private def lexicalPi : LexicalType 0 scope.dimensionCount := .pi (.name 0) (.name 0)

#guard (inferType noQueries scope lexicalPi).isSome
#guard (inferType noQueries scope (.name 1)).isNone
#guard (synthesize noQueries scope (.lambda (.variable 0))).isNone

/-- A function variable keeps its written product formation from the
declaration, so even its pulled head can be recovered without a query. -/
def declaredFunctionIsVisible : Bool :=
  match inferType noQueries scope lexicalPi with
  | none => false
  | some compiled =>
    let localScope := Telescope.term scope compiled.expected.type
    let decl := (VariableDeclarations.default scope).termExtension compiled.expected.form
    match synthesizeWithDeclarations noQueries localScope decl (.variable 0) with
    | none => false
    | some reading => reading.productHead.isSome

#guard declaredFunctionIsVisible

open PathConfluenceObstruction (registry eqIso)

private noncomputable def checkedHost : LexicalHost := { noQueries with conversions := registry }

private theorem inferNat {context : Presheaf.{0}} {count : Nat} (site : Telescope context count)
    (declarations : VariableDeclarations site) :
    inferTypeWithDeclarations checkedHost site declarations (.name 0) = some ⟨natIn context, none⟩ := by
  rw [inferTypeWithDeclarations.eq_def]
  rfl

private def identityTerm : LexicalTerm 0 scope.dimensionCount := .annotate lexicalPi (.lambda (.variable 0))

/-- An actually unannotated lambda reads its newest lexical variable.
The binder's declaration and the requested codomain are checked at
their real context, and compilation produces the written lambda. -/
theorem lexical_identity_checks :
    ∃ result, synthesize checkedHost scope identityTerm = some result ∧
      result.term.ruleTree = .node .lambda [.node .leaf []] := by
  let domain := natIn terminal
  let opened := Telescope.term scope domain.type
  let body := natIn domain.type.family.total
  let declarations := (VariableDeclarations.default scope).termExtension domain.form
  let argument := declarations.readVariable 0
  have sameType : argument.type = body.type := by
    change (fibrantNat.reindex (terminalMap terminal)).reindex domain.type.family.projection =
      fibrantNat.reindex (terminalMap domain.type.family.total)
    rw [fibrantNat.reindex_compose]
    exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl)
  let chosen : SurfaceAt opened body.form :=
    ⟨convert (eqIso sameType) argument.member, .convert body.form (eqIso sameType) argument.term, rfl⟩
  have query : registry.query argument.formation body.form = some (eqIso sameType) := by
    classical
    change (if same : argument.type = body.type then some (eqIso same) else none) = _
    rw [dite_eq_left sameType]
  have matching := (argument.coerce_exact registry body.form chosen).mpr ⟨_, query, rfl⟩
  have variableAccepted : checkWithDeclarations checkedHost opened declarations (.variable 0) ⟨body, none⟩ =
      some chosen := by
    simp only [checkWithDeclarations, synthesizeWithDeclarations, Option.bind_some]
    exact matching
  let expected : TypeReading terminal := ⟨⟨domain.type.pi body.type, .pi domain.form body.form⟩, none⟩
  have compiled : inferType checkedHost scope lexicalPi = some expected := by
    unfold inferType lexicalPi
    rw [inferTypeWithDeclarations.eq_def]
    change (do
      let first ← inferTypeWithDeclarations checkedHost scope (VariableDeclarations.default scope) (.name 0)
      let second ← inferTypeWithDeclarations checkedHost (.term scope first.expected.type)
        ((VariableDeclarations.default scope).termExtension first.expected.form) (.name 0)
      pure (⟨⟨first.expected.type.pi second.expected.type, .pi first.expected.form second.expected.form⟩, none⟩ :
        TypeReading terminal)) = _
    simp [inferNat, Option.bind_eq_bind, expected, domain, body]
  have lambdaAccepted : check checkedHost scope (.lambda (.variable 0)) expected =
      some (ExpectedType.lambdaResult domain.form chosen) := by
    simp only [check, checkWithDeclarations, expected, ExpectedType.checkLambda_direct]
    change Option.map (ExpectedType.lambdaResult domain.form)
        (checkWithDeclarations checkedHost opened declarations (.variable 0) ⟨body, none⟩) = _
    rw [variableAccepted]
    rfl
  refine ⟨SurfaceReading.ofDecorated (ExpectedType.lambdaResult domain.form chosen).term, ?_, rfl⟩
  unfold synthesize identityTerm
  rw [synthesizeWithDeclarations.eq_def]
  change (do
    let goal ← inferType checkedHost scope lexicalPi
    let result ← check checkedHost scope (.lambda (.variable 0)) goal
    pure (SurfaceReading.ofDecorated result.term)) = _
  simp [compiled, Option.bind_eq_bind, lambdaAccepted]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.Examples
