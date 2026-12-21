import CubicalLexicalElaboration
import CubicalParameterPathConfluenceObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.PathExample

open DependentPaths (Ambient BoundaryMatches Endpoints computedEndpoints endpointSite formPath pathType)
open PathConfluenceObstruction (classicalBoundary convert_section_heq eqIso registry)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)

private abbrev scope := Telescope.empty terminal
private abbrev lineContext := intervalProduct terminal

private def terminalMap (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩

private def natIn (context : Presheaf.{0}) : ExpectedType context :=
  ⟨fibrantNat.reindex (terminalMap context), .pull (.given fibrantNat) (terminalMap context)⟩

private def numeral (context : Presheaf.{0}) : Section (natIn context).type :=
  ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def seven {context : Presheaf.{0}} (site : Telescope context count) : SurfaceReading site :=
  .ofDecorated (.given (natIn context).form (numeral context))

/-- The only source names used below are Nat and seven. The host declines
all Path-head recognition. The chosen boundary test is exact, with
classical equality used by this fixture rather than an executable oracle. -/
private noncomputable def host (allowsBoundary : Bool) : LexicalHost where
  conversions := registry
  typeName {context} {_count} _ label := if label = 0 then some (natIn context) else none
  termName site label := if label = 7 then some (seven site) else none
  pathHead _ := none
  pathBoundary ambient := if allowsBoundary then some (classicalBoundary ambient) else none
  glueBoundary _ := none
  kanBoundary _ _ := none

private abbrev family := natIn lineContext
private abbrev ambient : Ambient terminal := family.type

private def endpoint (side : Bool) : ExpectedType terminal :=
  ⟨ambient.reindex (endpointSite terminal side), .pull family.form (endpointSite terminal side)⟩

private theorem sameEndpointType (side : Bool) : (natIn terminal).type = (endpoint side).type := by
  symm
  change (fibrantNat.reindex (terminalMap lineContext)).reindex (endpointSite terminal side) =
    fibrantNat.reindex (terminalMap terminal)
  rw [fibrantNat.reindex_compose]
  exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl)

private def checkedSeven {context : Presheaf.{0}} (site : Telescope context count)
    (expected : ExpectedType context) (sameType : (natIn context).type = expected.type) : SurfaceAt site expected.form :=
  ⟨convert (eqIso sameType) (numeral context),
    .convert expected.form (eqIso sameType) (seven site).term, rfl⟩

private theorem inferNat (available : Bool) {context : Presheaf.{0}} (site : Telescope context count)
    (decl : VariableDeclarations site) :
    inferTypeWithDeclarations (host available) site decl (.name 0) = some ⟨natIn context, none⟩ := by
  rw [inferTypeWithDeclarations.eq_def]
  rfl

private theorem checkSeven (available : Bool) {context : Presheaf.{0}} (site : Telescope context count)
    (decl : VariableDeclarations site) (expected : ExpectedType context) (sameType : (natIn context).type = expected.type) :
    checkWithDeclarations (host available) site decl (.name 7) ⟨expected, none⟩ = some (checkedSeven site expected sameType) := by
  rw [checkWithDeclarations.eq_def]
  change (synthesizeWithDeclarations (host available) site decl (.name 7)).bind
    (fun read => read.coerce registry expected.form) = _
  rw [synthesizeWithDeclarations.eq_def]
  change (seven site).coerce registry expected.form = some (checkedSeven site expected sameType)
  apply ((seven site).coerce_exact registry expected.form _).mpr
  refine ⟨eqIso sameType, ?_, rfl⟩
  classical
  change (if same : (natIn context).type = expected.type then some (eqIso same) else none) = _
  rw [dite_eq_left sameType]
  rfl

private def endpoints : Endpoints ambient
  | false => (checkedSeven scope (endpoint false) (sameEndpointType false)).member
  | true => (checkedSeven scope (endpoint true) (sameEndpointType true)).member

private def checkedBody : SurfaceAt (.dimension scope) family.form := checkedSeven (.dimension scope) family rfl

private theorem endpoints_fit : BoundaryMatches checkedBody.member endpoints := by
  have exactBody : checkedBody.member = numeral lineContext := by
    apply section_eq_of_member
    exact Map.equal_of_apply_eq fun _ => rfl
  intro side
  rw [exactBody]
  apply Map.equal_of_apply_eq
  intro d place
  have close (which : Bool) : HEq ((endpoints which).member.apply place) ((numeral terminal).member.apply place) := by
    cases which
    · exact convert_section_heq (sameEndpointType false) (numeral terminal) place
    · exact convert_section_heq (sameEndpointType true) (numeral terminal) place
  exact eq_of_heq (show HEq ((computedEndpoints (numeral lineContext) side).member.apply place)
    ((numeral terminal).member.apply place) from HEq.rfl) |>.trans (eq_of_heq (close side).symm)

private def lexicalPath : LexicalType 0 scope.dimensionCount := .path (.name 0) (.name 7) (.name 7)
private def abstraction : LexicalTerm 0 scope.dimensionCount := .pathAbstract (.name 7)
private def written : LexicalTerm 0 scope.dimensionCount := .annotate lexicalPath abstraction

private def expected : TypeReading terminal :=
  ⟨⟨pathType endpoints, formPath family.form endpoints⟩, some (.formed family.form endpoints)⟩

private theorem inferPath (available : Bool) : inferType (host available) scope lexicalPath = some expected := by
  unfold inferType lexicalPath
  rw [inferTypeWithDeclarations.eq_def]
  simp only [Option.bind_eq_bind]
  erw [inferNat available (.dimension scope) (VariableDeclarations.default scope).dimensionExtension]
  erw [Option.bind_some]
  erw [checkSeven available scope (VariableDeclarations.default scope) (endpoint false) (sameEndpointType false)]
  erw [Option.bind_some]
  erw [checkSeven available scope (VariableDeclarations.default scope) (endpoint true) (sameEndpointType true)]
  rfl

private def pathValue : SurfaceAt scope expected.expected.form :=
  ExpectedType.introducePath family.form endpoints checkedBody endpoints_fit

private theorem bodyChecks (available : Bool) :
    checkWithDeclarations (host available) (.dimension scope) (VariableDeclarations.default scope).dimensionExtension
      (.name 7) ⟨family, none⟩ = some checkedBody :=
  checkSeven available (.dimension scope) _ family rfl

private theorem checkAbstraction : check (host true) scope abstraction expected = some pathValue := by
  unfold check abstraction
  rw [checkWithDeclarations.eq_def]
  change (ExpectedType.StandardPathHead.formed family.form endpoints).checkOptional
    (fun goal => checkWithDeclarations (host true) (.dimension scope) (VariableDeclarations.default scope).dimensionExtension
      (.name 7) ⟨goal, none⟩) (host true).pathBoundary = some pathValue
  apply (ExpectedType.StandardPathHead.checkOptional_formed_exact family.form endpoints _ _ _).mpr
  exact ⟨checkedBody, classicalBoundary ambient, bodyChecks true, rfl, endpoints_fit, rfl⟩

private theorem checkDeclined : check (host false) scope abstraction expected = none := by
  unfold check abstraction
  rw [checkWithDeclarations.eq_def]
  change (ExpectedType.StandardPathHead.formed family.form endpoints).checkOptional
    (fun goal => checkWithDeclarations (host false) (.dimension scope) (VariableDeclarations.default scope).dimensionExtension
      (.name 7) ⟨goal, none⟩) (host false).pathBoundary = none
  change (checkWithDeclarations (host false) (.dimension scope) (VariableDeclarations.default scope).dimensionExtension
    (.name 7) ⟨family, none⟩).bind
    (fun body => match (host false).pathBoundary ambient with
      | none => none
      | some boundary => ExpectedType.checkPathBoundary family.form endpoints body boundary) = none
  rw [bodyChecks false]
  rfl

/-- The surface type synthesizes its own canonical Path witness. With
both checked endpoints and body equal to seven, the lexical abstraction
stores the boundary proof and retains the complete declared-path tree. -/
theorem checks_path_using_synthesized_witness :
    ∃ result, synthesize (host true) scope written = some result ∧
      result.inferredMember = ⟨expected.expected.type, pathValue.member, expected.expected.form⟩ ∧
      result.term.ruleTree = .node .pathAt [.node .leaf [], .node .leaf [], .node .leaf []] := by
  refine ⟨SurfaceReading.ofDecorated pathValue.term, ?_,
    congrArg (InferredMember.mk _ pathValue.member) pathValue.formation, rfl⟩
  unfold synthesize written
  rw [synthesizeWithDeclarations.eq_def]
  change (do
    let goal ← inferType (host true) scope lexicalPath
    let result ← check (host true) scope abstraction goal
    pure (SurfaceReading.ofDecorated result.term)) = _
  simp [inferPath, checkAbstraction, Option.bind_eq_bind]

/-- If the otherwise identical host declines the actual boundary
tester, the type still elaborates and the lexical term is rejected. -/
theorem declines_without_boundary_tester :
    inferType (host false) scope lexicalPath = some expected ∧ synthesize (host false) scope written = none := by
  refine ⟨inferPath false, ?_⟩
  unfold synthesize written
  rw [synthesizeWithDeclarations.eq_def]
  change (do
    let goal ← inferType (host false) scope lexicalPath
    let result ← check (host false) scope abstraction goal
    pure (SurfaceReading.ofDecorated result.term)) = _
  simp [inferPath, checkDeclined, Option.bind_eq_bind]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.PathExample
