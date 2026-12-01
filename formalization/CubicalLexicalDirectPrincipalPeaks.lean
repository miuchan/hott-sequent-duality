import CubicalLexicalDirectRootRules

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)

/-- On spines of names, cuts and ascriptions, remember only the
constructors. In particular no lexical substitution words are kept. -/
inductive PassiveSpine where
  | name
  | cut (child : PassiveSpine)
  | ascribe (child : PassiveSpine)
  | ascribeCode (child : PassiveSpine)

def passiveSpine : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Option PassiveSpine
  | _, _, _, _, .name _ => some .name
  | _, _, _, _, .cut _ body => (passiveSpine body).map PassiveSpine.cut
  | _, _, _, _, .ascribeBuilt _ body => (passiveSpine body).map PassiveSpine.ascribe
  | _, _, _, _, .ascribeBuiltCode _ body => (passiveSpine body).map PassiveSpine.ascribeCode
  | _, _, _, _, _ => none

theorem PrincipalStep.passiveSpine_none {host : Host} {context : Presheaf.{0}} {count : Nat}
    {scope : Telescope context count} {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : PrincipalStep host first next) : first.passiveSpine = none := by
  induction move
  case root move => cases move <;> rfl
  all_goals first | rfl | simp_all only [passiveSpine, Option.map_none]

theorem principalNormal_of_spine {host : Host} {context : Presheaf.{0}} {count : Nat}
    {scope : Telescope context count} {decls : VariableDeclarations scope} {written : CutSource scope decls}
    {shape : PassiveSpine} (observed : written.passiveSpine = some shape) : PrincipalNormal host written := by
  intro next step
  rw [step.passiveSpine_none] at observed
  cases observed

/-- Record just the passive constructor observation of a principal
transition. Its endpoints may be represented by any term at the
fixed scope, so script erasure can identify additional representatives. -/
def SpineStep (host : Host) {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    (decls : VariableDeclarations scope) (first next : Option PassiveSpine) : Prop :=
  ∃ source target : CutSource scope decls,
    source.passiveSpine = first ∧ target.passiveSpine = next ∧ PrincipalStep host source target

theorem SpineStep.no_from_passive {host : Host} {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {shape : PassiveSpine} {next : Option PassiveSpine} :
    ¬ SpineStep host scope decls (some shape) next := by
  rintro ⟨source, target, observed, _, step⟩
  exact principalNormal_of_spine observed target step

theorem SpineStep.no_common_reduct {host : Host} {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {left right : PassiveSpine} (different : left ≠ right) :
    ¬ ∃ target, ReductionPath (SpineStep host scope decls) (some left) target ∧
      ReductionPath (SpineStep host scope decls) (some right) target := by
  rintro ⟨target, first, next⟩
  cases first with
  | more step _ => exact SpineStep.no_from_passive step
  | refl =>
    cases next with
    | more step _ => exact SpineStep.no_from_passive step
    | refl => exact different rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.PrincipalPathPeakExample

open CutSource (PrincipalStep PrincipalSteps PrincipalNormal PassiveSpine SpineStep)
open SimpleFunctions (ReductionPath)
open BoundSides (Dimension)
open FormationCompiler (Derivation)
open PresheafNat (terminal fibrantNat)
open DependentPaths (Ambient BoundaryMatches Endpoints computedEndpoints endpointSite endpointPosition scopedPosition)
open Russell.UATransport (intervalProduct)
open PathConfluenceObstruction (classicalBoundary registry eqIso convert_section_heq)
open Lexical (SubstitutionContext TypeReading checkedEndpoints)

private abbrev root := Telescope.empty terminal
private def declarations := VariableDeclarations.default root
private def terminalMap (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩
private def natAt (context : Presheaf.{0}) : ExpectedType context :=
  ⟨fibrantNat.reindex (terminalMap context), .pull (.given fibrantNat) (terminalMap context)⟩
private abbrev family := natAt (intervalProduct terminal)
private def ambient : TypeReading (intervalProduct terminal) := ⟨family, none⟩
private def endType (side : Bool) : ExpectedType terminal :=
  ⟨_, .pull family.form (endpointSite terminal side)⟩

private def numeral (context : Presheaf.{0}) (n : Nat) : Section (natAt context).type :=
  ⟨⟨fun site => ⟨site, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def named (scope : Telescope context count) (n : Nat) : SurfaceReading scope :=
  .ofDecorated (.given (natAt context).form (numeral context n))

private noncomputable def typeName {context : Presheaf.{0}} {count : Nat} (_ : Telescope context count) (label : Nat) :
    Option (ExpectedType context) := by
  classical
  exact if label = 0 then some (natAt context)
    else if equal : context = terminal then
      if label = 1 ∨ label = 2 then some (equal.symm ▸ endType false) else none
    else none

private noncomputable def host : Host where
  lexical := {
    conversions := registry
    typeName := typeName
    termName scope n := some (named scope n)
    pathHead _ := none
    pathBoundary family := some (classicalBoundary family)
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private theorem sameEndpointType (side : Bool) : (natAt terminal).type = (endType side).type := by
  symm
  change (fibrantNat.reindex (terminalMap (intervalProduct terminal))).reindex (endpointSite terminal side) =
    fibrantNat.reindex (terminalMap terminal)
  rw [fibrantNat.reindex_compose]
  exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl)

private def checkedSeven (scope : Telescope context count) (expected : ExpectedType context)
    (equal : (natAt context).type = expected.type) : SurfaceAt scope expected.form :=
  ⟨_, .convert expected.form (eqIso equal) (named scope 7).term, rfl⟩

private theorem checkedSeven_exact (scope : Telescope context count) (expected : ExpectedType context)
    (equal : (natAt context).type = expected.type) :
    (named scope 7).coerce registry expected.form = some (checkedSeven scope expected equal) := by
  apply ((named scope 7).coerce_exact registry expected.form _).mpr
  refine ⟨eqIso equal, ?_, rfl⟩
  classical
  change (if same : (natAt context).type = expected.type then some (eqIso same) else none) = _
  rw [dite_eq_left equal]
  rfl

private def endpoint (side : Bool) : SurfaceAt root (endType side).form := checkedSeven root (endType side) (sameEndpointType side)
private def checkedBody : SurfaceAt root.dimension family.form := checkedSeven root.dimension family rfl

private theorem endpoints_fit : BoundaryMatches checkedBody.member (checkedEndpoints family.form (endpoint false) (endpoint true)) := by
  have exactBody : checkedBody.member = numeral (intervalProduct terminal) 7 := by
    apply section_eq_of_member
    exact Map.equal_of_apply_eq fun _ => rfl
  intro side
  rw [exactBody]
  apply Map.equal_of_apply_eq
  intro d site
  have exactEndpoint (which : Bool) :
      HEq (((checkedEndpoints family.form (endpoint false) (endpoint true)) which).member.apply site) ((numeral terminal 7).member.apply site) := by
    cases which
    · exact convert_section_heq (sameEndpointType false) (numeral terminal 7) site
    · exact convert_section_heq (sameEndpointType true) (numeral terminal 7) site
  exact eq_of_heq (show HEq ((computedEndpoints (numeral (intervalProduct terminal) 7) side).member.apply site)
    ((numeral terminal 7).member.apply site) from HEq.rfl) |>.trans (eq_of_heq (exactEndpoint side).symm)

private noncomputable def boundary : CutBoundary.PathPremises host.lexical family.form (named root 7) (named root 7) (named root.dimension 7) :=
  ⟨endpoint false, endpoint true, checkedBody, checkedSeven_exact root (endType false) _,
    checkedSeven_exact root (endType true) _, checkedSeven_exact root.dimension family rfl, classicalBoundary family.type,
    rfl, endpoints_fit⟩

private def position : Dimension root.dimensionCount := .bottom
private theorem selectedEndpoint : Geometry.AtEndpoint (WrittenPosition.ofScoped root position) false := by
  apply (Geometry.atEndpoint_iff _ _).mpr
  rw [WrittenPosition.interpret_scoped]
  exact Map.equal_of_apply_eq (fun _ => rfl)

private def endpointCode : Expr .formation 0 root.dimensionCount := .name 1
private theorem selectedType : Forms host root declarations endpointCode ⟨endType false, none⟩ := by
  apply Forms.typeName
  change typeName root 1 = some (endType false)
  simp [typeName]

private def lineCode : Expr .formation 0 root.dimension.dimensionCount := .name 0
private theorem lineAt : Forms host root.dimension declarations.dimensionExtension lineCode ambient :=
  .typeName rfl

private def written : CutSource root declarations := .pathApply (.pathAt lineCode (.name 7) (.name 7) (.name 7)) position
private def beta : CutSource root declarations := .cut (SubstitutionContext.singleDimension declarations position) (.ascribeBuilt lineCode (.name 7))
private def atZero : CutSource root declarations := .ascribeBuilt endpointCode (.name 7)

private theorem betaStep : PrincipalStep host written beta :=
  .root (.declaredPath lineAt (.name rfl) (.name rfl) (.name rfl) boundary position)

private theorem endpointStep : PrincipalStep host written atZero :=
  .root (.endpoint lineAt (.name rfl) (.name rfl) (.name rfl) boundary position false selectedEndpoint selectedType)

/-- Both typed steps actually apply to the same declared Path. The
normal forms have different constructors and exactly equal readings. -/
theorem declared_path_terminal_fork :
    PrincipalStep host written beta ∧ PrincipalStep host written atZero ∧
    PrincipalNormal host beta ∧ PrincipalNormal host atZero ∧ beta ≠ atZero ∧
    CutSource.observe host beta = CutSource.observe host atZero := by
  refine ⟨betaStep, endpointStep, CutSource.principalNormal_of_spine rfl,
    CutSource.principalNormal_of_spine rfl, ?_, CutSource.principalPaths_same_reading (.single betaStep) (.single endpointStep)⟩
  intro same
  have shape := congrArg CutSource.passiveSpine same
  change some (PassiveSpine.cut (.ascribe .name)) = some (PassiveSpine.ascribe .name) at shape
  cases shape

/-- Erasing the written substitutions still leaves a cut on one branch
and an ascription on the other. Even the induced spine graph admits
no common reduct. -/
theorem declared_path_no_common_spine :
    ¬ ∃ target, ReductionPath (SpineStep host root declarations) beta.passiveSpine target ∧
      ReductionPath (SpineStep host root declarations) atZero.passiveSpine target :=
  SpineStep.no_common_reduct (by intro same; cases same)


theorem declared_path_no_literal_common_reduct :
    ¬ ∃ target, PrincipalSteps host beta target ∧ PrincipalSteps host atZero target := by
  rintro ⟨target, left, right⟩
  obtain ⟨_, _, normalBeta, normalEndpoint, different, _⟩ := declared_path_terminal_fork
  exact different ((normalBeta.stuck_path left).trans (normalEndpoint.stuck_path right).symm)

/-- Both edges also exist after forgetting the scripts and other
payloads. The two different passive constructor spines cannot join. -/
theorem declared_path_erased_fork :
    SpineStep host root declarations written.passiveSpine beta.passiveSpine ∧
    SpineStep host root declarations written.passiveSpine atZero.passiveSpine ∧
    ¬ ∃ target, ReductionPath (SpineStep host root declarations) beta.passiveSpine target ∧
      ReductionPath (SpineStep host root declarations) atZero.passiveSpine target :=
  ⟨⟨written, beta, rfl, rfl, betaStep⟩, ⟨written, atZero, rfl, rfl, endpointStep⟩, declared_path_no_common_spine⟩

private def endReading : InferredMember terminal :=
  ⟨(endType false).type, (endpoint false).member, (endType false).form⟩

private theorem observedEndpoint : CutSource.observe host atZero = some endReading := by
  have derives : CutSource.Derives host atZero (SurfaceReading.ofDecorated (endpoint false).term) :=
    .ascribeBuilt selectedType (.name rfl) boundary.lowChecked
  rw [← CutSource.observe_exact, derives.accepts]
  rfl

/-- The written source and each terminal branch actually compile to
certificates with the same native readback, at the literal lower
formation and with numeral seven. -/
theorem declared_path_compiled_fork (receiver : Conversions) :
    (CutSource.compile host written).bind (ParameterSurface.infer receiver) = some endReading ∧
    (CutSource.compile host beta).bind (ParameterSurface.infer receiver) = some endReading ∧
    (CutSource.compile host atZero).bind (ParameterSurface.infer receiver) = some endReading ∧
    ((endpoint false).member.member.apply (d := 0) ()).2 = (7 : Nat) := by
  have sourceEq := (endpointStep.toEquality (CutSource.principalRules_sound host)).observe_eq
  have betaEq := CutSource.principalPaths_same_reading (.single betaStep) (.single endpointStep)
  simp only [CutSource.observe_compiled]
  refine ⟨sourceEq.trans observedEndpoint, betaEq.trans observedEndpoint, observedEndpoint, ?_⟩
  have point := convert_section_heq (sameEndpointType false) (numeral terminal 7) (d := 0) ()
  exact congrArg (fun value => value.2) (eq_of_heq point)

/-- An exported typed witness keeps the two constructor observations
explicit for comparison with other notions of script erasure. -/
theorem exists_declared_path_spine_peak :
    ∃ (exampleHost : Host) (decls : VariableDeclarations (Telescope.empty terminal))
      (source first next : CutSource (Telescope.empty terminal) decls),
      PrincipalStep exampleHost source first ∧ PrincipalStep exampleHost source next ∧
      first.passiveSpine = some (PassiveSpine.cut (.ascribe .name)) ∧
      next.passiveSpine = some (PassiveSpine.ascribe .name) ∧
      CutSource.observe exampleHost first = CutSource.observe exampleHost next :=
  ⟨host, declarations, written, beta, atZero, betaStep, endpointStep, rfl, rfl,
    CutSource.principalPaths_same_reading (.single betaStep) (.single endpointStep)⟩

/-- Two written names can denote the very same checked endpoint
formation. Both principal contractions read back at that formation. -/
theorem exists_declared_endpoint_alias_peak :
    ∃ (exampleHost : Host) (decls : VariableDeclarations (Telescope.empty terminal))
      (source : CutSource (Telescope.empty terminal) decls) (reading : InferredMember terminal),
      CutSource.PrincipalRoot exampleHost source (.ascribeBuilt (.name 1) (.name 7)) ∧
      CutSource.PrincipalRoot exampleHost source (.ascribeBuilt (.name 2) (.name 7)) ∧
      CutSource.observe exampleHost (.ascribeBuilt (.name 1) (.name 7) : CutSource _ decls) = some reading ∧
      ∃ (expected : TypeReading terminal) (operand : SurfaceReading (Telescope.empty terminal))
        (selected : SurfaceAt (Telescope.empty terminal) expected.expected.form),
        Forms (kind := .formation) exampleHost (Telescope.empty terminal) decls (Expr.name 1) expected ∧
        Forms (kind := .formation) exampleHost (Telescope.empty terminal) decls (Expr.name 2) expected ∧
        CutSource.Derives exampleHost (.name 7 : CutSource _ decls) operand ∧
        operand.coerce exampleHost.lexical.conversions expected.expected.form = some selected := by
  have aliasType : Forms host root declarations (.name 2 : Expr .formation 0 root.dimensionCount)
      ⟨endType false, none⟩ := by
    apply Forms.typeName
    change typeName root 2 = some (endType false)
    simp [typeName]
  exact ⟨host, declarations, written, endReading,
    .endpoint lineAt (.name rfl) (.name rfl) (.name rfl) boundary position false selectedEndpoint selectedType,
    .endpoint lineAt (.name rfl) (.name rfl) (.name rfl) boundary position false selectedEndpoint aliasType,
    observedEndpoint, ⟨endType false, none⟩, named root 7, endpoint false,
    selectedType, aliasType, .name rfl, boundary.lowChecked⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.PrincipalPathPeakExample
