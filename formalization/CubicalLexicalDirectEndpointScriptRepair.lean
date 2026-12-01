import CubicalLexicalDirectAdministrativeScriptRepresentatives
import CubicalLexicalDirectEmptyPath

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

theorem EmptyFaceRoot.replayRepresentative {source target representative : CutSource scope decls}
    (step : EmptyFaceRoot host source target) (same : ScriptEquivalent source representative) :
    ∃ target', EmptyFaceRoot host representative target' ∧ ScriptEquivalent target target' := by
  cases step with
  | equation empty sourceAt targetAt formed =>
    exact ⟨_, .equation empty (same.recheck sourceAt) targetAt formed, .refl _⟩

/-- Empty-face equations can extend any root relation with exact
script replay. The original checked target remains a valid choice. -/
theorem RootScriptReplay.withEmptyFaceEquations {core : RootRelation}
    (replay : RootScriptReplay core) (host : Host) :
    RootScriptReplay ⟨fun source target => core.moves source target ∨ EmptyFaceRoot host source target⟩ := by
  intro _ _ _ _ _ _ _ move same
  rcases move with prior | empty
  · obtain ⟨target', accepted, scripts⟩ := replay prior same
    exact ⟨target', .inl accepted, scripts⟩
  · obtain ⟨target', accepted, scripts⟩ := empty.replayRepresentative same
    exact ⟨target', .inr accepted, scripts⟩

private def namedImages (ctx : SubstitutionContext) :
    LexicalSubstitution ctx.n ctx.source.dimensionCount ctx.m ctx.target.dimensionCount :=
  ⟨fun _ => .name 0, ctx.written.dimension⟩

private def namedGeometry (ctx : SubstitutionContext) : Geometry ctx.source ctx.target (namedImages ctx) :=
  ⟨ctx.geometry.map, ctx.geometry.code, ctx.geometry.coordinate_eq⟩

private def hasNamedFirstImage : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} → CutSource scope decls → Bool
  | _, _, _, _, .cut ctx _ =>
    if hasVariable : 0 < ctx.n then
      match ctx.written.variable ⟨0, hasVariable⟩ with
      | .name _ => true
      | _ => false
    else false
  | _, _, _, _, _ => false

private theorem forkBeta_noNamedImage {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) : hasNamedFirstImage beta = false := by
  rw [fork.betaShape]
  change (if hasVariable : 0 < count then
    (match (LexicalTerm.variable ⟨0, hasVariable⟩ : LexicalTerm count scope.dimensionCount) with
      | .name _ => true | _ => false)
    else false) = false
  split <;> rfl

private theorem noRepair_at_namedImage {source target : CutSource scope decls}
    (named : hasNamedFirstImage source = true) (step : EndpointRepairRoot host source target) : False := by
  cases step with
  | toEndpoint fork _ =>
    rw [forkBeta_noNamedImage fork] at named
    cases named
  | toBeta fork _ =>
    obtain ⟨_, _, shape⟩ := fork.endpointShape
    rw [shape] at named
    cases named

/-- With an ordinary variable in scope, a literal beta-side repair
is lost when the cut uses named ordinary images with the same map.
The recoded source has the exact checker output of the old source. -/
theorem CheckedEndpointFork.literalRepair_not_scriptReplay {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) (binder : 0 < count)
    (decreases : endpoint.reductionWeight ≤ beta.reductionWeight) :
    ∃ representative, ScriptEquivalent beta representative ∧
      EndpointRepairRoot host beta endpoint ∧
      (∃ read, eliminate host beta = some read ∧ eliminate host representative = some read) ∧
      ∀ target, ¬ (withEndpointRepair host).moves representative target := by
  let ctx := SubstitutionContext.singleDimension decls fork.position
  let representative := CutSource.cut (recodeCut ctx (namedImages ctx) (namedGeometry ctx))
    (.ascribeBuilt fork.family fork.line)
  have same : ScriptEquivalent beta representative :=
    fork.betaShape.symm ▸ ScriptEquivalent.cut ctx (namedImages ctx) (namedGeometry ctx) rfl (.refl _)
  obtain ⟨computation⟩ := fork.exact
  have named : hasNamedFirstImage representative = true := by
    change (if _ : 0 < count then true else false) = true
    exact dite_eq_left binder
  refine ⟨representative, same, .toEndpoint fork decreases,
    ⟨_, computation.sourceAt.accepts, (same.recheck computation.sourceAt).accepts⟩, ?_⟩
  have blocked {first target : CutSource scope decls}
      (step : (withEndpointRepair host).moves first target) (hasName : hasNamedFirstImage first = true) : False := by
    rcases step with (principal | fusion) | repair
    · cases principal <;> cases hasName
    · cases fusion <;> cases hasName
    · exact noRepair_at_namedImage hasName repair
  exact fun _ step => blocked step named

private theorem EndpointRepairRoot.checked {source target : CutSource scope decls}
    (move : EndpointRepairRoot host source target) : Nonempty (PrincipalComputation host source target) := by
  cases move with
  | toEndpoint fork _ => exact fork.exact
  | toBeta fork _ =>
    obtain ⟨accepted⟩ := fork.exact
    exact ⟨⟨accepted.after, accepted.before, accepted.targetAt, accepted.sourceAt, accepted.reads.symm⟩⟩

/-- The recoded endpoint rule still requires one of the original
checked forks. It allows its source cut to use any spelling of the
same interpreted substitution and retains the actual checked target. -/
def scriptEndpointRepairRules (host : Host) : RootRelation :=
  ⟨fun representative target => ∃ original, EndpointRepairRoot host original target ∧ ScriptEquivalent original representative⟩

theorem scriptEndpointRepairRules_scriptReplay (host : Host) :
    RootScriptReplay (scriptEndpointRepairRules host) := by
  rintro _ _ _ _ source target representative ⟨original, accepted, scripts⟩ next
  exact ⟨target, ⟨original, accepted, scripts.trans next⟩, .refl _⟩

theorem scriptEndpointRepairRules_exact {source target : CutSource scope decls}
    (move : (scriptEndpointRepairRules host).moves source target) :
    Nonempty (PrincipalComputation host source target) := by
  obtain ⟨_, move, scripts⟩ := move
  obtain ⟨accepted⟩ := move.checked
  exact ⟨⟨accepted.before, accepted.after, scripts.recheck accepted.sourceAt, accepted.targetAt, accepted.reads⟩⟩

theorem scriptEndpointRepairRules_sound (host : Host) : RootSound (scriptEndpointRepairRules host) host := by
  intro _ _ _ _ _ _ move
  obtain ⟨accepted⟩ := scriptEndpointRepairRules_exact move
  exact .principal accepted

theorem ScriptEquivalent.preorderWord_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : first.preorderWord = next.preorderWord := by
  induction same with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next
  | compose _ _ _ _ cap walls => simp only [preorderWord, cap, funext walls]
  | _ => simp_all only [preorderWord] <;> rfl

/-- The recoded source has the same full constructor word. The
original strict reduction weight or preorder tie-break survives. -/
theorem scriptEndpointRepairRules_decreases (host : Host) : RootLexDecreasing (scriptEndpointRepairRules host) := by
  rintro _ _ _ _ _ _ ⟨_, move, scripts⟩
  have less := move.decreases
  unfold LexRankLt at less ⊢
  have sameRank := congrArg preorderValue scripts.preorderWord_eq
  simp only [preorderRank] at less ⊢
  rw [scripts.weight_eq, sameRank] at less
  exact less

/-- The principal and fusion rules with the checked endpoint repair
that allows recoding of the source cut. -/
def withScriptEndpointRepair (host : Host) : RootRelation :=
  ⟨fun source target => (principalWithCutFusion host).moves source target ∨ (scriptEndpointRepairRules host).moves source target⟩

theorem withEndpointRepair_intoScriptRepair (host : Host) {source target : CutSource scope decls}
    (step : (withEndpointRepair host).moves source target) : (withScriptEndpointRepair host).moves source target := by
  rcases step with prior | repair
  · exact .inl prior
  · exact .inr ⟨source, repair, .refl _⟩

theorem withScriptEndpointRepair_scriptReplay (host : Host) :
    RootScriptReplay (withScriptEndpointRepair host) := by
  intro _ _ _ _ source target representative step same
  rcases step with prior | repair
  · obtain ⟨target', move, equivalent⟩ := principalWithCutFusion_scriptReplay host prior same
    exact ⟨target', .inl move, equivalent⟩
  · obtain ⟨target', move, equivalent⟩ := scriptEndpointRepairRules_scriptReplay host repair same
    exact ⟨target', .inr move, equivalent⟩

theorem withScriptEndpointRepair_sound (host : Host) : RootSound (withScriptEndpointRepair host) host := by
  intro _ _ _ _ _ _ step
  exact step.elim (principalWithCutFusion_sound host) (scriptEndpointRepairRules_sound host)

theorem withScriptEndpointRepair_decreases (host : Host) : RootLexDecreasing (withScriptEndpointRepair host) := by
  intro _ _ _ _ _ _ step
  exact step.elim (fun move => .inl (principalWithCutFusion_decrease host move))
    (scriptEndpointRepairRules_decreases host)

theorem withScriptEndpointRepair_stronglyNormalizing (host : Host) :
    WellFounded (fun target source : CutSource scope decls => ContextStep (withScriptEndpointRepair host) source target) :=
  ContextStep.lexStronglyNormalizing (withScriptEndpointRepair_decreases host)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.OpenEndpointScriptExample

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open PresheafNat (terminal fibrantNat)
open DependentPaths (Ambient BoundaryMatches Endpoints computedEndpoints endpointSite endpointPosition scopedPosition)
open Russell.UATransport (intervalProduct)
open PathConfluenceObstruction (classicalBoundary registry eqIso convert_section_heq)
open Lexical (SubstitutionContext TypeReading checkedEndpoints)

private abbrev parameter := fibrantNat.family.total
private abbrev root := Telescope.term (Telescope.empty terminal) fibrantNat
private def declarations := VariableDeclarations.default root
private def terminalMap (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩
private def natAt (context : Presheaf.{0}) : ExpectedType context :=
  ⟨fibrantNat.reindex (terminalMap context), .pull (.given fibrantNat) (terminalMap context)⟩
private abbrev family := natAt (intervalProduct parameter)
private def ambient : TypeReading (intervalProduct parameter) := ⟨family, none⟩
private def endType (side : Bool) : ExpectedType parameter :=
  ⟨_, .pull family.form (endpointSite parameter side)⟩

private def numeral (context : Presheaf.{0}) (n : Nat) : Section (natAt context).type :=
  ⟨⟨fun site => ⟨site, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def named (scope : Telescope context count) (n : Nat) : SurfaceReading scope :=
  .ofDecorated (.given (natAt context).form (numeral context n))

private def typeName {context : Presheaf.{0}} {count : Nat} (_ : Telescope context count) (label : Nat) :
    Option (ExpectedType context) :=
  if label = 0 then some (natAt context)
  else some ⟨_, .pull (natAt (intervalProduct context)).form (endpointSite context false)⟩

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

private theorem sameEndpointType (side : Bool) : (natAt parameter).type = (endType side).type := by
  symm
  change (fibrantNat.reindex (terminalMap (intervalProduct parameter))).reindex (endpointSite parameter side) =
    fibrantNat.reindex (terminalMap parameter)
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
  have exactBody : checkedBody.member = numeral (intervalProduct parameter) 7 := by
    apply section_eq_of_member
    exact Map.equal_of_apply_eq fun _ => rfl
  intro side
  rw [exactBody]
  apply Map.equal_of_apply_eq
  intro d site
  have exactEndpoint (which : Bool) :
      HEq (((checkedEndpoints family.form (endpoint false) (endpoint true)) which).member.apply site) ((numeral parameter 7).member.apply site) := by
    cases which
    · exact convert_section_heq (sameEndpointType false) (numeral parameter 7) site
    · exact convert_section_heq (sameEndpointType true) (numeral parameter 7) site
  exact eq_of_heq (show HEq ((computedEndpoints (numeral (intervalProduct parameter) 7) side).member.apply site)
    ((numeral parameter 7).member.apply site) from HEq.rfl) |>.trans (eq_of_heq (exactEndpoint side).symm)

private noncomputable def boundary : CutBoundary.PathPremises host.lexical family.form (named root 7) (named root 7) (named root.dimension 7) :=
  ⟨endpoint false, endpoint true, checkedBody, checkedSeven_exact root (endType false) _,
    checkedSeven_exact root (endType true) _, checkedSeven_exact root.dimension family rfl, classicalBoundary family.type,
    rfl, endpoints_fit⟩

private def position : Dimension root.dimensionCount := .bottom
private theorem selectedEndpoint : Geometry.AtEndpoint (WrittenPosition.ofScoped root position) false := by
  apply (Geometry.atEndpoint_iff _ _).mpr
  rw [WrittenPosition.interpret_scoped]
  exact Map.equal_of_apply_eq (fun _ => rfl)

private def endpointCode : Expr .formation 1 root.dimensionCount := .name 1
private theorem selectedType : Forms host root declarations endpointCode ⟨endType false, none⟩ := by
  apply Forms.typeName
  change typeName root 1 = some (endType false)
  simp [typeName, endType]

private def lineCode : Expr .formation 1 root.dimension.dimensionCount := .name 0
private theorem lineAt : Forms host root.dimension declarations.dimensionExtension lineCode ambient :=
  .typeName rfl

private def written : CutSource root declarations := .pathApply (.pathAt lineCode (.name 7) (.name 7) (.name 7)) position
private def beta : CutSource root declarations := .cut (SubstitutionContext.singleDimension declarations position) (.ascribeBuilt lineCode (.name 7))
private def atZero : CutSource root declarations := .ascribeBuilt endpointCode (.name 7)

private theorem betaStep : CutSource.PrincipalRoot host written beta :=
  .declaredPath lineAt (.name rfl) (.name rfl) (.name rfl) boundary position

private theorem endpointStep : CutSource.PrincipalRoot host written atZero :=
  .endpoint lineAt (.name rfl) (.name rfl) (.name rfl) boundary position false selectedEndpoint selectedType

private def fork : CutSource.CheckedEndpointFork host beta atZero :=
  ⟨lineCode, .name 7, .name 7, .name 7, position, betaStep, endpointStep, rfl, ⟨endpointCode, .name 7, rfl⟩⟩

/-- A declared constant Nat path in a context with one ordinary
parameter gives an actual accepted counterexample to strict
replay of the literal repair rule. -/
theorem existing_endpoint_repair_is_not_script_replay :
    ¬ CutSource.RootScriptReplay (CutSource.withEndpointRepair host) := by
  obtain ⟨representative, equivalent, repair, _, noRoot⟩ :=
    fork.literalRepair_not_scriptReplay (by decide) (by decide)
  intro replay
  obtain ⟨target, move, _⟩ := replay (.inr repair) equivalent
  exact noRoot target move

theorem checked_recoding_replays_actual_endpoint_fork :
    ∃ representative, CutSource.ScriptEquivalent beta representative ∧
      (CutSource.withScriptEndpointRepair host).moves representative atZero ∧
      (∃ read, CutSource.eliminate host beta = some read ∧ CutSource.eliminate host representative = some read) ∧
      ∀ target, ¬ (CutSource.withEndpointRepair host).moves representative target := by
  obtain ⟨representative, equivalent, repair, accepted, noRoot⟩ :=
    fork.literalRepair_not_scriptReplay (by decide) (by decide)
  exact ⟨representative, equivalent, .inr ⟨beta, repair, equivalent⟩, accepted, noRoot⟩


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.OpenEndpointScriptExample
