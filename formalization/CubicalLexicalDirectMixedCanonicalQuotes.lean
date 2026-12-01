import CubicalLexicalDirectCanonicalEmptyQuotes
import CubicalLexicalDirectPathOperandPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open CutBoundary (PathPremises)
open DependentPaths (endpointSite)
open Lexical (SubstitutionContext)
open Russell.UATransport (intervalProduct)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host} {base : RootRelation}

/-- Keep the actual canonical quotation after a checked competing
computation, when its target still passes the strict rank test. -/
theorem CanonicalEmptyQuoteRoot.requote {source quoted changed : CutSource scope decls}
    (initial : CanonicalEmptyQuoteRoot host source quoted)
    (competing : ContextualEquality host source changed)
    (eligible : 0 < changed.visibleNames ∨ 3 < changed.reductionWeight) :
    CanonicalEmptyQuoteRoot host changed quoted := by
  cases initial with
  | quote target checked _ =>
    cases checked with
    | equation empty sourceAt quoteAt compared =>
      obtain ⟨_, after, same⟩ := competing.transport sourceAt
      exact .quote target (.equation empty after quoteAt ((congrArg inferredExpected same).symm.trans compared)) eligible

/-- The mixed residual after re-quoting and checking script equality
with the intended canonical quotation. -/
structure SmallUnquotedBranch (result quoted : CutSource scope decls) : Prop where
  noNames : result.visibleNames = 0
  small : result.reductionWeight ≤ 3
  different : ¬ ScriptEquivalent result quoted

private theorem ContextStep.canonicalQuote_source_eligible {source target : CutSource scope decls}
    (move : ContextStep (canonicalEmptyQuoteRules host) source target) :
    0 < source.visibleNames ∨ 3 < source.reductionWeight := by
  induction move with
  | root entered =>
    cases entered with
    | quote _ _ eligible => exact eligible
  | @composeWall _ _ _ _ _ _ cap _ before after index _ _ ih =>
    have names := wallWeight_ge (fun i => (before i).visibleNames) index
    have mass := wallWeight_ge (fun i => (before i).reductionWeight) index
    simp only [visibleNames, reductionWeight]
    omega
  | _ =>
    simp only [visibleNames, reductionWeight]
    omega

/-- A small residual is terminal for canonical quotation even at
nested positions and after changing its scripts. Any further join
must use actual retained base computation. -/
theorem SmallUnquotedBranch.quote_terminal {result quoted : CutSource scope decls}
    (pending : SmallUnquotedBranch result quoted) (next : ScriptClass scope decls) :
    ¬ QuotientScriptStep (canonicalEmptyQuoteRules host) (scriptClass result) next := by
  intro step
  obtain ⟨_, actual, _⟩ :=
    (QuotientScriptStep.atRepresentative (canonicalEmptyQuoteRules_replay host) result next).mp step
  rcases actual.canonicalQuote_source_eligible with names | mass
  · rw [pending.noNames] at names
    exact (Nat.lt_irrefl 0) names
  · exact Nat.not_lt_of_ge pending.small mass

/-- A canonical root and a compatible checked base move join using
the same written quotation, unless the base result is small,
name-free, and in a different script class. -/
theorem CanonicalEmptyQuoteRoot.compatible_join_or_small {source quoted changed : CutSource scope decls}
    (initial : CanonicalEmptyQuoteRoot host source quoted)
    (sound : RootSound base host) (competing : ContextStep base source changed) :
    ReductionJoin (CanonicalMultipleEmptyStepFor base host) (scriptClass quoted) (scriptClass changed) ∨
      SmallUnquotedBranch changed quoted := by
  classical
  by_cases eligible : 0 < changed.visibleNames ∨ 3 < changed.reductionWeight
  · have answer := initial.requote (competing.toEquality sound) eligible
    exact .inl ⟨scriptClass quoted, .refl _, .single (.inr ⟨changed, quoted, .root answer, rfl, rfl⟩)⟩
  · by_cases same : ScriptEquivalent changed quoted
    · have literal : scriptClass changed = scriptClass quoted := Quotient.sound (s := scriptSetoid scope decls) same
      rw [literal]
      exact .inl (ReductionJoin.refl _ _)
    · exact .inr ⟨Nat.eq_zero_of_not_pos ((not_or.mp eligible).1),
        Nat.le_of_not_gt ((not_or.mp eligible).2), same⟩

theorem CanonicalEmptyQuoteRoot.principal_join_or_small {source quoted changed : CutSource scope decls}
    (initial : CanonicalEmptyQuoteRoot host source quoted)
    (principal : PrincipalRoot host source changed) :
    ReductionJoin (canonicalMultipleCheckedEmpty host) (scriptClass quoted) (scriptClass changed) ∨
      SmallUnquotedBranch changed quoted :=
  initial.compatible_join_or_small (checkedWithNameAliasRules_sound host)
    (.root (.inl (checkedScriptWithCutRepair_includesPrincipal host principal)))

theorem ContextSteps.canonicalQuote_into_combined {first next : CutSource scope decls}
    (steps : ContextSteps (canonicalEmptyQuoteRules host) first next) :
    ReductionPath (CanonicalMultipleEmptyStepFor base host) (scriptClass first) (scriptClass next) :=
  steps.lift scriptClass (fun step => .single (.inr ⟨_, _, step, rfl, rfl⟩))

private theorem principal_checked_into_combined {first next : CutSource scope decls}
    (step : PrincipalRoot host first next) : canonicalMultipleCheckedEmpty host (scriptClass first) (scriptClass next) :=
  (ContextStep.root (rule := checkedWithNameAliasRules host)
    (.inl (checkedScriptWithCutRepair_includesPrincipal host step))).checkedNames_into_canonicalMultipleEmpty
      step.visibleNames_le

section Path

variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper nextLower nextUpper : CutSource scope decls}
variable {body nextBody : CutSource scope.dimension decls.dimensionExtension}
variable {ambient : Lexical.TypeReading (intervalProduct context)}
variable {low high : SurfaceReading scope} {line : SurfaceReading scope.dimension}
variable (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
variable (lowerAt : Derives host lower low) (upperAt : Derives host upper high) (bodyAt : Derives host body line)
variable (boundary : PathPremises host.lexical ambient.expected.form low high line)
variable (position : Dimension scope.dimensionCount)
variable (lowerQuotes : ContextSteps (canonicalEmptyQuoteRules host) lower nextLower)
variable (upperQuotes : ContextSteps (canonicalEmptyQuoteRules host) upper nextUpper)
variable (bodyQuotes : ContextSteps (canonicalEmptyQuoteRules host) body nextBody)

include familyAt lowerAt upperAt bodyAt boundary lowerQuotes upperQuotes bodyQuotes in
/-- Quotations in the three actual operands commute with declared
Path beta. The body's quotation path is replayed under the same
checked type and original signed cut. -/
theorem declaredBeta_canonicalQuote_operands_join :
    ReductionJoin (canonicalMultipleCheckedEmpty host)
      (scriptClass (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)))
      (scriptClass (.pathApply (.pathAt family nextLower nextUpper nextBody) position)) := by
  obtain ⟨beta, preserved⟩ := declaredPath_beta_operands (canonicalEmptyQuoteRules_sound host)
    familyAt lowerAt upperAt bodyAt boundary position lowerQuotes upperQuotes bodyQuotes
  exact ⟨_, preserved.canonicalQuote_into_combined, .single (principal_checked_into_combined beta)⟩

include familyAt lowerAt upperAt bodyAt boundary lowerQuotes upperQuotes bodyQuotes in
/-- Quotations in declared endpoints and body commute with a
checked endpoint choice at its independent exact annotation. -/
theorem declaredEndpoint_canonicalQuote_operands_join (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {endpoint : Expr .formation count scope.dimensionCount}
    (endpointAt : Forms host scope decls endpoint
      ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩) :
    ReductionJoin (canonicalMultipleCheckedEmpty host)
      (scriptClass (.ascribeBuilt endpoint (if side then upper else lower)))
      (scriptClass (.pathApply (.pathAt family nextLower nextUpper nextBody) position)) := by
  obtain ⟨principal, preserved⟩ := declaredPath_endpoint_operands (canonicalEmptyQuoteRules_sound host)
    familyAt lowerAt upperAt bodyAt boundary position side atEnd endpointAt lowerQuotes upperQuotes bodyQuotes
  exact ⟨_, preserved.canonicalQuote_into_combined, .single (principal_checked_into_combined principal)⟩

end Path

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.MixedLambdaQuoteExample

open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open PathConfluenceObstruction (eqIso registry)
open PresheafNat (terminal fibrantNat)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

private def noFace : Face terminal where
  holds _ := False
  stable impossible _ := impossible.elim

private abbrev base := noFace.context
private abbrev site := Telescope.face (Telescope.empty terminal) noFace
private abbrev declarations := VariableDeclarations.default site
private theorem empty : EmptyCubeContext base := fun point => point.property

private def natAt (context : Presheaf.{0}) : Small context :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def numeral (scope : Telescope context count) : SurfaceReading scope :=
  let number : Section (natAt context) := ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given (natAt context)) number)

private abbrev domain := natAt base
private abbrev head : Derivation base domain := .given domain
private abbrev bodyScope := Telescope.term site domain
private abbrev bodyDecls := declarations.termExtension head

private def body (variableBody : Bool) : CutSource bodyScope bodyDecls :=
  if variableBody then .variable 0 else .name 2

private def bodyReading (variableBody : Bool) : SurfaceReading bodyScope :=
  if variableBody then bodyDecls.readVariable 0 else numeral bodyScope

private abbrev argument : CutSource site declarations := .name 7
private def selected : SurfaceAt site head :=
  ⟨_, .convert head (FibrantIso.identity _) (numeral site).term, rfl⟩

private def substitution := SubstitutionContext.singleTerm declarations head (.name 0) selected.member
private def targetReading (variableBody : Bool) : SurfaceReading site :=
  (bodyReading variableBody).pull site substitution.geometry.map

private def goal (variableBody : Bool) : ExpectedType base :=
  ⟨(targetReading variableBody).type, (targetReading variableBody).formation⟩

private noncomputable def fixture (variableBody : Bool) : Host where
  lexical := {
    conversions := registry
    typeName {context} {_} _ _ := by
      classical
      exact if same : context = base then some (same.symm ▸ goal variableBody) else none
    termName scope _ := some (numeral scope)
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private theorem bodyAt (variableBody : Bool) :
    Derives (fixture variableBody) (body variableBody) (bodyReading variableBody) := by
  cases variableBody
  · exact .name rfl
  · exact .variable _ 0

private theorem choosesArgument : (numeral site).coerce registry head = some selected := by
  apply ((numeral site).coerce_exact registry head selected).mpr
  refine ⟨FibrantIso.identity _, ?_, rfl⟩
  classical
  change (if same : domain = domain then some (eqIso same) else none) = some (FibrantIso.identity _)
  exact dite_eq_left rfl

private abbrev source (variableBody : Bool) := CutSource.apply (.lambda head (body variableBody)) argument
private abbrev beta (variableBody : Bool) := CutSource.cut substitution (body variableBody)

private theorem betaRoot (variableBody : Bool) : PrincipalRoot (fixture variableBody) (source variableBody) (beta variableBody) :=
  .lambda (bodyAt variableBody) (.name rfl) choosesArgument (.name 0)

private theorem preferredType (variableBody : Bool) :
    Forms (fixture variableBody) site declarations (.name (kind := .formation) 0) ⟨goal variableBody, none⟩ :=
  .typeName (by classical simp [fixture])

private noncomputable def canonical (variableBody : Bool) :
    CanonicalEmptyQuote (fixture variableBody) declarations (goal variableBody) empty :=
  .ofPresentation (EmptyQuotePresentation.ofEqualityRegistry rfl _ empty (preferredType variableBody))

private theorem quoteRoot (variableBody : Bool) :
    CanonicalEmptyQuoteRoot (fixture variableBody) (source variableBody) (canonical variableBody).quote := by
  obtain ⟨calculation⟩ := (betaRoot variableBody).exact
  have rawBeta : Derives (fixture variableBody) (beta variableBody) (targetReading variableBody) :=
    .cut (bodyAt variableBody)
  have actual := sameReading calculation.targetAt rawBeta
  have shape : inferredExpected calculation.before.inferredMember = goal variableBody :=
    (congrArg inferredExpected calculation.reads).trans
      (congrArg (fun read : SurfaceReading site => inferredExpected read.inferredMember) actual)
  have names : 0 < (source variableBody).visibleNames := by
    change 0 < (body variableBody).visibleNames + 1
    exact Nat.zero_lt_succ _
  exact .quote (canonical variableBody)
    ((canonical variableBody).presentation.emptyFaceRoot calculation.sourceAt shape) (.inl names)

/-- Both actual root choices fire for a named lambda body on the
literal false face. The beta result keeps the body name and
re-quotes in one step at the same checked formation. -/
theorem actual_named_lambda_quote_join :
    CanonicalEmptyQuoteRoot (fixture false) (source false) (canonical false).quote ∧
    PrincipalRoot (fixture false) (source false) (beta false) ∧
    ReductionJoin (canonicalMultipleCheckedEmpty (fixture false))
      (scriptClass (canonical false).quote) (scriptClass (beta false)) := by
  let old := betaRoot false
  let emptyStep := quoteRoot false
  have eligible : 0 < (beta false).visibleNames := Nat.zero_lt_succ 0
  have after := emptyStep.requote old.toEquality (.inl eligible)
  exact ⟨emptyStep, old, _, .refl _, .single (.inr ⟨_, _, .root after, rfl, rfl⟩)⟩

/-- With the newest variable as body the same actual kind of
mixed peak can instead reach a different two-node result.
No compatible canonical quote is available at that branch. -/
theorem actual_variable_lambda_quote_residual :
    CanonicalEmptyQuoteRoot (fixture true) (source true) (canonical true).quote ∧
    PrincipalRoot (fixture true) (source true) (beta true) ∧
    SmallUnquotedBranch (beta true) (canonical true).quote := by
  refine ⟨quoteRoot true, betaRoot true, rfl, by decide, ?_⟩
  intro scripts
  have weights := scripts.weight_eq
  change 2 = 3 at weights
  cases weights

private theorem no_declared_endpoint (mode : Bool) {context : Presheaf.{0}} {n : Nat}
    {scope : Telescope context n} {decls : VariableDeclarations scope}
    {family : Expr .formation n (scope.dimensionCount + 1)} {lower upper target : CutSource scope decls}
    {line : CutSource scope.dimension decls.dimensionExtension} {position : BoundSides.Dimension scope.dimensionCount}
    (move : PrincipalRoot (fixture mode) (.pathApply (.pathAt family lower upper line) position) target) : False := by
  cases move with
  | declaredPath _ _ _ _ boundary _ | endpoint _ _ _ _ boundary _ _ _ _ =>
    have rejected : none = some boundary.boundary := boundary.offered
    cases rejected

private theorem no_endpoint_repair (mode : Bool) {context : Presheaf.{0}} {n : Nat}
    {scope : Telescope context n} {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (step : EndpointRepairRoot (fixture mode) first next) : False := by
  cases step with
  | toEndpoint checked _ | toBeta checked _ => exact no_declared_endpoint mode checked.betaStep

private theorem no_endpoint_spelling (mode : Bool) {context : Presheaf.{0}} {n : Nat}
    {scope : Telescope context n} {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : (endpointRepairAfterAscriptionRules (fixture mode)).moves first next) : False := by
  obtain ⟨_, _, initial, _, _⟩ := move
  obtain ⟨_, also, _⟩ := initial
  exact no_endpoint_repair mode also

private theorem no_endpoint_shortcut (mode : Bool) {context : Presheaf.{0}} {n : Nat}
    {scope : Telescope context n} {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : (endpointCutShortcutRules (checkedScriptComputations (fixture mode)) (fixture mode)).moves first next) : False := by
  obtain ⟨_, actual, _⟩ := move
  cases actual with
  | toEndpoint peak _ | toCut peak _ => exact no_declared_endpoint mode peak.fork.betaStep

private theorem fusion_source_large {localHost : Host} {context : Presheaf.{0}} {n : Nat}
    {scope : Telescope context n} {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : CutFusionRoot localHost first next) : 4 ≤ first.reductionWeight := by
  cases move <;> exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (reductionWeight_pos _)))

private theorem identity_fusion_source_large {localHost : Host} {context : Presheaf.{0}} {n : Nat}
    {scope : Telescope context n} {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : IdentityFusionRoot localHost first next) : 3 ≤ first.reductionWeight := by
  cases move with
  | bridge erase fusion =>
    cases erase
    exact Nat.le_of_succ_le_succ (fusion_source_large fusion)

private theorem frame_source_large {localHost : Host} {context : Presheaf.{0}} {n : Nat}
    {scope : Telescope context n} {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : (scriptFusionFrameRepairRules localHost).moves first next) : 4 ≤ first.reductionWeight := by
  obtain ⟨_, actual, scripts⟩ := move
  have target : 3 ≤ next.reductionWeight := by
    cases actual with
    | type fusion _ | code fusion _ =>
      cases fusion
      exact Nat.succ_le_succ (Nat.succ_le_succ (reductionWeight_pos _))
  exact scripts.weight_eq ▸ Nat.succ_le_of_lt (Nat.lt_of_le_of_lt target actual.decreases)

private def cutOrVariable : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} → CutSource scope decls → Prop
  | _, _, _, _, .cut _ _ | _, _, _, _, .variable _ => True
  | _, _, _, _, _ => False

private theorem tiny_cutVariable_no_root (mode : Bool) {context : Presheaf.{0}} {n : Nat}
    {scope : Telescope context n} {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : (checkedWithNameAliasRules (fixture mode)).moves first next)
    (shape : cutOrVariable first) (size : first.reductionWeight ≤ 2) : False := by
  rcases move with ((((((((principal | fusion) | endpoint) | frame) | identity) | bridge) | alias) | annotation) | shortcut) | name
  · cases principal <;> exact shape
  · have large := fusion_source_large fusion
    omega
  · exact no_endpoint_spelling mode endpoint
  · have large := frame_source_large frame
    omega
  · cases identity
    exact shape
  · have large := identity_fusion_source_large bridge
    omega
  · cases alias
    exact shape
  · have actual := annotation.1
    cases actual <;> exact shape
  · exact no_endpoint_shortcut mode shortcut
  · cases name
    exact shape

private theorem variable_no_checkedStep (mode : Bool) {context : Presheaf.{0}} {n : Nat}
    {scope : Telescope context n} {decls : VariableDeclarations scope} {index : Fin n} {next : CutSource scope decls}
    (move : ContextStep (checkedWithNameAliasRules (fixture mode)) (.variable index) next) : False := by
  cases move with
  | root actual => exact tiny_cutVariable_no_root mode actual True.intro (Nat.le_succ 1)

private theorem false_beta_no_checkedStep {next : CutSource site declarations}
    (move : ContextStep (checkedWithNameAliasRules (fixture true)) (beta true) next) : False := by
  rcases move.cut_view with actual | ⟨_, inside, _⟩
  · exact tiny_cutVariable_no_root true actual True.intro (Nat.le_refl 2)
  · exact variable_no_checkedStep true inside

/-- The variable-body beta branch is terminal for the entire
combined relation, including every retained base and quote step. -/
theorem actual_variable_lambda_beta_terminal (next : ScriptClass site declarations) :
    ¬ canonicalMultipleCheckedEmpty (fixture true) (scriptClass (beta true)) next := by
  intro move
  rcases move with ⟨old, _⟩ | newQuote
  · obtain ⟨_, actual, _⟩ :=
      (QuotientScriptStep.atRepresentative (checkedWithNameAliasRules_replay (fixture true)) (beta true) next).mp old
    exact false_beta_no_checkedStep actual
  · exact actual_variable_lambda_quote_residual.2.2.quote_terminal next newQuote

private def pullDepth : {c : Presheaf.{0}} → {A : Small c} → Derivation c A → Nat
  | _, _, .pull form _ => pullDepth form + 1
  | _, _, _ => 0

private theorem emptyVariableReading_depth {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
    (decls : VariableDeclarations scope) (goal : ExpectedType c) (empty : EmptyCubeContext c) :
    pullDepth (emptyVariableReading decls goal empty).formation = pullDepth goal.form + 2 := by
  let read := (decls.termExtension goal.form).readVariable 0
  let change : Map c goal.type.family.total := (emptyVariableContext decls goal empty).geometry.map
  exact congrArg (fun member : InferredMember c => pullDepth member.formation) (read.pull_reading scope change)

private theorem quote_does_not_erase {goal : ExpectedType base}
    (presentation : EmptyQuotePresentation (fixture true) declarations goal empty)
    {next : CutSource site declarations}
    (erase : IdentityAscriptionRoot (fixture true) presentation.quote next) : False := by
  change IdentityAscriptionRoot (fixture true)
    (.ascribeBuilt presentation.written (emptyVariableCut declarations goal empty)) next at erase
  cases erase with
  | erase formed accepted identity =>
    rename_i other metadata selected
    have formedEq := Option.some.inj (formed.accepts.symm.trans presentation.formed.accepts)
    cases formedEq
    have reads := sameReading accepted (emptyVariableCut_checked (fixture true) declarations goal empty)
    have depth := congrArg (fun value : SurfaceReading site => pullDepth value.formation) reads
    simp only [SurfaceReading.formation, SurfaceReading.ofDecorated, selected.formation] at depth
    rw [emptyVariableReading_depth] at depth
    omega

private theorem no_smaller_checked_spelling {goal : ExpectedType base}
    (canonical : CanonicalEmptyQuote (fixture true) declarations goal empty)
    {written : Expr .formation 0 site.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms (fixture true) site declarations written ⟨goal, metadata⟩)
    (smaller : writtenFormationRank written < writtenFormationRank canonical.presentation.written) : False :=
  Nat.not_lt_of_ge (canonical.least
    ⟨written, metadata, formed, canonical.presentation.restoration, canonical.presentation.selected⟩) smaller

private theorem ascribeBuilt_view {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {decls : VariableDeclarations s} {rule : RootRelation} {written : Expr .formation n s.dimensionCount}
    {operand next : CutSource s decls} (step : ContextStep rule (.ascribeBuilt written operand) next) :
    rule.moves (.ascribeBuilt written operand) next ∨
      ∃ changed, ContextStep rule operand changed ∧ next = .ascribeBuilt written changed := by
  cases step with
  | root chosen => exact .inl chosen
  | ascribeBuilt _ child => exact .inr ⟨_, child, rfl⟩

private theorem actual_quote_no_checkedStep {next : CutSource site declarations}
    (move : ContextStep (checkedWithNameAliasRules (fixture true)) (canonical true).quote next) : False := by
  let chosen := canonical true
  let P := chosen.presentation
  change ContextStep (checkedWithNameAliasRules (fixture true))
    (.ascribeBuilt P.written (emptyVariableCut declarations (goal true) empty)) next at move
  rcases (ascribeBuilt_view move).symm with ⟨_, child, _⟩ | root
  ·
    rcases child.cut_view with root | ⟨_, body, _⟩
    · exact tiny_cutVariable_no_root true root True.intro (Nat.le_refl 2)
    · exact variable_no_checkedStep true body
  ·
    rcases root with ((((((((principal | fusion) | endpoint) | frame) | erase) | bridge) | alias) | annotation) | shortcut) | name
    · cases principal
    · have bound := fusion_source_large fusion
      change 4 ≤ 3 at bound
      omega
    · exact no_endpoint_spelling true endpoint
    · have bound := frame_source_large frame
      change 4 ≤ 3 at bound
      omega
    · exact quote_does_not_erase P erase
    · cases bridge with
      | bridge identity fusion =>
        cases identity
        cases fusion
    · cases alias with
      | changeType start finish checked selected smaller =>
        have inferred := Option.some.inj (start.accepts.symm.trans P.formed.accepts)
        cases inferred
        exact no_smaller_checked_spelling chosen finish smaller
    · have sound := certifiedAnnotation_sound (fixture true) annotation
      cases annotation.1 with
      | ascribeBuilt operand step =>
        obtain ⟨_, nextAt⟩ := checkedAscription_retainsExpected P.formed P.checks sound
        exact no_smaller_checked_spelling chosen nextAt (SyntaxKey.exprNumber_step_lt step)
    · exact no_endpoint_shortcut true shortcut
    · cases name

theorem actual_variable_lambda_quote_terminal (next : ScriptClass site declarations) :
    ¬ canonicalMultipleCheckedEmpty (fixture true) (scriptClass (canonical true).quote) next := by
  intro move
  rcases move with ⟨old, _⟩ | newQuote
  · obtain ⟨_, actual, _⟩ :=
      (QuotientScriptStep.atRepresentative (checkedWithNameAliasRules_replay (fixture true))
        (canonical true).quote next).mp old
    exact actual_quote_no_checkedStep actual
  · obtain ⟨_, actual, _⟩ :=
      (QuotientScriptStep.atRepresentative (canonicalEmptyQuoteRules_replay (fixture true))
        (canonical true).quote next).mp newQuote
    rcases actual.canonicalQuote_source_eligible with names | mass
    · simp only [CanonicalEmptyQuote.visibleNames_eq_zero] at names
      omega
    · simp only [CanonicalEmptyQuote.reductionWeight_eq_three] at mass
      omega

/-- The mixed peak in the variable example is an actual obstruction:
both successors are terminal in the retained combined relation. -/
theorem actual_variable_lambda_quote_nonconfluent :
    ¬ ReductionJoin (canonicalMultipleCheckedEmpty (fixture true))
      (scriptClass (beta true)) (scriptClass (canonical true).quote) := by
  rintro ⟨common, fromBeta, fromQuote⟩
  have same := (ReductionPath.eq_of_normal actual_variable_lambda_beta_terminal fromBeta).trans
    (ReductionPath.eq_of_normal actual_variable_lambda_quote_terminal fromQuote).symm
  have weights := congrArg scriptClassWeight same
  change 2 = 3 at weights
  cases weights

theorem actual_variable_lambda_nonconfluent_peak :
    canonicalMultipleCheckedEmpty (fixture true) (scriptClass (source true)) (scriptClass (beta true)) ∧
    canonicalMultipleCheckedEmpty (fixture true) (scriptClass (source true)) (scriptClass (canonical true).quote) ∧
    ¬ ReductionJoin (canonicalMultipleCheckedEmpty (fixture true))
      (scriptClass (beta true)) (scriptClass (canonical true).quote) :=
  ⟨principal_checked_into_combined (betaRoot true), .inr ⟨_, _, .root (quoteRoot true), rfl, rfl⟩,
    actual_variable_lambda_quote_nonconfluent⟩

/-- The formerly nonjoinable branches of the actual variable-body
peak admit a reverse empty-face equation at their common checked
formation. Its direction discards one source constructor. -/
theorem actual_variable_lambda_quote_compaction_data :
    ∃ (ambient : Presheaf.{0}) (scope : Telescope ambient 0)
      (decls : VariableDeclarations scope) (host : Host) (source beta quote : CutSource scope decls),
      PrincipalRoot host source beta ∧ CanonicalEmptyQuoteRoot host source quote ∧
      ¬ ReductionJoin (canonicalMultipleCheckedEmpty host) (scriptClass beta) (scriptClass quote) ∧
      EmptyFaceRoot host quote beta ∧ beta.visibleNames = 0 ∧
      beta.reductionWeight = 2 ∧ quote.reductionWeight = 3 := by
  refine ⟨base, site, declarations, fixture true, source true, beta true, (canonical true).quote,
    betaRoot true, quoteRoot true, actual_variable_lambda_quote_nonconfluent, ?_, rfl, rfl, rfl⟩
  have shape : inferredExpected (canonical true).presentation.reading.inferredMember = goal true :=
    congrArg inferredExpected (canonical true).presentation.reading_exact
  exact .equation empty (canonical true).presentation.checks (.cut (bodyAt true)) shape

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.MixedLambdaQuoteExample
