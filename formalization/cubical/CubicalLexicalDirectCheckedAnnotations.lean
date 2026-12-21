import CubicalLexicalDirectAnnotationConversion
import CubicalLexicalDirectCanonicalSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

/-- A fallback is consulted only after the old registry rejects the
exact pair of formation trees. -/
def conversionFallback (base extra : Conversions) : Conversions :=
  ⟨fun first next => (base.query first next).orElse fun _ => extra.query first next⟩

theorem conversionFallback_extends (base extra : Conversions) : base.Extends (conversionFallback base extra) := by
  intro stored answer found
  unfold Conversions.readKey at found ⊢
  simp [conversionFallback, found]

/-- Name and observation rules return literal universe terms rather
than separately rebuilt constructor presentations. -/
inductive PrimitiveCode : Expr .code n d → Prop
  | name (label : Nat) : PrimitiveCode (.name label)
  | observe (term : LexicalTerm n d) (meaning : Nat) : PrimitiveCode (.observe term meaning)

private theorem literalCodeQuote {context : Presheaf.{0}} (code : Map context russellUniverse.{0}) :
    Reading.fromFormation (decoded (Reading.fromCode code)) = Reading.fromCode code := by
  have readings {first next : Reading context} (codes : first.code = next.code) (formed : first.formed = next.formed) :
      first = next := by
    cases first
    cases next
    cases codes
    cases formed
    rfl
  exact readings (Russell.classify_decodeFibrant code) rfl

private theorem primitiveCode_literal {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : Expr .code count scope.dimensionCount} {code : Reading context}
    (primitive : PrimitiveCode written) (checked : Forms host scope decls written code) :
    ∃ actual, code = Reading.fromCode actual := by
  cases primitive with
  | name label =>
    cases checked
    exact ⟨_, rfl⟩
  | observe term meaning =>
    cases checked
    exact ⟨_, rfl⟩

/-- For primitive codes the round trip preserves the entire checker
result, including the formed presentation used by later conversions. -/
theorem primitive_quoteDecode_infer (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    (decls : VariableDeclarations scope) {written : Expr .code count scope.dimensionCount}
    (primitive : PrimitiveCode written) :
    infer host scope decls (.quote (.decode written)) = infer host scope decls written := by
  rw [infer, infer]
  cases accepted : infer host scope decls written with
  | none => rfl
  | some reading =>
    obtain ⟨actual, rfl⟩ := primitiveCode_literal primitive ((infer_iff host scope decls written reading).mp accepted)
    exact congrArg some (literalCodeQuote actual)

namespace CutSource

open CutBoundary (PrincipalComputation)
open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}

/-- A primitive quote/decode ascription contracts after actual source
checking. Its code observation and the entire body derivation replay. -/
inductive PrimitiveCodeAnnotationRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | lexical {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {written : Expr .code count scope.dimensionCount}
      {body : LexicalTerm count scope.dimensionCount} {reading : SurfaceReading scope}
      (primitive : PrimitiveCode written) (accepted : Derives host (decls := decls) (.ascribeCode (.quote (.decode written)) body) reading) :
      PrimitiveCodeAnnotationRoot host (decls := decls) (.ascribeCode (.quote (.decode written)) body) (.ascribeCode written body)
  | built {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {written : Expr .code count scope.dimensionCount}
      {body : CutSource scope decls} {reading : SurfaceReading scope}
      (primitive : PrimitiveCode written) (accepted : Derives host (.ascribeBuiltCode (.quote (.decode written)) body) reading) :
      PrimitiveCodeAnnotationRoot host (.ascribeBuiltCode (.quote (.decode written)) body) (.ascribeBuiltCode written body)

theorem PrimitiveCodeAnnotationRoot.exact {host : Host} {source target : CutSource scope decls}
    (step : PrimitiveCodeAnnotationRoot host source target) : Nonempty (PrincipalComputation host source target) := by
  cases step with
  | lexical primitive accepted =>
    have same := primitive_quoteDecode_infer host decls primitive
    have after := accepted.accepts
    simp only [eliminate, checkDecoded, same] at after
    refine ⟨⟨_, _, accepted, eliminate_reflects host _ _ ?_, rfl⟩⟩
    exact after
  | built primitive accepted =>
    have same := primitive_quoteDecode_infer host decls primitive
    have after := accepted.accepts
    simp only [eliminate, same] at after
    refine ⟨⟨_, _, accepted, eliminate_reflects host _ _ ?_, rfl⟩⟩
    exact after

theorem PrimitiveCodeAnnotationRoot.writtenStep {host : Host} {source target : CutSource scope decls}
    (step : PrimitiveCodeAnnotationRoot host source target) : AnnotationRoot source target := by
  cases step with
  | lexical _ _ => exact .ascribeCode _ (.quoteDecode _)
  | built _ _ => exact .ascribeBuiltCode _ (.quoteDecode _)

theorem PrimitiveCodeAnnotationRoot.decreases {host : Host} {source target : CutSource scope decls}
    (step : PrimitiveCodeAnnotationRoot host source target) : target.annotationWeight < source.annotationWeight :=
  step.writtenStep.decreases

def primitiveCodeAnnotationRules (host : Host) : RootRelation := ⟨PrimitiveCodeAnnotationRoot host⟩

theorem primitiveCodeAnnotationRules_sound (host : Host) : RootSound (primitiveCodeAnnotationRules host) host := by
  intro _ _ _ _ _ _ step
  obtain ⟨calculation⟩ := step.exact
  exact .principal calculation

/-- Construct a beta join after an annotation change when the
original and rebuilt conversions deliver the same section at the
actual domain. The raw argument formations are allowed to differ. -/
theorem lambda_join_after_annotation {host : Host} {rule : RootRelation} (includes : IncludesPrincipal rule host)
    {domain : Small context} {head : Derivation context domain}
    {body : CutSource (.term scope domain) (decls.termExtension head)} {bodyRead : SurfaceReading (.term scope domain)}
    (bodyAt : Derives host body bodyRead)
    {first next : CutSource scope decls} {old new : SurfaceReading scope}
    (firstAt : Derives host first old) (nextAt : Derives host next new)
    {oldSelected newSelected : SurfaceAt scope head}
    (firstQuery : old.coerce host.lexical.conversions head = some oldSelected)
    (nextQuery : new.coerce host.lexical.conversions head = some newSelected)
    (agrees : oldSelected.member = newSelected.member)
    (script : LexicalTerm count scope.dimensionCount) :
    ContextStep rule (.apply (.lambda head body) first)
        (.cut (SubstitutionContext.singleTerm decls head script oldSelected.member) body) ∧
      ReductionJoin (ContextStep rule) (.cut (SubstitutionContext.singleTerm decls head script oldSelected.member) body)
        (.apply (.lambda head body) next) := by
  refine ⟨.root (includes (.lambda bodyAt firstAt firstQuery script)), _, .refl _, ?_⟩
  rw [agrees]
  exact .single (.root (includes (.lambda bodyAt nextAt nextQuery script)))

namespace BetaAnnotationExample

open PresheafNat (terminal fibrantNat)
open PathConfluenceObstruction (registry eqIso)

private abbrev root := Telescope.empty terminal
private abbrev declarations := VariableDeclarations.default root

private def natural (context : Presheaf.{0}) : Small context :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def natReading (context : Presheaf.{0}) : Lexical.TypeReading context :=
  ⟨⟨natural context, .given (natural context)⟩, none⟩

private def numeral (scope : Telescope context count) : SurfaceReading scope :=
  let member : Section (natural context) := ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (natReading context).expected.form member)

private def decodedHead {context : Presheaf.{0}} {type : Small context} (form : Derivation context type) : Bool :=
  match form with
  | .universeTerm _ => true
  | _ => false

private noncomputable def decodedOnly : Conversions :=
  ⟨fun first next => if decodedHead next then registry.query first next else none⟩

private noncomputable def base : Host where
  lexical :=
    { conversions := decodedOnly
      typeName {context} {_} _ _ := some (natReading context).expected
      termName scope _ := some (numeral scope)
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_context} {_count} _ {_part} {_base} _ _ => none

private noncomputable def fixed : Host := base.withConversions (conversionFallback decodedOnly registry)
private theorem preserves : base.lexical.conversions.Extends fixed.lexical.conversions :=
  conversionFallback_extends decodedOnly registry

private abbrev namedNat : Expr .formation 0 root.dimensionCount := .name 0
private abbrev roundTrip : Expr .formation 0 root.dimensionCount := .decode (.quote namedNat)
private abbrev oldGoal := decoded (Reading.fromFormation (natReading terminal))
private abbrev head := oldGoal.expected.form
private abbrev bodyScope := Telescope.term root oldGoal.expected.type
private abbrev bodyDecls := declarations.termExtension head
private def body : CutSource bodyScope bodyDecls := .variable ⟨0, by decide⟩
private def fn : CutSource root declarations := .lambda head body
private def oldArg : CutSource root declarations := .ascribeBuilt roundTrip (.name 7)
private def newArg : CutSource root declarations := .ascribeBuilt namedNat (.name 7)
private def source : CutSource root declarations := .apply fn oldArg
private def annotationBranch : CutSource root declarations := .apply fn newArg

private theorem query {context : Presheaf.{0}} {first next : Small context}
    (source : Derivation context first) (target : Derivation context next) (same : first = next) :
    registry.query source target = some (eqIso same) := by
  classical
  change (if equal : first = next then some (eqIso equal) else none) = some (eqIso same)
  exact dite_eq_left same

private theorem fixed_query {context : Presheaf.{0}} {first next : Small context}
    (source : Derivation context first) (target : Derivation context next) :
    fixed.lexical.conversions.query source target = registry.query source target := by
  change ((if decodedHead target then registry.query source target else none).orElse
    fun _ => registry.query source target) = registry.query source target
  cases decodedHead target <;> cases registry.query source target <;> rfl

private theorem nativeEq : (natural terminal) = oldGoal.expected.type :=
  (Reading.fromFormation (natReading terminal)).decodes.symm

private def oldAt : SurfaceAt root head :=
  ⟨_, .convert head (eqIso nativeEq) (numeral root).term, rfl⟩

private def newAt : SurfaceAt root (natReading terminal).expected.form :=
  ⟨_, .convert (natReading terminal).expected.form (eqIso rfl) (numeral root).term, rfl⟩

private theorem formedNamed : Forms base root declarations namedNat (natReading terminal) :=
  .typeName rfl

private theorem oldArgument : Derives base oldArg (.ofDecorated oldAt.term) := by
  apply Derives.ascribeBuilt (.decode (.quote formedNamed)) (.name rfl)
  apply ((numeral root).coerce_exact base.lexical.conversions head oldAt).mpr
  exact ⟨_, query (numeral root).formation head nativeEq, rfl⟩

private theorem newArgument : Derives fixed newArg (.ofDecorated newAt.term) := by
  apply Derives.ascribeBuilt (formedNamed.extendRegistry preserves) (.name rfl)
  apply ((numeral root).coerce_exact fixed.lexical.conversions (natReading terminal).expected.form newAt).mpr
  exact ⟨_, (fixed_query _ _).trans (query _ _ rfl), rfl⟩

private def firstSelection : SurfaceAt root head :=
  ⟨_, .convert head (eqIso rfl) oldAt.term, rfl⟩

private def nextSelection : SurfaceAt root head :=
  ⟨_, .convert head (eqIso nativeEq) newAt.term, rfl⟩

private theorem firstQuery :
    (SurfaceReading.ofDecorated oldAt.term).coerce base.lexical.conversions head = some firstSelection :=
  ((SurfaceReading.ofDecorated oldAt.term).coerce_exact base.lexical.conversions head firstSelection).mpr
    ⟨_, query (SurfaceReading.ofDecorated oldAt.term).formation head rfl, rfl⟩

private theorem fixedFirstQuery :
    (SurfaceReading.ofDecorated oldAt.term).coerce fixed.lexical.conversions head = some firstSelection :=
  ((SurfaceReading.ofDecorated oldAt.term).coerce_exact fixed.lexical.conversions head firstSelection).mpr
    ⟨_, (fixed_query _ _).trans (query _ _ rfl), rfl⟩

private theorem fixedNextQuery :
    (SurfaceReading.ofDecorated newAt.term).coerce fixed.lexical.conversions head = some nextSelection :=
  ((SurfaceReading.ofDecorated newAt.term).coerce_exact fixed.lexical.conversions head nextSelection).mpr
    ⟨_, (fixed_query _ _).trans (query _ _ nativeEq), rfl⟩

private theorem selectedSame : firstSelection.member = nextSelection.member := by
  apply section_eq_of_member
  exact Map.equal_of_apply_eq (fun _ => rfl)

private def beta : CutSource root declarations :=
  .cut (SubstitutionContext.singleTerm declarations head (.name 7) firstSelection.member) body

private theorem betaBefore : PrincipalRoot base source beta :=
  .lambda (.variable _ ⟨0, by decide⟩) oldArgument firstQuery (.name 7)

private theorem rejectsNewArg : eliminate base newArg = none := by
  simp only [newArg, eliminate, formedNamed.accepts, Option.bind_eq_bind, Option.bind_some]
  rfl

private theorem rejectsBranch : eliminate base annotationBranch = none := by
  simp only [annotationBranch, eliminate, Option.bind_eq_bind, rejectsNewArg, Option.bind_none]
  cases eliminate base fn with
  | none => rfl
  | some reading =>
    simp only [Option.bind_some]
    cases reading.productHead <;> rfl

/-- The genuine annotation step competes with ordinary beta. Under
the original formation-sensitive registry, only the beta branch can
still compile. -/
theorem accepted_beta_rejected_annotation :
    PrincipalRoot base source beta ∧ ContextStep annotationRules source annotationBranch ∧
      (eliminate base source).isSome = true ∧ eliminate base annotationBranch = none := by
  obtain ⟨accepted⟩ := betaBefore.exact
  refine ⟨betaBefore, .applyArg fn (.root (.ascribeBuilt _ (.decodeQuote _))), ?_, rejectsBranch⟩
  rw [accepted.sourceAt.accepts]
  rfl

/-- The conservative extension repairs exactly the local conversion
used by the changed argument. Both actual beta derivations lead to
the same written cut and every old successful compilation is kept. -/
theorem repaired_beta_annotation :
    base.lexical.conversions.Extends fixed.lexical.conversions ∧
      ContextStep (canonicalSourceRules fixed) source beta ∧
      ContextStep annotationRules source annotationBranch ∧
      ReductionJoin (ContextStep (canonicalSourceRules fixed)) beta annotationBranch := by
  have joins := lambda_join_after_annotation (canonicalSourceRules_includesPrincipal fixed)
    (.variable _ ⟨0, by decide⟩) (oldArgument.extendRegistry preserves) newArgument fixedFirstQuery fixedNextQuery
    selectedSame (.name 7)
  exact ⟨preserves, joins.1, .applyArg fn (.root (.ascribeBuilt _ (.decodeQuote _))), joins.2⟩

/-- Returning the same section at the lambda domain is sufficient for
the join. The two argument annotations themselves have different
literal formation readings, even in the repaired host. -/
theorem repaired_argument_readings_differ :
    observe fixed oldArg ≠ observe fixed newArg := by
  have old : Derives fixed oldArg (.ofDecorated oldAt.term) := oldArgument.extendRegistry preserves
  rw [← observe_exact, ← observe_exact, old.accepts, newArgument.accepts]
  intro same
  have formations := congrArg (fun read : InferredMember terminal => decodedHead read.formation) (Option.some.inj same)
  cases formations

/-- Ordinary beta reads only the argument selected at the domain.
The original and changed application therefore have the same full
read in the repaired host, as witnessed by their common actual cut. -/
theorem repaired_application_reading :
    observe fixed source = observe fixed annotationBranch := by
  obtain ⟨_, first, _, joined⟩ := repaired_beta_annotation
  obtain ⟨common, left, right⟩ := joined
  have sound : RootSound (canonicalSourceRules fixed) fixed := canonicalOrdinaryRules_sound fixed writtenFormationRank
  exact (first.toEquality sound).observe_eq.trans
    (((ContextSteps.toEquality left sound).observe_eq).trans ((ContextSteps.toEquality right sound).observe_eq).symm)

/-- Even the repaired host cannot make the unrestricted annotation
relation sound for the complete reading. The two accepted bare
ascriptions deliberately record different formation constructors. -/
theorem unrestricted_annotation_not_sound :
    ¬ RootSound annotationRules fixed := by
  intro sound
  have step : AnnotationRoot oldArg newArg := .ascribeBuilt _ (.decodeQuote _)
  exact repaired_argument_readings_differ (sound step).observe_eq

end BetaAnnotationExample

end CutSource

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct
