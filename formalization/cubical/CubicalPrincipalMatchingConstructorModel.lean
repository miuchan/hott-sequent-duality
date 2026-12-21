import CubicalPrincipalMatchingConstructorLanding

namespace NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

/-- Support bounds are required only for the declared variable and
premise slots, in addition to the constructor signature bounds. -/
structure DeclarationBounds (theory : Theory R) (stages : DirectedStages.{m}) : Prop where
  variables : ∀ {i d} (rule : theory.Rule i d), stages.HasCommonBound (theory.declare rule).scope.Variable
  premises : ∀ {i d} (rule : theory.Rule i d), stages.HasCommonBound (theory.declare rule).Premise

def Theory.WhereDefined (theory : Theory R) {Y : Diagram.{m,m,m} J}
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) : Prop :=
  ∀ {i d} (rule : theory.Rule i d) (environment : (theory.declare rule).scope.Env Y),
    (∀ premise, ((theory.declare rule).test premise).Holds target environment) →
    ∀ {first next}, DemandTerm.Eval target environment (theory.declare rule).left first →
      DemandTerm.Eval target environment (theory.declare rule).right next → first = next

/-- A declaration whose hypotheses demand the two sides, or otherwise
suffice to evaluate them, is defined wherever it is applicable. -/
def Theory.DefinedSides (theory : Theory R) {Y : Diagram.{m,m,m} J}
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) : Prop :=
  ∀ {i d} (rule : theory.Rule i d) (environment : (theory.declare rule).scope.Env Y),
    (∀ premise, ((theory.declare rule).test premise).Holds target environment) →
    (DemandTest.defined (theory.declare rule).left).Holds target environment ∧
    (DemandTest.defined (theory.declare rule).right).Holds target environment

theorem Theory.models_of_defined (theory : Theory R) {Y : Diagram.{m,m,m} J}
    {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
    (defined : theory.DefinedSides target) (equations : theory.WhereDefined target) :
    theory.Models target := by
  intro i d rule environment premises
  obtain ⟨⟨first, left⟩, ⟨next, right⟩⟩ := defined rule environment premises
  have same := equations rule environment premises left right
  exact ⟨first, left, same.symm ▸ right⟩

/-- Guard each declared equality by definedness of both sides.
This does not change which already witnessed chart instances generate
the scheduled quotient. -/
def Theory.withDefinedPremises (theory : Theory R) : Theory R where
  Rule := theory.Rule
  declare rule :=
    let decl := theory.declare rule
    { scope := decl.scope
      Premise := Sum decl.Premise Bool
      test := fun choice => match choice with
        | .inl part => decl.test part
        | .inr false => .defined decl.left
        | .inr true => .defined decl.right
      left := decl.left
      right := decl.right }

theorem Theory.withDefinedPremises_charts (theory : Theory R) :
    theory.withDefinedPremises.charts = theory.charts := by
  funext stage sort cube left right
  apply propext
  constructor
  · rintro ⟨rule, environment, premises, first, next⟩
    exact ⟨rule, environment, fun part => premises (.inl part), first, next⟩
  · rintro ⟨rule, environment, premises, first, next⟩
    refine ⟨rule, environment, ?_, first, next⟩
    intro choice
    cases choice with
    | inl part => exact premises part
    | inr side =>
      cases side
      · exact ⟨_, first⟩
      · exact ⟨_, next⟩

theorem Theory.withDefinedPremises_defined (theory : Theory R) {Y : Diagram.{m,m,m} J}
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) :
    theory.withDefinedPremises.DefinedSides target := by
  intro i d rule environment premises
  exact ⟨premises (.inr false), premises (.inr true)⟩

section Source

variable (theory : Theory R) (O : OrdinalShape.{m}) (seed : LedgerIteration.State R) (start : O.Index)

private noncomputable abbrev chain := ScheduledTarget.carrierChain O seed theory.charts start
private noncomputable abbrev compiled := ScheduledLedger.rows O seed theory.charts start
private noncomputable abbrev records := ScheduledTarget.limitRecords O seed theory.charts start

/-- The actual scheduled source colimit satisfies each declared
equation on its jointly defined domain. A witnessed instance is
collected at a common stage and settled at a strictly later cut. -/
theorem Theory.source_where_defined (signature : ScheduledLedger.SignatureBound O seed start)
    (support : DeclarationBounds theory (O.directed start)) :
    theory.WhereDefined (records theory O seed start) := by
  intro i d rule environment premises first next fromFirst fromNext
  let decl := theory.declare rule
  let P := chain theory O seed start
  let translatedTest (p : decl.Premise) :=
    ScheduledLedger.newTest O seed theory.charts start (decl.test p)
  obtain ⟨a, original, represented⟩ :=
    P.lift_bounded (support.variables rule) decl.scope.sort decl.scope.cube environment
  have envEq : DemandScope.Env.map (scope := decl.scope) (P.inclusion a) original = environment := funext represented
  have eventual (p : decl.Premise) : (translatedTest p).Eventual original := by
    have atLimit := ScheduledTarget.holds_at_limit_to_new O seed theory.charts start (premises p)
    exact DemandTest.lift_colimit_holds signature.arguments original (envEq.symm ▸ atLimit)
  obtain ⟨b, toPremises, together⟩ := DemandTest.gather (support.premises rule) original translatedTest eventual
  let atPremises : decl.scope.Env (P.stage b) := DemandScope.Env.map (scope := decl.scope) (P.advance toPremises) original
  have envAtPremises : atPremises.map (P.inclusion b) = environment := by
    funext name
    exact (P.include_move toPremises (original name)).trans (represented name)
  have leftLimit := ScheduledTarget.eval_at_limit_to_new O seed theory.charts start fromFirst
  have rightLimit := ScheduledTarget.eval_at_limit_to_new O seed theory.charts start fromNext
  obtain ⟨l, toLeft, left, readLeft, leftImage⟩ :=
    DemandTerm.lift_colimit_eval signature.arguments atPremises (envAtPremises.symm ▸ leftLimit)
  obtain ⟨r, toRight, right, readRight, rightImage⟩ :=
    DemandTerm.lift_colimit_eval signature.arguments atPremises (envAtPremises.symm ▸ rightLimit)
  obtain ⟨c, liftLeft, liftRight⟩ := (O.directed start).upper l r
  let toCommon := (O.directed start).trans toLeft liftLeft
  let commonEnv : decl.scope.Env (P.stage c) := atPremises.map (P.advance toCommon)
  let leftCommon := P.move liftLeft left
  let rightCommon := P.move liftRight right
  have movedLeft := readLeft.map (DemandInterpretation.advance (R := compiled theory O seed start) liftLeft)
  have movedRight := readRight.map (DemandInterpretation.advance (R := compiled theory O seed start) liftRight)
  rw [DemandTerm.env_move_move] at movedLeft movedRight
  have actualLeft := ScheduledLedger.eval_to_old O seed theory.charts start movedLeft
  have actualRight := ScheduledLedger.eval_to_old O seed theory.charts start movedRight
  rw [ScheduledLedger.old_new_term] at actualLeft actualRight
  have actualPremises (p : decl.Premise) :
      (decl.test p).Holds ((ScheduledLedger.history O seed theory.charts start).live c).records commonEnv := by
    have moved := DemandTest.holds_map (DemandInterpretation.advance (R := compiled theory O seed start) toCommon)
      (together p)
    have actual := ScheduledLedger.holds_to_old O seed theory.charts start moved
    rwa [ScheduledLedger.old_new_test] at actual
  obtain ⟨later, strictly⟩ := signature.later c
  have settled :
      P.move (.inr strictly) leftCommon = P.move (.inr strictly) rightCommon :=
    theory.global_landing O seed start strictly rule commonEnv actualPremises actualLeft actualRight
  have commonImage : ((P.inclusion c).component i).apply leftCommon =
      ((P.inclusion c).component i).apply rightCommon :=
    (P.include_equal_iff leftCommon rightCommon).mpr ⟨later, .inr strictly, .inr strictly, settled⟩
  exact leftImage.symm.trans ((P.include_move liftLeft left).symm.trans
    (commonImage.trans ((P.include_move liftRight right).trans rightImage)))

theorem Theory.source_models (signature : ScheduledLedger.SignatureBound O seed start)
    (support : DeclarationBounds theory (O.directed start)) (defined : theory.DefinedSides (records theory O seed start)) :
    theory.Models (records theory O seed start) :=
  theory.models_of_defined defined (theory.source_where_defined O seed start signature support)

/-- The canonical scheduler always models the guarded declaration
theory, whose two additional positive tests demand the two sides. -/
theorem Theory.source_models_guarded (signature : ScheduledLedger.SignatureBound O seed start)
    (support : DeclarationBounds theory.withDefinedPremises (O.directed start)) :
    theory.withDefinedPremises.Models (records theory O seed start) := by
  have model : theory.withDefinedPremises.Models (records theory.withDefinedPremises O seed start) :=
    theory.withDefinedPremises.source_models O seed start signature support (theory.withDefinedPremises_defined _)
  unfold records at model
  rw [Theory.withDefinedPremises_charts] at model
  intro i d rule environment premises
  exact model rule environment premises

end Source
end NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts
