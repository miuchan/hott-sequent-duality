import CubicalLexicalOrdinarySubstitutionRules
import CubicalSurfaceOrdinaryEliminationBaseChange

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)

/-- The ordinary lexical constructors, including annotations with
ordinary lexical type formers. Named primitives may denote any
compared fibrant type. -/
def ordinaryTerm : LexicalTerm n d → Prop
  | .name _ | .variable _ => True
  | .lambda body | .first body | .second body => ordinaryTerm body
  | .apply left right | .pair left right => ordinaryTerm left ∧ ordinaryTerm right
  | .annotate type term => (¬ containsPath type) ∧ ordinaryTerm term
  | _ => False

private def asSum {context : Presheaf.{0}} {scope : Telescope context count} (head : SurfaceReading.SumHead scope) :
    SurfaceAt scope (.sigma head.head head.tail) :=
  ⟨head.member, head.term, head.formation⟩

private def SynthesisBelow {sourceHost targetHost : LexicalHost}
    (rules : OrdinaryReplayRules sourceHost targetHost) (weight : Nat) : Prop :=
  ∀ (ctx : SubstitutionContext), rules.admissible ctx →
    ∀ {written : ctx.SourceTerm} {original : SurfaceReading ctx.source},
      Synthesizes sourceHost ctx.source ctx.sourceDecls written original →
      ordinaryTerm written → written.weight < weight →
      Nonempty (RecheckedSynthesis targetHost ctx written original)

private def CheckingBelow {sourceHost targetHost : LexicalHost}
    (rules : OrdinaryReplayRules sourceHost targetHost) (weight : Nat) : Prop :=
  ∀ (ctx : SubstitutionContext), rules.admissible ctx →
    ∀ {written : ctx.SourceTerm} {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
      {original : SurfaceAt ctx.source goal.expected.form},
      Checks sourceHost ctx.source ctx.sourceDecls written goal original →
      ordinaryTerm written → written.weight < weight →
      (comparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map) →
      rules.aligned ctx goal.expected nextGoal.expected comparison →
      ∃ next : SurfaceAt ctx.target nextGoal.expected.form,
        Checks targetHost ctx.target ctx.targetDecls (written.subst ctx.written) nextGoal next ∧
        Section.Compares comparison original.member next.member

private theorem ordinaryReplayBelow {sourceHost targetHost : LexicalHost}
    (rules : OrdinaryReplayRules sourceHost targetHost) (weight : Nat) :
    SynthesisBelow rules weight ∧ CheckingBelow rules weight := by
  induction weight with
  | zero =>
    constructor
    · intro ctx allowed written original proof ordinary size
      exact (Nat.not_lt_zero _ size).elim
    · intro ctx allowed written goal nextGoal original proof ordinary size comparison aligned
      exact (Nat.not_lt_zero _ size).elim
  | succ weight ih =>
    obtain ⟨synthChild, checkChild⟩ := ih
    have synthHere : SynthesisBelow rules (weight + 1) := by
      intro ctx allowed written original proof ordinary size
      cases proof with
      | name assigned => exact rules.name ctx allowed assigned
      | «variable» _ index => exact rules.variable ctx allowed index
      | apply principal selected operand =>
        obtain ⟨principalOrdinary, operandOrdinary⟩ := ordinary
        have principalSize := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨moved⟩ := synthChild ctx allowed principal principalOrdinary principalSize
        obtain ⟨heads⟩ := rules.product ctx allowed principal selected moved
        have operandSize := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨argument, accepted, agrees⟩ := checkChild ctx allowed
          (nextGoal := ⟨⟨heads.next.domain, heads.next.head⟩, none⟩)
          operand operandOrdinary operandSize heads.domainComparison heads.domainAligned
        let selectedFibre := selectedBody heads.domainComparison heads.tailComparison _ argument.member agrees
        exact ⟨⟨_, .apply moved.synthesizes heads.selected accepted, selectedFibre,
          pi_substitute_apply heads.domainComparison heads.tailComparison _ _ _ _ heads.agrees agrees⟩⟩
      | first principal projected =>
        obtain ⟨head, selected, rfl⟩ := SurfaceReading.first_exact _ _ |>.mp projected
        have smaller := Nat.lt_of_succ_lt_succ size
        obtain ⟨moved⟩ := synthChild ctx allowed principal ordinary smaller
        obtain ⟨heads⟩ := rules.sum ctx allowed principal selected moved
        exact ⟨⟨_, .first moved.synthesizes ((SurfaceReading.first_exact _ _).mpr ⟨heads.next, heads.selected, rfl⟩),
          heads.domainComparison,
          SurfaceAt.firstChecked_compares heads.domainComparison heads.tailComparison
            (asSum head) (asSum heads.next) heads.agrees⟩⟩
      | second principal projected =>
        obtain ⟨head, selected, rfl⟩ := SurfaceReading.second_exact _ _ |>.mp projected
        have smaller := Nat.lt_of_succ_lt_succ size
        obtain ⟨moved⟩ := synthChild ctx allowed principal ordinary smaller
        obtain ⟨heads⟩ := rules.sum ctx allowed principal selected moved
        let selectedFibre := SurfaceAt.secondComparison heads.domainComparison heads.tailComparison
          (asSum head) (asSum heads.next) heads.agrees
        exact ⟨⟨_, .second moved.synthesizes ((SurfaceReading.second_exact _ _).mpr ⟨heads.next, heads.selected, rfl⟩),
          selectedFibre, SurfaceAt.secondChecked_compares heads.domainComparison heads.tailComparison
            (asSum head) (asSum heads.next) heads.agrees⟩⟩
      | annotate formed checked =>
        obtain ⟨typeOrdinary, bodyOrdinary⟩ := ordinary
        obtain ⟨localType, typeAligned⟩ := rules.formation ctx allowed formed typeOrdinary
        have smaller := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨localBody, accepted, agrees⟩ := checkChild ctx allowed checked bodyOrdinary smaller localType.comparison typeAligned
        exact ⟨⟨_, .annotate localType.formed accepted, localType.comparison, agrees⟩⟩
      | pathApply _ _ | unglue _ _ | compose _ _ _ _ _ => exact ordinary.elim
    refine ⟨synthHere, ?_⟩
    intro ctx allowed written goal nextGoal original proof ordinary size comparison aligned
    cases proof with
    | lambda selected inside =>
      rename_i domain range head tail body oldBody site
      obtain ⟨binder⟩ := rules.binder ctx allowed .pi comparison aligned selected
      let scope := ctx.termBinder head binder.nextHead binder.domainComparison
      have admissible := rules.extend ctx allowed head binder.nextHead binder.domainComparison binder.domainAligned
      have smaller := Nat.lt_of_succ_lt_succ size
      obtain ⟨nextBody, checked, agrees⟩ := checkChild scope admissible
        (nextGoal := ⟨⟨binder.nextBody, binder.nextTail⟩, none⟩) inside ordinary smaller binder.tailComparison binder.tailAligned
      let target := ExpectedType.lambdaResult binder.nextHead nextBody
      refine ⟨binder.nextSite.finish target, .lambda binder.selected checked, ?_⟩
      exact IntroductionComparison.finish_compares ctx binder.finishSquare
        (SurfaceAt.lambdaChecked_compares binder.domainComparison binder.tailComparison _ _ _ _ agrees)
    | pair selected first second =>
      obtain ⟨firstOrdinary, secondOrdinary⟩ := ordinary
      obtain ⟨binder⟩ := rules.binder ctx allowed .sigma comparison aligned selected
      have firstSize := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨localFirst, firstAt, firstAgrees⟩ := checkChild ctx allowed
        (nextGoal := ⟨⟨binder.nextDomain, binder.nextHead⟩, none⟩)
        first firstOrdinary firstSize binder.domainComparison binder.domainAligned
      let selectedFibre := selectedBody binder.domainComparison binder.tailComparison _ localFirst.member firstAgrees
      have secondSize := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨localSecond, secondAt, secondAgrees⟩ := checkChild ctx allowed
        (nextGoal := ⟨⟨_, .pull binder.nextTail localFirst.member.member⟩, none⟩)
        second secondOrdinary secondSize selectedFibre
        (rules.fibre ctx allowed _ _ _ _ binder.domainComparison binder.tailComparison _ localFirst.member firstAgrees
          binder.tailAligned)
      let target := ExpectedType.pairResult binder.nextTail localFirst localSecond
      refine ⟨binder.nextSite.finish target, .pair binder.selected firstAt secondAt, ?_⟩
      exact IntroductionComparison.finish_compares ctx binder.finishSquare
        (sigma_substitute_pair binder.domainComparison binder.tailComparison _ _ _ _ firstAgrees secondAgrees)
    | convert synthesized query =>
      rename_i reading sourceIso
      obtain ⟨moved⟩ := synthHere ctx allowed synthesized ordinary size
      obtain ⟨iso, replayed, agrees⟩ := rules.conversion ctx allowed synthesized moved comparison aligned query
      let result : SurfaceAt ctx.target nextGoal.expected.form :=
        ⟨convert iso moved.reading.member, .convert nextGoal.expected.form iso moved.reading.term, rfl⟩
      refine ⟨result, .convert moved.synthesizes replayed, ?_⟩
      change Section.Compares comparison (convert sourceIso reading.member) (convert iso moved.reading.member)
      rw [agrees]
      exact reindexCheckingIso_compares ctx.geometry moved.comparison comparison sourceIso moved.agrees
    | pathAbstract _ _ _ _ | glue _ _ _ _ _ => exact ordinary.elim

/-- Re-synthesize a substituted ordinary lexical term. Every selected
head and dependent result is the one used by the target checker. -/
theorem recheckOrdinarySynthesis {sourceHost targetHost : LexicalHost} (rules : OrdinaryReplayRules sourceHost targetHost)
    (ctx : SubstitutionContext) (allowed : rules.admissible ctx)
    {written : ctx.SourceTerm} {original : SurfaceReading ctx.source}
    (proof : Synthesizes sourceHost ctx.source ctx.sourceDecls written original) (ordinary : ordinaryTerm written) :
    Nonempty (RecheckedSynthesis targetHost ctx written original) :=
  (ordinaryReplayBelow rules (written.weight + 1)).1 ctx allowed proof ordinary (Nat.lt_succ_self _)

/-- Recheck an ordinary lexical term after mixed substitution at an
independently compared expected formation. -/
theorem recheckOrdinaryTerm {sourceHost targetHost : LexicalHost} (rules : OrdinaryReplayRules sourceHost targetHost)
    (ctx : SubstitutionContext) (allowed : rules.admissible ctx)
    {written : ctx.SourceTerm} {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
    {original : SurfaceAt ctx.source goal.expected.form}
    (proof : Checks sourceHost ctx.source ctx.sourceDecls written goal original) (ordinary : ordinaryTerm written)
    (comparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map)
    (aligned : rules.aligned ctx goal.expected nextGoal.expected comparison) :
    ∃ next : SurfaceAt ctx.target nextGoal.expected.form,
      checkWithDeclarations targetHost ctx.target ctx.targetDecls (written.subst ctx.written) nextGoal = some next ∧
      Section.Compares comparison original.member next.member := by
  obtain ⟨next, accepted, agrees⟩ :=
    (ordinaryReplayBelow rules (written.weight + 1)).2 ctx allowed proof ordinary (Nat.lt_succ_self _) comparison aligned
  exact ⟨next, (check_iff targetHost ctx.target ctx.targetDecls _ nextGoal next).mpr accepted, agrees⟩

/-- A well-typed bare lambda can replace a synthesizing variable.
The original checker accepts the result in checking mode. -/
theorem newestIntroductionSubstitutionChecks {context : Presheaf.{0}} {scope : Telescope context count}
    (host : LexicalHost) (declarations : VariableDeclarations scope) (goal : TypeReading context)
    (body : LexicalTerm (count + 1) scope.dimensionCount)
    {argument : SurfaceAt scope goal.expected.form}
    (typed : checkWithDeclarations host scope declarations (.lambda body) goal = some argument) :
    let extended := Telescope.term scope goal.expected.type
    let extendedDecls := declarations.termExtension goal.expected.form
    let newest : LexicalTerm (count + 1) scope.dimensionCount := .variable 0
    let reduct := newest.subst (.singleTerm (.lambda body))
    synthesizeWithDeclarations host extended extendedDecls newest = some (extendedDecls.readVariable 0) ∧
      synthesizeWithDeclarations host scope declarations reduct = none ∧
      checkWithDeclarations host scope declarations reduct goal = some argument := by
  dsimp only
  constructor
  · exact (synthesize_iff host _ _ _ _).mpr (.variable _ 0)
  · refine ⟨?_, typed⟩
    change synthesizeWithDeclarations host scope declarations (.lambda body) = none
    rw [synthesizeWithDeclarations.eq_def]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
