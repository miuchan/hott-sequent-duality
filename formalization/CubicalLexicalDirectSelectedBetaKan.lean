import CubicalLexicalDirectSelectedKanConfluence
import CubicalLexicalDirectPrincipalSelection
import CubicalLexicalDirectPathOperandPeaks
import CubicalLexicalDirectTermFormationReduction
import CubicalLexicalDirectEndpointAscriptionClosure

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open CutBoundary (PathPremises)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open Russell.UATransport (intervalProduct)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

def selectedBetaMoves (host : Host) (first next : CutSource scope decls) : Prop :=
  (selectBetaHeadRoot host first).map Subtype.val = some next

private theorem betaHead_move {first next : CutSource scope decls}
    (move : selectedBetaMoves host first next) : PrincipalRoot host first next ∧ first.IsBetaHead := by
  obtain ⟨found, _, rfl⟩ := Option.map_eq_some_iff.mp move
  exact found.property

private theorem selectedLambda {domain : Small context} {head : Derivation context domain}
    {body : CutSource (.term scope domain) (decls.termExtension head)} {argument : CutSource scope decls}
    {bodyRead : SurfaceReading (.term scope domain)} {argRead : SurfaceReading scope}
    {used : SurfaceAt scope head} (bodyAt : Derives host body bodyRead) (argAt : Derives host argument argRead)
    (chosen : argRead.coerce host.lexical.conversions head = some used) :
    selectedBetaMoves host (.apply (.lambda head body) argument)
      (.cut (SubstitutionContext.singleTerm decls head (.name 0) used.member) body) := by
  unfold selectedBetaMoves
  rw [selectBetaHeadRoot, selectLambdaRoot]
  rw [Option.attach_eq_some _ ⟨bodyRead, bodyAt.accepts⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨argRead, argAt.accepts⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨used, chosen⟩]
  rfl

private theorem selectedComputedPath {body : CutSource scope.dimension decls.dimensionExtension}
    {read : SurfaceReading scope.dimension} (position : Dimension scope.dimensionCount)
    (bodyAt : Derives host body read) :
    selectedBetaMoves host (.pathApply (.pathAbstract body) position)
      (.cut (SubstitutionContext.singleDimension decls position) body) := by
  unfold selectedBetaMoves
  rw [selectBetaHeadRoot, selectComputedPathRoot]
  rw [Option.attach_eq_some _ ⟨read, bodyAt.accepts⟩]
  rfl

private theorem selectedDeclaredPath
    {family : Expr .formation count (scope.dimensionCount + 1)}
    {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
    (position : Dimension scope.dimensionCount) (checked : CheckedDeclaredPath host family lower upper body) :
    selectedBetaMoves host (.pathApply (.pathAt family lower upper body) position)
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)) := by
  unfold selectedBetaMoves
  rw [selectBetaHeadRoot, selectDeclaredPathRoot]
  rw [checkDeclaredPath_complete checked]
  rfl

private theorem betaFromDeclared
    {family : Expr .formation count (scope.dimensionCount + 1)}
    {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
    {position : Dimension scope.dimensionCount}
    (move : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position)
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body))) :
    selectedBetaMoves host (.pathApply (.pathAt family lower upper body) position)
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)) := by
  cases move with
  | declaredPath familyAt lowAt highAt lineAt boundary _ =>
    exact selectedDeclaredPath position ⟨_, _, _, _, familyAt, lowAt, highAt, lineAt, boundary⟩

private def isCutResult (term : CutSource scope decls) : Prop :=
  match term with
  | .cut _ _ => True
  | _ => False

/-- The three β constructors, allowing every written argument script
offered by the original lambda rule. The result-shape test excludes
the distinct declared endpoint rule. -/
def writtenBetaRules (host : Host) : RootRelation :=
  ⟨fun first next => PrincipalRoot host first next ∧ first.IsBetaHead ∧ isCutResult next⟩

theorem selectedBeta_in_written {first next : CutSource scope decls}
    (move : selectedBetaMoves host first next) : (writtenBetaRules host).moves first next := by
  have ⟨principal, atBeta⟩ := betaHead_move move
  refine ⟨principal, atBeta, ?_⟩
  cases principal with
  | lambda _ _ _ _ | path _ _ | declaredPath _ _ _ _ _ _ => exact True.intro
  | endpoint familyAt lowAt highAt lineAt boundary position _ _ _ =>
    have actual := selectedDeclaredPath position ⟨_, _, _, _, familyAt, lowAt, highAt, lineAt, boundary⟩
    have impossible := Option.some.inj (move.symm.trans actual)
    cases impossible
  | _ => cases atBeta

def withSelectedBeta (host : Host) (base : RootRelation) : RootRelation :=
  ⟨fun first next => base.moves first next ∨ selectedBetaMoves host first next⟩

def withWrittenBeta (host : Host) (base : RootRelation) : RootRelation :=
  ⟨fun first next => base.moves first next ∨ (writtenBetaRules host).moves first next⟩

private theorem expand_written_beta (base : RootRelation) {first next : CutSource scope decls}
    (move : (writtenBetaRules host).moves first next) :
    SourceConversion (withScriptChanges (withSelectedBeta host base)) first next := by
  obtain ⟨principal, atBeta, cutResult⟩ := move
  cases principal with
  | lambda bodyAt argumentAt chosen argumentCode =>
    rename_i domain head sourceReading targetReading used body argument
    let chosenCtx := SubstitutionContext.singleTerm decls head (.name 0) used.member
    let originalCtx := SubstitutionContext.singleTerm decls head argumentCode used.member
    have beta : SourceConversion (withScriptChanges (withSelectedBeta host base))
        (.apply (.lambda head body) argument) (.cut chosenCtx body) :=
      .single (.inl (.root (.inl (.inr (selectedLambda bodyAt argumentAt chosen)))))
    have same : ScriptEquivalent (.cut chosenCtx body) (.cut originalCtx body) :=
      .cut chosenCtx originalCtx.written originalCtx.geometry rfl (.refl _)
    exact beta.trans (.single (.inl (.root (.inr same))))
  | path bodyAt position =>
    exact .single (.inl (.root (.inl (.inr (selectedComputedPath position bodyAt)))))
  | declaredPath familyAt lowAt highAt lineAt boundary position =>
    exact .single (.inl (.root (.inl (.inr (selectedDeclaredPath position
      ⟨_, _, _, _, familyAt, lowAt, highAt, lineAt, boundary⟩)))))
  | endpoint _ _ _ _ _ _ _ _ _ => exact cutResult.elim
  | _ => exact atBeta.elim

theorem expandWrittenBeta (base : RootRelation) {first next : CutSource scope decls}
    (move : (writtenBetaRules host).moves first next) :
    SourceConversion (withScriptChanges (withSelectedBeta host base)) first next :=
  expand_written_beta base move

/-- Fixing the β selector preserves the old β conversions on the
written-script quotient, even in the presence of arbitrary retained
base rules. The lambda case only recodes the same interpreted map. -/
theorem selectedBeta_conversion_iff_written (host : Host) (base : RootRelation)
    (first next : ScriptClass scope decls) :
    ScriptClassConversion (withSelectedBeta host base) first next ↔
      ScriptClassConversion (withWrittenBeta host base) first next := by
  symm
  apply scriptClassConversion_iff_of_root_expansions
    (old := withSelectedBeta host base) (extended := withWrittenBeta host base)
  · intro _ _ _ _ _ _ step
    exact step.imp id selectedBeta_in_written
  · intro _ _ _ _ _ _ step
    rcases step with retained | beta
    · exact .single (.inl (.root (.inl (.inl retained))))
    · exact expand_written_beta base beta

private theorem replayChosenArgument {domain : Small context} {head : Derivation context domain}
    {before next : SurfaceReading scope}
    (same : before.inferredMember = next.inferredMember) {used : SurfaceAt scope head}
    (selected : before.coerce host.lexical.conversions head = some used) :
    ∃ moved : SurfaceAt scope head, next.coerce host.lexical.conversions head = some moved ∧ moved.member = used.member := by
  have observations := (Observation.coerceMember_exact host.lexical.conversions head before).trans
    ((congrArg (Observation.coerceMember host.lexical.conversions head) same).trans
      (Observation.coerceMember_exact host.lexical.conversions head next).symm)
  rw [selected] at observations
  cases chosen : next.coerce host.lexical.conversions head with
  | none => rw [chosen] at observations; cases observations
  | some found =>
    rw [chosen] at observations
    exact ⟨found, rfl, (Option.some.inj observations).symm⟩

namespace FiniteKanProfile

def betaKanRules (profile : FiniteKanProfile host) : RootRelation :=
  ⟨fun first next => selectedBetaMoves host first next ∨ profile.selectedMoves first next⟩

variable (profile : FiniteKanProfile host)

theorem betaKan_principal {first next : CutSource scope decls}
    (step : profile.betaKanRules.moves first next) : PrincipalRoot host first next :=
  step.elim (fun beta => (betaHead_move beta).1) profile.selectedPrincipal

theorem betaKan_sound : RootSound profile.betaKanRules host :=
  fun step => (profile.betaKan_principal step).toEquality

theorem betaKan_decreases : RootDecreasing profile.betaKanRules :=
  fun step => principalRules_decrease host (profile.betaKan_principal step)

private theorem betaKan_excludes_intro : ExcludesPrincipalIntro profile.betaKanRules := by
  intro _ _ _ _ source target step shell
  cases profile.betaKan_principal step <;> exact shell

private theorem betaKan_deterministic {source first next : CutSource scope decls}
    (left : profile.betaKanRules.moves source first) (right : profile.betaKanRules.moves source next) :
    first = next := by
  have disjoint {a b : CutSource scope decls} (beta : selectedBetaMoves host source a)
      (kan : profile.selectedMoves source b) : False := by
    have listed := profile.selectedMoves_listed kan
    have atBeta := (betaHead_move beta).2
    cases source <;> first | exact listed.elim | exact atBeta
  rcases left with b | k <;> rcases right with b' | k'
  · exact Option.some.inj (b.symm.trans b')
  · exact (disjoint b k').elim
  · exact (disjoint b' k).elim
  · exact Option.some.inj (k.symm.trans k')

end FiniteKanProfile

/-- The actual beta choices recheck after a proper operand step of a
larger sound calculus whose competing roots agree at the selected beta redexes. -/
theorem selectedBeta_peak_with {rule : RootRelation}
    (includes : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b : CutSource s ds},
      selectedBetaMoves host a b → rule.moves a b)
    (sound : RootSound rule host) (excludes : ExcludesPrincipalIntro rule)
    (sameRoot : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b d : CutSource s ds},
      selectedBetaMoves host a b → rule.moves a d → b = d)
    {source first next : CutSource scope decls}
    (chosen : selectedBetaMoves host source first) (other : ContextStep rule source next) :
    ReductionJoin (ContextStep rule) first next := by
  have atBeta := (betaHead_move chosen).2
  cases (betaHead_move chosen).1 with
  | lambda bodyAt argAt used _ =>
    have actual := selectedLambda bodyAt argAt used
    rw [Option.some.inj (chosen.symm.trans actual)]
    cases other with
    | root right =>
      exact sameRoot actual right ▸ ReductionJoin.refl _ _
    | applyFn _ inside =>
      cases inside with
      | root impossible => exact (excludes impossible True.intro).elim
      | lambda _ inside =>
        obtain ⟨_, later, _⟩ := (inside.toEquality sound).transport bodyAt
        exact ⟨_, .single (.cut _ inside), .single (.root (includes (selectedLambda later argAt used)))⟩
    | applyArg _ inside =>
      obtain ⟨_, later, same⟩ := (inside.toEquality sound).transport argAt
      obtain ⟨moved, selected, exactMember⟩ := replayChosenArgument same used
      have actual := selectedLambda bodyAt later selected
      rw [exactMember] at actual
      exact ⟨_, .refl _, .single (.root (includes actual))⟩
  | path bodyAt position =>
    cases other with
    | root right =>
      exact sameRoot chosen right ▸ ReductionJoin.refl _ _
    | pathApply _ inside =>
      cases inside with
      | root impossible => exact (excludes impossible True.intro).elim
      | pathAbstract step =>
        obtain ⟨_, later, _⟩ := (step.toEquality sound).transport bodyAt
        exact ⟨_, .single (.cut _ step), .single (.root (includes (selectedComputedPath position later)))⟩
  | declaredPath familyAt lowerAt upperAt bodyAt boundary position =>
    cases other with
    | root right =>
      exact sameRoot chosen right ▸ ReductionJoin.refl _ _
    | pathApply _ inside =>
      cases inside with
      | root impossible => exact (excludes impossible True.intro).elim
      | pathLower _ _ _ step =>
        obtain ⟨moves, residual⟩ := declaredPath_beta_operands sound familyAt lowerAt upperAt
          bodyAt boundary position (.single step) (.refl _) (.refl _)
        exact ⟨_, residual, .single (.root (includes (betaFromDeclared moves)))⟩
      | pathUpper _ _ _ step =>
        obtain ⟨moves, residual⟩ := declaredPath_beta_operands sound familyAt lowerAt upperAt
          bodyAt boundary position (.refl _) (.single step) (.refl _)
        exact ⟨_, residual, .single (.root (includes (betaFromDeclared moves)))⟩
      | pathBody _ _ _ step =>
        obtain ⟨moves, residual⟩ := declaredPath_beta_operands sound familyAt lowerAt upperAt
          bodyAt boundary position (.refl _) (.refl _) (.single step)
        exact ⟨_, residual, .single (.root (includes (betaFromDeclared moves)))⟩
  | endpoint familyAt lowerAt upperAt bodyAt boundary position side endpoint endpointAt =>
    have selectsBeta := selectedDeclaredPath position
      ⟨_, _, _, _, familyAt, lowerAt, upperAt, bodyAt, boundary⟩
    have impossible := Option.some.inj (chosen.symm.trans selectsBeta)
    cases impossible
  | _ => cases atBeta

namespace FiniteKanProfile

variable (profile : FiniteKanProfile host)

theorem betaKan_rootPeaks : RootContextPeaks profile.betaKanRules := by
  intro _ _ _ _ _ _ _ first next
  rcases first with beta | kan
  · exact selectedBeta_peak_with Or.inl profile.betaKan_sound profile.betaKan_excludes_intro
      (fun left right => profile.betaKan_deterministic (Or.inl left) right) beta next
  · exact profile.selected_rootPeak_with Or.inr profile.betaKan_sound
      (fun left right => profile.betaKan_deterministic (Or.inr left) right) kan next

theorem betaKan_confluent {source left right : CutSource scope decls}
    (first : ContextSteps profile.betaKanRules source left) (next : ContextSteps profile.betaKanRules source right) :
    ReductionJoin (ContextStep profile.betaKanRules) left right :=
  ContextSteps.confluent_of_rootPeaks profile.betaKan_rootPeaks
    (ContextStep.stronglyNormalizing profile.betaKan_decreases) first next

private def selectedBetaSelector (host : Host) : RootSelector ⟨selectedBetaMoves host⟩ where
  next term := (selectBetaHeadRoot host term).attach.map fun found =>
    ⟨found.val.val, by
      change (selectBetaHeadRoot host term).map Subtype.val = some found.val.val
      exact congrArg (Option.map Subtype.val) found.property⟩
  exhausted term absent target move := by
    have noChoice := Option.attach_eq_none_iff.mp (Option.map_eq_none_iff.mp absent)
    change (selectBetaHeadRoot host term).map Subtype.val = some target at move
    rw [noChoice] at move
    cases move

private def selectBetaKanRoot (term : CutSource scope decls) :
    Option {target : CutSource scope decls // profile.betaKanRules.moves term target} :=
  (((selectedBetaSelector host).next term).map fun chosen => ⟨chosen.val, .inl chosen.property⟩).orElse fun _ =>
    (profile.selectedSelector.next term).map fun chosen => ⟨chosen.val, .inr chosen.property⟩

def betaKanSelector : RootSelector profile.betaKanRules where
  next := profile.selectBetaKanRoot
  exhausted term absent target move := by
    unfold selectBetaKanRoot at absent
    cases beta : (selectedBetaSelector host).next term with
    | some found =>
      rw [beta] at absent
      cases absent
    | none =>
      rw [beta] at absent
      have noKan : profile.selectedSelector.next term = none :=
        Option.map_eq_none_iff.mp absent
      exact move.elim ((selectedBetaSelector host).exhausted term beta target)
        (profile.selectedSelector.exhausted term noKan target)

/-- The actual β and ordered full-wall lookups give a terminal result
in their common compatible system. -/
def normalizeBetaKan (term : CutSource scope decls) : FinishedReduction profile.betaKanRules term :=
  normalizeWith profile.betaKanSelector profile.betaKan_decreases term

theorem normalizeBetaKan_reading (term : CutSource scope decls) (receiver : Conversions) :
    (compile host term).bind (ParameterSurface.infer receiver) =
      (compile host (profile.normalizeBetaKan term).normal).bind (ParameterSurface.infer receiver) :=
  normalizeWith_compiler profile.betaKanSelector profile.betaKan_decreases profile.betaKan_sound term receiver

theorem normalizeBetaKan_eq_iff (first next : CutSource scope decls) :
    (profile.normalizeBetaKan first).normal = (profile.normalizeBetaKan next).normal ↔
      SourceConversion profile.betaKanRules first next := by
  constructor
  · intro same
    have left : SourceConversion profile.betaKanRules first (profile.normalizeBetaKan first).normal :=
      (profile.normalizeBetaKan first).path.lift id (fun move => .single (.inl move))
    have right : SourceConversion profile.betaKanRules next (profile.normalizeBetaKan first).normal := by
      rw [same]
      exact (profile.normalizeBetaKan next).path.lift id (fun move => .single (.inl move))
    exact left.trans right.reverse
  · have edge {before after : CutSource scope decls} (step : ContextStep profile.betaKanRules before after) :
        (profile.normalizeBetaKan before).normal = (profile.normalizeBetaKan after).normal :=
      ContextSteps.terminal_unique_of_rootPeaks profile.betaKan_rootPeaks
        (ContextStep.stronglyNormalizing profile.betaKan_decreases)
        (profile.normalizeBetaKan before).path (.more step (profile.normalizeBetaKan after).path)
        (profile.normalizeBetaKan before).terminal (profile.normalizeBetaKan after).terminal
    intro conversion
    induction conversion with
    | refl => rfl
    | more change _ rest =>
      exact (change.elim edge (fun backwards => (edge backwards).symm)).trans rest

variable {reading : InferredMember context}

abbrev BetaKanFormationState (host : Host) (reading : InferredMember context) :=
  TermFormationState (fun term : CutSource scope decls => observe host term) reading

abbrev BetaKanFormationStep :=
  TermFormationState.Step (observation := fun term : CutSource scope decls => observe host term)
    (reading := reading) (ContextStep profile.betaKanRules)

theorem betaKan_step_observe {first next : CutSource scope decls}
    (move : ContextStep profile.betaKanRules first next) : observe host first = observe host next :=
  (move.toEquality profile.betaKan_sound).observe_eq

theorem betaKanFormation_stronglyNormalizing :
    WellFounded (fun next first : BetaKanFormationState (scope := scope) (decls := decls) host reading =>
      profile.BetaKanFormationStep first next) :=
  TermFormationState.stronglyNormalizing (ContextStep.stronglyNormalizing profile.betaKan_decreases)

theorem betaKanFormation_confluent
    {source first next : BetaKanFormationState (scope := scope) (decls := decls) host reading}
    (left : ReductionPath profile.BetaKanFormationStep source first)
    (right : ReductionPath profile.BetaKanFormationStep source next) :
    ReductionJoin profile.BetaKanFormationStep first next :=
  (TermFormationState.join_iff_script_join (term := ContextStep profile.betaKanRules) profile.betaKan_step_observe).mpr
    (profile.betaKan_confluent (TermFormationState.scriptPath left) (TermFormationState.scriptPath right))

/-- Run the mixed term normalizer, then prepare the actual formation
of its unchanged complete checked observation. -/
def normalizeBetaKanFormation (start : BetaKanFormationState (scope := scope) (decls := decls) host reading) :
    BetaKanFormationState (scope := scope) (decls := decls) host reading :=
  let finish := profile.normalizeBetaKan start.1.val
  ⟨⟨finish.normal, (finish.path.toEquality profile.betaKan_sound).observe_eq.symm.trans start.1.property⟩,
    TermFormationState.preparedForm reading⟩

theorem reachesBetaKanFormation (start : BetaKanFormationState (scope := scope) (decls := decls) host reading) :
    ReductionPath profile.BetaKanFormationStep start (profile.normalizeBetaKanFormation start) := by
  obtain ⟨_, path⟩ := TermFormationState.liftScriptPath (term := ContextStep profile.betaKanRules)
    profile.betaKan_step_observe start (profile.normalizeBetaKan start.1.val).path
  exact path.trans (TermFormationState.reachesPrepared _)

theorem normalizeBetaKanFormation_terminal
    (start : BetaKanFormationState (scope := scope) (decls := decls) host reading) :
    ∀ next, ¬ profile.BetaKanFormationStep (profile.normalizeBetaKanFormation start) next :=
  (TermFormationState.terminal_iff (term := ContextStep profile.betaKanRules) profile.betaKan_step_observe _).mpr
    ⟨(profile.normalizeBetaKan start.1.val).terminal, reading.formation.prepare_separated⟩

theorem normalizeBetaKanFormation_readback
    (start : BetaKanFormationState (scope := scope) (decls := decls) host reading) :
    ∃ (original : SurfaceReading scope) (output : ParameterSurface scope),
      Derives host (profile.normalizeBetaKanFormation start).1.val original ∧
      output.CutFreeSyntax ∧ output.ruleTree = original.term.ruleTree ∧
      ∀ receiver, output.infer receiver = some reading.prepared :=
  TermFormationState.readback_of_observation (profile.normalizeBetaKanFormation start).1.property
    (profile.normalizeBetaKanFormation start).2.val

end FiniteKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
