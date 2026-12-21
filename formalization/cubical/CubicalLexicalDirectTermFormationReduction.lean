import CubicalLexicalDirectPreparedCutReadback
import CubicalLexicalDirectQuoteShapeCompaction
import CubicalLexicalDirectSelectedKanConfluence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation PullFusion)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

/-- The written term is still checked by the original host at its
literal reading. The independently reduced formation must have the
same prepared derivation at the very same small fibrant type. -/
abbrev CheckedTerm {α : Type u} (observation : α → Option (InferredMember context))
    (reading : InferredMember context) :=
  {term : α // observation term = some reading}

abbrev FormationVariant (reading : InferredMember context) :=
  {form : Derivation context reading.type // form.prepare = reading.formation.prepare}

abbrev TermFormationState {α : Type u} (observation : α → Option (InferredMember context))
    (reading : InferredMember context) :=
  CheckedTerm observation reading × FormationVariant reading

namespace TermFormationState

variable {α : Type u} {observation : α → Option (InferredMember context)} {reading : InferredMember context}

abbrev State := TermFormationState observation reading

def preparedForm (read : InferredMember context) : FormationVariant read :=
  ⟨read.formation.prepare, read.formation.prepare_idempotent⟩

inductive Step (term : α → α → Prop) :
    State (observation := observation) (reading := reading) → State (observation := observation) (reading := reading) → Prop
  | written {first next : CheckedTerm observation reading}
      (form : FormationVariant reading) (move : term first.val next.val) :
      Step term (first, form) (next, form)
  | formation (script : CheckedTerm observation reading)
      {first next : FormationVariant reading} (move : PullFusion first.val next.val) :
      Step term (script, first) (script, next)

variable {term : α → α → Prop}

theorem stronglyNormalizing (terms : WellFounded (fun next first => term first next)) :
    WellFounded (fun next first : State (observation := observation) (reading := reading) => Step term first next) := by
  let termOrder : WellFoundedRelation (α) := ⟨_, terms⟩
  let formOrder : WellFoundedRelation (Derivation context reading.type) :=
    ⟨_, PullFusion.stronglyNormalizing context reading.type⟩
  let project (stage : State (observation := observation) (reading := reading)) :
      α × Derivation context reading.type := (stage.1.val, stage.2.val)
  refine Subrelation.wf ?_ (InvImage.wf project (Prod.lex termOrder formOrder).wf)
  intro next first step
  cases step with
  | written form move => exact .left _ _ move
  | formation script move => exact .right _ move

theorem scriptPath {first next : State (observation := observation) (reading := reading)}
    (path : ReductionPath (Step term) first next) :
    ReductionPath term first.1.val next.1.val :=
  path.lift (fun stage => stage.1.val) fun move => by
    cases move with
    | written _ step => exact .single step
    | formation _ _ => exact .refl _

theorem formationPath {first next : State (observation := observation) (reading := reading)}
    (path : ReductionPath (Step term) first next) :
    ReductionPath PullFusion first.2.val next.2.val :=
  path.lift (fun stage => stage.2.val) fun move => by
    cases move with
    | written _ _ => exact .refl _
    | formation _ step => exact .single step

private theorem path_with_invariant {β : Type v} {relation : β → β → Prop} {valid : β → Prop}
    (keeps : ∀ {a b}, relation a b → valid a → valid b)
    {a b : β} (path : ReductionPath relation a b) (initial : valid a) :
    ∃ final : valid b, ReductionPath (fun s t : Subtype valid => relation s.val t.val) ⟨a, initial⟩ ⟨b, final⟩ := by
  induction path with
  | refl => exact ⟨initial, .refl _⟩
  | more move _ shorter =>
    obtain ⟨final, rest⟩ := shorter (keeps move initial)
    exact ⟨final, .more move rest⟩

theorem liftScriptPath
    (keeps : ∀ {a b}, term a b → observation a = observation b)
    (state : State (observation := observation) (reading := reading)) {next : α}
    (path : ReductionPath term state.1.val next) :
    ∃ accepted : observation next = some reading,
      ReductionPath (Step term) state (⟨next, accepted⟩, state.2) := by
  obtain ⟨accepted, lifted⟩ :=
    path_with_invariant (relation := term) (valid := fun script => observation script = some reading)
      (fun move first => (keeps move).symm.trans first) path state.1.property
  exact ⟨accepted, lifted.lift (fun script => (script, state.2)) (fun move => .single (.written state.2 move))⟩

theorem reachesPrepared (state : State (observation := observation) (reading := reading)) :
    ReductionPath (Step term) state (state.1, preparedForm reading) := by
  obtain ⟨valid, lifted⟩ := path_with_invariant
    (fun move before => move.prepare_eq.symm.trans before)
    (PullFusion.reachesPrepared state.2.val) state.2.property
  have assembled := lifted.lift (next := Step term) (fun form => (state.1, form))
    (fun move => .single (.formation state.1 move))
  have aligns : (⟨state.2.val.prepare, valid⟩ : FormationVariant reading) = preparedForm reading :=
    Subtype.ext state.2.property
  exact aligns ▸ assembled

/-- Every joint join is precisely a written-term join. Formation
fusion introduces no independent obstruction to directed joins. -/
theorem join_iff_script_join
    (keeps : ∀ {a b}, term a b → observation a = observation b)
    {first next : State (observation := observation) (reading := reading)} :
    ReductionJoin (Step term) first next ↔ ReductionJoin term first.1.val next.1.val := by
  constructor
  · rintro ⟨middle, left, right⟩
    exact ⟨middle.1.val, scriptPath left, scriptPath right⟩
  · rintro ⟨middle, left, right⟩
    obtain ⟨accepted, leftPath⟩ := liftScriptPath (term := term) keeps first left
    obtain ⟨_, rightPath⟩ := liftScriptPath (term := term) keeps next right
    exact ⟨(⟨middle, accepted⟩, preparedForm reading),
      leftPath.trans (reachesPrepared _), rightPath.trans (reachesPrepared _)⟩

theorem confluent_iff_script_confluent
    (keeps : ∀ {a b}, term a b → observation a = observation b) :
    (∀ {source first next : State (observation := observation) (reading := reading)},
      ReductionPath (Step term) source first → ReductionPath (Step term) source next →
        ReductionJoin (Step term) first next) ↔
      ∀ {source first next : α}, observation source = some reading →
        ReductionPath term source first → ReductionPath term source next → ReductionJoin term first next := by
  constructor
  · intro joint source first next accepted before after
    let start : State (observation := observation) (reading := reading) := (⟨source, accepted⟩, preparedForm reading)
    obtain ⟨_, left⟩ := liftScriptPath (term := term) keeps start before
    obtain ⟨_, right⟩ := liftScriptPath (term := term) keeps start after
    exact (join_iff_script_join (term := term) keeps).mp (joint left right)
  · intro script source first next before after
    exact (join_iff_script_join (term := term) keeps).mpr (script source.1.property (scriptPath before) (scriptPath after))

theorem terminal_iff
    (keeps : ∀ {a b}, term a b → observation a = observation b)
    (state : State (observation := observation) (reading := reading)) :
    (∀ next, ¬ Step term state next) ↔
      (∀ next, ¬ term state.1.val next) ∧ state.2.val.separated := by
  constructor
  · intro terminal
    refine ⟨?_, (PullFusion.terminal_iff_separated state.2.val).mp ?_⟩
    · intro next move
      have accepted : observation next = some reading := (keeps move).symm.trans state.1.property
      exact terminal (⟨next, accepted⟩, state.2) (.written state.2 move)
    · intro next move
      have valid : next.prepare = reading.formation.prepare := move.prepare_eq.symm.trans state.2.property
      exact terminal (state.1, ⟨next, valid⟩) (.formation state.1 move)
  · rintro ⟨noTerm, ready⟩ next edge
    cases edge with
    | written _ move => exact noTerm _ move
    | formation _ move => exact (PullFusion.terminal_iff_separated _).mpr ready _ move

theorem mixed_square
    {first next : CheckedTerm observation reading}
    {before after : FormationVariant reading} (script : term first.val next.val)
    (fusion : PullFusion before.val after.val) :
    Step term (next, before) (next, after) ∧ Step term (first, after) (next, after) :=
  ⟨.formation next fusion, .written after script⟩

variable {host : Host}

def ofDerivation {source : CutSource scope decls} {read : SurfaceReading scope}
    (checked : Derives host source read) :
    TermFormationState (observeScriptClass (scope := scope) (decls := decls) host) read.inferredMember :=
  ⟨⟨scriptClass source, by rw [observeScriptClass_written, ← observe_exact, checked.accepts]; rfl⟩,
    ⟨read.formation, rfl⟩⟩

def ofWritten {source : CutSource scope decls} {read : SurfaceReading scope}
    (checked : Derives host source read) :
    TermFormationState (fun term : CutSource scope decls => observe host term) read.inferredMember :=
  ⟨⟨source, by
      change observe host source = some read.inferredMember
      rw [← observe_exact, checked.accepts]
      rfl⟩, ⟨read.formation, rfl⟩⟩

private theorem reannotate {original : SurfaceReading scope}
    (literal : original.inferredMember = reading)
    (form : Derivation context reading.type) :
    ∃ output : ParameterSurface scope, output.CutFreeSyntax ∧
      output.ruleTree = original.term.ruleTree ∧
      ∀ receiver, output.infer receiver = some ⟨reading.type, reading.member, form⟩ := by
  subst reading
  refine ⟨.decorated (.convert form (FibrantIso.identity original.type) original.term), True.intro, rfl, ?_⟩
  intro receiver
  have identityMember : convert (FibrantIso.identity original.type) original.member = original.member :=
    section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)
  exact congrArg (fun member => some (InferredMember.mk original.type member form)) identityMember

theorem readback_of_observation {source : CutSource scope decls} (actual : observe host source = some reading)
    (form : Derivation context reading.type) :
    ∃ (original : SurfaceReading scope) (output : ParameterSurface scope),
      Derives host source original ∧ output.CutFreeSyntax ∧ output.ruleTree = original.term.ruleTree ∧
      ∀ receiver, output.infer receiver = some ⟨reading.type, reading.member, form⟩ := by
  rw [← observe_exact] at actual
  obtain ⟨original, accepts, same⟩ := Option.map_eq_some_iff.mp actual
  have typed := eliminate_reflects host source original accepts
  obtain ⟨output, cutFree, tree, fullReading⟩ := reannotate same form
  exact ⟨original, output, typed, cutFree, tree, fullReading⟩

/-- Every current formation has a checked cut-free certificate on
each actual written representative, with the same section and rule tree. -/
theorem readback (state : TermFormationState (observeScriptClass (scope := scope) (decls := decls) host) reading)
    (source : CutSource scope decls) (representative : scriptClass source = state.1.val) :
    ∃ (original : SurfaceReading scope) (output : ParameterSurface scope),
      Derives host source original ∧ output.CutFreeSyntax ∧ output.ruleTree = original.term.ruleTree ∧
      ∀ receiver, output.infer receiver = some ⟨reading.type, reading.member, state.2.val⟩ :=
  readback_of_observation ((observeScriptClass_written host source).symm.trans
    ((congrArg (observeScriptClass host) representative).trans state.1.property)) state.2.val

theorem shapeStep_keeps {first next : ScriptClass scope decls} (move : shapeCompactCanonicalCheckedEmpty host first next) :
    observeScriptClass host first = observeScriptClass host next :=
  canonicalConversion_observe_eq (shapeCompactConversion_iff_canonical.mp (.single (.inl move)))

theorem shapeAndFormation_stronglyNormalizing (host : Host) (reading : InferredMember context) :
    WellFounded (fun next first : TermFormationState (observeScriptClass (scope := scope) (decls := decls) host) reading =>
      Step (shapeCompactCanonicalCheckedEmpty host) first next) :=
  stronglyNormalizing (shapeCompactCanonicalCheckedEmpty_stronglyNormalizing host)

end TermFormationState

namespace FiniteKanProfile

variable {host : Host} (profile : FiniteKanProfile host)
variable {reading : InferredMember context}

abbrev SelectedFormationState (host : Host) (reading : InferredMember context) :=
  TermFormationState (fun term : CutSource scope decls => observe host term) reading

abbrev SelectedFormationStep :=
  TermFormationState.Step (observation := fun term : CutSource scope decls => observe host term)
    (reading := reading) (ContextStep profile.selectedRelation)

theorem selectedFormation_stronglyNormalizing :
    WellFounded (fun next before : SelectedFormationState (scope := scope) (decls := decls) host reading =>
      profile.SelectedFormationStep before next) :=
  TermFormationState.stronglyNormalizing (ContextStep.stronglyNormalizing profile.selected_decreases)

theorem selectedFormation_confluent
    {source first next : SelectedFormationState (scope := scope) (decls := decls) host reading}
    (left : ReductionPath profile.SelectedFormationStep source first)
    (right : ReductionPath profile.SelectedFormationStep source next) :
    ReductionJoin profile.SelectedFormationStep first next :=
  (TermFormationState.join_iff_script_join (term := ContextStep profile.selectedRelation)
    profile.selected_step_observe).mpr
    (profile.selected_confluent (TermFormationState.scriptPath left) (TermFormationState.scriptPath right))

/-- Compute a jointly terminal term and formation by the actual
ordered full-wall selector, then the structural formation preparer. -/
def normalizeSelectedFormation (start : SelectedFormationState (scope := scope) (decls := decls) host reading) :
    SelectedFormationState (scope := scope) (decls := decls) host reading :=
  let finish := profile.normalizeSelected start.1.val
  ⟨⟨finish.normal, (profile.selected_path_observe finish.path).symm.trans start.1.property⟩,
    TermFormationState.preparedForm reading⟩

theorem reachesSelectedFormation
    (start : SelectedFormationState (scope := scope) (decls := decls) host reading) :
    ReductionPath profile.SelectedFormationStep start (profile.normalizeSelectedFormation start) := by
  obtain ⟨_, path⟩ := TermFormationState.liftScriptPath (term := ContextStep profile.selectedRelation)
    profile.selected_step_observe start (profile.normalizeSelected start.1.val).path
  exact path.trans (TermFormationState.reachesPrepared _)

theorem normalizeSelectedFormation_terminal
    (start : SelectedFormationState (scope := scope) (decls := decls) host reading) :
    ∀ next, ¬ profile.SelectedFormationStep (profile.normalizeSelectedFormation start) next := by
  apply (TermFormationState.terminal_iff (term := ContextStep profile.selectedRelation)
    profile.selected_step_observe _).mpr
  exact ⟨(profile.normalizeSelected start.1.val).terminal, reading.formation.prepare_separated⟩

theorem normalizeSelectedFormation_unique
    {start actual : SelectedFormationState (scope := scope) (decls := decls) host reading}
    (path : ReductionPath profile.SelectedFormationStep start actual)
    (terminal : ∀ next, ¬ profile.SelectedFormationStep actual next) :
    actual = profile.normalizeSelectedFormation start := by
  obtain ⟨_, before, after⟩ := profile.selectedFormation_confluent path (profile.reachesSelectedFormation start)
  exact (ReductionPath.eq_of_normal terminal before).trans
    (ReductionPath.eq_of_normal (profile.normalizeSelectedFormation_terminal start) after).symm

theorem normalizeSelectedFormation_readback
    (start : SelectedFormationState (scope := scope) (decls := decls) host reading) :
    ∃ (original : SurfaceReading scope) (output : ParameterSurface scope),
      Derives host (profile.normalizeSelectedFormation start).1.val original ∧
      output.CutFreeSyntax ∧ output.ruleTree = original.term.ruleTree ∧
      ∀ receiver, output.infer receiver = some reading.prepared :=
  TermFormationState.readback_of_observation (profile.normalizeSelectedFormation start).1.property
    (profile.normalizeSelectedFormation start).2.val

end FiniteKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
