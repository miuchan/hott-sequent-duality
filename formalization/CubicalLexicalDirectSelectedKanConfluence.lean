import CubicalLexicalDirectKanSchedule
import CubicalLexicalDirectCriticalPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (fullWallTarget)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count arity : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}
variable {family : Expr .formation count (scope.dimensionCount + 1)} {guards : Fin arity → WrittenFace scope}
variable {cap nextCap : CutSource scope decls}
variable {walls nextWalls : ∀ i, WallSource (decls := decls) guards i}

private structure SelectedAlternative (head : CheckedKanHead host family cap guards walls) where
  index : Fin arity
  choice : KanAnnotations scope
  checked : KanRootCertificate head index choice

private def SelectedAlternative.replay {head : CheckedKanHead host family cap guards walls}
    (schedule : CheckedKanSchedule head nextCap nextWalls) (old : SelectedAlternative head) :
    SelectedAlternative schedule.updated :=
  ⟨old.index, old.choice, old.checked.replayInSchedule schedule⟩

private def selectAlternative (generators : FiniteGenerators context) (tests : KanRootTests host)
    (head : CheckedKanHead host family cap guards walls) (candidates : Fin arity → List (KanAnnotations scope)) :
    Option (SelectedAlternative head) :=
  (List.finRange arity).findSome? fun index =>
    (candidates index).findSome? fun choice =>
      (checkKanAlternative generators tests head index choice).map fun certificate => ⟨index, choice, certificate⟩

private theorem findSome_map {α β γ : Type _} (inputs : List α) (f : α → Option β) (g : β → γ) :
    (inputs.findSome? fun value => (f value).map g) = (inputs.findSome? f).map g := by
  induction inputs with
  | nil => rfl
  | cons head tail ih =>
    cases found : f head <;> simp only [List.findSome?_cons, found, Option.map_none, Option.map_some, ih]

private theorem checkAlternative_replay {head : CheckedKanHead host family cap guards walls}
    (schedule : CheckedKanSchedule head nextCap nextWalls) (generators : FiniteGenerators context)
    (tests : KanRootTests host) (index : Fin arity) (choice : KanAnnotations scope) :
    checkKanAlternative generators tests schedule.updated index choice =
      (checkKanAlternative generators tests head index choice).map (KanRootCertificate.replayInSchedule schedule) := by
  cases found : checkKanAlternative generators tests head index choice with
  | some original => exact original.replayed_alternative_checks schedule generators tests
  | none =>
    cases observed : checkKanAlternative generators tests schedule.updated index choice with
    | none => rfl
    | some moved =>
      let reverse : CheckedKanSchedule schedule.updated cap walls :=
        ⟨head, schedule.ambient.symm, schedule.capReading.symm, fun i => (schedule.wallReading i).symm,
          schedule.wholeReading.symm⟩
      have restores := moved.replayed_alternative_checks reverse generators tests
      change checkKanAlternative generators tests head index choice = some (moved.replayInSchedule reverse) at restores
      rw [found] at restores
      cases restores

private theorem selectAlternative_replay {head : CheckedKanHead host family cap guards walls}
    (schedule : CheckedKanSchedule head nextCap nextWalls) (generators : FiniteGenerators context)
    (tests : KanRootTests host) (candidates : Fin arity → List (KanAnnotations scope)) :
    selectAlternative generators tests schedule.updated candidates =
      (selectAlternative generators tests head candidates).map (SelectedAlternative.replay schedule) := by
  unfold selectAlternative
  rw [← findSome_map]
  congr 1
  funext index
  rw [← findSome_map]
  congr 1
  funext choice
  rw [checkAlternative_replay schedule]
  simp only [Option.map_map]
  rfl

private theorem selectKanRoot_as_alternative (generators : FiniteGenerators context) (tests : KanRootTests host)
    (head : CheckedKanHead host family cap guards walls) (candidates : Fin arity → List (KanAnnotations scope)) :
    selectKanRoot generators tests family cap guards walls candidates =
      (selectAlternative generators tests head candidates).map
        (fun selection => ⟨selection.checked.target, selection.checked.principal⟩) := by
  unfold selectKanRoot selectAlternative
  simp only [checkKanHead_complete head, Option.bind_eq_bind, Option.bind_some]
  rw [← findSome_map]
  congr 1
  funext index
  rw [← findSome_map]
  congr 1
  funext choice
  simp only [Option.map_map]
  rfl

namespace FiniteKanProfile

/-- Keep the one root actually returned by the ordered finite
selector, with the original proof-producing checks. -/
def selectedMoves (profile : FiniteKanProfile host) (first next : CutSource scope decls) : Prop :=
  (profile.next first).map Subtype.val = some next

def selectedRelation (profile : FiniteKanProfile host) : RootRelation := ⟨profile.selectedMoves⟩

theorem selectedMoves_listed (profile : FiniteKanProfile host) {first next : CutSource scope decls}
    (move : profile.selectedMoves first next) : profile.moves first next := by
  obtain ⟨chosen, _, rfl⟩ := Option.map_eq_some_iff.mp move
  exact chosen.property

theorem selectedPrincipal (profile : FiniteKanProfile host) {first next : CutSource scope decls}
    (move : profile.selectedMoves first next) : PrincipalRoot host first next := by
  have listed := profile.selectedMoves_listed move
  cases first <;> first | exact listed.2.principal | exact False.elim listed

theorem selected_sound (profile : FiniteKanProfile host) : RootSound profile.selectedRelation host :=
  fun move => (profile.selectedPrincipal move).toEquality

theorem selected_step_observe (profile : FiniteKanProfile host) {first next : CutSource scope decls}
    (move : ContextStep profile.selectedRelation first next) : observe host first = observe host next :=
  (move.toEquality profile.selected_sound).observe_eq

theorem selected_path_observe (profile : FiniteKanProfile host) {first next : CutSource scope decls}
    (path : ContextSteps profile.selectedRelation first next) : observe host first = observe host next :=
  (path.toEquality profile.selected_sound).observe_eq

theorem selected_decreases (profile : FiniteKanProfile host) : RootDecreasing profile.selectedRelation :=
  fun move => principalRules_decrease host (profile.selectedPrincipal move)

private theorem next_as_alternative (profile : FiniteKanProfile host) (generators : FiniteGenerators context)
    (available : profile.generators scope = some generators) (head : CheckedKanHead host family cap guards walls) :
    (profile.next (.compose family cap guards walls)).map Subtype.val =
      (selectAlternative generators profile.tests head (profile.candidates scope family guards)).map
        (fun selection => selection.checked.target) := by
  simp only [FiniteKanProfile.next]
  rw [Option.attach_eq_some _ ⟨generators, available⟩]
  change Option.map Subtype.val (Option.map _ (selectKanRoot generators profile.tests family cap guards walls
    (profile.candidates scope family guards)).attach) = _
  rw [Option.map_map]
  change (selectKanRoot generators profile.tests family cap guards walls
    (profile.candidates scope family guards)).attach.map (fun found => found.val.val) = _
  rw [Option.attach_map_val, selectKanRoot_as_alternative generators profile.tests head, Option.map_map]
  rfl

private theorem replay_selected (profile : FiniteKanProfile host) (generators : FiniteGenerators context)
    (available : profile.generators scope = some generators) {head : CheckedKanHead host family cap guards walls}
    (schedule : CheckedKanSchedule head nextCap nextWalls) (chosen : SelectedAlternative head)
    (selected : selectAlternative generators profile.tests head (profile.candidates scope family guards) = some chosen) :
    profile.selectedMoves (.compose family nextCap guards nextWalls)
      (chosen.replay schedule).checked.target := by
  unfold selectedMoves
  rw [profile.next_as_alternative generators available schedule.updated, selectAlternative_replay schedule, selected]
  rfl

private theorem selected_root_peaks_at_kan (profile : FiniteKanProfile host) {rule : RootRelation}
    (includes : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b : CutSource s ds},
      profile.selectedMoves a b → rule.moves a b)
    (sound : RootSound rule host)
    (sameRoot : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b d : CutSource s ds},
      profile.selectedMoves a b → rule.moves a d → b = d)
    (generators : FiniteGenerators context) (available : profile.generators scope = some generators)
    (head : CheckedKanHead host family cap guards walls) (chosen : SelectedAlternative head)
    (selected : selectAlternative generators profile.tests head (profile.candidates scope family guards) = some chosen)
    {next : CutSource scope decls} (competing : ContextStep rule (.compose family cap guards walls) next) :
    ReductionJoin (ContextStep rule) chosen.checked.target next := by
  cases competing with
  | root other =>
    have own : profile.selectedMoves (.compose family cap guards walls) chosen.checked.target := by
      unfold selectedMoves
      rw [profile.next_as_alternative generators available head, selected]
      rfl
    exact sameRoot own other ▸ ReductionJoin.refl _ _
  | composeCap _ _ _ inside =>
    obtain ⟨schedule⟩ := head.replay_contextual_paths sound (.single inside) (fun _ => .refl _)
    have moved := profile.replay_selected generators available schedule chosen selected
    exact ⟨_, .refl _, .single (.root (includes moved))⟩
  | composeWall _ _ _ row inside others =>
    rename_i after
    have paths (i : Fin arity) : ContextSteps rule (walls i) (after i) := by
      by_cases active : i = row
      · subst i
        exact .single inside
      · rw [others i active]
        exact .refl _
    obtain ⟨schedule⟩ := head.replay_contextual_paths sound (.refl _) paths
    have moved := profile.replay_selected generators available schedule chosen selected
    refine ⟨(chosen.replay schedule).checked.target, ?_, .single (.root (includes moved))⟩
    change ContextSteps rule
      (fullWallTarget (guards chosen.index) chosen.checked.full (walls chosen.index) chosen.choice.wall chosen.choice.upper)
      (fullWallTarget (guards chosen.index) chosen.checked.full (after chosen.index) chosen.choice.wall chosen.choice.upper)
    by_cases active : chosen.index = row
    · exact .single (.ascribeBuilt _ (.cut _ (.ascribeBuilt _ (active.symm ▸ inside))))
    · rw [others chosen.index active]
      exact .refl _

/-- Selected full-wall steps also join competing steps of an enlarged
calculus, provided it has the same reduct at selected Kan roots
and preserves the checked readings of operand steps. -/
theorem selected_rootPeak_with (profile : FiniteKanProfile host) {rule : RootRelation}
    (includes : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b : CutSource s ds},
      profile.selectedMoves a b → rule.moves a b)
    (sound : RootSound rule host)
    (sameRoot : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b d : CutSource s ds},
      profile.selectedMoves a b → rule.moves a d → b = d)
    {first left right : CutSource scope decls}
    (selected : profile.selectedMoves first left) (competing : ContextStep rule first right) :
    ReductionJoin (ContextStep rule) left right := by
  have listed := profile.selectedMoves_listed selected
  cases first <;> first | exact False.elim listed | skip
  obtain ⟨generators, available⟩ := Option.isSome_iff_exists.mp listed.1
  obtain ⟨head, _, _, _, _, _⟩ := listed.2
  simp only [selectedMoves] at selected
  rw [profile.next_as_alternative generators available head] at selected
  obtain ⟨chosen, accepted, rfl⟩ := Option.map_eq_some_iff.mp selected
  exact profile.selected_root_peaks_at_kan includes sound sameRoot generators available head chosen accepted competing

theorem selected_rootPeaks (profile : FiniteKanProfile host) : RootContextPeaks profile.selectedRelation := by
  intro c n s ds first left right selected competing
  exact profile.selected_rootPeak_with (fun move => move) profile.selected_sound
    (fun first next => Option.some.inj (first.symm.trans next)) selected competing

/-- The deterministically selected Kan contractions are confluent
in every written term context, including binders and whole walls.
This is the Kan-only subsystem selected by the given finite profile. -/
theorem selected_confluent (profile : FiniteKanProfile host)
    {source first next : CutSource scope decls}
    (left : ContextSteps profile.selectedRelation source first) (right : ContextSteps profile.selectedRelation source next) :
    ReductionJoin (ContextStep profile.selectedRelation) first next :=
  ContextSteps.confluent_of_rootPeaks profile.selected_rootPeaks
    (ContextStep.stronglyNormalizing profile.selected_decreases) left right

def selectedSelector (profile : FiniteKanProfile host) : RootSelector profile.selectedRelation where
  next term := (profile.next term).attach.map fun found =>
    ⟨found.val.val, by
      change (profile.next term).map Subtype.val = some found.val.val
      exact congrArg (Option.map Subtype.val) found.property⟩
  exhausted term absent target move := by
    have missing := Option.map_eq_none_iff.mp absent
    have original := Option.attach_eq_none_iff.mp missing
    change (profile.next term).map Subtype.val = some target at move
    rw [original] at move
    cases move

def normalizeSelected (profile : FiniteKanProfile host) (term : CutSource scope decls) :
    FinishedReduction profile.selectedRelation term :=
  normalizeWith profile.selectedSelector profile.selected_decreases term

theorem normalizeSelected_reading (profile : FiniteKanProfile host)
    (term : CutSource scope decls) (receiver : Conversions) :
    (compile host term).bind (ParameterSurface.infer receiver) =
      (compile host (profile.normalizeSelected term).normal).bind (ParameterSurface.infer receiver) :=
  normalizeWith_compiler profile.selectedSelector profile.selected_decreases profile.selected_sound term receiver

/-- A selected-normal form is unique and characterizes the source
conversion generated by just these selected contextual Kan steps. -/
theorem normalizeSelected_eq_iff (profile : FiniteKanProfile host) (first next : CutSource scope decls) :
    (profile.normalizeSelected first).normal = (profile.normalizeSelected next).normal ↔
      SourceConversion profile.selectedRelation first next := by
  constructor
  · intro equal
    have left : SourceConversion profile.selectedRelation first (profile.normalizeSelected first).normal :=
      (profile.normalizeSelected first).path.lift id (fun move => .single (.inl move))
    have right : SourceConversion profile.selectedRelation next (profile.normalizeSelected first).normal := by
      rw [equal]
      exact (profile.normalizeSelected next).path.lift id (fun move => .single (.inl move))
    exact left.trans right.reverse
  · have step {before after : CutSource scope decls} (move : ContextStep profile.selectedRelation before after) :
        (profile.normalizeSelected before).normal = (profile.normalizeSelected after).normal :=
      ContextSteps.terminal_unique_of_rootPeaks profile.selected_rootPeaks
        (ContextStep.stronglyNormalizing profile.selected_decreases)
        (profile.normalizeSelected before).path (.more move (profile.normalizeSelected after).path)
        (profile.normalizeSelected before).terminal (profile.normalizeSelected after).terminal
    intro related
    induction related with
    | refl => rfl
    | more edge _ remaining =>
      exact (edge.elim step (fun backward => (step backward).symm)).trans remaining

end FiniteKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
