import CubicalLexicalDirectKanResidualMerges
import CubicalLexicalDirectCanonicalGuardedKanPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (fullWallTarget upperWallCut)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)

local notation "Selected" => profile.selectedWithResidualMerges least

theorem selectedWithResidualMerges_sound : RootSound Selected host := by
  intro _ _ _ _ source target root
  have equality := (profile.selectedWithResidualMerges_conversion_iff least source target).mp (.single (.inl (.root root)))
  exact equality.toEquality (fun step => step.elim profile.sound (canonicalTypeAlias_sound host))

theorem selected_name_has_no_root {label : Nat} {target : CutSource scope decls} :
    ¬ (Selected).moves (.name label) target := by
  intro move
  rcases move with (head | alias) | merge
  · exact (profile.selected_canonical least head).elim
  · cases alias
  · obtain ⟨_, _, _, _, _, fromFirst, _⟩ := merge.fork.shared
    obtain ⟨_, _, _, _, _, _, impossible⟩ := fromFirst
    cases impossible

/-- A sound ambient relation may keep other rules, as long as it
retains the selected rules and leaves primitive names terminal. -/
structure SelectedReplayRules (rules : RootRelation) : Prop where
  includes : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site}
    {first next : CutSource site variables}, (Selected).moves first next → rules.moves first next
  sound : RootSound rules host
  namesTerminal : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} {label}
    {target : CutSource site variables}, ¬ rules.moves (.name label) target

theorem selectedReplayRules : profile.SelectedReplayRules least Selected :=
  ⟨id, profile.selectedWithResidualMerges_sound least, profile.selected_name_has_no_root least⟩

private theorem name_path {rules : RootRelation} (extension : profile.SelectedReplayRules least rules)
    {label : Nat} {target : CutSource scope decls} (path : ContextSteps rules (.name label) target) :
    (.name label : CutSource scope decls) = target := by
  apply ReductionPath.eq_of_normal _ path
  intro _ move
  cases move with
  | root root => exact extension.namesTerminal root

def selectedWithIdentityAscriptions : RootRelation :=
  ⟨fun source target => (Selected).moves source target ∨ (identityAscriptionRules host).moves source target⟩

theorem selectedIdentityReplayRules : profile.SelectedReplayRules least (profile.selectedWithIdentityAscriptions least) := by
  refine ⟨Or.inl, fun move => move.elim (profile.selectedWithResidualMerges_sound least) (identityAscriptionRules_sound host), ?_⟩
  intro _ _ _ _ _ _ move
  rcases move with original | erase
  · exact profile.selected_name_has_no_root least original
  · rcases erase with eraseType | eraseCode
    · cases eraseType
    · cases eraseCode

theorem selectedWithIdentityAscriptions_rank {first next : CutSource scope decls}
    (step : ContextStep (profile.selectedWithIdentityAscriptions least) first next) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (fullWallResidualRank next) (fullWallResidualRank first) := by
  rcases ContextStep.splitRootUnion (left := Selected) (right := identityAscriptionRules host) step with kept | erase
  · exact profile.residualMerges_rank least (kept.weakenRoots (profile.selected_in_full least))
  · exact Prod.Lex.left _ _ (erase.decreases (identityAscriptionRules_decreases host))

theorem selectedWithIdentityAscriptions_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (profile.selectedWithIdentityAscriptions least) first next) :=
  Subrelation.wf (fun step => profile.selectedWithIdentityAscriptions_rank least step)
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)

theorem selectedWithIdentityAscriptions_conversion_iff (first next : CutSource scope decls) :
    SourceConversion (profile.selectedWithIdentityAscriptions least) first next ↔
      SourceConversion ⟨fun source target => profile.guardedWithAliases.moves source target ∨
        (identityAscriptionRules host).moves source target⟩ first next := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ source target root
    rcases root with selected | erase
    · have prior := (profile.selectedWithResidualMerges_conversion_iff least source target).mp (.single (.inl (.root selected)))
      exact prior.map id (fun step => step.weakenRoots Or.inl)
    · exact .single (.inl (.root (.inr erase)))
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ source target root
    rcases root with guarded | erase
    · have prior := (profile.selectedWithResidualMerges_conversion_iff least source target).mpr (.single (.inl (.root guarded)))
      exact prior.map id (fun step => step.weakenRoots Or.inl)
    · exact .single (.inl (.root (.inr erase)))

section Recheck

variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
variable {cap nextCap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls nextWalls : ∀ i, WallSource (decls := decls) guards i}
variable {head : CheckedKanHead host family cap guards walls}

private def reverseSchedule (schedule : CheckedKanSchedule head nextCap nextWalls) :
    CheckedKanSchedule schedule.updated cap walls :=
  ⟨head, schedule.ambient.symm, schedule.capReading.symm, fun i => (schedule.wallReading i).symm, schedule.wholeReading.symm⟩

private theorem target_fixed (schedule : CheckedKanSchedule head nextCap nextWalls)
    {index : Fin arity} {codes : KanAnnotations scope} (cert : KanRootCertificate head index codes)
    (least : AscriptionGoalTests host) (same : nextWalls index = walls index) :
    ((cert.replayInSchedule schedule).canonicalize least).target = (cert.canonicalize least).target := by
  have unchanged := cert.canonicalCodes_replayInSchedule schedule least
  exact (congrArg (fun pair : KanAnnotations scope =>
    fullWallTarget (guards index) cert.full (nextWalls index) pair.wall pair.upper) unchanged).trans
      (congrArg (fun term => fullWallTarget (guards index) cert.full term
        (cert.canonicalCodes least).wall (cert.canonicalCodes least).upper) same)

private theorem named_wall_fixed
    {rules : RootRelation} (extension : profile.SelectedReplayRules least rules)
    (named : profile.onlyNamedWallTargets least (.compose family cap guards walls) = true)
    (wallPaths : ∀ row, ContextSteps rules (walls row) (nextWalls row))
    {index : Fin arity} {codes : KanAnnotations scope} (cert : KanRootCertificate head index codes)
    (available : (profile.decideWall (guards index)).isSome = true)
    (listed : codes ∈ profile.candidates scope family guards index) : nextWalls index = walls index := by
  obtain ⟨label, literal⟩ := profile.named_of_all least named cert available listed
  have startsAtName : ContextSteps rules (.name label) (nextWalls index) := literal ▸ wallPaths index
  exact (profile.name_path least extension startsAtName).symm.trans literal.symm

/-- Replaying the full checker in both directions preserves the exact
canonical target set of a named source. Admitted primitive walls are
terminal, including in the relation with whole-residual merges. -/
theorem named_canonicalTargets_recheck {rules : RootRelation} (extension : profile.SelectedReplayRules least rules)
    (schedule : CheckedKanSchedule head nextCap nextWalls)
    (named : profile.onlyNamedWallTargets least (.compose family cap guards walls) = true)
    (wallPaths : ∀ row, ContextSteps rules (walls row) (nextWalls row)) (target : CutSource scope decls) :
    profile.canonicalMoves least (.compose family cap guards walls) target ↔
      profile.canonicalMoves least (.compose family nextCap guards nextWalls) target := by
  constructor
  · rintro ⟨found, index, codes, available, listed, cert, rfl⟩
    have sameHead := Option.some.inj ((checkKanHead_complete found).symm.trans (checkKanHead_complete head))
    subst found
    have fixed := profile.named_wall_fixed least extension named wallPaths cert available listed
    exact ⟨schedule.updated, index, codes, available, listed, cert.replayInSchedule schedule,
      (target_fixed schedule cert least fixed).symm⟩
  · rintro ⟨found, index, codes, available, listed, cert, rfl⟩
    have sameHead := Option.some.inj ((checkKanHead_complete found).symm.trans schedule.checks)
    subst found
    let back := reverseSchedule schedule
    let original := cert.replayInSchedule back
    have fixed := profile.named_wall_fixed least extension named wallPaths original available listed
    exact ⟨head, index, codes, available, listed, original, (target_fixed back cert least fixed.symm).symm⟩

private theorem replayed_residual_reaches_selection {target : CutSource scope decls}
    (candidate : profile.canonicalMoves least (.compose family cap guards walls) target) :
    ∃ chosen, profile.selectedWallMoves least (.compose family cap guards walls) chosen ∧
      ContextSteps Selected target chosen := by
  by_cases named : profile.onlyNamedWallTargets least (.compose family cap guards walls) = true
  · obtain ⟨picked, found⟩ := Option.isSome_iff_exists.mp (profile.leastWallTarget_present least candidate)
    have reaches := profile.leastWallTarget_reached least found candidate (profile.named_of_all least named)
    refine ⟨picked.val, ?_, reaches.lift id (fun step => .single (step.weakenRoots Or.inr))⟩
    simp only [selectedWallMoves, named, ite_true, found, Option.map_some]
  · exact ⟨target, by simpa only [selectedWallMoves, ite_eq_right named] using candidate, .refl _⟩

/-- If a source becomes named only after operand reduction, replay
its original row and then use the certified residual path to the new
minimum. A source already named keeps its literal selected result. -/
theorem selectedWall_replays_to_root {rules : RootRelation} (extension : profile.SelectedReplayRules least rules)
    {target : CutSource scope decls}
    (selected : profile.selectedWallMoves least (.compose family cap guards walls) target)
    (capPath : ContextSteps rules cap nextCap)
    (wallPaths : ∀ row, ContextSteps rules (walls row) (nextWalls row)) :
    ∃ chosen, profile.selectedWallMoves least (.compose family nextCap guards nextWalls) chosen ∧
      ContextSteps rules target chosen := by
  obtain ⟨head, index, codes, available, listed, cert, rfl⟩ := profile.selected_canonical least selected
  obtain ⟨schedule⟩ := head.replay_contextual_paths extension.sound capPath wallPaths
  by_cases named : profile.onlyNamedWallTargets least (.compose family cap guards walls) = true
  · have unchanged := profile.named_canonicalTargets_recheck least extension schedule named wallPaths
    have again := profile.selected_named_of_same_targets least unchanged named selected
    exact ⟨_, again, .refl _⟩
  · let residual := cert.replayInSchedule schedule
    have resulting : profile.canonicalMoves least (.compose family nextCap guards nextWalls)
        (residual.canonicalize least).target := ⟨schedule.updated, index, codes, available, listed, residual, rfl⟩
    obtain ⟨chosen, again, merge⟩ := profile.replayed_residual_reaches_selection least resulting
    exact ⟨chosen, again, (cert.canonical_reduct_path schedule least (wallPaths index)).trans
      (merge.lift id (fun step => .single (step.weakenRoots extension.includes)))⟩

theorem selectedWall_replays_operand_schedule {rules : RootRelation} (extension : profile.SelectedReplayRules least rules)
    {target : CutSource scope decls}
    (selected : profile.selectedWallMoves least (.compose family cap guards walls) target)
    (capPath : ContextSteps rules cap nextCap)
    (wallPaths : ∀ row, ContextSteps rules (walls row) (nextWalls row)) :
    ReductionJoin (ContextStep rules) target (.compose family nextCap guards nextWalls) := by
  obtain ⟨chosen, root, reaches⟩ := profile.selectedWall_replays_to_root least extension selected capPath wallPaths
  exact ⟨chosen, reaches, .single (.root (extension.includes (.inl (.inl root))))⟩

/-- Two arbitrary selected canonical residuals join if one actual
operand schedule reaches a checked source whose admitted walls are names. -/
theorem selectedWall_join_of_named_schedule {rules : RootRelation} (extension : profile.SelectedReplayRules least rules)
    {first next : CutSource scope decls}
    (left : profile.selectedWallMoves least (.compose family cap guards walls) first)
    (right : profile.selectedWallMoves least (.compose family cap guards walls) next)
    (capPath : ContextSteps rules cap nextCap)
    (wallPaths : ∀ row, ContextSteps rules (walls row) (nextWalls row))
    (named : profile.onlyNamedWallTargets least (.compose family nextCap guards nextWalls) = true) :
    ReductionJoin (ContextStep rules) first next := by
  obtain ⟨firstChosen, firstRoot, firstPath⟩ := profile.selectedWall_replays_to_root least extension left capPath wallPaths
  obtain ⟨nextChosen, nextRoot, nextPath⟩ := profile.selectedWall_replays_to_root least extension right capPath wallPaths
  cases profile.selected_namedWall_unique least named firstRoot nextRoot
  exact ⟨firstChosen, firstPath, nextPath⟩

end Recheck

/-- All proper overlaps of selected Kan roots join in the ambient
relation. A same-position overlap is returned with its root witness. -/
theorem selectedWall_properPeak_with {rules : RootRelation} (extension : profile.SelectedReplayRules least rules)
    {source first next : CutSource scope decls} (root : profile.selectedWallMoves least source first)
    (other : ContextStep rules source next) :
    ReductionJoin (ContextStep rules) first next ∨ rules.moves source next := by
  have canonical := profile.selected_canonical least root
  cases source <;> try exact canonical.elim
  case compose family guards cap walls =>
    cases other with
    | root competing => exact .inr competing
    | composeCap _ _ _ step =>
      exact .inl (profile.selectedWall_replays_operand_schedule least extension root (.single step) (fun _ => .refl _))
    | @composeWall _ _ _ _ _ _ _ _ _ after index inside unchanged =>
      have paths (row : Fin _) : ContextSteps rules (walls row) (after row) := by
        by_cases same : row = index
        · subst row
          exact .single inside
        · rw [unchanged row same]
          exact .refl _
      exact .inl (profile.selectedWall_replays_operand_schedule least extension root (.refl _) paths)

theorem selectedWall_properPeak {source first next : CutSource scope decls}
    (root : profile.selectedWallMoves least source first) (other : ContextStep Selected source next) :
    ReductionJoin (ContextStep Selected) first next ∨ profile.selectedWallMoves least source next := by
  rcases profile.selectedWall_properPeak_with least (profile.selectedReplayRules least) root other with joined | competing
  · exact .inl joined
  · have canonical := profile.selected_canonical least root
    cases source <;> try exact canonical.elim
    case compose =>
      rcases competing with (row | alias) | merge
      · exact .inr row
      · cases alias
      · obtain ⟨_, _, _, _, _, prior, _⟩ := merge.fork.shared
        obtain ⟨_, _, _, _, _, _, impossible⟩ := prior
        cases impossible

/-- At an all-named source, even two competing selected roots have
the same literal target. -/
theorem selectedNamedWall_rootPeak {source first next : CutSource scope decls}
    (named : profile.onlyNamedWallTargets least source = true)
    (root : profile.selectedWallMoves least source first) (other : ContextStep Selected source next) :
    ReductionJoin (ContextStep Selected) first next := by
  rcases profile.selectedWall_properPeak least root other with joined | competing
  · exact joined
  · cases profile.selected_namedWall_unique least named root competing
    exact ReductionJoin.refl _ _

/-- The remaining obligations are competing unselected wall
alternatives at a single head and overlaps rooted at residual merges. -/
structure SelectedRemainingPeaks : Prop where
  differentWalls : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site}
    {source first next : CutSource site variables},
    profile.onlyNamedWallTargets least source = false → profile.selectedWallMoves least source first →
      profile.selectedWallMoves least source next → ReductionJoin (ContextStep Selected) first next
  residual : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site}
    {source first next : CutSource site variables},
    FullWallResidualMerge (profile.canonicalRoot least) source first → ContextStep Selected source next →
      ReductionJoin (ContextStep Selected) first next

theorem selectedRootPeaks_iff : RootContextPeaks Selected ↔ profile.SelectedRemainingPeaks least := by
  constructor
  · intro peaks
    exact ⟨fun _ first next => peaks (.inl (.inl first)) (.root (.inl (.inl next))),
      fun first next => peaks (.inr first) next⟩
  · intro remaining _ _ _ _ source first next own other
    rcases own with (kan | alias) | merge
    · rcases profile.selectedWall_properPeak least kan other with joined | competing
      · exact joined
      · cases flag : profile.onlyNamedWallTargets least source with
        | false => exact remaining.differentWalls flag kan competing
        | true =>
          cases profile.selected_namedWall_unique least flag kan competing
          exact ReductionJoin.refl _ _
    · cases alias with
      | rename formed minimum checked query smaller =>
        let edge := CanonicalTypeAliasRoot.rename formed minimum checked query smaller
        cases other with
        | root alternative =>
          rcases alternative with (impossible | nextAlias) | nextMerge
          · exact (profile.selected_canonical least impossible).elim
          · cases edge.targets_equal nextAlias
            exact ReductionJoin.refl _ _
          · obtain ⟨common, newPath, oldPath⟩ := remaining.residual nextMerge (.root (.inl (.inr edge)))
            exact ⟨common, oldPath, newPath⟩
        | ascribeBuilt _ body =>
          exact edge.join_body (profile.selectedWithResidualMerges_sound least) (fun move => .inl (.inr move)) (.single body)
    · exact remaining.residual merge other

/-- Contextual confluence is equivalent to the remaining root
obligations, using the verified strong normalization of the joint rule. -/
theorem selectedConfluent_iff :
    (∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site}
      {source first next : CutSource site variables},
      ContextSteps Selected source first → ContextSteps Selected source next →
        ReductionJoin (ContextStep Selected) first next) ↔ profile.SelectedRemainingPeaks least := by
  constructor
  · intro all
    exact (profile.selectedRootPeaks_iff least).mp (fun root other => all (.single (.root root)) (.single other))
  · intro remaining _ _ _ _ _ _ _ first next
    exact ContextSteps.confluent_of_rootPeaks ((profile.selectedRootPeaks_iff least).mpr remaining)
      (profile.selectedWithResidualMerges_stronglyNormalizing least) first next

end GuardedKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
