import CubicalOriginPreservingCompletion
import CubicalNativeWrittenAnnotationReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RankedOriginCompletion

open CertifiedPeakCompletion (RankOrder Signed)
open NativeCutProof (CompletedMixedProof CompletedMixedStep NativeWithIntroductionRetag
  completedMixed completedMixed_confluent mixedCompletionRank ofReading)
open OriginCompletion (Compiler Fits State compileState NativeWeight NativeConversionClass nativeConversionSetoid)
open SimpleFunctions (ReductionPath ReductionJoin)

universe u

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
  {Weight : Type u} [RankOrder Weight]

/-- A ranked written presentation uses the actual recoding classes
of source scripts. The directed relation may be nonconfluent. -/
structure WrittenSystem (s : Telescope c n) (decls : VariableDeclarations s)
    (Weight : Type u) [RankOrder Weight] where
  moves : ScriptClass s decls → ScriptClass s decls → Prop
  rank : ScriptClass s decls → Weight
  decreases : ∀ {first next}, moves first next → RankOrder.lt (rank next) (rank first)

variable {system : WrittenSystem s decls Weight} {check : Compiler s decls}

abbrev NativeJoin (first next : CompletedMixedProof s) : Prop :=
  ReductionJoin CompletedMixedStep first next

private theorem nativeJoin_trans {first middle next : CompletedMixedProof s}
    (left : NativeJoin first middle) (right : NativeJoin middle next) : NativeJoin first next := by
  obtain ⟨a, firstLeg, middleLeft⟩ := left
  obtain ⟨b, middleRight, nextLeg⟩ := right
  obtain ⟨common, fromA, fromB⟩ := completedMixed_confluent middleLeft middleRight
  exact ⟨common, firstLeg.trans fromA, nextLeg.trans fromB⟩

abbrev emitted (read : SurfaceReading s) : CompletedMixedProof s := completedMixed (ofReading read)

/-- Signed written replay must find the actual compiler output at
the far endpoint and an actual native conversion. It applies from
an accepted endpoint in either orientation, including reverse
conversion through a host's checked rules. -/
def SignedReplay (system : WrittenSystem s decls Weight) (check : Compiler s decls) : Prop :=
  ∀ {first next read}, Signed system.moves first next → check first = some read →
    ∃ found, check next = some found ∧ NativeJoin (emitted read) (emitted found)

theorem signedReplay_of_invariant
    (stable : ∀ {first next}, system.moves first next → check first = check next) :
    SignedReplay system check := by
  intro first next read move accepted
  have same : check first = check next := move.elim stable (fun reverse => (stable reverse).symm)
  exact ⟨read,same.symm.trans accepted,ReductionJoin.refl _ _⟩

private theorem fits_after_signed (replay : SignedReplay system check)
    {first next : ScriptClass s decls} {proof : CompletedMixedProof s}
    (move : Signed system.moves first next) (support : Fits check first proof) :
    Fits check next proof := by
  obtain ⟨read,accepted,joined⟩ := support
  obtain ⟨found,settled,replayed⟩ := replay move accepted
  exact ⟨found,settled,nativeJoin_trans replayed.symm joined⟩

private theorem fits_after_native {origin : ScriptClass s decls} {first next : CompletedMixedProof s}
    (support : Fits check origin first) (move : CompletedMixedStep first next) :
    Fits check origin next := by
  obtain ⟨read,accepted,joined⟩ := support
  exact ⟨read,accepted,nativeJoin_trans joined ⟨next,.single move,.refl _⟩⟩

/-- The existing supported origin states retain the exact two
proof-level projections. Written moves require a native join. -/
inductive BaseStep (system : WrittenSystem s decls Weight) (check : Compiler s decls) :
    State check → State check → Prop where
  | written {first next} (step : system.moves first.written next.written)
      (native : NativeJoin first.native next.native) : BaseStep system check first next
  | native {first next} (same : first.written = next.written)
      (step : CompletedMixedStep first.native next.native) : BaseStep system check first next

private def mixedLevelRank (proof : CompletedMixedProof s) : NativeWeight :=
  CertifiedPeakCompletion.levelRank mixedCompletionRank NativeWithIntroductionRetag proof

def rank (system : WrittenSystem s decls Weight) (state : State check) : Weight × NativeWeight :=
  (system.rank state.written, mixedLevelRank state.native)

section Rankings

variable [DecidableEq Weight]

theorem BaseStep.decreases {first next : State check} (move : BaseStep system check first next) :
    RankOrder.lt (rank system next) (rank system first) := by
  cases move with
  | written step _ => exact .left _ _ (system.decreases step)
  | native same step =>
    apply Prod.lex_def.mpr
    refine .inr ⟨congrArg system.rank same.symm,?_⟩
    obtain ⟨before, after, fromEq, toEq, _, smaller⟩ := step
    change RankOrder.lt (mixedLevelRank next.native) (mixedLevelRank first.native)
    rw [← toEq, ← fromEq]
    exact smaller

abbrev Completed (system : WrittenSystem s decls Weight) (check : Compiler s decls) :=
  CertifiedPeakCompletion.Level (rank (check := check) system) (BaseStep system check)

def complete (system : WrittenSystem s decls Weight) (state : State check) : Completed system check :=
  CertifiedPeakCompletion.atLevel (rank system) (BaseStep system check) state

abbrev Step (first next : Completed system check) : Prop :=
  CertifiedPeakCompletion.Step (rank (check := check) system) (BaseStep system check) first next

theorem complete_step {first next : State check} (move : BaseStep system check first next) :
    Step (complete system first) (complete system next) :=
  ⟨first,next,rfl,rfl,.basis (.inl move) (RankOrder.leOfLt move.decreases),move.decreases⟩

theorem stronglyNormalizing : WellFounded (fun next first : Completed system check => Step first next) :=
  CertifiedPeakCompletion.stronglyNormalizing (rank system) (BaseStep system check)

theorem confluent {source first next : Completed system check}
    (left : ReductionPath Step source first) (right : ReductionPath Step source next) :
    ReductionJoin Step first next :=
  CertifiedPeakCompletion.confluent (rank system) (BaseStep system check) left right

end Rankings

abbrev WrittenConversion (system : WrittenSystem s decls Weight)
    (first next : ScriptClass s decls) : Prop :=
  ReductionPath (Signed system.moves) first next

private theorem reverseSigned {Point : Type u} {moves : Point → Point → Prop}
    {first next : Point} (path : ReductionPath (Signed moves) first next) :
    ReductionPath (Signed moves) next first := by
  induction path with
  | refl point => exact .refl point
  | more edge _ tail => exact tail.trans (.single (edge.elim Or.inr Or.inl))

private theorem BaseStep.projects_written {first next : State check} (move : BaseStep system check first next) :
    WrittenConversion system first.written next.written := by
  cases move with
  | written actual _ => exact .single (.inl actual)
  | native same _ => exact same ▸ .refl _

private theorem BaseStep.projects_native {first next : State check} (move : BaseStep system check first next) :
    NativeJoin first.native next.native := by
  cases move with
  | written _ joined => exact joined
  | native _ actual => exact ⟨_,.single actual,.refl _⟩

private theorem conversion_projects_written {first next : State check}
    (path : ReductionPath (Signed (BaseStep system check)) first next) :
    WrittenConversion system first.written next.written :=
  path.lift State.written (fun edge => edge.elim BaseStep.projects_written
    (fun reverse => reverseSigned reverse.projects_written))

private theorem conversion_projects_native {first next : State check}
    (path : ReductionPath (Signed (BaseStep system check)) first next) :
    NativeJoin first.native next.native := by
  induction path with
  | refl state => exact ReductionJoin.refl _ state.native
  | more step _ rest =>
    exact nativeJoin_trans (step.elim BaseStep.projects_native (fun reverse => reverse.projects_native.symm)) rest

theorem join_reflects [DecidableEq Weight] {first next : State check}
    (joined : ReductionJoin Step (complete system first) (complete system next)) :
    WrittenConversion system first.written next.written ∧ NativeJoin first.native next.native := by
  have path := (CertifiedPeakCompletion.join_iff_conversion (rank system)
    (BaseStep system check) first next).mp joined
  exact ⟨conversion_projects_written path,conversion_projects_native path⟩

/-- An original signed written path lifts at a fixed native proof.
No directed join on the raw written presentation is required. -/
theorem lift_writtenConversion (replay : SignedReplay system check) {input : State check}
    {origin : ScriptClass s decls} (path : WrittenConversion system input.written origin) :
    ∃ endState : State check, endState.written = origin ∧ endState.native = input.native ∧
      ReductionPath (Signed (BaseStep system check)) input endState := by
  have lift {first next : ScriptClass s decls} (path : WrittenConversion system first next) :
      ∀ input : State check, input.written = first →
        ∃ endState : State check, endState.written = next ∧ endState.native = input.native ∧
          ReductionPath (Signed (BaseStep system check)) input endState := by
    induction path with
    | refl term => exact fun state same => ⟨state,same,rfl,.refl _⟩
    | @more initial middle final edge _ rest =>
      intro state atStart
      have exactEdge : Signed system.moves state.written middle := atStart.symm ▸ edge
      let next : State check := ⟨middle,state.native,fits_after_signed replay exactEdge state.fits⟩
      have linked : Signed (BaseStep system check) state next :=
        exactEdge.imp (fun forward => .written forward (ReductionJoin.refl _ _))
          (fun back => .written back (ReductionJoin.refl _ _))
      obtain ⟨finish, atEnd, keptNative, trail⟩ := rest next rfl
      exact ⟨finish,atEnd,keptNative,.more linked trail⟩
  exact lift path input rfl

theorem lift_nativePath {input : State check} {native : CompletedMixedProof s}
    (path : ReductionPath CompletedMixedStep input.native native) :
    ∃ endState : State check, endState.written = input.written ∧ endState.native = native ∧
      ReductionPath (BaseStep system check) input endState := by
  have lift {first next : CompletedMixedProof s} (path : ReductionPath CompletedMixedStep first next) :
      ∀ input : State check, input.native = first →
        ∃ endState : State check, endState.written = input.written ∧ endState.native = next ∧
          ReductionPath (BaseStep system check) input endState := by
    induction path with
    | refl term => exact fun state same => ⟨state,rfl,same,.refl _⟩
    | @more initial middle final edge _ rest =>
      intro state atStart
      have exactEdge : CompletedMixedStep state.native middle := atStart.symm ▸ edge
      let next : State check := ⟨state.written,middle,fits_after_native state.fits exactEdge⟩
      have linked : BaseStep system check state next := .native rfl exactEdge
      obtain ⟨finish,keptWritten,atEnd,trail⟩ := rest next rfl
      exact ⟨finish,keptWritten,atEnd,.more linked trail⟩
  exact lift path input rfl

private theorem same_state {first next : State check}
    (written : first.written = next.written) (native : first.native = next.native) : first = next := by
  cases first
  cases next
  cases written
  cases native
  rfl

private theorem same_written_nativeJoin {first next : State check} (written : first.written = next.written) :
    NativeJoin first.native next.native := by
  obtain ⟨read,old,one⟩ := first.fits
  obtain ⟨found,final,two⟩ := next.fits
  have same := Option.some.inj (old.symm.trans ((congrArg check written).trans final))
  exact nativeJoin_trans one.symm (same.symm ▸ two)

private theorem same_written_joins {first next : State check} (written : first.written = next.written) :
    ReductionJoin (BaseStep system check) first next := by
  obtain ⟨native,fromFirst,fromNext⟩ := same_written_nativeJoin written
  obtain ⟨left,originLeft,nativeLeft,pathLeft⟩ := lift_nativePath (system := system) fromFirst
  obtain ⟨right,originRight,nativeRight,pathRight⟩ := lift_nativePath (system := system) fromNext
  have same := same_state (originLeft.trans (written.trans originRight.symm)) (nativeLeft.trans nativeRight.symm)
  exact ⟨left,pathLeft,same.symm ▸ pathRight⟩

/-- The joint completion reflects exactly the written conversion
on accepted, supported states. The native projection is preserved
as well and is witnessed by the certified replay, not by readback
equality. -/
theorem join_iff_written [DecidableEq Weight] (replay : SignedReplay system check) {first next : State check} :
    ReductionJoin Step (complete system first) (complete system next) ↔
      WrittenConversion system first.written next.written := by
  constructor
  · exact fun joined => (join_reflects joined).1
  · intro path
    obtain ⟨endState, written, _, front⟩ := lift_writtenConversion replay path
    obtain ⟨common,fromEnd,fromNext⟩ := same_written_joins (system := system) written
    have lift {a b : State check} (path : ReductionPath (BaseStep system check) a b) :
        ReductionPath (Signed (BaseStep system check)) a b :=
      path.lift id (fun move => .single (.inl move))
    exact (CertifiedPeakCompletion.join_iff_conversion (rank system) (BaseStep system check) first next).mpr
      (front.trans ((lift fromEnd).trans (reverseSigned (lift fromNext))))

section Projections

variable [DecidableEq Weight]

def writtenConversionSetoid (system : WrittenSystem s decls Weight) : Setoid (ScriptClass s decls) where
  r := WrittenConversion system
  iseqv := ⟨ReductionPath.refl,reverseSigned,ReductionPath.trans⟩

abbrev WrittenConversionClass (system : WrittenSystem s decls Weight) :=
  Quotient (writtenConversionSetoid system)

def writtenClass (system : WrittenSystem s decls Weight) (state : State check) : WrittenConversionClass system :=
  Quotient.mk _ state.written

def completedWritten (system : WrittenSystem s decls Weight) : Completed system check → WrittenConversionClass system :=
  Quotient.lift (writtenClass system) (fun _ _ same =>
    Quotient.sound (s := writtenConversionSetoid system) (conversion_projects_written same.2.replay))

def completedNative (system : WrittenSystem s decls Weight) : Completed system check → NativeConversionClass s :=
  Quotient.lift (fun state => Quotient.mk (nativeConversionSetoid s) state.native) (fun _ _ same =>
    Quotient.sound (s := nativeConversionSetoid s) (conversion_projects_native same.2.replay))

/-- Both comparisons descend through the extra rank-preserving
certificates and hold along all completed directed paths. -/
theorem path_projects {first next : Completed system check} (path : ReductionPath Step first next) :
    completedWritten system first = completedWritten system next ∧
      completedNative system first = completedNative system next := by
  induction path with
  | refl => exact ⟨rfl,rfl⟩
  | more move _ rest =>
    obtain ⟨before,after,rfl,rfl,certificate,_⟩ := move
    exact ⟨(Quotient.sound (s := writtenConversionSetoid system)
        (conversion_projects_written certificate.replay)).trans rest.1,
      (Quotient.sound (s := nativeConversionSetoid s)
        (conversion_projects_native certificate.replay)).trans rest.2⟩

theorem completed_join_iff_written (replay : SignedReplay system check) {first next : Completed system check} :
    ReductionJoin Step first next ↔ completedWritten system first = completedWritten system next := by
  constructor
  · rintro ⟨common,left,right⟩
    exact ((path_projects left).1).trans ((path_projects right).1).symm
  · obtain ⟨left,rfl⟩ := Quotient.exists_rep first
    obtain ⟨right,rfl⟩ := Quotient.exists_rep next
    intro same
    exact (join_iff_written replay).mpr (Quotient.exact (s := writtenConversionSetoid system) same)

private theorem terminal_projects_written (replay : SignedReplay system check) {state : State check}
    (terminal : ∀ after, ¬ Step (complete system state) after) :
    ∀ after, ¬ system.moves state.written after := by
  intro origin move
  let child : State check := ⟨origin,state.native,fits_after_signed replay (.inl move) state.fits⟩
  exact terminal (complete system child) (complete_step (.written move (ReductionJoin.refl _ _)))

private theorem terminal_projects_native {state : State check}
    (terminal : ∀ after, ¬ Step (complete system state) after) :
    ∀ after, ¬ CompletedMixedStep state.native after := by
  intro proof move
  let child : State check := ⟨state.written,proof,fits_after_native state.fits move⟩
  exact terminal (complete system child) (complete_step (.native rfl move))

/-- Any terminal joint class has a terminal written representative
and a literal cut-free native proof in its retained conversion class. -/
theorem reaches_terminal (replay : SignedReplay system check) (source : Completed system check) :
    ∃ (normal : State check) (read : SurfaceReading s),
      ReductionPath Step source (complete system normal) ∧
      (∀ after, ¬ Step (complete system normal) after) ∧
      (∀ after, ¬ system.moves normal.written after) ∧ normal.native = emitted read := by
  obtain ⟨last,path,terminal⟩ := CertifiedPeakCompletion.reaches_normal (rank system) (BaseStep system check) source
  obtain ⟨state,rfl⟩ := Quotient.exists_rep last
  have noNative := terminal_projects_native terminal
  obtain ⟨proof,actual⟩ := Quotient.exists_rep state.native
  have representative : completedMixed proof = state.native := actual
  have noReduct : ∀ after, ¬ CompletedMixedStep (completedMixed proof) after := by
    rw [representative]
    exact noNative
  have quotes := NativeCutProof.completedMixedTerminal_quoted proof noReduct
  exact ⟨state,proof.normalReading,path,terminal,terminal_projects_written replay terminal,
    representative.symm.trans (congrArg completedMixed quotes.symm)⟩

/-- Native emission from a supported terminal class retains the
original complete unital judgement at every receiving registry. -/
theorem compile_reaches_cutFree (replay : SignedReplay system check)
    {origin : ScriptClass s decls} {read : SurfaceReading s} (accepted : check origin = some read) :
    ∃ (normal : State check) (output : ParameterSurface s),
      ReductionPath Step (complete system (compileState accepted)) (complete system normal) ∧
      (∀ after, ¬ Step (complete system normal) after) ∧
      (∀ after, ¬ system.moves normal.written after) ∧ output.CutFreeSyntax ∧
      ∀ receiver : Conversions, output.infer receiver = some read.inferredMember.unital := by
  let start := compileState accepted
  obtain ⟨normal,terminalRead,path,terminal,noWritten,proof⟩ := reaches_terminal replay (complete system start)
  have kept := (path_projects path).2
  have moved : NativeJoin start.native normal.native := Quotient.exact (s := nativeConversionSetoid s) kept
  change NativeJoin (emitted read) normal.native at moved
  rw [proof] at moved
  have exactReading := NativeCutProof.completedMixedJoin_preserves_unital moved
  rw [NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact] at exactReading
  refine ⟨normal,.decorated (unitalReading terminalRead).term,path,terminal,noWritten,True.intro,fun _ => ?_⟩
  change some (unitalReading terminalRead).inferredMember = some read.inferredMember.unital
  rw [unitalReading_inferred, exactReading]

end Projections

section Legacy

open NativeCutProof (ContextualComputation NativeWithCutFusion NativeWithCutSpecialization
  CompiledReadingConversion writtenReplayNativeRoots)

private theorem legacyNative_moves {first next : NativeCutProof s}
    (move : ContextualComputation writtenReplayNativeRoots first next) :
    NativeWithCutSpecialization first next := by
  have included : NativeWithCutFusion first next :=
    NativeCutProof.contextualComputation_iff_compatible.mpr
      ((NativeCutProof.contextualComputation_iff_compatible.mp move).weakenRoots
        (roots := NativeJudgement.innermostCutRoots.union writtenReplayNativeRoots)
        (larger := NativeJudgement.innermostCutRoots.union NativeCutProof.nativeFusionRoots)
        (fun edge => edge.imp id Or.inl))
  exact .inl (.inl (.inl (.inl (.inl (.inl included)))))

/-- The established exact legacy compiler path is a path in the
same mixed native completion used by the ranked joint system. -/
theorem legacyCompiled_mixedJoin {first next : SurfaceReading s}
    (moves : CompiledReadingConversion first next) :
    NativeJoin (emitted first) (emitted next) :=
  NativeCutProof.completedMixed_join_iff_original.mpr
    (moves.lift id (fun edge => .single (edge.imp legacyNative_moves legacyNative_moves)))

theorem signedReplay_of_legacyConversion (host : Host)
    (replay : ∀ {first next read}, Signed system.moves first next →
      readScriptClass host first = some read →
      ∃ found, readScriptClass host next = some found ∧ CompiledReadingConversion read found) :
    SignedReplay system (readScriptClass host) := by
  intro first next read step checked
  obtain ⟨found,accepted,moved⟩ := replay step checked
  exact ⟨found,accepted,legacyCompiled_mixedJoin moved⟩

private theorem legacy_in_checked (host : Host) {first next : CutSource s decls}
    (move : (nativeAdministrativeReplayRoots host).moves first next) :
    (checkedScriptComputations host).moves first next := by
  rcases move with (((principal | unit) | alias) | endpoint | ⟨written, read, before, after⟩)
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl principal))))))
  · exact .inl (.inl (.inl (.inr unit)))
  · exact .inl (.inr alias)
  · exact .inl (.inl (.inl (.inl (.inl (.inr endpoint)))))
  · exact .inr ⟨written, ⟨⟨read,read,before,after,rfl⟩⟩⟩

private def widenPeak {host : Host} {base larger : RootRelation}
    (includes : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {first next : CutSource s decls}, base.moves first next → larger.moves first next)
    {beta endpoint : CutSource s decls} {changed : CutSource s.dimension decls.dimensionExtension}
    (peak : CheckedBetaCutPeak base host beta endpoint changed) :
    CheckedBetaCutPeak larger host beta endpoint changed :=
  ⟨peak.fork,peak.oriented,includes peak.change,peak.checked,peak.lost⟩

/-- Reusing a shortcut in a larger root family retains the actual
shared checked fork and all its exact comparison data. -/
theorem endpointCutShortcut_weakenRoots {host : Host} {base larger : RootRelation}
    (includes : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {first next : CutSource s decls}, base.moves first next → larger.moves first next)
    {first next : CutSource s decls} (move : (endpointCutShortcutRules base host).moves first next) :
    (endpointCutShortcutRules larger host).moves first next := by
  obtain ⟨original,cut,same⟩ := move
  cases cut with
  | toEndpoint peak oriented => exact ⟨_,.toEndpoint (widenPeak includes peak) oriented,same⟩
  | toCut peak oriented => exact ⟨_,.toCut (widenPeak includes peak) oriented,same⟩

abbrev LegacyRules (host : Host) :=
  withReplayableCutShortcuts (nativeAdministrativeReplayRoots host) host

theorem legacy_includes_in_checkedCutRepair (host : Host) {first next : CutSource s decls}
    (move : (LegacyRules host).moves first next) : (checkedScriptWithCutRepair host).moves first next :=
  move.imp (legacy_in_checked host) (endpointCutShortcut_weakenRoots (legacy_in_checked host))

/-- Rank the actual legacy principal, identity-ascription, alias,
endpoint repair, checked literal annotation and witnessed shortcut
rules, together with every contextual position. -/
def legacySystem (host : Host) : WrittenSystem s decls ComputationRank where
  moves := QuotientScriptStep (LegacyRules host)
  rank := quotientComputationRank
  decreases move := checkedScriptWithCutRepair_rank_decreases
    (move.weakenRoots (legacy_includes_in_checkedCutRepair host))

theorem legacy_signedReplay (host : Host) : SignedReplay (legacySystem (s := s) (decls := decls) host) (readScriptClass host) := by
  apply signedReplay_of_legacyConversion
  intro first next read edge accepted
  have conversion : ScriptClassConversion (LegacyRules host) first next := .single edge
  exact cutShortcutScriptConversion_replaysNative (nativeAdministrativeReplayRoots_replayNatively host)
    (nativeAdministrativeReplayRoots_includeEndpoints host) conversion accepted

/-- The supported legacy completion reflects the entire certified
legacy source conversion on actual accepted emissions, including
reverse contextual steps and endpoint shortcuts. -/
theorem legacy_emissions_join_iff_written {host : Host} {first next : CutSource s decls}
    {before after : SurfaceReading s} (left : Derives host first before) (right : Derives host next after) :
    ReductionJoin Step
      (complete (legacySystem host) (compileState (check := readScriptClass host) (origin := scriptClass first) left.accepts))
      (complete (legacySystem host) (compileState (check := readScriptClass host) (origin := scriptClass next) right.accepts)) ↔
    ScriptClassConversion (LegacyRules host) (scriptClass first) (scriptClass next) :=
  join_iff_written (legacy_signedReplay host)

end Legacy

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RankedOriginCompletion
