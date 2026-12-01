import CubicalExactMixedReadingReplay
import CubicalUnitalWrittenCanonicalCompiler
import CubicalRankedOriginCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin)
open Lexical (SubstitutionContext)
open NativeCutProof (CompletedMixedStep completedMixed ofReading)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

private theorem acceptedReading_unital {term : CutSource s decls} {read : SurfaceReading s}
    (accepted : eliminateUnital host term = some read) : read.inferredMember.unital = read.inferredMember := by
  have observed := eliminateUnital_exact host term
  rw [accepted] at observed
  have fixed := observeUnital_fixed host term
  rw [← observed] at fixed
  exact Option.some.inj fixed

/-- The normalized checker fixes the full unital observation of an
accepted input. A native join of accepted results thus supplies
the literal inferred equality needed by the enclosing rule. -/
theorem ReadingOptionReplay.of_checkedJoin {first next : CutSource s decls} {left right : SurfaceReading s}
    (before : eliminateUnital host first = some left) (after : eliminateUnital host next = some right)
    (joined : ReductionJoin CompletedMixedStep (completedMixed (ofReading left)) (completedMixed (ofReading right))) :
    ReadingOptionReplay (eliminateUnital host first) (eliminateUnital host next) := by
  have observed := NativeCutProof.completedMixedJoin_preserves_unital joined
  rw [NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact,
    acceptedReading_unital before, acceptedReading_unital after] at observed
  rw [before, after]
  exact .some ⟨observed, joined⟩

private theorem normalizedCut_reject (change : SubstitutionContext) (body : CutSource change.source change.sourceDecls)
    (rejected : eliminateUnital host body = none) : eliminateUnital host (.cut change body) = none := by
  change eliminateWith host unitalReading (.cut change body) = none
  simp only [eliminateWith]
  change ((eliminateUnital host body).map _).map unitalReading = none
  rw [rejected]
  rfl

private theorem normalized_unit_root (host : Host) (body : CutSource s decls) :
    ReadingOptionReplay (eliminateUnital host (.cut (identityCutContext decls) body)) (eliminateUnital host body) := by
  cases checked : eliminateUnital host body with
  | none =>
    have atCut := normalizedCut_reject (identityCutContext decls) body checked
    exact atCut.symm ▸ checked.symm ▸ (show ReadingOptionReplay (s := s) none none from .none)
  | some read =>
    obtain ⟨output, accepted, joined⟩ := eliminateUnital_identityCut_mixedJoin checked
    exact checked ▸ ReadingOptionReplay.of_checkedJoin accepted checked joined

/-- A typed identity substitution can be erased before any enclosing
normalized check, even with a different written script for its map. -/
theorem geometricErasure_replays_normalized (host : Host) : NormalizedRootReplay host geometricErasureRoots := by
  intro c n s declarations first next move
  cases (show GeometricErasure first next from move) with
  | @erase c n scope decls written geometry unit body =>
    have same : ScriptEquivalent (.cut (identityCutContext decls) body)
        (.cut (recodeCut (identityCutContext decls) written geometry) body) :=
      .cut (identityCutContext decls) written geometry unit.symm (.refl _)
    have reads : eliminateUnital host (.cut (identityCutContext decls) body) =
        eliminateUnital host (.cut (recodeCut (identityCutContext decls) written geometry) body) :=
      same.eliminateWith_eq host unitalReading
    rw [← reads]
    exact normalized_unit_root host body

/-- Adjacent-cut fusion for the original per-premise compiler keeps
its witness of coherence at the actual intermediate check. -/
inductive RecheckedCutRoot (host : Host) : {base : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope base count} → {variables : VariableDeclarations scope} →
    CutSource scope variables → CutSource scope variables → Prop
  | erase {first next : CutSource scope variables} : GeometricErasure first next → RecheckedCutRoot host first next
  | fuse {first : SubstitutionContext} {targetContext : Presheaf.{0}}
      {target : Telescope targetContext count} {variables : VariableDeclarations target}
      {written : LexicalSubstitution first.m first.target.dimensionCount count target.dimensionCount}
      (geometry : LexicalSubstitution.Geometry first.target target written)
      (body : CutSource first.source first.sourceDecls)
      (coherent : ∀ read, eliminateUnital host body = some read →
        ReductionJoin CompletedMixedStep
          (completedMixed (ofReading (unitalReading (read.pull first.target first.geometry.map))))
          (completedMixed (ofReading (read.pull first.target first.geometry.map)))) :
      RecheckedCutRoot host (.cut (first.next target variables geometry) (.cut first body))
        (.cut (first.thenDo target variables geometry) body)

def recheckedCutRules (host : Host) : RootRelation := ⟨RecheckedCutRoot host⟩

theorem recheckedCut_replays_normalized (host : Host) : NormalizedRootReplay host (recheckedCutRules host) := by
  intro c n s declarations first next move
  cases (show RecheckedCutRoot host first next from move) with
  | erase erased => exact geometricErasure_replays_normalized host erased
  | @fuse _ inner _ target variables written geometry term consistent =>
    cases checked : eliminateUnital host term with
    | none =>
      have left := normalizedCut_reject (inner.next target variables geometry) (.cut inner term)
        (normalizedCut_reject inner term checked)
      have right := normalizedCut_reject (inner.thenDo target variables geometry) term checked
      exact left.symm ▸ right.symm ▸ (show ReadingOptionReplay (s := target) none none from .none)
    | some read =>
      obtain ⟨staged, fused, left, right, joined⟩ :=
        eliminateUnital_fusion_of_middleJoin inner geometry checked (consistent read checked)
      exact ReadingOptionReplay.of_checkedJoin left right joined

theorem ContextStep.recheckedCut_replays_normalized {first next : CutSource s decls}
    (move : ContextStep (recheckedCutRules host) first next) :
    ReadingOptionReplay (eliminateUnital host first) (eliminateUnital host next) :=
  move.replay_normalized (CutSource.recheckedCut_replays_normalized host)

theorem QuotientScriptStep.replay_normalized {rule : RootRelation} {first next : ScriptClass s decls}
    (move : QuotientScriptStep rule first next) (roots : NormalizedRootReplay host rule) :
    ReadingOptionReplay (eliminateUnitalClass host first) (eliminateUnitalClass host next) := by
  obtain ⟨_, _, actual, rfl, rfl⟩ := move
  exact actual.replay_normalized roots

theorem RecheckedCutRoot.decreases {first next : CutSource s decls} (move : RecheckedCutRoot host first next) :
    next.reductionWeight < first.reductionWeight := by
  cases move with
  | erase erased =>
    cases erased with
    | erase geometry unit body =>
      change body.reductionWeight < body.reductionWeight + 1
      omega
  | fuse geometry body consistent =>
    change body.reductionWeight + 1 < body.reductionWeight + 1 + 1
    omega

namespace RankedOriginCompletion

open OriginCompletion (compileState)
open CertifiedPeakCompletion (RankOrder)

/-- The replay theorem is independent of the particular written
rank. A system may use any ranked subrelation of the actual contextual
rules, including steps that keep the syntactic weight unchanged. -/
theorem signedReplay_of_normalizedRoots {Weight : Type u} [RankOrder Weight]
    {rule : RootRelation} (system : WrittenSystem s decls Weight) (roots : NormalizedRootReplay host rule)
    (witnesses : ∀ {first next}, system.moves first next → QuotientScriptStep rule first next) :
    SignedReplay system (eliminateUnitalClass host) := by
  intro first next read signed accepted
  have checked : ReadingOptionReplay (eliminateUnitalClass host first) (eliminateUnitalClass host next) :=
    signed.elim (fun move => QuotientScriptStep.replay_normalized (witnesses move) roots)
      (fun back => (QuotientScriptStep.replay_normalized (witnesses back) roots).symm)
  obtain ⟨after, offered, _, native⟩ := checked.recheck accepted
  exact ⟨after, offered, native⟩

/-- Root certificates suffice for a ranked joint system on actual
script classes. No separate rechecking hypothesis is imposed at
enclosing terms or their dependent boundary tables. -/
def normalizedWrittenSystem (rule : RootRelation) (smaller : RootDecreasing rule) : WrittenSystem s decls Nat where
  moves := QuotientScriptStep rule
  rank := scriptClassWeight
  decreases move := by
    obtain ⟨_, _, actual, rfl, rfl⟩ := move
    exact actual.decreases smaller

theorem normalizedWritten_signedReplay {rule : RootRelation} (roots : NormalizedRootReplay host rule)
    (smaller : RootDecreasing rule) :
    SignedReplay (normalizedWrittenSystem (s := s) (decls := decls) rule smaller) (eliminateUnitalClass host) :=
  signedReplay_of_normalizedRoots (normalizedWrittenSystem rule smaller) roots (fun edge => edge)

theorem normalizedWritten_emissions_join_iff {rule : RootRelation} (roots : NormalizedRootReplay host rule)
    (smaller : RootDecreasing rule) {first next : CutSource s decls} {left right : SurfaceReading s}
    (before : eliminateUnital host first = some left) (after : eliminateUnital host next = some right) :
    ReductionJoin Step
      (complete (normalizedWrittenSystem rule smaller)
        (compileState (check := eliminateUnitalClass host) (origin := scriptClass first) before))
      (complete (normalizedWrittenSystem rule smaller)
        (compileState (check := eliminateUnitalClass host) (origin := scriptClass next) after)) ↔
    ScriptClassConversion rule (scriptClass first) (scriptClass next) :=
  join_iff_written (normalizedWritten_signedReplay roots smaller)

theorem recheckedCut_emissions_join_iff {first next : CutSource s decls} {left right : SurfaceReading s}
    (before : eliminateUnital host first = some left) (after : eliminateUnital host next = some right) :
    ReductionJoin Step
      (complete (normalizedWrittenSystem (recheckedCutRules host) RecheckedCutRoot.decreases)
        (compileState (check := eliminateUnitalClass host) (origin := scriptClass first) before))
      (complete (normalizedWrittenSystem (recheckedCutRules host) RecheckedCutRoot.decreases)
        (compileState (check := eliminateUnitalClass host) (origin := scriptClass next) after)) ↔
    ScriptClassConversion (recheckedCutRules host) (scriptClass first) (scriptClass next) :=
  normalizedWritten_emissions_join_iff (recheckedCut_replays_normalized host) RecheckedCutRoot.decreases before after

end RankedOriginCompletion

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
