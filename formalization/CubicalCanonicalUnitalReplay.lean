import CubicalCanonicalFormationContextReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)
open CodeExposurePrincipalOrigin (presented)
open NativeCutProof (ofReading canonicalFormation_join_of_mixed canonicalFormation_join_trans
  canonicalFormation_normalizedPull_join canonicalFormation_join_unitalReading completedMixed_join_iff_original
  nativeComposite_structural_join_all structuralSpecialization_ofReading stagedStructuralSpecialization SymmetricConversion)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

theorem PresentationOptionReplay.refl (checked : Option (SurfaceReading s)) : PresentationOptionReplay checked checked := by
  cases checked with
  | none => exact .none
  | some read => exact .some (NativeCutProof.CompiledReadingConversion.to_presentation (.refl (ofReading read)))

theorem PresentationOptionReplay.symm {first next : Option (SurfaceReading s)}
    (move : PresentationOptionReplay first next) : PresentationOptionReplay next first := by
  cases move with
  | none => exact .none
  | some witnessed => exact .some ⟨witnessed.1.symm, witnessed.2.symm⟩

theorem PresentationOptionReplay.trans {first middle next : Option (SurfaceReading s)}
    (left : PresentationOptionReplay first middle) (right : PresentationOptionReplay middle next) :
    PresentationOptionReplay first next := by
  cases left with
  | none => cases right; exact .none
  | some left =>
    cases right with
    | some right => exact .some ⟨left.1.trans right.1, canonicalFormation_join_trans left.2 right.2⟩

private theorem bothRejected {first next : Option (SurfaceReading s)} (before : first = none) (after : next = none) :
    PresentationOptionReplay first next := before.symm ▸ after.symm ▸ .none

private theorem eliminateUnital_cut_map (change : Lexical.SubstitutionContext)
    (term : CutSource change.source change.sourceDecls) :
    eliminateUnital host (.cut change term) =
      ((eliminateUnital host term).map (fun read => read.pull change.target change.geometry.map)).map unitalReading := by
  rfl

private theorem eliminateUnital_cut_none (change : Lexical.SubstitutionContext)
    {term : CutSource change.source change.sourceDecls} (rejected : eliminateUnital host term = none) :
    eliminateUnital host (.cut change term) = none :=
  (eliminateUnital_cut_map change term).trans (congrArg (fun result =>
    (result.map (fun read => read.pull change.target change.geometry.map)).map unitalReading) rejected)

private theorem eliminateUnital_cut_some (change : Lexical.SubstitutionContext)
    {term : CutSource change.source change.sourceDecls} {read : SurfaceReading change.source}
    (checked : eliminateUnital host term = some read) :
    eliminateUnital host (.cut change term) = some (unitalReading (read.pull change.target change.geometry.map)) :=
  (eliminateUnital_cut_map change term).trans (congrArg (fun result =>
    (result.map (fun actual => actual.pull change.target change.geometry.map)).map unitalReading) checked)

/-- The compiler's intermediate formation conversion can be erased
along the actual outer substitution. Thus fusion replays for every
choice of the input compiler result, including rejection. -/
theorem eliminateUnital_fusion_presentation (first : Lexical.SubstitutionContext)
    {written : LexicalSubstitution first.m first.target.dimensionCount n s.dimensionCount}
    (geometry : LexicalSubstitution.Geometry first.target s written) (body : CutSource first.source first.sourceDecls) :
    PresentationOptionReplay (eliminateUnital host (.cut (first.next s decls geometry) (.cut first body)))
      (eliminateUnital host (.cut (first.thenDo s decls geometry) body)) := by
  cases accepted : eliminateUnital host body with
  | none =>
    exact bothRejected (eliminateUnital_cut_none (first.next s decls geometry) (eliminateUnital_cut_none first accepted))
      (eliminateUnital_cut_none (first.thenDo s decls geometry) accepted)
  | some read =>
    let fused := read.pull s (first.thenDo s decls geometry).geometry.map
    have before : eliminateUnital host (.cut (first.next s decls geometry) (.cut first body)) =
        some (unitalReading ((unitalReading (read.pull first.target first.geometry.map)).pull s geometry.map)) :=
      eliminateUnital_cut_some (first.next s decls geometry) (eliminateUnital_cut_some first accepted)
    have after : eliminateUnital host (.cut (first.thenDo s decls geometry) body) = some (unitalReading fused) :=
      eliminateUnital_cut_some (first.thenDo s decls geometry) accepted
    have raw := nativeComposite_structural_join_all (ofReading read) first.target s first.geometry.code geometry.code
    unfold stagedStructuralSpecialization at raw
    rw [structuralSpecialization_ofReading, structuralSpecialization_ofReading, structuralSpecialization_ofReading] at raw
    obtain ⟨_, left, right⟩ := raw
    have composite := canonicalFormation_join_of_mixed (completedMixed_join_iff_original.mpr
      ((SymmetricConversion.of_path left).trans (SymmetricConversion.of_path right).reverse))
    have expose := canonicalFormation_normalizedPull_join (s := s) (read.pull first.target first.geometry.map) geometry.code
    exact PresentationOptionReplay.of_checked_join before after
      (canonicalFormation_join_trans expose (canonicalFormation_join_trans composite (canonicalFormation_join_unitalReading fused).symm))

theorem unitalCutRoots_replay_presentation : PresentationRootReplay host unitalCutRoots := by
  intro _ _ _ _ _ _ root
  cases root with
  | @identity _ _ scope variables body =>
    cases accepted : eliminateUnital host body with
    | none =>
      exact bothRejected (eliminateUnital_cut_none (identityCutContext variables) accepted) accepted
    | some read =>
      obtain ⟨_, before, join⟩ := eliminateUnital_identityCut_mixedJoin accepted
      exact PresentationOptionReplay.of_checked_join before accepted (canonicalFormation_join_of_mixed join)
  | @fuse _ first _ _ _ _ geometry body => exact eliminateUnital_fusion_presentation first geometry body

theorem QuotientScriptStep.replay_unital_presentation {first next : ScriptClass s decls}
    (step : QuotientScriptStep unitalCutRoots first next) :
    PresentationOptionReplay (eliminateUnitalClass host first) (eliminateUnitalClass host next) := by
  obtain ⟨_, _, move, rfl, rfl⟩ := step
  exact move.replay_normalized_presentation unitalCutRoots_replay_presentation

theorem unitalScriptPath_replay_presentation {first next : ScriptClass s decls}
    (path : ReductionPath (QuotientScriptStep unitalCutRoots) first next) :
    PresentationOptionReplay (eliminateUnitalClass host first) (eliminateUnitalClass host next) := by
  induction path with
  | refl => exact PresentationOptionReplay.refl _
  | more step _ ih => exact step.replay_unital_presentation.trans ih

/-- Arbitrarily many units and adjacent cuts may be normalized before
checking. This leaves the complete compiler observation and native
presentation conversion invariant. -/
theorem eliminateCanonicalExposure_prepared_replay (host : Host) (written : CutSource s decls) :
    PresentationOptionReplay (eliminateCanonicalExposure host (scriptClass written)) (eliminateUnital host (presented written)) := by
  rw [CodeExposurePrincipalOrigin.compiler_presents, OriginCompletion.canonicalCompiler]
  exact (unitalScriptPath_replay_presentation (host := host) (canonicalUnitalClass_reaches (scriptClass (presented written)))).symm

/-- Administrative cut normalization can change the shapes of both
endpoints. A checked principal root still contributes its actual
contextual step to the common written and native completion. -/
theorem CanonicalFormationOrigin.principal_of_context_replay {first next : CutSource s decls} {rule : RootRelation}
    (actual : ContextStep (principalRules host) first next)
    (validated : ContextStep rule first next) (roots : PresentationRootReplay host (presentedRootRules rule))
    {value : SurfaceReading s} (checked : eliminateCanonicalExposure host (scriptClass first) = some value) :
    CanonicalFormationOrigin.PrincipalStep host (scriptClass first) (scriptClass next) := by
  have before := eliminateCanonicalExposure_prepared_replay host first
  have after := eliminateCanonicalExposure_prepared_replay host next
  have step := validated.in_presentation.replay_normalized_presentation roots
  obtain ⟨output, accepted, join⟩ := (before.trans (step.trans after.symm)).recheck checked
  exact ⟨⟨first, next, actual, rfl, rfl⟩, value, output, checked, accepted, join.2⟩

theorem CanonicalFormationOrigin.principal_of_replayed_root {first next : CutSource s decls}
    (replayed : ContextStep (replayedPrincipalRules host) first next)
    {value : SurfaceReading s} (checked : eliminateCanonicalExposure host (scriptClass first) = some value) :
    CanonicalFormationOrigin.PrincipalStep host (scriptClass first) (scriptClass next) := by
  have actual : ContextStep (principalRules host) first next := replayed.weakenRoots (fun root =>
    (show ReplayedPrincipalRoot host _ _ from root).1)
  exact principal_of_context_replay actual replayed replayedPrincipalRules_have_prepared_replay checked

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
