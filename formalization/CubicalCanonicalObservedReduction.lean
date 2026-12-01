import CubicalNativeCanonicalObservation
import CubicalCheckedContextPrincipalReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CodeExposurePrincipalOrigin (presented)
open NativeCutProof (PresentationReadingReplay ofReading ofReading_inferred_exact)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

/-- Literal equality of complete checked observations supplies a
native witness. The finite conversion comes from the old calculus. -/
theorem NativeCutProof.PresentationReadingReplay.of_inferred_eq {first next : SurfaceReading s}
    (same : first.inferredMember = next.inferredMember) : PresentationReadingReplay first next := by
  refine ⟨same, NativeCutProof.canonicalFormation_join_iff_unital.mpr ?_⟩
  rw [ofReading_inferred_exact, ofReading_inferred_exact, same]

theorem presentationOptionReplay_iff_observations {first next : Option (SurfaceReading s)} :
    PresentationOptionReplay first next ↔ first.map SurfaceReading.inferredMember = next.map SurfaceReading.inferredMember := by
  constructor
  · intro replay
    cases replay with
    | none => rfl
    | some replay => exact congrArg some replay.1
  · cases first with
    | none => cases next <;> simp
    | some first =>
      cases next with
      | none => simp
      | some next => exact fun same => .some (PresentationReadingReplay.of_inferred_eq (Option.some.inj same))

theorem PresentationOptionReplay.of_observeUnital_eq {first next : CutSource s decls}
    (same : observeUnital host first = observeUnital host next) :
    PresentationOptionReplay (eliminateUnital host first) (eliminateUnital host next) := by
  apply presentationOptionReplay_iff_observations.mpr
  rwa [eliminateUnital_exact, eliminateUnital_exact]

theorem ReplayedPrincipalRoot.of_prepared_observation {first next : CutSource s decls}
    (actual : PrincipalRoot host first next)
    (same : observeUnital host (presented first) = observeUnital host (presented next)) :
    ReplayedPrincipalRoot host first next :=
  ⟨actual, PresentationOptionReplay.of_observeUnital_eq same⟩

/-- For accepted roots the observation-level subject-reduction
criterion is equivalent to an exact witness from the actual checker. -/
def AcceptedUnitalObservationReplay (host : Host) (rule : RootRelation) : Prop :=
  ∀ {site : Presheaf.{0}} {k : Nat} {scope : Telescope site k} {variables : VariableDeclarations scope}
    {first next : CutSource scope variables} {observed : InferredMember site}, rule.moves first next →
    observeUnital host first = some observed → observeUnital host next = some observed

theorem acceptedPresentationRootReplay_iff_observation {rule : RootRelation} :
    AcceptedPresentationRootReplay host rule ↔ AcceptedUnitalObservationReplay host rule := by
  constructor
  · intro sound _ _ _ _ first next observed root sourceAt
    rw [← eliminateUnital_exact] at sourceAt
    obtain ⟨source, accepted, same⟩ := Option.map_eq_some_iff.mp sourceAt
    obtain ⟨result, resultAt, replay⟩ := sound root accepted
    rw [← eliminateUnital_exact, resultAt]
    exact congrArg some (replay.1.symm.trans same)
  · intro sound _ _ _ _ first next read root checked
    have sourceAt : observeUnital host first = some read.inferredMember := by
      rw [← eliminateUnital_exact, checked]
      rfl
    have accepted := sound (observed := read.inferredMember) root sourceAt
    rw [← eliminateUnital_exact] at accepted
    obtain ⟨result, resultAt, observed⟩ := Option.map_eq_some_iff.mp accepted
    exact ⟨result, resultAt, PresentationReadingReplay.of_inferred_eq observed.symm⟩

/-- A prepared observation comparison suffices for a sound original
contextual step of the shared completion. It does not replace the
written step by an equality of its native outputs. -/
theorem CanonicalFormationOrigin.principal_of_observation_context {rule : RootRelation} {first next : CutSource s decls}
    (actual : ContextStep (principalRules host) first next) (validated : ContextStep rule first next)
    (sound : AcceptedUnitalObservationReplay host (presentedRootRules rule))
    {read : SurfaceReading s} (checked : eliminateCanonicalExposure host (scriptClass first) = some read) :
    PrincipalStep host (scriptClass first) (scriptClass next) :=
  principal_of_accepted_context actual validated (acceptedPresentationRootReplay_iff_observation.mpr sound) checked

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
