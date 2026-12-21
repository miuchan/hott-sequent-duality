import CubicalCanonicalUnitalReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CodeExposurePrincipalOrigin (presented)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

private theorem bindChecked {A : Type u} {B : Type v} {before : Option A} {check : A → Option B}
    (accepted : (before.bind check).isSome) : ∃ chosen, before = some chosen ∧ (check chosen).isSome := by
  obtain ⟨_, beforeAt⟩ := Option.isSome_iff_exists.mp accepted
  obtain ⟨chosen, observed, afterAt⟩ := Option.bind_eq_some_iff.mp beforeAt
  exact ⟨chosen, observed, Option.isSome_iff_exists.mpr ⟨_, afterAt⟩⟩

private theorem bindChecked_input {A : Type u} {B : Type v} {before : Option A} {check : A → Option B}
    (accepted : (before.bind check).isSome) : before.isSome := by
  obtain ⟨chosen, observed, _⟩ := bindChecked accepted
  exact Option.isSome_iff_exists.mpr ⟨chosen, observed⟩

private theorem bindChecked_continuation {A : Type u} {B : Type v} {before : Option A} {check : A → Option B}
    (accepted : (before.bind check).isSome) : (check (bindChecked accepted).choose).isSome :=
  (bindChecked accepted).choose_spec.2

def acceptedRootRules (host : Host) (rule : RootRelation) : RootRelation :=
  ⟨fun first next => rule.moves first next ∧ (eliminateUnital host first).isSome⟩

/-- A successful surrounding computation checks the actual premise
changed by the step. For a Kan wall this uses the selected row of
the complete dependent wall table. -/
theorem ContextStep.restrict_to_accepted_root {rule : RootRelation} {first next : CutSource s decls}
    (move : ContextStep rule first next) (checked : (eliminateUnital host first).isSome) :
    ContextStep (acceptedRootRules host rule) first next := by
  induction move with
  | root atRoot => exact .root ⟨atRoot, checked⟩
  | ascribeBuilt type _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    exact .ascribeBuilt type (ih (bindChecked_input (bindChecked_continuation checked)))
  | ascribeBuiltCode code _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    exact .ascribeBuiltCode code (ih (bindChecked_input (bindChecked_continuation checked)))
  | cut change _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map] at checked
    exact .cut change (ih checked)
  | lambda head _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map] at checked
    exact .lambda head (ih checked)
  | applyFn arg _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    exact .applyFn arg (ih (bindChecked_input checked))
  | applyArg fn _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    exact .applyArg fn (ih (bindChecked_input (bindChecked_continuation checked)))
  | pairLeft head tail rhs _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    exact .pairLeft head tail rhs (ih (bindChecked_input checked))
  | pairRight head tail lhs _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    exact .pairRight head tail lhs (ih (bindChecked_input (bindChecked_continuation (bindChecked_continuation checked))))
  | first _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map] at checked
    exact .first (ih (bindChecked_input checked))
  | second _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map] at checked
    exact .second (ih (bindChecked_input checked))
  | pathAbstract _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map] at checked
    exact .pathAbstract (ih checked)
  | pathLower family upper body _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    exact .pathLower family upper body (ih (bindChecked_input (bindChecked_continuation checked)))
  | pathUpper family lower body _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    exact .pathUpper family lower body (ih (bindChecked_input (bindChecked_continuation (bindChecked_continuation checked))))
  | pathBody family lower upper _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    have selected := bindChecked_continuation (bindChecked_continuation (bindChecked_continuation checked))
    exact .pathBody family lower upper (ih (bindChecked_input selected))
  | pathApply position _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map] at checked
    exact .pathApply position (ih (bindChecked_input checked))
  | glueBase formed part _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    exact .glueBase formed part (ih (bindChecked_input checked))
  | gluePart formed base _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    exact .gluePart formed base (ih (bindChecked_input (bindChecked_continuation checked)))
  | unglue _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map] at checked
    exact .unglue (ih (bindChecked_input checked))
  | composeCap family guards walls _ ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    exact .composeCap family guards walls (ih (bindChecked_input (bindChecked_continuation checked)))
  | composeWall family cap guards index _ siblings ih =>
    simp only [eliminateUnital, eliminateWith, Option.isSome_map, Option.bind_eq_bind] at checked
    have selected := bindChecked_input (bindChecked_continuation (bindChecked_continuation checked))
    obtain ⟨_, table⟩ := Option.isSome_iff_exists.mp selected
    exact .composeWall family cap guards index (ih (Option.isSome_iff_exists.mpr ⟨_, allTable_get table index⟩)) siblings

/-- A root proof only needs to replay accepted sources. The checker
cannot reach a rejected moved operand along a successful computation. -/
def AcceptedPresentationRootReplay (host : Host) (rule : RootRelation) : Prop :=
  ∀ {site : Presheaf.{0}} {k : Nat} {scope : Telescope site k} {variables : VariableDeclarations scope}
    {first next : CutSource scope variables} {read : SurfaceReading scope}, rule.moves first next →
      eliminateUnital host first = some read →
      ∃ output, eliminateUnital host next = some output ∧ NativeCutProof.PresentationReadingReplay read output

theorem ContextStep.recheck_normalized_of_accepted_roots {rule : RootRelation} {first next : CutSource s decls}
    (move : ContextStep rule first next) (roots : AcceptedPresentationRootReplay host rule)
    {read : SurfaceReading s} (checked : eliminateUnital host first = some read) :
    ∃ output, eliminateUnital host next = some output ∧ NativeCutProof.PresentationReadingReplay read output := by
  have actual := move.restrict_to_accepted_root (Option.isSome_iff_exists.mpr ⟨_, checked⟩)
  have acceptedRoots : PresentationRootReplay host (acceptedRootRules host rule) := by
    rintro _ _ _ _ _ _ ⟨root, accepted⟩
    obtain ⟨source, sourceAt⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨target, targetAt, replay⟩ := roots root sourceAt
    rw [sourceAt, targetAt]
    exact .some replay
  exact (actual.replay_normalized_presentation acceptedRoots).recheck checked

theorem CanonicalFormationOrigin.principal_of_accepted_context {rule : RootRelation} {first next : CutSource s decls}
    (actual : ContextStep (principalRules host) first next)
    (validated : ContextStep rule first next) (roots : AcceptedPresentationRootReplay host (presentedRootRules rule))
    {read : SurfaceReading s} (checked : eliminateCanonicalExposure host (scriptClass first) = some read) :
    CanonicalFormationOrigin.PrincipalStep host (scriptClass first) (scriptClass next) := by
  obtain ⟨source, sourceAt, firstReplay⟩ := (eliminateCanonicalExposure_prepared_replay host first).recheck checked
  obtain ⟨_, targetAt, moveReplay⟩ := validated.in_presentation.recheck_normalized_of_accepted_roots roots sourceAt
  obtain ⟨output, accepted, lastReplay⟩ := (eliminateCanonicalExposure_prepared_replay host next).symm.recheck targetAt
  exact ⟨⟨first, next, actual, rfl, rfl⟩, read, output, checked, accepted,
    NativeCutProof.canonicalFormation_join_trans firstReplay.2 (NativeCutProof.canonicalFormation_join_trans moveReplay.2 lastReplay.2)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
