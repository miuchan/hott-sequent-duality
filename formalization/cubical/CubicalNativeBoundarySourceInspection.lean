import CubicalNativeIntegratedPartialNormalization
import CubicalNativeSourceFormationRegistration

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Integrated.Partial.BoundarySourceInspection

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open RecursiveSystemTerms (pack)
open GeneratedFormation (Payload)
open GeneratedFormation.SourceRegistration (Compare compare)
open NativeJudgement.StepSearch (Inspection)
open DependentPaths (endpointSite)

set_option maxHeartbeats 1600000

/-- Inspect the head of the original logical tree. Structural
    specialization preserves this head, even after pulling its type. -/
def specializationHead {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement true s a) : Bool :=
  match proof.tree with
  | .node .apply _ | .node .first _ | .node .second _
  | .node .pathApply _ | .node .unglue _ | .node .kan _ => true
  | _ => false

private theorem principal_head {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s}
    (edge : boundaryPrincipalPackedRoots.moves first next) :
    specializationHead first.proof = true := by
  rcases edge with (((computed | ordinary) | declared) | boundary)
  · cases computed <;> rfl
  · cases ordinary <;> rfl
  · cases declared <;> rfl
  · rcases boundary with glue | kan
    · cases glue <;> rfl
    · cases kan <;> rfl

private theorem specialized_head {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s}
    (edge : PrincipalSpecializationReplay boundaryPrincipalPackedRoots first next) :
    specializationHead first.proof = true := by
  cases edge with
  | afterCut outer principal =>
    unfold specializationHead
    rw [structuralSpecialization_tree]
    exact principal_head principal

/-- The outermost pulled map is the literal typed primitive payload. -/
def pullPayload : {c : Presheaf.{0}} → {A : Small c} → Derivation c A → Option Payload
  | _, _, .pull _ change => some (.pull change)
  | _, _, _ => none

private theorem allowCuts_formation {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement false s a) : proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

private theorem branch_payload {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    (fork : DeclaredEndpointFork s) (fromBeta : Bool) :
    pullPayload (fork.branch fromBeta).proof.formation = some (.pull (endpointSite c fork.side)) := by
  cases fromBeta
  · change pullPayload (fork.boundary fork.side).allowCuts.formation = _
    rw [allowCuts_formation, fork.exactEndpoint]
    rfl
  · change pullPayload (fork.body.eliminateAlong s (endpointSite c fork.side)).allowCuts.formation = _
    rw [allowCuts_formation, NativeJudgement.eliminateAlong_formation]
    rfl

private theorem packedOrigin {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s}
    (edge : (PrincipalSpecializationReplay boundaryPrincipalPackedRoots first next ∨ EndpointTreeReplay first next) ∨
      (EndpointConversionReplay first next ∨ EndpointSkeletonReplay first next)) :
    specializationHead first.proof = true ∨ ∃ side, pullPayload first.proof.formation = some (.pull (endpointSite c side)) := by
  rcases edge with (specialize | tree) | (conversion | skeleton)
  · exact Or.inl (specialized_head specialize)
  · cases tree with
    | witnessed fork fromBeta _ => exact Or.inr ⟨fork.side, branch_payload fork fromBeta⟩
  · cases conversion with
    | witnessed fork fromBeta _ _ => exact Or.inr ⟨fork.side, branch_payload fork fromBeta⟩
  · cases skeleton with
    | witnessed fork fromBeta _ _ => exact Or.inr ⟨fork.side, branch_payload fork fromBeta⟩

/-- Every original boundary repair has an actual specialization head
    or is a branch of an exact declared endpoint fork. In the latter
    case its outer pull records that very signed endpoint map. -/
theorem origin {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {before after : NativeJudgement true s a} (edge : boundaryRepairs.moves before after) :
    specializationHead before = true ∨ ∃ side, pullPayload before.formation = some (.pull (endpointSite c side)) :=
  packedOrigin (first := pack before) (next := pack after) edge

theorem absent_of_origin {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true s a)
    (notSpecialized : specializationHead before = false)
    (notEndpoint : ∀ side, pullPayload before.formation ≠ some (.pull (endpointSite c side))) :
    ∀ after, ¬ boundaryRepairs.moves before after := by
  intro after rule
  rcases origin rule with special | ⟨side, pulled⟩
  · rw [notSpecialized] at special
    contradiction
  · exact notEndpoint side pulled


private theorem leastTreeSize (tree : NativeJudgement.RuleTree) :
    sizeOf (NativeJudgement.RuleTree.node .leaf []) ≤ sizeOf tree := by
  cases tree with
  | node rule children =>
    cases rule <;> cases children <;> simp [NativeJudgement.RuleTree.node.sizeOf_spec] <;> omega

/-- At a minimal logical leaf with no retained conversions, the only
    possible boundary step is the witnessed skeleton tie-break.
    Structural specialization and tree replay require a smaller
    logical tree, while conversion replay requires a smaller count. -/
theorem minimal_onlySkeleton {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {before after : NativeJudgement true s a}
    (tree : before.tree = .node .leaf []) (clean : before.conversionCount = 0)
    (edge : boundaryRepairs.moves before after) : EndpointSkeletonReplay (pack before) (pack after) := by
  change (PrincipalSpecializationReplay boundaryPrincipalPackedRoots (pack before) (pack after) ∨
    EndpointTreeReplay (pack before) (pack after)) ∨
      (EndpointConversionReplay (pack before) (pack after) ∨ EndpointSkeletonReplay (pack before) (pack after)) at edge
  have minimum : ¬ sizeOf after.tree < sizeOf before.tree :=
    tree.symm ▸ Nat.not_lt_of_ge (leastTreeSize after.tree)
  rcases edge with (specialized | smaller) | (conversion | skeleton)
  · exact (minimum (specialized.decreases_tree boundaryPrincipalPackedRoots_shrinksTree)).elim
  · exact (minimum smaller.treeSize_lt).elim
  · have count : after.conversionCount < before.conversionCount := conversion.invariants.2.2
    rw [clean] at count
    exact (Nat.not_lt_zero _ count).elim
  · exact skeleton

section Foreign

open Russell.UATransport (intervalProduct intervalEndpoint)
open BoundSides (CubeSub)

/-- A pull whose literal outer context differs from the dimension
    context cannot occur on either branch of a declared endpoint fork. -/
theorem other_context_excludes_endpoints {c old : Presheaf.{0}} (change : Map c old)
    (separate : old ≠ intervalProduct c) (side : Bool) :
    Payload.pull change ≠ .pull (endpointSite c side) :=
  fun equal => separate (Payload.pull.inj equal).1

private theorem endpoint_times_differ :
    intervalEndpoint (e := 0) false ≠ intervalEndpoint (e := 0) true := by
  intro equal
  let read : (representable 1).At 0 → Bool :=
    Quot.lift (fun sub : CubeSub 1 0 => (sub 0).erase.eval (fun _ => false))
      (fun _ _ same => same 0 (fun _ => false))
  exact Bool.noConfusion (congrArg read equal)

/-- A target context with just one possible vertex cannot be the
    endpoint dimension context over any given original vertex. -/
theorem thin_target_excludes_dimension {c old : Presheaf.{0}} (vertex : c.At 0)
    (thin : Subsingleton (old.At 0)) : old ≠ intervalProduct c := by
  intro same
  subst old
  have ends := @Subsingleton.elim _ thin ((endpointSite c false).apply vertex) ((endpointSite c true).apply vertex)
  exact endpoint_times_differ (congrArg Prod.snd ends)

/-- The actual boundary query on such a pulled supplied proof is
    decided outright, without a primitive equality comparison. -/
def checkThinSupplied {c old : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {A : Small old} (form : Derivation old A) (change : Map c old) (value : Section (A.reindex change))
    (vertex : c.At 0) (thin : Subsingleton (old.At 0)) :
    Inspection boundaryRepairs.moves (.supplied (scope := s) (.pull form change) value) :=
  .absent (absent_of_origin _ rfl fun side same => other_context_excludes_endpoints change
    (thin_target_excludes_dimension vertex thin) side (Option.some.inj same))

end Foreign

section Check

variable (probe : Compare)

private def different (first next : Payload) : Option (PLift (first ≠ next)) :=
  match compare probe first next with
  | some (.isFalse negative) => some ⟨negative⟩
  | _ => none

/-- Only two exact primitive comparisons are needed to refute
    the presence of the original signed endpoint map. -/
def checkEndpoints (c : Presheaf.{0}) (seen : Payload) :
    Option (PLift (∀ side, seen ≠ .pull (endpointSite c side))) := do
  let zero ← different probe seen (.pull (endpointSite c false))
  let one ← different probe seen (.pull (endpointSite c true))
  return ⟨fun side => match side with | false => zero.down | true => one.down⟩

theorem checkEndpoints_available (c : Presheaf.{0}) (seen : Payload)
    (zero : ∃ no, compare probe seen (.pull (endpointSite c false)) = some (.isFalse no))
    (one : ∃ no, compare probe seen (.pull (endpointSite c true)) = some (.isFalse no)) :
    (checkEndpoints probe c seen).isSome = true := by
  obtain ⟨_, atZero⟩ := zero
  obtain ⟨_, atOne⟩ := one
  simp only [checkEndpoints, different, atZero, atOne, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]

/-- A sound negative reader for the actual boundary repair family.
    It remains unanswered if a structural specialization head is
    present or a signed comparison cannot be decided negatively. -/
def check : CheckAt boundaryRepairs boundaryHead :=
  fun {c} _ _ _ _ before _ =>
    if unrelated : specializationHead before = false then
      match observed : pullPayload before.formation with
      | none => some (.absent (absent_of_origin before unrelated (fun side named => by
          rw [observed] at named
          cases named)))
      | some seen =>
        (checkEndpoints probe c seen).map fun no =>
          .absent (absent_of_origin before unrelated (fun side equal => no.down side
            (Option.some.inj (observed.symm.trans equal))))
    else none

theorem check_available {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true s a) (eligible : boundaryHead before = true)
    (unrelated : specializationHead before = false) {seen : Payload}
    (observed : pullPayload before.formation = some seen)
    (negative : (checkEndpoints probe c seen).isSome = true) :
    (check probe before eligible).isSome = true := by
  unfold check
  rw [dite_eq_left unrelated]
  split
  · rfl
  · rename_i found read
    cases Option.some.inj (observed.symm.trans read)
    rw [Option.isSome_map]
    exact negative

/-- Two negative readbacks already settle a pulled supplied leaf,
    even in an ordinary-variable scope. -/
theorem supplied_pull_available {c old : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {A : Small old} (form : Derivation old A) (change : Map c old) (value : Section (A.reindex change))
    (negativeZero : ∃ no, compare probe (.pull change) (.pull (endpointSite c false)) = some (.isFalse no))
    (negativeOne : ∃ no, compare probe (.pull change) (.pull (endpointSite c true)) = some (.isFalse no)) :
    (check probe (.supplied (scope := s) (.pull form change) value) rfl).isSome = true :=
  check_available probe _ rfl rfl rfl (checkEndpoints_available probe c (.pull change) negativeZero negativeOne)

/-- Preserve every answered prior boundary query and try the
    endpoint provenance test only at an unanswered original site. -/
def withCheck (checks : LocalChecks) : LocalChecks :=
  {checks with boundary := fun proof eligible =>
    (checks.boundary proof eligible).orElse fun _ => check probe proof eligible }

theorem withCheck_retains {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (checks : LocalChecks) (before : NativeJudgement true s a) (eligible : boundaryHead before = true)
    {result : Inspection boundaryRepairs.moves before} (found : checks.boundary before eligible = some result) :
    (withCheck probe checks).boundary before eligible = some result := by
  simp only [withCheck, found, Option.orElse_some]

theorem withCheck_fallback {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (checks : LocalChecks) (before : NativeJudgement true s a) (eligible : boundaryHead before = true)
    (missing : checks.boundary before eligible = none) :
    (withCheck probe checks).boundary before eligible = check probe before eligible := by
  simp only [withCheck, missing, Option.orElse_none]

end Check

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Integrated.Partial.BoundarySourceInspection
