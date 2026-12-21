import CubicalLexicalDirectCrossSpellingEndpointRepair
import CubicalLexicalDirectResidualCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PathPremises)
open Lexical (checkedEndpoints)
open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private theorem checkedEndpoint_reading {type : ScheduledRussellProducts.Small context}
    {oldForm : FormationCompiler.Derivation context type} {new : ExpectedType context}
    (before : SurfaceAt scope oldForm)
    {written : Expr .formation count scope.dimensionCount} {operand : CutSource scope decls}
    (formed : Forms host scope decls written ⟨new, none⟩)
    {result : SurfaceReading scope} (checked : Derives host (.ascribeBuilt written operand) result)
    (same : (SurfaceReading.ofDecorated before.term).inferredMember = result.inferredMember) :
    ∃ (raw : SurfaceReading scope) (selected : SurfaceAt scope oldForm),
      Forms host scope decls written ⟨⟨type, oldForm⟩, none⟩ ∧ Derives host operand raw ∧
      raw.coerce host.lexical.conversions oldForm = some selected ∧ before.member = selected.member := by
  obtain ⟨raw, selected, bodyAt, conversion⟩ := Derives.ascribed_operand formed checked
  have agrees := same.trans (congrArg SurfaceReading.inferredMember
    (sameReading checked (.ascribeBuilt formed bodyAt conversion)))
  have literal := (SurfaceAt.literalReading before).symm.trans (agrees.trans (SurfaceAt.literalReading selected))
  have sameFormation : (⟨type, oldForm⟩ : ExpectedType context) = new := congrArg inferredExpected literal
  cases sameFormation
  exact ⟨raw, selected, formed, bodyAt, conversion, eq_of_heq ((InferredMember.mk.injEq ..).mp literal).2.1⟩

/-- Reconstruct the checked Path redex with a different endpoint
operand and a different checking derivation. Only the selected
section at the exact boundary formation is compared. -/
theorem CheckedEndpointFork.transfer_endpoint
    {beta oldEndpoint : CutSource scope decls} (fork : CheckedEndpointFork host beta oldEndpoint)
    {goal : ExpectedType context} {written : Expr .formation count scope.dimensionCount} {operand : CutSource scope decls}
    (formed : Forms host scope decls written ⟨goal, none⟩)
    {before after : SurfaceReading scope}
    (oldAt : Derives host oldEndpoint before) (newAt : Derives host (.ascribeBuilt written operand) after)
    (same : before.inferredMember = after.inferredMember) :
    Nonempty (CheckedEndpointFork host beta (.ascribeBuilt written operand)) := by
  obtain ⟨oldCode, oldChild, oldShape⟩ := fork.endpointShape
  subst oldEndpoint
  rcases fork with ⟨family, lower, upper, body, position, betaStep, endpoint, shape, _⟩
  cases shape
  cases endpoint with
  | endpoint familyAt lowerAt upperAt bodyAt boundary position side atEnd oldCodeAt =>
    cases side with
    | false =>
      have actual := Derives.ascribeBuilt oldCodeAt lowerAt boundary.lowChecked
      have reads := (congrArg SurfaceReading.inferredMember (sameReading actual oldAt)).trans same
      obtain ⟨raw, selected, codeAt, selectedAt, choice, members⟩ :=
        checkedEndpoint_reading boundary.low formed newAt reads
      let replayed : PathPremises host.lexical _ raw _ _ :=
        ⟨selected, boundary.high, boundary.line, choice, boundary.highChecked, boundary.lineChecked,
          boundary.boundary, boundary.offered, by
            have endpoints : checkedEndpoints _ selected boundary.high = checkedEndpoints _ boundary.low boundary.high := by
              funext side
              cases side
              · exact members.symm
              · rfl
            rw [endpoints]
            exact boundary.fits⟩
      exact ⟨checkedDeclaredPathFork familyAt selectedAt upperAt bodyAt replayed position false atEnd codeAt⟩
    | true =>
      have actual := Derives.ascribeBuilt oldCodeAt upperAt boundary.highChecked
      have reads := (congrArg SurfaceReading.inferredMember (sameReading actual oldAt)).trans same
      obtain ⟨raw, selected, codeAt, selectedAt, choice, members⟩ :=
        checkedEndpoint_reading boundary.high formed newAt reads
      let replayed : PathPremises host.lexical _ _ raw _ :=
        ⟨boundary.low, selected, boundary.line, boundary.lowChecked, choice, boundary.lineChecked,
          boundary.boundary, boundary.offered, by
            have endpoints : checkedEndpoints _ boundary.low selected = checkedEndpoints _ boundary.low boundary.high := by
              funext side
              cases side
              · rfl
              · exact members.symm
            rw [endpoints]
            exact boundary.fits⟩
      exact ⟨checkedDeclaredPathFork familyAt lowerAt selectedAt bodyAt replayed position true atEnd codeAt⟩

namespace EndpointSpelling

variable {goal : ExpectedType context} {beta nextBeta : CutSource scope decls}

private theorem endpoint_has_no_metadata (entry : EndpointSpelling host beta goal) : entry.annotation.metadata = none := by
  have endpointCase {family : Expr .formation count (scope.dimensionCount + 1)}
      {lower upper selected : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
      {position : BoundSides.Dimension scope.dimensionCount}
      (step : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) (.ascribeBuilt entry.written selected)) :
      entry.annotation.metadata = none := by
    cases step with
    | endpoint _ _ _ _ _ _ _ _ formed =>
      have same := Option.some.inj (entry.annotation.accepts.accepts.symm.trans formed.accepts)
      have metadata : entry.annotation.metadata.isNone = true :=
        congrArg (fun reading : Lexical.TypeReading context => reading.canonicalPath.isNone) same
      exact Option.isNone_iff_eq_none.mp metadata
  exact endpointCase entry.endpoint.fork.endpointStep

private theorem endpoint_formation (entry : EndpointSpelling host beta goal) :
    Forms host scope decls entry.written ⟨goal, none⟩ := by
  have original := entry.annotation.accepts
  rw [entry.endpoint_has_no_metadata] at original
  exact original

/-- A checked conversion of beta sources transports any genuine
named endpoint into the other source's actual checked fork. The
original endpoint spelling and raw name stay literal. -/
theorem transfer_of_conversion (profile : PrincipalSelectionProfile host)
    (entry : EndpointSpelling host beta goal) (anchor : EndpointSpelling host nextBeta goal)
    (converted : ScriptClassConversion profile.withOuterEndpointRepairs (scriptClass beta) (scriptClass nextBeta)) :
    ∃ transferred : EndpointSpelling host nextBeta goal,
      transferred.written = entry.written ∧ transferred.endpoint.label = entry.endpoint.label := by
  obtain ⟨origin⟩ := entry.endpoint.fork.exact
  obtain ⟨destination⟩ := anchor.endpoint.fork.exact
  have originBeta := entry.endpoint.scripts.recheck origin.sourceAt
  have destinationBeta := anchor.endpoint.scripts.recheck destination.sourceAt
  have same := converted.observe_eq profile.outerEndpointRepairs_sound
  rw [observeScriptClass_written, observeScriptClass_written, ← observe_exact, ← observe_exact,
    originBeta.accepts, destinationBeta.accepts, Option.map_some, Option.map_some] at same
  have ends := destination.reads.symm.trans ((Option.some.inj same).symm.trans origin.reads)
  obtain ⟨fork⟩ := anchor.endpoint.fork.transfer_endpoint entry.endpoint_formation destination.targetAt origin.targetAt ends
  exact ⟨⟨entry.written, ⟨entry.endpoint.label, anchor.endpoint.fromBeta, fork, anchor.endpoint.scripts⟩,
    entry.annotation⟩, rfl, rfl⟩

/-- Recheck every supplied entry at one actual beta site. Membership
carries the original term and name, so both the checked spelling and
any actual erasure of that spelling can be replayed. -/
theorem transfer_table_of_conversion (profile : PrincipalSelectionProfile host)
    (anchor : EndpointSpelling host nextBeta goal)
    (converted : ScriptClassConversion profile.withOuterEndpointRepairs (scriptClass beta) (scriptClass nextBeta))
    (entries : List (EndpointSpelling host beta goal)) :
    ∃ transferred : List (EndpointSpelling host nextBeta goal),
      ∀ entry ∈ entries, ∃ replay ∈ transferred,
        replay.term = entry.term ∧ replay.endpoint.label = entry.endpoint.label := by
  induction entries with
  | nil => exact ⟨[], fun _ absent => (List.not_mem_nil absent).elim⟩
  | cons head tail induction =>
    obtain ⟨headReplay, spelling, label⟩ := head.transfer_of_conversion profile anchor converted
    obtain ⟨tailReplay, covers⟩ := induction
    refine ⟨headReplay :: tailReplay, ?_⟩
    intro entry listed
    rcases List.mem_cons.mp listed with rfl | later
    · refine ⟨headReplay, List.mem_cons_self, ?_, label⟩
      change CutSource.ascribeBuilt headReplay.written (.name headReplay.endpoint.label) =
        CutSource.ascribeBuilt entry.written (.name entry.endpoint.label)
      exact (congrArg (fun code => CutSource.ascribeBuilt code (.name headReplay.endpoint.label)) spelling).trans
        (congrArg (fun name => CutSource.ascribeBuilt entry.written (.name name)) label)
    · obtain ⟨replay, found, term, name⟩ := covers entry later
      exact ⟨replay, List.mem_cons_of_mem _ found, term, name⟩

/-- Once the actual contextual reducer changes the name under the
annotation, the new spelling is a genuine endpoint of the original
beta source. The reduction keeps the written annotation unchanged. -/
theorem replay_under_name_reduction (profile : PrincipalSelectionProfile host)
    (entry : EndpointSpelling host beta goal) {label : Nat}
    (reduced : ContextSteps profile.withOuterEndpointRepairs (.name (decls := decls) entry.endpoint.label) (.name label)) :
    ∃ replay : EndpointSpelling host beta goal, replay.written = entry.written ∧ replay.endpoint.label = label ∧
      ContextSteps profile.withCanonicalEndpointMerges entry.term replay.term := by
  have inside : ContextSteps profile.withOuterEndpointRepairs entry.term (.ascribeBuilt entry.written (.name label)) :=
    reduced.lift (CutSource.ascribeBuilt entry.written) (fun step => .single (ContextStep.ascribeBuilt entry.written step))
  obtain ⟨checked⟩ := entry.endpoint.fork.exact
  obtain ⟨_, newAt, same⟩ :=
    (inside.toEquality profile.outerEndpointRepairs_sound).transport checked.targetAt
  obtain ⟨fork⟩ := entry.endpoint.fork.transfer_endpoint entry.endpoint_formation checked.targetAt newAt same
  refine ⟨⟨entry.written, ⟨label, entry.endpoint.fromBeta, fork, entry.endpoint.scripts⟩, entry.annotation⟩,
    rfl, rfl, ?_⟩
  exact inside.lift id (fun step => .single (step.weakenRoots (nextRule := profile.withCanonicalEndpointMerges) Or.inl))

theorem replay_after_name_alias (profile : PrincipalSelectionProfile host)
    (entry : EndpointSpelling host beta goal) {label : Nat}
    (alias : CheckedNameAliasRoot host (.name (decls := decls) entry.endpoint.label) (.name label)) :
    ∃ replay : EndpointSpelling host beta goal, replay.written = entry.written ∧ replay.endpoint.label = label ∧
      ContextSteps profile.withCanonicalEndpointMerges entry.term replay.term :=
  entry.replay_under_name_reduction profile (.single (.root (.inl (.inl (.inr alias)))))

end EndpointSpelling

theorem PrincipalSelectionProfile.canonicalEndpointMerges_sound (profile : PrincipalSelectionProfile host) :
    RootSound profile.withCanonicalEndpointMerges host := by
  intro _ _ _ _ _ _ move
  rcases move with original | merged
  · exact profile.outerEndpointRepairs_sound original
  · exact (profile.expandCanonicalEndpointMerge merged).toEquality profile.outerEndpointRepairs_sound

namespace EndpointSpellingChoice

variable {goal : ExpectedType context} {firstBeta secondBeta : CutSource scope decls}

/-- Two finite endpoint tables attached to converted beta sources
admit a common finite selection at one source. Every originally listed
endpoint reaches the same literal reduct, including each bare branch
that was already obtained by a checked identity erasure. -/
theorem select_joins_converted_tables (profile : PrincipalSelectionProfile host)
    (firstSeed : EndpointSpelling host firstBeta goal) (firstOthers : List (EndpointSpelling host firstBeta goal))
    (secondSeed : EndpointSpelling host secondBeta goal) (secondOthers : List (EndpointSpelling host secondBeta goal))
    (converted : ScriptClassConversion profile.withOuterEndpointRepairs (scriptClass secondBeta) (scriptClass firstBeta))
    (test : FormationGoalTest host decls goal) :
    ∃ others : List (EndpointSpelling host firstBeta goal),
      let target := selectTerm profile firstSeed others test
      (∀ entry ∈ firstSeed :: firstOthers,
        ContextSteps profile.withCanonicalEndpointMerges entry.term target ∧
        (IdentityAscriptionRoot host entry.term (.name entry.endpoint.label) →
          ContextSteps profile.withCanonicalEndpointMerges (.name entry.endpoint.label) target)) ∧
      (∀ entry ∈ secondSeed :: secondOthers,
        ContextSteps profile.withCanonicalEndpointMerges entry.term target ∧
        (IdentityAscriptionRoot host entry.term (.name entry.endpoint.label) →
          ContextSteps profile.withCanonicalEndpointMerges (.name entry.endpoint.label) target)) := by
  obtain ⟨replays, covers⟩ := firstSeed.transfer_table_of_conversion profile converted (secondSeed :: secondOthers)
  refine ⟨firstOthers ++ replays, ?_, ?_⟩
  · intro entry present
    have listed : entry ∈ firstSeed :: (firstOthers ++ replays) := by
      rw [← List.cons_append]
      exact List.mem_append_left _ present
    exact ⟨select_directed profile firstSeed _ test listed,
      select_after_original_erasure profile firstSeed _ test listed⟩
  · intro entry present
    obtain ⟨replay, inTable, term, label⟩ := covers entry present
    have listed : replay ∈ firstSeed :: (firstOthers ++ replays) := List.mem_cons_of_mem _
      (List.mem_append_right _ inTable)
    have path := select_directed profile firstSeed _ test listed
    have erased := select_after_original_erasure profile firstSeed _ test listed
    rw [term] at path
    rw [term, label] at erased
    exact ⟨path, erased⟩

/-- Both original beta residuals have directed paths to the joint
endpoint, with a checked target at the first beta's exact reading. -/
theorem join_converted_beta_sources (profile : PrincipalSelectionProfile host)
    (first : EndpointSpelling host firstBeta goal) (second : EndpointSpelling host secondBeta goal)
    (converted : ScriptClassConversion profile.withOuterEndpointRepairs (scriptClass secondBeta) (scriptClass firstBeta))
    (test : FormationGoalTest host decls goal) {reading : SurfaceReading scope}
    (checked : Derives host firstBeta reading) :
    ∃ target : CutSource scope decls, ∃ result : SurfaceReading scope,
      Derives host target result ∧ reading.inferredMember = result.inferredMember ∧
      ContextSteps profile.withCanonicalEndpointMerges firstBeta target ∧
      ContextSteps profile.withCanonicalEndpointMerges secondBeta target := by
  obtain ⟨others, left, right⟩ := select_joins_converted_tables profile first [] second [] converted test
  have leftPath : ContextSteps profile.withCanonicalEndpointMerges firstBeta (selectTerm profile first others test) :=
    .more (.root (.inl (.inr first.endpoint.original_repair))) (left first List.mem_cons_self).1
  have rightPath : ContextSteps profile.withCanonicalEndpointMerges secondBeta (selectTerm profile first others test) :=
    .more (.root (.inl (.inr second.endpoint.original_repair))) (right second List.mem_cons_self).1
  obtain ⟨result, targetAt, same⟩ := (leftPath.toEquality profile.canonicalEndpointMerges_sound).transport checked
  exact ⟨_, result, targetAt, same, leftPath, rightPath⟩

end EndpointSpellingChoice

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
