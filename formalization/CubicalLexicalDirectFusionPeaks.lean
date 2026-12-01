import CubicalLexicalDirectPrincipalAnnotationPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host} {rule : RootRelation}

def IncludesCutFusion (rule : RootRelation) (host : Host) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls},
    CutFusionRoot host first next → rule.moves first next

/-- A step at one of the two nested cut frames, rather than inside
the body. The second alternative retains the actual outer cut. -/
def CutFusionFrameRoot (rule : RootRelation) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | _, _, _, _, .cut outer body, target =>
    rule.moves (.cut outer body) target ∨ ∃ next, rule.moves body next ∧ target = .cut outer next
  | _, _, _, _, _, _ => False

section Staged

variable {first : SubstitutionContext}
variable {replacement : LexicalSubstitution first.m first.target.dimensionCount count scope.dimensionCount}
variable {geometry : Geometry first.target scope replacement}
variable {body next : CutSource first.source first.sourceDecls}

theorem ContextStep.stagedCuts_view {current : CutSource scope decls}
    (move : ContextStep rule (stagedCuts scope decls geometry body) current) :
    (∃ after, ContextStep rule body after ∧ current = stagedCuts scope decls geometry after) ∨
      CutFusionFrameRoot rule (stagedCuts scope decls geometry body) current := by
  rcases move.cut_view with outer | ⟨inside, innerMove, rfl⟩
  · exact .inr (.inl outer)
  · rcases innerMove.cut_view with inner | ⟨after, step, rfl⟩
    · exact .inr (.inr ⟨_, inner, rfl⟩)
    · exact .inl ⟨after, step, rfl⟩

/-- Transport both actual fusion queries across any checked body
computation. The reductions retain the identical written type
annotation and composite substitution on their common target. -/
theorem CutFusionPremises.type_body_join_for {goal : ExpectedType context}
    (premises : CutFusionPremises scope geometry host body goal)
    {written : Expr .formation count scope.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host scope decls written ⟨goal, metadata⟩)
    (sound : RootSound rule host) (includes : IncludesCutFusion rule host)
    (path : ContextSteps rule body next) :
    ReductionJoin (ContextStep rule)
      (.ascribeBuilt written (fusedCut scope decls geometry body))
      (.ascribeBuilt written (stagedCuts scope decls geometry next)) := by
  obtain ⟨replayed⟩ := premises.replayBody sound path
  refine ⟨.ascribeBuilt written (fusedCut scope decls geometry next), ?_, .single (.root (includes (.type replayed formed)))⟩
  exact path.lift (fun child => CutSource.ascribeBuilt written (fusedCut scope decls geometry child))
    (fun move => .single (.ascribeBuilt written (.cut _ move)))

/-- The code case retains the full checked code and both its formed
presentation and exact decoded result. -/
theorem CutFusionPremises.code_body_join_for {reading : Reading context}
    (premises : CutFusionPremises scope geometry host body reading.formed.expected)
    {written : Expr .code count scope.dimensionCount} (formed : Forms host scope decls written reading)
    (sound : RootSound rule host) (includes : IncludesCutFusion rule host)
    (path : ContextSteps rule body next) :
    ReductionJoin (ContextStep rule)
      (.ascribeBuiltCode written (fusedCut scope decls geometry body))
      (.ascribeBuiltCode written (stagedCuts scope decls geometry next)) := by
  obtain ⟨replayed⟩ := premises.replayBody sound path
  refine ⟨.ascribeBuiltCode written (fusedCut scope decls geometry next), ?_, .single (.root (includes (.code replayed formed)))⟩
  exact path.lift (fun child => CutSource.ascribeBuiltCode written (fusedCut scope decls geometry child))
    (fun move => .single (.ascribeBuiltCode written (.cut _ move)))

/-- Rebuild the bridge from both original local witnesses. The
identity query is replayed at the exact nested formation independently
of the conversion used by the fused successor. -/
theorem IdentityFusionRoot.body_join_for {goal : ExpectedType context}
    (premises : CutFusionPremises scope geometry host body goal)
    {written : Expr .formation count scope.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host scope decls written ⟨goal, metadata⟩)
    (erase : IdentityAscriptionRoot host (.ascribeBuilt written (stagedCuts scope decls geometry body))
      (stagedCuts scope decls geometry body))
    (sound : RootSound rule host) (includes : IncludesIdentityFusion rule host)
    (path : ContextSteps rule body next) :
    ReductionJoin (ContextStep rule)
      (.ascribeBuilt written (fusedCut scope decls geometry body))
      (stagedCuts scope decls geometry next) := by
  obtain ⟨replayed⟩ := premises.replayBody sound path
  have rebuiltErase : IdentityAscriptionRoot host (.ascribeBuilt written (stagedCuts scope decls geometry next))
      (stagedCuts scope decls geometry next) :=
    erase.replayBody (.cut (first.next scope decls geometry) (.cut first (path.toEquality sound)))
  refine ⟨.ascribeBuilt written (fusedCut scope decls geometry next), ?_,
    .single (.root (includes (.bridge rebuiltErase (.type replayed formed))))⟩
  exact path.lift (fun child => CutSource.ascribeBuilt written (fusedCut scope decls geometry child))
    (fun move => .single (.ascribeBuilt written (.cut _ move)))

end Staged

/-- The outer annotation and either cut frame are the only
possible positions of a competing root outside the payload. -/
def AscribedFusionBoundary (rule : RootRelation) (source target : CutSource scope decls) : Prop :=
  rule.moves source target ∨
    match source with
    | .ascribeBuilt written staged =>
      ∃ next, CutFusionFrameRoot rule staged next ∧ target = .ascribeBuilt written next
    | .ascribeBuiltCode written staged =>
      ∃ next, CutFusionFrameRoot rule staged next ∧ target = .ascribeBuiltCode written next
    | _ => False

theorem CutFusionRoot.inner_join_or_boundary {source left right : CutSource scope decls}
    (fusion : CutFusionRoot host source left) (competing : ContextStep rule source right)
    (sound : RootSound rule host) (includes : IncludesCutFusion rule host) :
    ReductionJoin (ContextStep rule) left right ∨ AscribedFusionBoundary rule source right := by
  cases fusion with
  | type premises formed =>
    cases competing with
    | root move => exact .inr (.inl move)
    | ascribeBuilt _ bodyMove =>
      rcases bodyMove.stagedCuts_view with ⟨after, move, rfl⟩ | boundary
      · exact .inl (premises.type_body_join_for formed sound includes (.single move))
      · exact .inr (.inr ⟨_, boundary, rfl⟩)
  | code premises formed =>
    cases competing with
    | root move => exact .inr (.inl move)
    | ascribeBuiltCode _ bodyMove =>
      rcases bodyMove.stagedCuts_view with ⟨after, move, rfl⟩ | boundary
      · exact .inl (premises.code_body_join_for formed sound includes (.single move))
      · exact .inr (.inr ⟨_, boundary, rfl⟩)

theorem IdentityFusionRoot.inner_join_or_boundary {source left right : CutSource scope decls}
    (bridge : IdentityFusionRoot host source left) (competing : ContextStep rule source right)
    (sound : RootSound rule host) (includes : IncludesIdentityFusion rule host) :
    ReductionJoin (ContextStep rule) left right ∨ CutFusionFrameRoot rule source right := by
  cases bridge with
  | bridge erase fusion =>
    cases erase with
    | erase original literal identity =>
      cases fusion with
      | type premises formed =>
        rcases competing.stagedCuts_view with ⟨after, move, rfl⟩ | boundary
        · exact .inl (IdentityFusionRoot.body_join_for premises formed (.erase original literal identity)
            sound includes (.single move))
        · exact .inr boundary

private def cutPrefix : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Nat
  | _, _, _, _, .cut _ body => cutPrefix body + 1
  | _, _, _, _, _ => 0

private theorem ScriptEquivalent.cutPrefix_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : cutPrefix first = cutPrefix next := by
  induction same with
  | refl _ => rfl
  | symm _ same => exact same.symm
  | trans _ _ first next => exact first.trans next
  | cut _ _ _ _ _ same => exact congrArg (· + 1) same
  | _ => rfl

private theorem scriptEndpointRepair_cutPrefix {source target : CutSource scope decls}
    (repair : (scriptEndpointRepairRules host).moves source target) :
    cutPrefix source ≤ 1 := by
  obtain ⟨old, move, recoded⟩ := repair
  rw [← recoded.cutPrefix_eq]
  cases move with
  | toEndpoint fork _ => rw [fork.betaShape]; simp only [cutPrefix, Nat.zero_add, Nat.le_refl]
  | toBeta fork _ =>
    obtain ⟨_, _, equation⟩ := fork.endpointShape
    rw [equation]
    exact Nat.zero_le _

/-- In the directed script calculus only the checked endpoint
bridge and the identity/fusion bridge can contract a bare cut at
the root. The result retains the actual offered rule witness. -/
private theorem scriptComputation_cut_root_cases_of_prefix {source target : CutSource scope decls}
    (move : (scriptComputationRules host).moves source target) (cut : 0 < cutPrefix source) :
    IdentityFusionRoot host source target ∨ (scriptEndpointRepairRules host).moves source target := by
  rcases move with ((((((principal | fused) | endpoint) | identity) | bridge) | alias) | annotation)
  · cases principal <;> cases cut
  · cases fused <;> cases cut
  · exact .inr endpoint
  · cases identity
    cases cut
  · exact .inl bridge
  · cases alias
    cases cut
  · cases annotation <;> cases cut

theorem scriptComputation_cut_root_cases {ctx : SubstitutionContext}
    {body : CutSource ctx.source ctx.sourceDecls} {target : CutSource ctx.target ctx.targetDecls}
    (move : (scriptComputationRules host).moves (.cut ctx body) target) :
    IdentityFusionRoot host (.cut ctx body) target ∨
      (scriptEndpointRepairRules host).moves (.cut ctx body) target :=
  scriptComputation_cut_root_cases_of_prefix move (Nat.zero_lt_succ _)

section StagedBoundary

variable {first : SubstitutionContext}
variable {replacement : LexicalSubstitution first.m first.target.dimensionCount count scope.dimensionCount}
variable {geometry : Geometry first.target scope replacement}
variable {body : CutSource first.source first.sourceDecls}

/-- At the outer two-cut prefix only a competing identity/fusion
bridge survives. At the inner cut the certified endpoint repair
may also apply. No other proper frame roots remain. -/
theorem CutFusionFrameRoot.scriptCases {target : CutSource scope decls}
    (boundary : CutFusionFrameRoot (scriptComputationRules host) (stagedCuts scope decls geometry body) target) :
    IdentityFusionRoot host (stagedCuts scope decls geometry body) target ∨
      ∃ next, (IdentityFusionRoot host (.cut first body) next ∨
        (scriptEndpointRepairRules host).moves (.cut first body) next) ∧
        target = .cut (first.next scope decls geometry) next := by
  rcases boundary with outer | ⟨next, inner, equation⟩
  · rcases scriptComputation_cut_root_cases outer with bridge | repair
    · exact .inl bridge
    · have bound := scriptEndpointRepair_cutPrefix repair
      simp only [cutPrefix] at bound
      omega
  · exact .inr ⟨next, scriptComputation_cut_root_cases inner, equation⟩

section Annotation

variable {goal : ExpectedType context}
variable {type nextType : Expr .formation count scope.dimensionCount}
variable {oldMetadata nextMetadata : Option (ExpectedType.StandardPathHead goal)}

private theorem checked_ascription_goal {written : Expr .formation count scope.dimensionCount}
    {payload : CutSource scope decls} {read : SurfaceReading scope}
    (checked : Derives host (.ascribeBuilt written payload) read) :
    ∃ formed, Forms host scope decls written formed ∧ inferredExpected read.inferredMember = formed.expected := by
  cases checked with
  | ascribeBuilt formed operand chosen =>
    rename_i actual before selected
    exact ⟨actual, formed, congrArg inferredExpected (SurfaceAt.literalReading selected)⟩

/-- Rechecking the contracted type annotation determines the same
literal goal from the complete checked output. The existing staged
and fused offers therefore apply to the new spelling. -/
theorem CutFusionPremises.type_annotation_recheck
    (premises : CutFusionPremises scope geometry host body goal)
    (formed : Forms host scope decls type ⟨goal, oldMetadata⟩)
    (checked : ContextualEquality host (.ascribeBuilt type (stagedCuts scope decls geometry body))
      (.ascribeBuilt nextType (stagedCuts scope decls geometry body))) :
    ∃ metadata, Forms host scope decls nextType ⟨goal, metadata⟩ := by
  let initial := premises.typeAscription formed
  obtain ⟨_, nextAt, reads⟩ := checked.transport initial.sourceAt
  obtain ⟨formedNext, actual, nextGoal⟩ := checked_ascription_goal nextAt
  have firstGoal : inferredExpected initial.before.inferredMember = goal :=
    congrArg inferredExpected (SurfaceAt.literalReading premises.stagedChecked)
  have literal := firstGoal.symm.trans ((congrArg inferredExpected reads).trans nextGoal)
  obtain ⟨newGoal, metadata⟩ := formedNext
  change goal = newGoal at literal
  subst newGoal
  exact ⟨metadata, actual⟩

/-- The outer type annotation contraction and the checked cut
fusion commute literally. Both original queries and the actual
changed type formation are retained. -/
theorem CutFusionPremises.type_annotation_peak
    (premises : CutFusionPremises scope geometry host body goal)
    (formed : Forms host scope decls type ⟨goal, oldMetadata⟩)
    (nextFormed : Forms host scope decls nextType ⟨goal, nextMetadata⟩)
    (change : UniverseReduction.Step type nextType) :
    CutFusionRoot host (.ascribeBuilt nextType (stagedCuts scope decls geometry body))
      (.ascribeBuilt nextType (fusedCut scope decls geometry body)) ∧
    AnnotationRoot (.ascribeBuilt type (fusedCut scope decls geometry body))
      (.ascribeBuilt nextType (fusedCut scope decls geometry body)) ∧
    Nonempty (PrincipalComputation host (.ascribeBuilt type (fusedCut scope decls geometry body))
      (.ascribeBuilt nextType (fusedCut scope decls geometry body))) :=
  let before := premises.typeAscription formed
  let after := premises.typeAscription nextFormed
  ⟨.type premises nextFormed, .ascribeBuilt _ change, ⟨⟨_, _, before.targetAt, after.targetAt, rfl⟩⟩⟩

/-- Code ascriptions carry an intermediate formed presentation. A
written code change that checks with the complete original code
reading preserves this presentation and both actual fusion queries. -/
theorem CutFusionPremises.code_annotation_peak {read : Reading context}
    (premises : CutFusionPremises scope geometry host body read.formed.expected)
    {code nextCode : Expr .code count scope.dimensionCount}
    (formed : Forms host scope decls code read) (nextFormed : Forms host scope decls nextCode read)
    (change : UniverseReduction.Step code nextCode) :
    CutFusionRoot host (.ascribeBuiltCode nextCode (stagedCuts scope decls geometry body))
      (.ascribeBuiltCode nextCode (fusedCut scope decls geometry body)) ∧
    AnnotationRoot (.ascribeBuiltCode code (fusedCut scope decls geometry body))
      (.ascribeBuiltCode nextCode (fusedCut scope decls geometry body)) ∧
    Nonempty (PrincipalComputation host (.ascribeBuiltCode code (fusedCut scope decls geometry body))
      (.ascribeBuiltCode nextCode (fusedCut scope decls geometry body))) :=
  let before := premises.codeAscription formed
  let after := premises.codeAscription nextFormed
  ⟨.code premises nextFormed, .ascribeBuiltCode _ change, ⟨⟨_, _, before.targetAt, after.targetAt, rfl⟩⟩⟩

end Annotation

/-- Compare an accepted built type annotation change at the same
root as fusion. Soundness is needed for this annotation occurrence
only. -/
theorem CutFusionRoot.typeAnnotation_join {type nextType : Expr .formation count scope.dimensionCount}
    {payload fused : CutSource scope decls}
    (first : CutFusionRoot host (.ascribeBuilt type payload) fused)
    (change : UniverseReduction.Step type nextType)
    (checked : ContextualEquality host (.ascribeBuilt type payload) (.ascribeBuilt nextType payload))
    (includes : IncludesCutFusion rule host)
    (annotations : ∀ {before after : CutSource scope decls},
      AnnotationRoot before after → rule.moves before after) :
    ReductionJoin (ContextStep rule) fused (.ascribeBuilt nextType payload) := by
  cases first with
  | type premises formed =>
    obtain ⟨_, nextFormed⟩ := premises.type_annotation_recheck formed checked
    obtain ⟨replay, contract, _⟩ := premises.type_annotation_peak formed nextFormed change
    exact ⟨_, .single (.root (annotations contract)), .single (.root (includes replay))⟩

/-- For a code annotation, retain the actual intermediate formed
presentation by checking equality of the complete code readings.
This includes the primitive quote/decode round trip. -/
theorem CutFusionRoot.codeAnnotation_join {code nextCode : Expr .code count scope.dimensionCount}
    {payload fused : CutSource scope decls}
    (first : CutFusionRoot host (.ascribeBuiltCode code payload) fused)
    (change : UniverseReduction.Step code nextCode)
    (same : infer host scope decls code = infer host scope decls nextCode)
    (includes : IncludesCutFusion rule host)
    (annotations : ∀ {before after : CutSource scope decls},
      AnnotationRoot before after → rule.moves before after) :
    ReductionJoin (ContextStep rule) fused (.ascribeBuiltCode nextCode payload) := by
  cases first with
  | code premises formed =>
    have nextFormed := (infer_iff host scope decls nextCode _).mp (same.symm.trans formed.accepts)
    obtain ⟨replay, contract, _⟩ := premises.code_annotation_peak formed nextFormed change
    exact ⟨_, .single (.root (annotations contract)), .single (.root (includes replay))⟩

end StagedBoundary

private def composeInside (target : Telescope context count) (targetDecls : VariableDeclarations target) :
    {middle : Presheaf.{0}} → {middleCount : Nat} → {middleScope : Telescope middle middleCount} →
    {middleDecls : VariableDeclarations middleScope} → CutSource middleScope middleDecls →
    {written : LexicalSubstitution middleCount middleScope.dimensionCount count target.dimensionCount} →
    Geometry middleScope target written → Option (CutSource target targetDecls)
  | _, _, _, _, .cut inner body, _, outer =>
    some (.cut (inner.thenDo target targetDecls outer) body)
  | _, _, _, _, _, _, _ => none

private def compositeHead (source : CutSource scope decls) : Option (CutSource scope decls) :=
  match source with
  | .cut outer body => composeInside outer.target outer.targetDecls body outer.geometry
  | _ => none

private def annotatedCompositeHead (source : CutSource scope decls) : Option (CutSource scope decls) :=
  match source with
  | .ascribeBuilt type body => (compositeHead body).map (CutSource.ascribeBuilt type)
  | .ascribeBuiltCode code body => (compositeHead body).map (CutSource.ascribeBuiltCode code)
  | _ => none

private theorem CutFusionRoot.compositeHead_exact {source target : CutSource scope decls}
    (step : CutFusionRoot host source target) :
    annotatedCompositeHead source = some target := by
  cases step <;> rfl

/-- The actual two written substitutions determine the unique fused
target, independently of how the checking witness was supplied. -/
theorem CutFusionRoot.targets_equal {source first next : CutSource scope decls}
    (left : CutFusionRoot host source first) (right : CutFusionRoot host source next) : first = next :=
  Option.some.inj (left.compositeHead_exact.symm.trans right.compositeHead_exact)

private theorem IdentityFusionRoot.targetShape {source target : CutSource scope decls}
    (step : IdentityFusionRoot host source target) :
    ∃ (written : Expr .formation count scope.dimensionCount) (inside : CutSource scope decls),
      target = .ascribeBuilt written inside ∧ compositeHead source = some inside := by
  cases step with
  | bridge erased fusion =>
    cases erased
    cases fusion
    exact ⟨_, _, rfl, rfl⟩

/-- Two bare bridges may choose different written type annotations.
The composite body is literal, and the checked readings recover a
single formed goal, so the ordered alias rules join the outcomes. -/
theorem IdentityFusionRoot.sameRoot_join {source first next : CutSource scope decls}
    (left : IdentityFusionRoot host source first) (right : IdentityFusionRoot host source next)
    (aliases : ∀ {localContext : Presheaf.{0}} {localCount : Nat}
      {localScope : Telescope localContext localCount} {localDecls : VariableDeclarations localScope}
      {before after : CutSource localScope localDecls},
      AscriptionAliasRoot host writtenFormationRank before after → rule.moves before after) :
    ReductionJoin (ContextStep rule) first next := by
  obtain ⟨leftWritten, leftBody, rfl, leftShape⟩ := left.targetShape
  obtain ⟨rightWritten, rightBody, rfl, rightShape⟩ := right.targetShape
  have body : leftBody = rightBody := Option.some.inj (leftShape.symm.trans rightShape)
  subst rightBody
  obtain ⟨leftCheck⟩ := left.exact
  obtain ⟨rightCheck⟩ := right.exact
  let base : RootRelation := ⟨fun _ _ => False⟩
  have joined := accepted_ascriptions_join base writtenFormationRank leftCheck.targetAt rightCheck.targetAt
    (leftCheck.joinReadings rightCheck).reads writtenFormationRank_inj
  exact joined.map id (fun move => ContextStep.weakenRoots
    (firstRule := withAscriptionAliases base host writtenFormationRank) (nextRule := rule)
    (fun edge => edge.elim False.elim aliases) move)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
