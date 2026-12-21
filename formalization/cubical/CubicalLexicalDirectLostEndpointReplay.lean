import CubicalLexicalDirectNormalizedEndpointTables

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionPath ReductionJoin)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private theorem CoveredNamedEndpoint.rebase_script
    {beta nextBeta target : CutSource scope decls} {goal : ExpectedType context}
    (covered : CoveredNamedEndpoint host beta goal target) (scripts : ScriptEquivalent beta nextBeta) :
    CoveredNamedEndpoint host nextBeta goal target := by
  cases covered with
  | original entry => exact .original (entry.rebaseBeta scripts)
  | canonical entry least => exact .canonical (entry.rebaseBeta scripts) least
  | bare entry erase => exact .bare (entry.rebaseBeta scripts) erase

/-- Keep the actual checked fork and the selected reduction of its
beta branch. The endpoint retains its check even if independently
renamed, re-ascribed at the least spelling, or erased to a bare name. -/
inductive LostNamedEndpointRoot {host : Host} (profile : PrincipalSelectionProfile host) :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {ds : VariableDeclarations s} →
    CutSource s ds → CutSource s ds → Prop
  | replay {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
      {beta target : CutSource s ds} {goal : ExpectedType c}
      (entry : EndpointSpelling host beta goal)
      (line : CutSource s.dimension ds.dimensionExtension)
      (reduces : ContextSteps profile.selectedAscriptionAliasRules entry.endpoint.fromBeta
        (.cut (SubstitutionContext.singleDimension ds entry.endpoint.fork.position) line))
      (lost : ∀ code body, line ≠ .ascribeBuilt code body)
      (covered : CoveredNamedEndpoint host beta goal target) :
      LostNamedEndpointRoot profile (.cut (SubstitutionContext.singleDimension ds entry.endpoint.fork.position) line) target

namespace LostNamedEndpointRoot

variable {profile : PrincipalSelectionProfile host}

/-- Expand a replay step into the old rules, including the actual
selected steps inside the cut and replay of the original endpoint. -/
theorem expands {first next : CutSource scope decls} (move : LostNamedEndpointRoot profile first next) :
    SourceConversion profile.withOuterEndpointRepairs first next := by
  cases move with
  | @replay c n s ds beta target goal entry line reduced _ covered =>
    have earlier : SourceConversion profile.withOuterEndpointRepairs entry.endpoint.fromBeta
        (.cut (SubstitutionContext.singleDimension ds entry.endpoint.fork.position) line) :=
      reduced.lift id (fun step => .single (.inl
        (step.weakenRoots (nextRule := profile.withOuterEndpointRepairs) Or.inl)))
    have fromOriginal := (covered.rebase_script entry.endpoint.scripts.symm).reaches_from_beta profile
    exact earlier.reverse.trans (fromOriginal.lift id (fun step => .single (.inl step)))

/-- The checked equality is obtained by the explicit paths through
the original fork. Source and target remain actual compiler inputs. -/
theorem sound {first next : CutSource scope decls} (move : LostNamedEndpointRoot profile first next) :
    ContextualEquality host first next :=
  move.expands.toEquality profile.outerEndpointRepairs_sound

theorem decreases {first next : CutSource scope decls} (move : LostNamedEndpointRoot profile first next) :
    LexRankLt next first := by
  cases move with
  | @replay c n s ds beta target goal entry line _ _ covered =>
    have positive := reductionWeight_pos line
    cases covered with
    | original original =>
      have weights : original.term.reductionWeight ≤
          (CutSource.cut (SubstitutionContext.singleDimension ds entry.endpoint.fork.position) line).reductionWeight := by
        change 2 ≤ line.reductionWeight + 1
        omega
      rcases Nat.lt_or_eq_of_le weights with smaller | tied
      · exact .inl smaller
      · exact cutAboveAscribe (SubstitutionContext.singleDimension ds entry.endpoint.fork.position)
          original.written line (.name original.endpoint.label) tied
    | canonical original least =>
      have weights : (original.canonicalTerm least).reductionWeight ≤
          (CutSource.cut (SubstitutionContext.singleDimension ds entry.endpoint.fork.position) line).reductionWeight := by
        change 2 ≤ line.reductionWeight + 1
        omega
      rcases Nat.lt_or_eq_of_le weights with smaller | tied
      · exact .inl smaller
      · exact cutAboveAscribe (SubstitutionContext.singleDimension ds entry.endpoint.fork.position)
          least.selected.1 line (.name original.endpoint.label) tied
    | bare =>
      apply Or.inl
      change 1 < line.reductionWeight + 1
      omega

end LostNamedEndpointRoot

namespace PrincipalSelectionProfile

variable (profile : PrincipalSelectionProfile host)

def withLostNamedEndpoints : RootRelation :=
  ⟨fun first next => profile.withOuterEndpointRepairs.moves first next ∨ LostNamedEndpointRoot profile first next⟩

theorem lostNamedEndpoints_sound : RootSound profile.withLostNamedEndpoints host :=
  fun edge => edge.elim profile.outerEndpointRepairs_sound LostNamedEndpointRoot.sound

theorem lostNamedEndpoints_conversion_iff (first next : CutSource scope decls) :
    SourceConversion profile.withLostNamedEndpoints first next ↔
      SourceConversion profile.withOuterEndpointRepairs first next := by
  constructor
  · apply SourceConversion.convert_via_roots
    intro _ _ _ _ _ _ edge
    exact edge.elim (fun old => .single (.inl (.root old))) LostNamedEndpointRoot.expands
  · exact SourceConversion.convert_via_roots (rule := profile.withOuterEndpointRepairs)
      (targetRule := profile.withLostNamedEndpoints) (fun old => .single (.inl (.root (.inl old))))

theorem lostNamedEndpoints_scriptConversion_iff (first next : ScriptClass scope decls) :
    ScriptClassConversion profile.withLostNamedEndpoints first next ↔
      ScriptClassConversion profile.withOuterEndpointRepairs first next := by
  apply scriptClassConversion_iff_of_root_expansions (old := profile.withOuterEndpointRepairs)
    (extended := profile.withLostNamedEndpoints)
  · exact fun old => .inl old
  · intro _ _ _ _ _ _ edge
    rcases edge with old | replayed
    · exact .single (.inl (.root (.inl old)))
    · exact SourceConversion.convert_via_roots (rule := profile.withOuterEndpointRepairs)
        (targetRule := withScriptChanges profile.withOuterEndpointRepairs)
        (fun old => .single (.inl (.root (.inl old)))) replayed.expands

private def sameCutWord : RootRelation := ⟨fun first next => next.preorderWord = first.preorderWord⟩

private theorem context_sameCutWord {first next : CutSource scope decls}
    (edge : ContextStep sameCutWord first next) : next.preorderWord = first.preorderWord := by
  induction edge with
  | root same => exact same
  | @composeWall _ _ _ _ _ _ _ _ before after index _ rest ih =>
    have same : (fun i => (after i).preorderWord) = fun i => (before i).preorderWord := by
      funext i
      by_cases selected : i = index
      · subst i
        exact ih
      · rw [rest i selected]
    simp only [preorderWord, same]
  | _ => simp_all only [preorderWord]

private theorem previousCutRank {first next : CutSource scope decls}
    (edge : ContextStep profile.withOuterEndpointRepairs first next) :
    LexRankLt next first ∨ next.lexRank = first.lexRank := by
  let decreasing : RootRelation := ⟨fun before after => LexRankLt after before⟩
  let divided : RootRelation := ⟨fun before after => decreasing.moves before after ∨ sameCutWord.moves before after⟩
  have split : ContextStep divided first next := edge.weakenRoots (nextRule := divided) (by
    intro _ _ _ _ _ _ root
    rcases root with ((principal | name) | alias) | endpoint
    · rcases profile.selectedAscription_moves_iff.mp principal with selected | administrative
      · exact .inl (.inl (profile.selected_decreases selected))
      · rcases administrative with (eraseType | eraseCode) | exposure
        · exact .inl (.inl eraseType.decreases)
        · cases eraseCode
          exact .inl (.inl (Nat.lt_succ_self _))
        · cases exposure
          exact .inr rfl
    · cases name
      exact .inr rfl
    · cases alias
      exact .inr rfl
    · exact .inl (endpointRepairAfterAscription_decreases host endpoint))
  rcases ContextStep.splitRootUnion (left := decreasing) (right := sameCutWord) split with smaller | stable
  · exact .inl (smaller.decreasesLex (fun root => root))
  · have word := context_sameCutWord stable
    have weight := congrArg List.length word
    rw [preorderWord_length, preorderWord_length] at weight
    exact .inr (Prod.ext weight (congrArg preorderValue word))

theorem lostNamedEndpoints_weakRank {first next : CutSource scope decls}
    (step : ContextStep profile.withLostNamedEndpoints first next) :
    LexRankLt next first ∨ next.lexRank = first.lexRank := by
  let replayed : RootRelation := ⟨LostNamedEndpointRoot profile⟩
  rcases ContextStep.splitRootUnion (left := profile.withOuterEndpointRepairs) (right := replayed) step with previous | added
  · exact profile.previousCutRank previous
  · exact .inl (added.decreasesLex LostNamedEndpointRoot.decreases)

theorem lostNamedEndpoints_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep profile.withLostNamedEndpoints first next) := by
  let structural := Prod.lex Nat.lt_wfRel Nat.lt_wfRel
  let previous : WellFoundedRelation (CutSource scope decls) :=
    ⟨fun next first => ContextStep profile.withOuterEndpointRepairs first next,
      profile.outerEndpointRepairs_stronglyNormalizing⟩
  refine Subrelation.wf ?_ (InvImage.wf (fun term => (term.lexRank, term)) (Prod.lex structural previous).wf)
  intro next first edge
  let replayed : RootRelation := ⟨LostNamedEndpointRoot profile⟩
  rcases ContextStep.splitRootUnion (left := profile.withOuterEndpointRepairs) (right := replayed) edge with old | added
  · rcases profile.previousCutRank old with smaller | same
    · exact .left _ _ smaller.toProdLex
    · change Prod.Lex structural.rel previous.rel (next.lexRank, next) (first.lexRank, first)
      rw [same]
      exact .right _ old
  · exact .left _ _ (added.decreasesLex LostNamedEndpointRoot.decreases).toProdLex

end PrincipalSelectionProfile

namespace EndpointSpelling

variable {beta target : CutSource scope decls} {goal : ExpectedType context}

/-- The checked lost-shell peak is resolved after independent
reduction on both branches. The added edge uses only the actual
selected beta path and a checked endpoint descendant. -/
theorem replay_after_beta_loses_ascription (profile : PrincipalSelectionProfile host)
    (entry : EndpointSpelling host beta goal) (line : CutSource scope.dimension decls.dimensionExtension)
    (betaSteps : ContextSteps profile.selectedAscriptionAliasRules entry.endpoint.fromBeta
      (.cut (SubstitutionContext.singleDimension decls entry.endpoint.fork.position) line))
    (lost : ∀ code body, line ≠ .ascribeBuilt code body)
    (endpointSteps : ContextSteps profile.selectedAscriptionAliasRules entry.term target) :
    ContextStep profile.withLostNamedEndpoints
      (.cut (SubstitutionContext.singleDimension decls entry.endpoint.fork.position) line) target :=
  .root (.inr (.replay entry line betaSteps lost (profile.covered_named_endpoint_reduces (.original entry) endpointSteps)))

end EndpointSpelling

/-- An actual pair of returned branch terms, with their computed
reduction traces and the check that the beta-side ascription is absent. -/
structure ComputedLostEndpointReplay (profile : PrincipalSelectionProfile host)
    {beta : CutSource scope decls} {goal : ExpectedType context} (entry : EndpointSpelling host beta goal) where
  line : CutSource scope.dimension decls.dimensionExtension
  endpoint : CutSource scope decls
  betaSteps : ContextSteps profile.selectedAscriptionAliasRules entry.endpoint.fromBeta
    (.cut (SubstitutionContext.singleDimension decls entry.endpoint.fork.position) line)
  endpointSteps : ContextSteps profile.selectedAscriptionAliasRules entry.term endpoint
  lost : ∀ code body, line ≠ .ascribeBuilt code body

namespace ComputedLostEndpointReplay

variable {profile : PrincipalSelectionProfile host} {beta : CutSource scope decls} {goal : ExpectedType context}
variable {entry : EndpointSpelling host beta goal}

def betaTerm (computed : ComputedLostEndpointReplay profile entry) : CutSource scope decls :=
  .cut (SubstitutionContext.singleDimension decls entry.endpoint.fork.position) computed.line

theorem step (computed : ComputedLostEndpointReplay profile entry) :
    ContextStep profile.withLostNamedEndpoints computed.betaTerm computed.endpoint :=
  entry.replay_after_beta_loses_ascription profile computed.line computed.betaSteps computed.lost computed.endpointSteps

theorem checks (computed : ComputedLostEndpointReplay profile entry) :
    ∃ first next : SurfaceReading scope, eliminate host computed.betaTerm = some first ∧
      eliminate host computed.endpoint = some next ∧ first.inferredMember = next.inferredMember := by
  obtain ⟨fork⟩ := entry.endpoint.fork.exact
  obtain ⟨first, checked, _⟩ := (computed.betaSteps.toEquality profile.selectedAscriptionAlias_sound).transport fork.sourceAt
  obtain ⟨next, reached, same⟩ := (computed.step.toEquality profile.lostNamedEndpoints_sound).transport checked
  exact ⟨first, next, checked.accepts, reached.accepts, same⟩

end ComputedLostEndpointReplay

private def directTypeAscription (term : CutSource scope decls) : Bool :=
  match term with
  | .ascribeBuilt _ _ => true
  | _ => false

private theorem directTypeAscription_false {term : CutSource scope decls} :
    directTypeAscription term = false ↔ ∀ code body, term ≠ .ascribeBuilt code body := by
  cases term <;> simp [directTypeAscription]

namespace EndpointSpelling

variable {beta : CutSource scope decls} {goal : ExpectedType context}

private theorem selectedAscription_to_alias (profile : PrincipalSelectionProfile host)
    {first next : CutSource scope decls} (path : ContextSteps profile.selectedAscriptionRules first next) :
    ContextSteps profile.selectedAscriptionAliasRules first next :=
  path.lift id (fun step => .single (step.weakenRoots (nextRule := profile.selectedAscriptionAliasRules)
    (fun root => .inl (.inl root))))

/-- Execute actual selected principal and ascription normalization
on both branches of a supplied checked endpoint. Return the certified
source reduction if the computed beta line has lost its ascription. -/
def computeLostReplay (profile : PrincipalSelectionProfile host) (entry : EndpointSpelling host beta goal) :
    Option (ComputedLostEndpointReplay profile entry) :=
  let line := profile.normalizeSelectedAscription (.ascribeBuilt entry.endpoint.fork.family entry.endpoint.fork.line)
  if missing : directTypeAscription line.normal = false then
    let endpoint := profile.normalizeSelectedAscription entry.term
    let cut := SubstitutionContext.singleDimension decls entry.endpoint.fork.position
    have steps : ContextSteps profile.selectedAscriptionAliasRules entry.endpoint.fromBeta (.cut cut line.normal) := by
      have transported := congrArg (fun start => ContextSteps profile.selectedAscriptionAliasRules start (.cut cut line.normal))
        entry.endpoint.fork.betaShape
      exact transported.mpr ((selectedAscription_to_alias profile line.path).lift (CutSource.cut cut)
        (fun step => .single (ContextStep.cut cut step)))
    some ⟨line.normal, endpoint.normal, steps, selectedAscription_to_alias profile endpoint.path,
      directTypeAscription_false.mp missing⟩
  else none

theorem computeLostReplay_exact (profile : PrincipalSelectionProfile host) (entry : EndpointSpelling host beta goal) :
    (computeLostReplay profile entry).isSome = true ↔
      ∀ code body,
        (profile.normalizeSelectedAscription (.ascribeBuilt entry.endpoint.fork.family entry.endpoint.fork.line)).normal ≠
          .ascribeBuilt code body := by
  rw [← directTypeAscription_false]
  by_cases missing : directTypeAscription
      (profile.normalizeSelectedAscription (.ascribeBuilt entry.endpoint.fork.family entry.endpoint.fork.line)).normal = false
  · simp [computeLostReplay, missing]
  · simp [computeLostReplay, missing]

end EndpointSpelling

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
