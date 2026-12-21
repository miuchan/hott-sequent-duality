import CubicalNativeDeclaredEndpointReplay
import CubicalLexicalDirectFormationRank
import CubicalFormationUnitalPulls

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open FormationCompiler (Derivation UnitMap UnitalPullStep)
open ScheduledRussellProducts (Small)
open LexicalRussell.Direct.SyntaxKey (Tree)

private def node (tag : Nat) (payload : Tree) : Tree := .fork (.atom tag) payload

private def sequence : List Tree → Tree
  | [] => .atom 0
  | child :: rest => .fork child (sequence rest)

private def formationShape : {c : Presheaf.{0}} → {type : Small c} → Derivation c type → Tree
  | _, _, .given _ => .atom 0
  | _, _, .universeTerm _ => .atom 1
  | _, _, .pi left right => node 2 (.fork (formationShape left) (formationShape right))
  | _, _, .sigma left right => node 3 (.fork (formationShape left) (formationShape right))
  | _, _, .path child _ => node 4 (formationShape child)
  | _, _, .glue left right _ => node 5 (.fork (formationShape left) (formationShape right))
  | _, _, .pull child _ => node 6 (formationShape child)

-- The weights omit maps, sections, and proof witnesses. Written
-- constructor choices and the forms of annotations remain visible.
def skeleton :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {type : Small c} → {member : Section type} →
      NativeJudgement mode s member → Tree
  | _, _, _, _, _, .supplied form _ => node 0 (formationShape form)
  | _, _, _, _, _, .variable _ index => node 1 (.atom index.val)
  | _, _, _, _, _, .lambda form child => node 2 (.fork (formationShape form) child.skeleton)
  | _, _, _, _, _, .apply form left right => node 3 (.fork (formationShape form) (.fork left.skeleton right.skeleton))
  | _, _, _, _, _, .pair form left right => node 4 (.fork (formationShape form) (.fork left.skeleton right.skeleton))
  | _, _, _, _, _, .first form child => node 5 (.fork (formationShape form) child.skeleton)
  | _, _, _, _, _, .second form child => node 6 (.fork (formationShape form) child.skeleton)
  | _, _, _, _, _, .substitute _ _ child => node 7 child.skeleton
  | _, _, _, _, _, .convert form _ child => node 8 (.fork (formationShape form) child.skeleton)
  | _, _, _, _, _, .path child => node 9 child.skeleton
  | _, _, _, _, _, .pathAt ends body _ => node 10 (.fork (.fork (ends false).skeleton (ends true).skeleton) body.skeleton)
  | _, _, _, _, _, .pathApply form _ child _ => node 11 (.fork (formationShape form) child.skeleton)
  | _, _, _, _, _, .kan _ form cap walls _ =>
      node 12 (.fork (formationShape form) (.fork cap.skeleton (sequence (List.ofFn (fun i => (walls i).skeleton)))))
  | _, _, _, _, _, .glue formed left right _ =>
      node 13 (.fork (formationShape formed.tree) (.fork left.skeleton right.skeleton))
  | _, _, _, _, _, .unglue formed child => node 14 (.fork (formationShape formed.tree) child.skeleton)
  | _, _, _, _, _, .russell _ code body => node 15 (.fork code.skeleton body.skeleton)

private theorem square_shell (total entry : Nat) (fits : entry ≤ total) :
    total * total + entry < (total + 1) * (total + 1) := by
  rw [Nat.add_mul, Nat.mul_add]
  simp only [Nat.one_mul, Nat.mul_one]
  omega

private theorem fork_left_lt {first next : Tree} (right : Tree) (less : next.number < first.number) :
    (Tree.fork next right).number < (Tree.fork first right).number := by
  let a := next.number
  let b := first.number
  let k := right.number
  change 2 * ((a + k) * (a + k) + a) + 1 < 2 * ((b + k) * (b + k) + b) + 1
  have inside := square_shell (a + k) a (Nat.le_add_right _ _)
  have ordered : (a + k + 1) * (a + k + 1) ≤ (b + k) * (b + k) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

private theorem fork_right_lt (left : Tree) {first next : Tree} (less : next.number < first.number) :
    (Tree.fork left next).number < (Tree.fork left first).number := by
  let a := next.number
  let b := first.number
  let k := left.number
  change 2 * ((k + a) * (k + a) + k) + 1 < 2 * ((k + b) * (k + b) + k) + 1
  have inside := square_shell (k + a) k (Nat.le_add_right _ _)
  have ordered : (k + a + 1) * (k + a + 1) ≤ (k + b) * (k + b) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

private theorem child_lt_node (tag : Nat) (child : Tree) : child.number < (node tag child).number := by
  let h := (Tree.atom tag).number
  let k := child.number
  change k < 2 * ((h + k) * (h + k) + h) + 1
  have bound : h + k ≤ (h + k) * (h + k) := Nat.le_mul_self _
  omega

private theorem formationShape_cast {c : Presheaf.{0}} {A B : Small c} (same : A = B)
    (form : Derivation c A) : formationShape (cast (congrArg (Derivation c) same) form) = formationShape form := by
  cases same
  rfl

private theorem unit_removal_formationShape {old new : Presheaf.{0}} {A : Small old}
    (form : Derivation old A) {change : Map new old} (unit : UnitMap change) :
    formationShape (unit.remove form) = formationShape form := by
  cases unit with
  | mk same equal =>
    cases same
    have actual := eq_of_heq equal
    subst change
    change formationShape (cast (congrArg (Derivation old) A.reindex_identity.symm) form) = _
    exact formationShape_cast A.reindex_identity.symm form

private theorem unital_decreases_formationShape {c : Presheaf.{0}} {A : Small c} {first next : Derivation c A}
    (move : UnitalPullStep first next) : (formationShape next).number < (formationShape first).number := by
  induction move with
  | @fuse old middle new A form outer inner =>
    simp only [Derivation.fusedPull, formationShape_cast (A.reindex_compose outer inner).symm, formationShape]
    exact child_lt_node 6 (node 6 (formationShape form))
  | unit form identity =>
    rw [unit_removal_formationShape form identity]
    exact child_lt_node 6 (formationShape form)
  | underPull _ _ smaller | pathFamily _ _ smaller => exact fork_right_lt _ smaller
  | piDomain _ _ smaller | sigmaDomain _ _ smaller | glueBase _ _ _ smaller => exact fork_right_lt _ (fork_left_lt _ smaller)
  | piBody _ _ smaller | sigmaBody _ _ smaller | gluePart _ _ _ smaller => exact fork_right_lt _ (fork_right_lt _ smaller)

/-- The existing native skeleton ranking also decreases when an
actual unital formation contraction retags a supplied leaf. -/
theorem supplied_unital_decreases_skeleton {c : Presheaf.{0}} {s : Telescope c n} {A : Small c}
    {first next : Derivation c A} (value : Section A) (move : UnitalPullStep first next) :
    (NativeJudgement.supplied next value : NativeJudgement true s value).skeleton.number <
      (NativeJudgement.supplied first value : NativeJudgement true s value).skeleton.number :=
  fork_right_lt _ (unital_decreases_formationShape move)

private theorem sequence_replacement_lt {arity : Nat} {before after : Fin arity → Tree} (focus : Fin arity)
    (less : (after focus).number < (before focus).number)
    (unchanged : ∀ i, i ≠ focus → before i = after i) :
    (sequence (List.ofFn after)).number < (sequence (List.ofFn before)).number := by
  induction arity with
  | zero => exact focus.elim0
  | succ arity ih =>
    simp only [List.ofFn_succ, sequence]
    cases focus using Fin.cases with
    | zero =>
      have same : (fun i : Fin arity => before i.succ) = (fun i => after i.succ) :=
        funext (fun i => unchanged i.succ (Fin.succ_ne_zero i))
      rw [same]
      exact fork_left_lt _ less
    | succ row =>
      rw [unchanged 0 (Ne.symm (Fin.succ_ne_zero row))]
      exact fork_right_lt _ (ih row less (fun i different =>
        unchanged i.succ (fun same => different (Fin.succ_inj.mp same))))

theorem CompatibleStep.decreases_skeleton {roots : RootRelation}
    (decrease : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {type : Small c} {member : Section type}
      {first next : NativeJudgement true s member}, roots.moves first next → next.skeleton.number < first.skeleton.number)
    {c : Presheaf.{0}} {s : Telescope c n} {type : Small c} {member : Section type}
    {first next : NativeJudgement true s member} (step : CompatibleStep roots first next) :
    next.skeleton.number < first.skeleton.number := by
  induction step with
  | root edge => exact decrease edge
  | underCut _ _ ih | path _ ih => exact fork_right_lt _ ih
  | lambda _ _ ih | first _ _ ih | second _ _ ih | convert _ _ _ ih | pathApply _ _ _ _ ih
  | unglue _ _ ih | pathBody _ _ _ ih => exact fork_right_lt _ (fork_right_lt _ ih)
  | applyFn _ _ _ ih | pairLeft _ _ _ ih | glueBase _ _ _ _ ih | kanCap _ _ _ _ _ ih =>
    exact fork_right_lt _ (fork_right_lt _ (fork_left_lt _ ih))
  | applyArg _ _ _ ih | pairRight _ _ _ ih | gluePart _ _ _ _ ih =>
    exact fork_right_lt _ (fork_right_lt _ (fork_right_lt _ ih))
  | russellCode _ _ _ ih => exact fork_right_lt _ (fork_left_lt _ ih)
  | russellValue _ _ _ ih => exact fork_right_lt _ (fork_right_lt _ ih)
  | pathEndpoint body fit side step others ih =>
    cases side
    · simp only [skeleton, node, others true (by decide)]
      exact fork_right_lt _ (fork_left_lt _ (fork_left_lt _ ih))
    · simp only [skeleton, node, others false (by decide)]
      exact fork_right_lt _ (fork_left_lt _ (fork_right_lt _ ih))
  | kanWall faces form base fit row step others ih =>
    have smaller := sequence_replacement_lt row ih (fun i different => congrArg skeleton (others i different))
    exact fork_right_lt _ (fork_right_lt _ (fork_right_lt _ smaller))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {c : Presheaf.{0}} {s : Telescope c n}

theorem compatible_preserves_conversionCount {roots : NativeJudgement.RootRelation}
    (invariant : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {type : Small c} {member : Section type}
      {first next : NativeJudgement true s member}, roots.moves first next →
        first.conversionCount = next.conversionCount)
    {type : Small c} {member : Section type} {first next : NativeJudgement true s member}
    (move : NativeJudgement.CompatibleStep roots first next) :
    first.conversionCount = next.conversionCount := by
  induction move
  case root edge => exact invariant edge
  case pathEndpoint body fit before after side step others ih =>
    cases side
    · simp only [NativeJudgement.conversionCount, ih, others true (by decide)]
    · simp only [NativeJudgement.conversionCount, ih, others false (by decide)]
  case kanWall faces ambient form cap sides base fit before after row step others ih =>
    have countEq : (fun i => (before i).conversionCount) = fun i => (after i).conversionCount := by
      funext i
      by_cases chosen : i = row
      · subst i
        exact ih
      · rw [others i chosen]
    simp only [NativeJudgement.conversionCount, countEq]
  all_goals simp_all only [NativeJudgement.conversionCount]

/-- Compare the constructor and formation skeletons of the two
actual reducts when the previous three rank coordinates coincide. -/
inductive EndpointSkeletonReplay : NativeCutProof s → NativeCutProof s → Prop where
  | witnessed (fork : DeclaredEndpointFork s) (fromBeta : Bool)
      (sameRank : (fork.branch fromBeta).endpointReplayRank = (fork.branch (!fromBeta)).endpointReplayRank)
      (smaller : (fork.branch (!fromBeta)).proof.skeleton.number < (fork.branch fromBeta).proof.skeleton.number) :
      EndpointSkeletonReplay (fork.branch fromBeta) (fork.branch (!fromBeta))

theorem EndpointSkeletonReplay.preserves_inferredMember {first next : NativeCutProof s}
    (move : EndpointSkeletonReplay first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | witnessed fork direction _ _ =>
    exact (fork.branch_same_inferred direction).symm.trans (fork.branch_same_inferred (!direction))

theorem EndpointSkeletonReplay.witnessed_span {first next : NativeCutProof s} (move : EndpointSkeletonReplay first next) :
    ∃ source, ReductionPath (ContextualComputation specializedBoundaryRoots) source first ∧
      ReductionPath (ContextualComputation specializedBoundaryRoots) source next := by
  cases move with
  | witnessed fork direction _ _ => exact ⟨fork.redex, fork.branch_path direction, fork.branch_path (!direction)⟩

theorem EndpointSkeletonReplay.rank_eq {first next : NativeCutProof s} (move : EndpointSkeletonReplay first next) :
    first.endpointReplayRank = next.endpointReplayRank := by
  cases move with
  | witnessed _ _ equal _ => exact equal

theorem EndpointSkeletonReplay.skeleton_lt {first next : NativeCutProof s} (move : EndpointSkeletonReplay first next) :
    next.proof.skeleton.number < first.proof.skeleton.number := by
  cases move with
  | witnessed _ _ _ smaller => exact smaller

def endpointSkeletonPackedRoots : PackedRoots := ⟨EndpointSkeletonReplay⟩

abbrev WithEndpointSkeletonReplay (first next : NativeCutProof s) : Prop :=
  WithDeclaredEndpointReplay first next ∨ Compatible endpointSkeletonPackedRoots.align first next

theorem EndpointSkeletonReplay.contextual {first next : NativeCutProof s} (step : EndpointSkeletonReplay first next) :
    WithEndpointSkeletonReplay first next :=
  .inr (endpointSkeletonPackedRoots.compatible step step.preserves_inferredMember)

theorem withEndpointSkeletonReplay_preserves_inferredMember {first next : NativeCutProof s}
    (step : WithEndpointSkeletonReplay first next) : first.inferredMember = next.inferredMember :=
  step.elim withDeclaredEndpointReplay_preserves_inferredMember (Compatible.preserves_inferredMember
    (endpointSkeletonPackedRoots.align_preservesFormation EndpointSkeletonReplay.preserves_inferredMember))

/-- The enlarged relation still uses one compatible closure of its
typed primitive and administrative root rules. -/
def endpointSkeletonRoots : NativeJudgement.RootRelation :=
  declaredEndpointComputationRoots.union (declaredEndpointCleanupRoots.union endpointSkeletonPackedRoots.align)

theorem withEndpointSkeletonReplay_iff_contextual {first next : NativeCutProof s} :
    WithEndpointSkeletonReplay first next ↔ ContextualComputation endpointSkeletonRoots first next := by
  constructor
  · rintro (((cut | compute) | cleanup) | tie)
    · exact .inl cut
    · exact .inr (compute.weakenRoots (larger := endpointSkeletonRoots) Or.inl)
    · exact .inr (cleanup.weakenRoots (larger := endpointSkeletonRoots) (fun step => .inr (.inl step)))
    · exact .inr (tie.weakenRoots (larger := endpointSkeletonRoots) (fun step => .inr (.inr step)))
  · rintro (cut | all)
    · exact .inl (.inl (.inl cut))
    · cases all with
      | atProof step =>
        rcases step.splitUnion with compute | further
        · exact .inl (.inl (.inr (.atProof compute)))
        · rcases further.splitUnion with cleanup | tie
          · exact .inl (.inr (.atProof cleanup))
          · exact .inr (.atProof tie)

theorem endpointSkeletonRoots_preservesFormation : endpointSkeletonRoots.PreservesFormation := by
  intro ctx count site type member first next root
  have related : ContextualComputation endpointSkeletonRoots ⟨type, member, first⟩ ⟨type, member, next⟩ :=
    .inr (.atProof (.root root))
  have inferred := withEndpointSkeletonReplay_preserves_inferredMember
    (withEndpointSkeletonReplay_iff_contextual.mpr related)
  exact eq_of_heq (InferredMember.mk.inj inferred).2.2

theorem endpointSkeletonRoots_retainsBoundary : boundaryPrincipalRoots.Subset endpointSkeletonRoots :=
  fun root => .inl (.inl (.inl (.inl root)))

theorem Compatible.endpointSkeleton_rank {first next : NativeCutProof s}
    (step : Compatible endpointSkeletonPackedRoots.align first next) :
    first.endpointReplayRank = next.endpointReplayRank ∧ next.proof.skeleton.number < first.proof.skeleton.number := by
  cases step with
  | atProof move =>
    have sizeAndCuts := compatible_preserves_treeSize_and_cuts (fun edge => by
      change EndpointSkeletonReplay _ _ at edge
      have equal := edge.rank_eq
      exact ⟨congrArg (fun rank : (Nat × Nat) × Nat => rank.1.1) equal,
        congrArg (fun rank => rank.1.2) equal⟩) move
    have counts := compatible_preserves_conversionCount (fun edge => by
      change EndpointSkeletonReplay _ _ at edge
      exact congrArg Prod.snd edge.rank_eq) move
    have smaller := move.decreases_skeleton (fun edge => by
      change EndpointSkeletonReplay _ _ at edge
      exact edge.skeleton_lt)
    exact ⟨Prod.ext (Prod.ext sizeAndCuts.1 sizeAndCuts.2) counts, smaller⟩

noncomputable def endpointSkeletonRank (proof : NativeCutProof s) : ((Nat × Nat) × Nat) × Nat :=
  (proof.endpointReplayRank, proof.proof.skeleton.number)

abbrev EndpointSkeletonOrder := Prod.Lex (Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt) Nat.lt

theorem withEndpointSkeletonReplay_rank_lt {first next : NativeCutProof s}
    (move : WithEndpointSkeletonReplay first next) : EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank := by
  rcases move with old | replay
  · exact .left _ _ (withDeclaredEndpointReplay_rank_lt old)
  · obtain ⟨sameRank, smaller⟩ := replay.endpointSkeleton_rank
    change Prod.Lex (Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt) Nat.lt
      (next.endpointReplayRank, next.proof.skeleton.number) (first.endpointReplayRank, first.proof.skeleton.number)
    rw [sameRank]
    exact .right _ smaller

theorem withEndpointSkeletonReplay_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => WithEndpointSkeletonReplay first next) :=
  Subrelation.wf (fun step => withEndpointSkeletonReplay_rank_lt step) (InvImage.wf endpointSkeletonRank
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

private theorem skeletonStep_expands {first next : NativeCutProof s} (step : WithEndpointSkeletonReplay first next) :
    SymmetricConversion WithDeclaredEndpointReplay first next := by
  rcases step with old | replay
  · exact .single (.inl old)
  · obtain ⟨source, left, right⟩ := endpointSkeletonPackedRoots.lift_root_span specializedBoundaryRoots_preservesFormation
      EndpointSkeletonReplay.witnessed_span replay
    have includeOld {first next : NativeCutProof s} (old : ContextualComputation specializedBoundaryRoots first next) :
        ReductionPath WithDeclaredEndpointReplay first next :=
      .single (include_old_endpoint_computation (.inl old))
    exact (SymmetricConversion.of_path (left.lift id includeOld)).reverse.trans
      (SymmetricConversion.of_path (right.lift id includeOld))

theorem withEndpointSkeletonReplay_conversion_iff {first next : NativeCutProof s} :
    SymmetricConversion WithEndpointSkeletonReplay first next ↔ SymmetricConversion WithDeclaredEndpointReplay first next := by
  constructor
  · intro path
    exact path.lift id (fun edge => edge.elim skeletonStep_expands (fun reverse => (skeletonStep_expands reverse).reverse))
  · intro path
    exact path.lift id (fun edge => .single (edge.imp Or.inl Or.inl))

theorem DeclaredEndpointFork.joins_of_distinctSkeleton (fork : DeclaredEndpointFork s)
    (tie : fork.beta.endpointReplayRank = fork.endpoint.endpointReplayRank)
    (different : fork.beta.proof.skeleton ≠ fork.endpoint.proof.skeleton) :
    ReductionJoin WithEndpointSkeletonReplay fork.beta fork.endpoint := by
  have unequal : fork.beta.proof.skeleton.number ≠ fork.endpoint.proof.skeleton.number :=
    fun equal => different (LexicalRussell.Direct.SyntaxKey.Tree.number_inj equal)
  rcases Nat.lt_or_gt_of_ne unequal with smaller | smaller
  · exact ⟨fork.beta, .refl _, .single (EndpointSkeletonReplay.witnessed fork false tie.symm smaller).contextual⟩
  · exact ⟨fork.endpoint, .single (EndpointSkeletonReplay.witnessed fork true tie smaller).contextual, .refl _⟩

namespace EqualRankExample

open PresheafNat (terminal fibrantNat)
open DependentPaths (Ambient endpointPosition endpointSite)
open LexicalRussell.Direct.SyntaxKey (Tree)

private abbrev site := Telescope.empty terminal
private abbrev family : Ambient terminal := fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩
private def value : Section family := ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def body : NativeJudgement false site.dimension value :=
  .convert (.given family) (FibrantIso.identity _) (.supplied (.given family) value)
private def boundary (side : Bool) : NativeJudgement false site ((DependentPaths.computedEndpoints value) side) :=
  .convert (.pull (.given family) (endpointSite terminal side)) (FibrantIso.identity _)
    (.supplied (.given _) (value.pull (endpointSite terminal side)))
private def code : MixedSubstitution.Code terminal site.dimension (endpointSite terminal false) :=
  .dimension (.parameters (Map.identityMap terminal)) (endpointPosition terminal false)
private def fork : DeclaredEndpointFork site where
  family := family
  value := value
  ends := DependentPaths.computedEndpoints value
  body := body
  boundary := boundary
  fit _ := rfl
  side := false
  exactEndpoint := rfl
  code := code

private def readMeasures {type : Small terminal} {point : Section type}
    (proof : NativeJudgement false site point) :
    NativeJudgement.RuleTree × Nat × Tree :=
  (proof.allowCuts.tree, proof.allowCuts.conversionCount, proof.allowCuts.skeleton)

private theorem beta_reads :
    (fork.beta.proof.tree, fork.beta.proof.conversionCount, fork.beta.proof.skeleton) =
      readMeasures (.convert (.pull (.given family) (endpointSite terminal false))
        ((FibrantIso.identity family).reindex (endpointSite terminal false))
        (.supplied (.pull (.given family) (endpointSite terminal false)) (value.pull (endpointSite terminal false)))) := by
  change readMeasures (body.eliminateAlong site (endpointSite terminal false)) = _
  simp only [body, NativeJudgement.eliminateAlong]
  rfl

/-- A genuine endpoint fork ties in logical size, cuts and conversion
count. The premise formation is a pull on the beta side and a supplied
formation on the declared side, so the new orientation joins it. -/
theorem actual_equalRank_endpoint_joins :
    fork.beta.endpointReplayRank = fork.endpoint.endpointReplayRank ∧
      fork.beta.proof.skeleton ≠ fork.endpoint.proof.skeleton ∧
        ReductionJoin WithEndpointSkeletonReplay fork.beta fork.endpoint := by
  have equalRank : fork.beta.endpointReplayRank = fork.endpoint.endpointReplayRank := by
    have logic := congrArg (fun reading => reading.1) beta_reads
    have conversions := congrArg (fun reading => reading.2.1) beta_reads
    exact Prod.ext (Prod.ext (congrArg sizeOf logic)
      ((fork.branch_cutFree true).trans (fork.branch_cutFree false).symm)) conversions
  have unequal : fork.beta.proof.skeleton ≠ fork.endpoint.proof.skeleton := by
    intro same
    have decoded := (congrArg (fun reading => reading.2.2) beta_reads).symm.trans same
    have arguments := (Tree.fork.inj (Tree.fork.inj decoded).2).2
    have premiseFormation := (Tree.fork.inj arguments).2
    cases premiseFormation
  exact ⟨equalRank, unequal, fork.joins_of_distinctSkeleton equalRank unequal⟩

end EqualRankExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
