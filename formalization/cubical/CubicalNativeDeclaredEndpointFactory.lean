import CubicalNativeCombinedResidualExecution
import CubicalNativeEndpointLeafJoin

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Integrated.Partial.DeclaredEndpointFactory

open ScheduledRussellProducts (Small)
open RecursiveSystemTerms (pack)
open NativeJudgement.StepSearch (Inspection)
open LexicalRussell.Direct.SyntaxKey (Tree)
open RecursiveSystemTerms.DependentNat.Unified.CombinedResidualExecution (rank rank_eq)

set_option maxHeartbeats 1600000

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

/-- Exactly the three witnessed endpoint repairs already accepted by
    the original boundary relation. This tag is retained by the factory. -/
inductive Replay : NativeCutProof s → NativeCutProof s → Type 1 where
  | tree {first next : NativeCutProof s} (step : EndpointTreeReplay first next) : Replay first next
  | conversion {first next : NativeCutProof s} (step : EndpointConversionReplay first next) : Replay first next
  | skeleton {first next : NativeCutProof s} (step : EndpointSkeletonReplay first next) : Replay first next

theorem Replay.reads {first next : NativeCutProof s} (move : Replay first next) :
    first.inferredMember = next.inferredMember := by
  cases move with
  | tree step => exact step.preserves_inferredMember
  | conversion step => exact step.preserves_inferredMember
  | skeleton step => exact step.preserves_inferredMember

theorem Replay.moves {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (move : Replay (pack first) (pack next)) :
    boundaryRepairs.moves first next := by
  cases move with
  | tree step => exact .inl (.inr step)
  | conversion step => exact .inr (.inl step)
  | skeleton step => exact .inr (.inr step)

/-- The old packed target is retained literally by the typed boundary
    answer obtained from its inferred reading. -/
structure Reply {A : Small c} {a : Section A} (before : NativeJudgement true s a) (target : NativeCutProof s) where
  after : NativeJudgement true s a
  edge : boundaryRepairs.moves before after
  read : pack after = target

def Replay.reply {A : Small c} {a : Section A} {before : NativeJudgement true s a}
    {target : NativeCutProof s} (move : Replay (pack before) target) : Reply before target := by
  obtain ⟨type, value, proof⟩ := target
  have same : (⟨A, a, before.formation⟩ : InferredMember c) = ⟨type, value, proof.formation⟩ := move.reads
  obtain ⟨typeEq, valueEq, _⟩ := InferredMember.mk.inj same
  cases typeEq
  cases eq_of_heq valueEq
  exact ⟨proof, move.moves, rfl⟩

private inductive NatComparison (first next : Nat) : Type where
  | less (read : first < next)
  | greater (read : next < first)
  | equal (read : first = next)

private def compareNat (first next : Nat) : NatComparison first next :=
  if less : first < next then .less less
  else if greater : next < first then .greater greater
  else .equal (Nat.le_antisymm (Nat.le_of_not_gt greater) (Nat.le_of_not_gt less))

private abbrev logical (proof : NativeCutProof s) := (rank proof).1.1.1

private theorem logical_exact (proof : NativeCutProof s) : logical proof = sizeOf proof.proof.tree :=
  congrArg (fun value => value.1.1.1) (rank_eq proof)

/-- The selection distinguishes a direct ordered fork from a pair
    of actual repairs to the shared supplied leaf, and from equality
    of the two original leaf proofs. -/
inductive Decision (fork : DeclaredEndpointFork s) : Type 1 where
  | ordered (fromBeta : Bool) (move : Replay (fork.branch fromBeta) (fork.branch (!fromBeta)))
  | joined (tie : fork.beta.endpointSkeletonRank = fork.endpoint.endpointSkeletonRank)
      (left : Replay fork.beta fork.commonLeaf) (right : Replay fork.endpoint fork.commonLeaf)
  | literal (tie : fork.beta.endpointSkeletonRank = fork.endpoint.endpointSkeletonRank)
      (same : fork.beta = fork.endpoint)

private theorem oldRank_eq (fork : DeclaredEndpointFork s)
    (size : sizeOf fork.beta.proof.tree = sizeOf fork.endpoint.proof.tree)
    (conversions : fork.beta.proof.conversionCount = fork.endpoint.proof.conversionCount) :
    fork.beta.endpointReplayRank = fork.endpoint.endpointReplayRank :=
  Prod.ext (Prod.ext size ((fork.branch_cutFree true).trans (fork.branch_cutFree false).symm)) conversions

private theorem leaf_min (tree : NativeJudgement.RuleTree) :
    sizeOf (NativeJudgement.RuleTree.node .leaf []) ≤ sizeOf tree := by
  cases tree with
  | node rule children =>
    cases rule <;> cases children <;> simp [NativeJudgement.RuleTree.node.sizeOf_spec] <;> omega

private def betaToLeafTree (fork : DeclaredEndpointFork s)
    (less : sizeOf fork.commonLeaf.proof.tree < sizeOf fork.beta.proof.tree) : Replay fork.beta fork.commonLeaf :=
  .tree (.witnessed fork.suppliedBoundary true less)

private def endpointToLeafTree (fork : DeclaredEndpointFork s)
    (less : sizeOf fork.commonLeaf.proof.tree < sizeOf fork.endpoint.proof.tree) : Replay fork.endpoint fork.commonLeaf := by
  have exactLess : sizeOf (fork.suppliedBody.branch (!false)).proof.tree < sizeOf (fork.suppliedBody.branch false).proof.tree := by
    change sizeOf fork.suppliedBody.beta.proof.tree < sizeOf fork.endpoint.proof.tree
    rwa [fork.suppliedBody_beta]
  have replay := EndpointTreeReplay.witnessed fork.suppliedBody false exactLess
  change EndpointTreeReplay fork.endpoint fork.suppliedBody.beta at replay
  exact .tree (fork.suppliedBody_beta ▸ replay)

private def betaToLeafConversions (fork : DeclaredEndpointFork s)
    (same : sizeOf fork.beta.proof.tree = sizeOf fork.commonLeaf.proof.tree)
    (less : fork.commonLeaf.proof.conversionCount < fork.beta.proof.conversionCount) :
    Replay fork.beta fork.commonLeaf :=
  .conversion (.witnessed fork.suppliedBoundary true same less)

private def endpointToLeafConversions (fork : DeclaredEndpointFork s)
    (same : sizeOf fork.endpoint.proof.tree = sizeOf fork.commonLeaf.proof.tree)
    (less : fork.commonLeaf.proof.conversionCount < fork.endpoint.proof.conversionCount) :
    Replay fork.endpoint fork.commonLeaf := by
  have exactSize : sizeOf (fork.suppliedBody.branch false).proof.tree = sizeOf (fork.suppliedBody.branch (!false)).proof.tree := by
    change sizeOf fork.endpoint.proof.tree = sizeOf fork.suppliedBody.beta.proof.tree
    rwa [fork.suppliedBody_beta]
  have exactLess : (fork.suppliedBody.branch (!false)).proof.conversionCount <
      (fork.suppliedBody.branch false).proof.conversionCount := by
    change fork.suppliedBody.beta.proof.conversionCount < fork.endpoint.proof.conversionCount
    rwa [fork.suppliedBody_beta]
  have replay := EndpointConversionReplay.witnessed fork.suppliedBody false exactSize exactLess
  change EndpointConversionReplay fork.endpoint fork.suppliedBody.beta at replay
  exact .conversion (fork.suppliedBody_beta ▸ replay)

private def tie (fork : DeclaredEndpointFork s)
    (tree : sizeOf fork.beta.proof.tree = sizeOf fork.endpoint.proof.tree)
    (conversion : fork.beta.proof.conversionCount = fork.endpoint.proof.conversionCount)
    (skeleton : fork.beta.proof.skeleton.number = fork.endpoint.proof.skeleton.number) :
    Decision fork :=
  let sameRank := oldRank_eq fork tree conversion
  have same : fork.beta.endpointSkeletonRank = fork.endpoint.endpointSkeletonRank := Prod.ext sameRank skeleton
  if smaller : logical fork.commonLeaf < logical fork.beta then
    have less : sizeOf fork.commonLeaf.proof.tree < sizeOf fork.beta.proof.tree :=
      (logical_exact fork.commonLeaf ▸ logical_exact fork.beta ▸ smaller)
    .joined same (betaToLeafTree fork less) (endpointToLeafTree fork (tree ▸ less))
  else
    have floor : sizeOf fork.beta.proof.tree = sizeOf fork.commonLeaf.proof.tree := by
      have upper := Nat.le_of_not_gt smaller
      rw [logical_exact fork.beta, logical_exact fork.commonLeaf] at upper
      have lower := leaf_min fork.beta.proof.tree
      rw [fork.commonLeaf_tree]
      exact Nat.le_antisymm (fork.commonLeaf_tree ▸ upper) lower
    if residual : 0 < fork.beta.proof.conversionCount then
      have less : fork.commonLeaf.proof.conversionCount < fork.beta.proof.conversionCount :=
        fork.commonLeaf_conversions.symm ▸ residual
      .joined same (betaToLeafConversions fork floor less)
        (endpointToLeafConversions fork (tree ▸ floor) (conversion ▸ less))
    else
      have clean : fork.beta.proof.conversionCount = 0 := by omega
      .literal same (fork.literal_eq_at_leaf_floor (floor.trans (congrArg sizeOf fork.commonLeaf_tree))
        clean sameRank (Tree.number_inj skeleton))

/-- Compute the exact original boundary repair at a checked declared
    fork. Both branches have no explicit cuts. The remaining three
    coordinates are compared in the native priority order. -/
def decide (fork : DeclaredEndpointFork s) : Decision fork :=
  match compareNat (logical fork.beta) (logical fork.endpoint) with
  | .less smaller =>
    .ordered false (.tree (.witnessed fork false (logical_exact fork.beta ▸ logical_exact fork.endpoint ▸ smaller)))
  | .greater smaller =>
    .ordered true (.tree (.witnessed fork true (logical_exact fork.beta ▸ logical_exact fork.endpoint ▸ smaller)))
  | .equal sameLogical =>
    have sameTree : sizeOf fork.beta.proof.tree = sizeOf fork.endpoint.proof.tree :=
      (logical_exact fork.beta).symm.trans (sameLogical.trans (logical_exact fork.endpoint))
    match compareNat fork.beta.proof.conversionCount fork.endpoint.proof.conversionCount with
    | .less smaller => .ordered false (.conversion (.witnessed fork false sameTree.symm smaller))
    | .greater smaller => .ordered true (.conversion (.witnessed fork true sameTree smaller))
    | .equal sameConversions =>
      match compareNat fork.beta.proof.skeleton.number fork.endpoint.proof.skeleton.number with
      | .less smaller => .ordered false (.skeleton (.witnessed fork false (oldRank_eq fork sameTree sameConversions).symm smaller))
      | .greater smaller => .ordered true (.skeleton (.witnessed fork true (oldRank_eq fork sameTree sameConversions) smaller))
      | .equal sameSkeleton => tie fork sameTree sameConversions sameSkeleton

structure Target (source : NativeCutProof s) where
  next : NativeCutProof s
  move : Replay source next

/-- Pick the actual replay available on the requested arm of this
    certified fork. The equality case and the smaller ordered branch
    carry no replay from this witness. -/
def Decision.select {fork : DeclaredEndpointFork s} (decision : Decision fork) (fromBeta : Bool) :
    Option (Target (fork.branch fromBeta)) :=
  match decision with
  | .ordered direction move =>
    if same : direction = fromBeta then some ⟨fork.branch (!direction), same ▸ move⟩ else none
  | .joined _ beta endpoint =>
    match fromBeta with
    | true => some ⟨fork.commonLeaf, beta⟩
    | false => some ⟨fork.commonLeaf, endpoint⟩
  | .literal _ _ => none

/-- A checked source bracket and a literal read of one reached reduct.
    No boundary repair edge or semantic rank decision is supplied. -/
structure Reached {A : Small c} {a : Section A} (before : NativeJudgement true s a) where
  fork : DeclaredEndpointFork s
  fromBeta : Bool
  read : pack before = fork.branch fromBeta

def Reached.beta (fork : DeclaredEndpointFork s) : Reached fork.beta.proof :=
  ⟨fork, true, rfl⟩

def Reached.endpoint (fork : DeclaredEndpointFork s) : Reached fork.endpoint.proof :=
  ⟨fork, false, rfl⟩

variable {A : Small c} {a : Section A} {before : NativeJudgement true s a}

/-- From the attached checked source bracket, construct the actual
    typed original boundary inspection. A local tie or a losing
    orientation does not assert that other sources cannot repair it. -/
def Reached.select (witness : Reached before) : Option (NativeJudgement.StepSearch.Inspection boundaryRepairs.moves before) :=
  (Decision.select (decide witness.fork) witness.fromBeta).map fun (next : Target (witness.fork.branch witness.fromBeta)) =>
    let move : Replay (pack before) next.next := witness.read.symm ▸ next.move
    let result := move.reply
    .found ⟨result.after, result.edge⟩


/-- The inspected target is the exact issued proof, not merely an
    inferred-member equivalent reduction. -/
theorem Reached.select_read (witness : Reached before) {next : Target (witness.fork.branch witness.fromBeta)}
    (issued : Decision.select (decide witness.fork) witness.fromBeta = some next) :
    ∃ result : {after // boundaryRepairs.moves before after},
      witness.select = some (.found result) ∧ pack result.val = next.next := by
  unfold Reached.select
  rw [issued]
  let move : Replay (pack before) next.next := witness.read.symm ▸ next.move
  exact ⟨⟨move.reply.after, move.reply.edge⟩, rfl, move.reply.read⟩

section Retagged

open DependentPaths (Ambient endpointSite)
open FormationCompiler (Derivation)

variable {family : Ambient c}
    (formation : Derivation _ family) (value : Section family)
    (presented : ∀ side, Derivation c (family.reindex (endpointSite c side)))
    (side : Bool) (code : MixedSubstitution.Code c s.dimension (endpointSite c side))

/-- The original supplied-but-retagged endpoint is actually accepted
    by the executable factory, which selects its checked beta arm
    by the conversion-count comparison. -/
theorem retagged_endpoint_selected :
    let fork := suppliedRetaggedFork formation value presented side code
    ∃ result : {after // boundaryRepairs.moves fork.endpoint.proof after},
      (Reached.endpoint fork).select = some (.found result) ∧ pack result.val = fork.beta := by
  let fork := suppliedRetaggedFork formation value presented side code
  have trees : fork.beta.proof.tree = fork.endpoint.proof.tree := rfl
  have sameLogical : logical fork.beta = logical fork.endpoint :=
    (logical_exact fork.beta).trans ((congrArg sizeOf trees).trans (logical_exact fork.endpoint).symm)
  have compareTree : compareNat (logical fork.beta) (logical fork.endpoint) = .equal sameLogical := by
    unfold compareNat
    rw [dite_eq_right (fun smaller => (Nat.ne_of_lt smaller) sameLogical),
      dite_eq_right (fun smaller => (Nat.ne_of_gt smaller) sameLogical)]
  have smaller : fork.beta.proof.conversionCount < fork.endpoint.proof.conversionCount := Nat.zero_lt_succ 0
  have compareConversions : compareNat fork.beta.proof.conversionCount fork.endpoint.proof.conversionCount =
      .less smaller := by
    exact dite_eq_left smaller
  apply (Reached.endpoint fork).select_read (next := ⟨fork.beta, .conversion (.witnessed fork false rfl smaller)⟩)
  change (decide fork).select false = _
  unfold decide
  rw [compareTree, compareConversions]
  rfl

end Retagged

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Integrated.Partial.DeclaredEndpointFactory
