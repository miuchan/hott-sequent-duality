import CubicalNativeKanWallForks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open DependentPaths (computedEndpoints endpointSite)
open ScheduledRussellProducts (Small)
open NativeJudgement (Rule RuleTree)
open LexicalRussell.Direct.SyntaxKey (Tree)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

namespace DeclaredEndpointFork

variable (fork : DeclaredEndpointFork s)

/-- Keep the original checked line, replacing only the presentations
of its already accepted endpoints by supplied proofs. -/
def suppliedBoundary : DeclaredEndpointFork s :=
  { fork with
    boundary := fun side => .supplied (.pull fork.body.formation (endpointSite c side)) (fork.ends side)
    exactEndpoint := rfl }

/-- Keep the original checked endpoints, but supply the existing body
section at its literal formation. -/
def suppliedBody : DeclaredEndpointFork s :=
  { fork with
    body := .supplied fork.body.formation fork.value
    exactEndpoint := fork.exactEndpoint }

def commonLeaf : NativeCutProof s := fork.suppliedBoundary.endpoint

theorem suppliedBoundary_beta : fork.suppliedBoundary.beta = fork.beta := rfl

theorem suppliedBody_endpoint : fork.suppliedBody.endpoint = fork.endpoint := rfl

/-- The two auxiliary forks have one literally identical leaf. The
checked boundary equation identifies the two section indices before
the proof terms are compared. -/
theorem suppliedBody_beta : fork.suppliedBody.beta = fork.commonLeaf := by
  have same : (computedEndpoints fork.value fork.side) = fork.ends fork.side :=
    section_eq_of_member (fork.fit fork.side)
  exact congrArg (fun sectionValue => NativeCutProof.mk _ sectionValue
    (NativeJudgement.supplied (.pull fork.body.formation (endpointSite c fork.side)) sectionValue))
    same

theorem commonLeaf_tree : fork.commonLeaf.proof.tree = .node .leaf [] := rfl

theorem commonLeaf_conversions : fork.commonLeaf.proof.conversionCount = 0 := rfl

theorem commonLeaf_cuts : fork.commonLeaf.proof.explicitCuts = 0 := rfl

end DeclaredEndpointFork

private theorem leaf_size_le (tree : NativeJudgement.RuleTree) :
    sizeOf (NativeJudgement.RuleTree.node .leaf []) ≤ sizeOf tree := by
  cases tree with
  | node rule premises =>
    have listSize : 1 ≤ sizeOf premises := by
      cases premises <;> simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;> omega
    have ruleSize : sizeOf rule = sizeOf NativeJudgement.Rule.leaf := by cases rule <;> rfl
    simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.nil.sizeOf_spec, ruleSize]
    omega

private theorem replay_by_two_ranks (fork : DeclaredEndpointFork s) (fromBeta : Bool)
    (smaller : sizeOf (fork.branch (!fromBeta)).proof.tree < sizeOf (fork.branch fromBeta).proof.tree ∨
      (sizeOf (fork.branch fromBeta).proof.tree = sizeOf (fork.branch (!fromBeta)).proof.tree ∧
        (fork.branch (!fromBeta)).proof.conversionCount < (fork.branch fromBeta).proof.conversionCount)) :
    WithRankedKanWalls (fork.branch fromBeta) (fork.branch (!fromBeta)) := by
  rcases smaller with tree | ⟨same, conversions⟩
  · exact .inl (.inl (EndpointTreeReplay.witnessed fork fromBeta tree).contextual)
  · exact .inl (.inl (EndpointConversionReplay.witnessed fork fromBeta same conversions).contextual)

theorem DeclaredEndpointFork.beta_to_leaf_above_minimum (fork : DeclaredEndpointFork s)
    (larger : sizeOf fork.commonLeaf.proof.tree < sizeOf fork.beta.proof.tree ∨ 0 < fork.beta.proof.conversionCount) :
    WithRankedKanWalls fork.beta fork.commonLeaf := by
  have lower : sizeOf fork.commonLeaf.proof.tree ≤ sizeOf fork.beta.proof.tree := by
    rw [fork.commonLeaf_tree]
    exact leaf_size_le _
  apply replay_by_two_ranks fork.suppliedBoundary true
  change sizeOf fork.commonLeaf.proof.tree < sizeOf fork.beta.proof.tree ∨
    (sizeOf fork.beta.proof.tree = sizeOf fork.commonLeaf.proof.tree ∧
      fork.commonLeaf.proof.conversionCount < fork.beta.proof.conversionCount)
  rw [fork.commonLeaf_conversions]
  omega

theorem DeclaredEndpointFork.endpoint_to_leaf_above_minimum (fork : DeclaredEndpointFork s)
    (larger : sizeOf fork.commonLeaf.proof.tree < sizeOf fork.endpoint.proof.tree ∨ 0 < fork.endpoint.proof.conversionCount) :
    WithRankedKanWalls fork.endpoint fork.commonLeaf := by
  have lower : sizeOf fork.commonLeaf.proof.tree ≤ sizeOf fork.endpoint.proof.tree := by
    rw [fork.commonLeaf_tree]
    exact leaf_size_le _
  have shadow : WithRankedKanWalls fork.suppliedBody.endpoint fork.suppliedBody.beta := by
    apply replay_by_two_ranks fork.suppliedBody false
    change sizeOf fork.suppliedBody.beta.proof.tree < sizeOf fork.endpoint.proof.tree ∨
      (sizeOf fork.endpoint.proof.tree = sizeOf fork.suppliedBody.beta.proof.tree ∧
        fork.suppliedBody.beta.proof.conversionCount < fork.endpoint.proof.conversionCount)
    rw [fork.suppliedBody_beta, fork.commonLeaf_conversions]
    omega
  rwa [fork.suppliedBody_endpoint, fork.suppliedBody_beta] at shadow

/-- A full-rank tie above the supplied leaf is not an obstruction:
two real companion forks supply the common target, without comparing
or erasing the proof-relevant conversion payloads. -/
theorem DeclaredEndpointFork.joins_tiedRank_above_leaf (fork : DeclaredEndpointFork s)
    (tie : fork.beta.endpointReplayRank = fork.endpoint.endpointReplayRank)
    (larger : sizeOf fork.commonLeaf.proof.tree < sizeOf fork.beta.proof.tree ∨ 0 < fork.beta.proof.conversionCount) :
    ReductionJoin WithRankedKanWalls fork.beta fork.endpoint := by
  have tree := congrArg (fun rank : (Nat × Nat) × Nat => rank.1.1) tie
  have conversions := congrArg Prod.snd tie
  change sizeOf fork.beta.proof.tree = sizeOf fork.endpoint.proof.tree at tree
  change fork.beta.proof.conversionCount = fork.endpoint.proof.conversionCount at conversions
  have largerEndpoint : sizeOf fork.commonLeaf.proof.tree < sizeOf fork.endpoint.proof.tree ∨
      0 < fork.endpoint.proof.conversionCount := by
    rwa [tree, conversions] at larger
  exact ⟨fork.commonLeaf, .single (fork.beta_to_leaf_above_minimum larger),
    .single (fork.endpoint_to_leaf_above_minimum largerEndpoint)⟩

private abbrev leaf : RuleTree := .node .leaf []

private theorem children_increase_tree_size (rule : Rule) (head : RuleTree) (tail : List RuleTree) :
    sizeOf leaf < sizeOf (RuleTree.node rule (head :: tail)) := by
  have tailSize : 1 ≤ sizeOf tail := by
    cases tail <;> simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;> omega
  have ruleSize : sizeOf rule = sizeOf Rule.leaf := by cases rule <;> rfl
  simp only [RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec, ruleSize]
  omega

private theorem minimum_tree_is_leaf {A : Small c} {a : Section A}
    (proof : NativeJudgement mode s a) (small : sizeOf proof.tree ≤ sizeOf leaf) : proof.tree = leaf := by
  induction proof
  case supplied => rfl
  case «variable» => rfl
  case substitute ih => exact ih small
  case convert ih => exact ih small
  all_goals
    exact (Nat.not_lt_of_ge small (children_increase_tree_size _ _ _)).elim

private theorem allowCuts_preserves_tree {A : Small c} {a : Section A} (proof : NativeJudgement false s a) :
    proof.allowCuts.tree = proof.tree := by
  rw [← proof.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate]

private theorem cast_allowCuts_count {A : Small c} {first next : Section A}
    (same : first = next) (proof : NativeJudgement false s first) :
    (same ▸ proof : NativeJudgement false s next).allowCuts.conversionCount = proof.allowCuts.conversionCount := by
  subst next
  rfl

private theorem specialized_leaf_eq_supplied {old : Presheaf.{0}} {source : Telescope old count}
    {A : Small old} {a : Section A} (body : NativeJudgement false source a) (change : Map c old)
    (small : sizeOf (body.eliminateAlong s change).allowCuts.tree ≤ sizeOf leaf)
    (noConvert : (body.eliminateAlong s change).allowCuts.conversionCount = 0) :
    (body.eliminateAlong s change).allowCuts =
      NativeJudgement.supplied (.pull body.formation change) (a.pull change) := by
  have sourceLeaf := minimum_tree_is_leaf (body.eliminateAlong s change).allowCuts small
  rw [allowCuts_preserves_tree, NativeJudgement.eliminateAlong_tree] at sourceLeaf
  cases body
  case supplied => rfl
  case «variable» => rfl
  case substitute impossible => contradiction
  case convert =>
    simp only [NativeJudgement.eliminateAlong, cast_allowCuts_count, NativeJudgement.allowCuts,
      NativeJudgement.conversionCount] at noConvert
    omega
  all_goals cases sourceLeaf

private theorem leaf_skeleton_tie_rigid {A : Small c} {a : Section A}
    (proof : NativeJudgement false s a)
    (small : sizeOf proof.allowCuts.tree ≤ sizeOf leaf)
    (noConvert : proof.allowCuts.conversionCount = 0)
    (same : proof.allowCuts.skeleton = (NativeJudgement.supplied (cuts := true) (scope := s) proof.formation a).skeleton) :
    proof.allowCuts = NativeJudgement.supplied proof.formation a := by
  have sourceLeaf := minimum_tree_is_leaf proof.allowCuts small
  rw [allowCuts_preserves_tree] at sourceLeaf
  cases proof
  case supplied => rfl
  case substitute impossible => contradiction
  case convert =>
    simp only [NativeJudgement.allowCuts, NativeJudgement.conversionCount] at noConvert
    omega
  case «variable» =>
    have choice := (Tree.fork.inj same).1
    cases choice
  all_goals cases sourceLeaf

/-- At the least unconverted logical leaf, a full skeleton tie forces
literal equality. The beta arm is supplied by mixed specialization.
The only other possible unconverted leaf, a declared variable, would
have a different skeleton. -/
theorem DeclaredEndpointFork.literal_eq_at_leaf_floor (fork : DeclaredEndpointFork s)
    (tree : sizeOf fork.beta.proof.tree = sizeOf (RuleTree.node .leaf []))
    (noConvert : fork.beta.proof.conversionCount = 0)
    (tie : fork.beta.endpointReplayRank = fork.endpoint.endpointReplayRank)
    (skeleton : fork.beta.proof.skeleton = fork.endpoint.proof.skeleton) :
    fork.beta = fork.endpoint := by
  have betaLiteral : fork.beta = fork.commonLeaf := by
    have exact := specialized_leaf_eq_supplied fork.body (endpointSite c fork.side) (Nat.le_of_eq tree) noConvert
    exact (congrArg (NativeCutProof.mk _ _) exact).trans fork.suppliedBody_beta
  have minimum := congrArg (fun rank : (Nat × Nat) × Nat => rank.1.1) tie
  have conversion := congrArg Prod.snd tie
  change sizeOf fork.beta.proof.tree = sizeOf fork.endpoint.proof.tree at minimum
  change fork.beta.proof.conversionCount = fork.endpoint.proof.conversionCount at conversion
  have endpointTree : sizeOf (fork.boundary fork.side).allowCuts.tree ≤ sizeOf leaf :=
    Nat.le_of_eq (minimum.symm.trans tree)
  have endpointConversion : (fork.boundary fork.side).allowCuts.conversionCount = 0 :=
    conversion.symm.trans noConvert
  have sameSkeleton : (fork.boundary fork.side).allowCuts.skeleton =
      (NativeJudgement.supplied (cuts := true) (scope := s)
        (fork.boundary fork.side).formation (fork.ends fork.side)).skeleton := by
    rw [betaLiteral] at skeleton
    rw [fork.exactEndpoint]
    exact skeleton.symm
  have declaredLiteral := leaf_skeleton_tie_rigid (fork.boundary fork.side) endpointTree endpointConversion sameSkeleton
  have endpointLiteral : fork.endpoint = fork.commonLeaf := by
    apply congrArg (NativeCutProof.mk _ _)
    rw [declaredLiteral, fork.exactEndpoint]
    rfl
  exact betaLiteral.trans endpointLiteral.symm

/-- Equal logical size, cut count, conversion count, and constructor
skeleton do not require a further lexical ordering to join a genuine
declared endpoint fork. -/
theorem DeclaredEndpointFork.joins_fullRankTie (fork : DeclaredEndpointFork s)
    (tie : fork.beta.endpointSkeletonRank = fork.endpoint.endpointSkeletonRank) :
    ReductionJoin WithRankedKanWalls fork.beta fork.endpoint := by
  have rank := congrArg Prod.fst tie
  have skeleton : fork.beta.proof.skeleton = fork.endpoint.proof.skeleton :=
    Tree.number_inj (congrArg Prod.snd tie)
  by_cases larger : sizeOf fork.commonLeaf.proof.tree < sizeOf fork.beta.proof.tree ∨
      0 < fork.beta.proof.conversionCount
  · exact fork.joins_tiedRank_above_leaf rank larger
  · have bound : sizeOf leaf ≤ sizeOf fork.beta.proof.tree := leaf_size_le fork.beta.proof.tree
    rw [fork.commonLeaf_tree] at larger
    have upper : sizeOf fork.beta.proof.tree ≤ sizeOf leaf :=
      Nat.le_of_not_gt (fun smaller => larger (.inl smaller))
    have betaTree := Nat.le_antisymm upper bound
    have copies : fork.beta.proof.conversionCount = 0 := by omega
    have same := fork.literal_eq_at_leaf_floor betaTree copies rank skeleton
    exact ⟨fork.beta, .refl _, same ▸ ReductionPath.refl _⟩

/-- Every witnessed pair of declared beta and endpoint branches is now
joinable in the existing combined native relation, including ties in
all four rank coordinates. -/
theorem DeclaredEndpointFork.joins_in_rankedKanWalls (fork : DeclaredEndpointFork s) :
    ReductionJoin WithRankedKanWalls fork.beta fork.endpoint := by
  by_cases size : sizeOf fork.beta.proof.tree = sizeOf fork.endpoint.proof.tree
  · by_cases conversions : fork.beta.proof.conversionCount = fork.endpoint.proof.conversionCount
    · have oldRank : fork.beta.endpointReplayRank = fork.endpoint.endpointReplayRank :=
        Prod.ext (Prod.ext size ((fork.branch_cutFree true).trans (fork.branch_cutFree false).symm)) conversions
      by_cases shape : fork.beta.proof.skeleton = fork.endpoint.proof.skeleton
      · exact fork.joins_fullRankTie (Prod.ext oldRank (congrArg Tree.number shape))
      · exact (fork.joins_of_distinctSkeleton oldRank shape).map (after := WithRankedKanWalls) id (fun edge => Or.inl edge)
    · exact (fork.joins_of_rank (.inr ⟨size, conversions⟩)).map id (fun move => .inl (.inl move))
  · exact (fork.joins_of_rank (.inl size)).map id (fun move => .inl (.inl move))


namespace DistinctIsoEndpoints

open DependentPaths (Ambient computedEndpoints endpointPosition endpointSite)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin)

private def swap : Bool → Nat → Nat
  | false, 0 => 1
  | false, 1 => 0
  | true, 2 => 3
  | true, 3 => 2
  | _, value => value

private theorem swap_twice (side : Bool) (value : Nat) : swap side (swap side value) = value := by
  cases side <;> (rcases value with _ | _ | _ | _ | value <;> rfl)

private def swapMap (side : Bool) :
    FamilyMap fibrantNat.family.projection fibrantNat.family.projection (Map.identityMap terminal) where
  value := ⟨fun value => ⟨value.1, swap side value.2⟩, fun _ _ => rfl⟩
  over _ := rfl

private def swapIso (side : Bool) : FibrantIso fibrantNat fibrantNat where
  forward := swapMap side
  backward := swapMap side
  backward_forward value := Sigma.ext rfl (heq_of_eq (swap_twice side value.2))
  forward_backward value := Sigma.ext rfl (heq_of_eq (swap_twice side value.2))
  forward_preserves := by intro d box allowed; rfl
  backward_preserves := by intro d box allowed; rfl

private abbrev site := Telescope.empty terminal
private def forget : Map (intervalProduct terminal) terminal := ⟨fun _ => (), fun _ _ => rfl⟩
private abbrev family : Ambient terminal := fibrantNat.reindex forget
private def seven : Section family := ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def ambientIso (side : Bool) : FibrantIso family family :=
  (swapIso side).reindex forget

private def endpointIso (side atEnd : Bool) : FibrantIso
    (family.reindex (endpointSite terminal atEnd)) (family.reindex (endpointSite terminal atEnd)) :=
  (ambientIso side).reindex (endpointSite terminal atEnd)

private def body : NativeJudgement false site.dimension seven :=
  .convert (.given family) (ambientIso false) (.supplied (.given family) seven)

private def boundary (side : Bool) : NativeJudgement false site (computedEndpoints seven side) :=
  .convert (.pull (.given family) (endpointSite terminal side)) (endpointIso true side)
    (.supplied (.pull (.given family) (endpointSite terminal side)) (computedEndpoints seven side))

private def code : MixedSubstitution.Code terminal site.dimension (endpointSite terminal false) :=
  .dimension (.parameters (Map.identityMap terminal)) (endpointPosition terminal false)

private def fork : DeclaredEndpointFork site where
  family := family
  value := seven
  ends := computedEndpoints seven
  body := body
  boundary := boundary
  fit _ := rfl
  side := false
  exactEndpoint := rfl
  code := code

private def betaLiteral : NativeCutProof site :=
  ⟨_, _, (NativeJudgement.convert (.pull (.given family) (endpointSite terminal false))
    (endpointIso false false)
    (NativeJudgement.supplied (.pull (.given family) (endpointSite terminal false))
      (computedEndpoints seven false)) : NativeJudgement false site _).allowCuts⟩

private theorem beta_eq : fork.beta = betaLiteral := by
  change NativeCutProof.mk _ _ (body.eliminateAlong site (endpointSite terminal false)).allowCuts = _
  simp only [body, NativeJudgement.eliminateAlong]
  rfl

private def headIso {A : Small terminal} {a : Section A} (proof : NativeJudgement true site a) :
    Option (Σ source : Small terminal, Σ target : Small terminal, FibrantIso source target) :=
  match proof with
  | .convert _ iso _ => some ⟨_, _, iso⟩
  | _ => none

private theorem different_payload : fork.beta ≠ fork.endpoint := by
  intro same
  rw [beta_eq] at same
  have observed := Option.some.inj (congrArg (fun packed : NativeCutProof site => headIso packed.proof) same)
  have innermost := eq_of_heq (Sigma.mk.inj observed).2
  have isos : endpointIso false false = endpointIso true false := eq_of_heq (Sigma.mk.inj innermost).2
  have zeroIndex := congrArg (fun iso : FibrantIso (family.reindex (endpointSite terminal false))
      (family.reindex (endpointSite terminal false)) => (iso.forward.value.apply (d := 0) ⟨(), (0 : Nat)⟩).2) isos
  exact Nat.noConfusion zeroIndex

theorem actual_fullRankTie_distinct_isos_join :
    DeclaredPathRoot fork.redex fork.cut ∧ DeclaredPathRoot fork.redex fork.endpoint ∧
    fork.beta.endpointSkeletonRank = fork.endpoint.endpointSkeletonRank ∧
    fork.beta.proof.skeleton = fork.endpoint.proof.skeleton ∧
    fork.beta.inferredMember = fork.endpoint.inferredMember ∧
    fork.beta ≠ fork.endpoint ∧ ReductionJoin WithRankedKanWalls fork.beta fork.endpoint := by
  have tied : fork.beta.endpointSkeletonRank = fork.endpoint.endpointSkeletonRank := by rw [beta_eq]; rfl
  have skeleton : fork.beta.proof.skeleton = fork.endpoint.proof.skeleton := by rw [beta_eq]; rfl
  exact ⟨fork.beta_step, fork.endpoint_step, tied, skeleton,
    (fork.branch_same_inferred true).symm.trans (fork.branch_same_inferred false),
    different_payload, fork.joins_fullRankTie tied⟩

end DistinctIsoEndpoints

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
