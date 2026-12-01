import CubicalNativeBoundaryComputation
import CubicalNativeOrdinarySpecializationReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open LexicalRussell.Direct.CutSource (wallWeight wallWeight_lt_at)
open ScheduledRussellProducts (Small)

/-- Count exactly the explicit conversion premises discarded by the
logical tree, including conversions in dependent endpoint and wall tables. -/
def conversionCount :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
      NativeJudgement true s a → Nat
  | _, _, _, _, _, .supplied _ _ | _, _, _, _, _, .variable _ _ => 0
  | _, _, _, _, _, .lambda _ body | _, _, _, _, _, .first _ body | _, _, _, _, _, .second _ body
  | _, _, _, _, _, .substitute _ _ body | _, _, _, _, _, .path body
  | _, _, _, _, _, .pathApply _ _ body _ | _, _, _, _, _, .unglue _ body => conversionCount body
  | _, _, _, _, _, .convert _ _ body => conversionCount body + 1
  | _, _, _, _, _, .apply _ left right | _, _, _, _, _, .pair _ left right
  | _, _, _, _, _, .glue _ left right _ | _, _, _, _, _, .russell _ left right =>
    conversionCount left + conversionCount right
  | _, _, _, _, _, .pathAt ends body _ =>
    conversionCount (ends false) + conversionCount (ends true) + conversionCount body
  | _, _, _, _, _, .kan _ _ cap walls _ => conversionCount cap + wallWeight (fun i => conversionCount (walls i))

theorem CompatibleStep.decreases_conversions {roots : RootRelation}
    (decreases : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
      {first next : NativeJudgement true s a}, roots.moves first next → next.conversionCount < first.conversionCount)
    {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (step : CompatibleStep roots first next) :
    next.conversionCount < first.conversionCount := by
  induction step
  case root edge => exact decreases edge
  case pathEndpoint body fit before after side step others ih =>
    cases side
    · have fixed := congrArg conversionCount (others true (by decide))
      simp only [conversionCount]
      omega
    · have fixed := congrArg conversionCount (others false (by decide))
      simp only [conversionCount]
      omega
  case kanWall faces ambient form cap sides base fit before after row step others ih =>
    have smaller := wallWeight_lt_at (before := fun i => (before i).conversionCount)
      (after := fun i => (after i).conversionCount) row ih (fun i different => congrArg conversionCount (others i different))
    simp only [conversionCount]
    omega
  all_goals simp only [conversionCount] <;> omega

theorem CompatibleStep.preserves_tree_and_cuts {roots : RootRelation}
    (invariant : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
      {first next : NativeJudgement true s a}, roots.moves first next →
        first.tree = next.tree ∧ first.explicitCuts = next.explicitCuts)
    {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (step : CompatibleStep roots first next) :
    first.tree = next.tree ∧ first.explicitCuts = next.explicitCuts := by
  induction step
  case root edge => exact invariant edge
  case pathEndpoint body fit before after side step others ih =>
    cases side
    · have fixed := others true (by decide)
      simp only [tree, explicitCuts, ih.1, ih.2, fixed, and_self]
    · have fixed := others false (by decide)
      simp only [tree, explicitCuts, ih.1, ih.2, fixed, and_self]
  case kanWall faces ambient form cap sides base fit before after row step others ih =>
    have component {B : Type} (measure : ∀ i, NativeJudgement true (.dimension (.face _ (faces i).face)) (sides i) → B)
        (chosen : measure row (before row) = measure row (after row)) :
        (fun i => measure i (before i)) = fun i => measure i (after i) := by
      funext i
      by_cases same : i = row
      · subst i
        exact chosen
      · rw [others i same]
    have trees := component (fun _ proof => proof.tree) ih.1
    have cuts := component (fun _ proof => proof.explicitCuts) ih.2
    simp only [tree, explicitCuts, trees, cuts, and_self]
  all_goals simp_all only [tree, explicitCuts, and_self]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open NativeJudgement (CompatibleStep)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count}

def identityPackedRoots : PackedRoots := ⟨IdentityErasure⟩

def identityRoots : NativeJudgement.RootRelation := identityPackedRoots.align

theorem IdentityErasure.contextual {first next : NativeCutProof scope} (step : IdentityErasure first next) :
    Compatible identityRoots first next :=
  identityPackedRoots.compatible step step.preserves_inferredMember

theorem identityRoots_preservesFormation : identityRoots.PreservesFormation :=
  identityPackedRoots.align_preservesFormation IdentityErasure.preserves_inferredMember

theorem Compatible.identity_invariants {first next : NativeCutProof scope}
    (step : Compatible identityRoots first next) :
    first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
    next.proof.conversionCount < first.proof.conversionCount := by
  cases step with
  | atProof move =>
    have immutable := move.preserves_tree_and_cuts (fun edge => by cases edge; exact ⟨rfl, rfl⟩)
    have smaller := move.decreases_conversions (fun edge => by
      cases edge with
      | erase body => exact Nat.lt_succ_self body.conversionCount)
    exact ⟨immutable.1, immutable.2, smaller⟩

/-- Both ordinary computation and identity erasure act in all actual
typed proof positions, alongside the original structural contractions. -/
def WithIdentityErasure (roots : NativeJudgement.RootRelation) (first next : NativeCutProof scope) : Prop :=
  ContextualComputation roots first next ∨ Compatible identityRoots first next

theorem withIdentityErasure_iff_compatible {roots : NativeJudgement.RootRelation} {first next : NativeCutProof scope} :
    WithIdentityErasure roots first next ↔ ContextualComputation (roots.union identityRoots) first next := by
  constructor
  · rintro ((structural | compute) | identity)
    · exact .inl structural
    · exact .inr (compute.weakenRoots (larger := roots.union identityRoots) (fun edge => .inl edge))
    · exact .inr (identity.weakenRoots (larger := roots.union identityRoots) (fun edge => .inr edge))
  · rintro (structural | computational)
    · exact .inl (.inl structural)
    · cases computational with
      | atProof move =>
        exact move.splitUnion.elim (fun computation => .inl (.inr (.atProof computation)))
          (fun identity => .inr (.atProof identity))

theorem withIdentityErasure_preserves_inferredMember {roots : NativeJudgement.RootRelation} (sound : roots.PreservesFormation)
    {first next : NativeCutProof scope} (step : WithIdentityErasure roots first next) :
    first.inferredMember = next.inferredMember :=
  step.elim (contextualComputation_preserves_inferredMember sound)
    (Compatible.preserves_inferredMember identityRoots_preservesFormation)

theorem withIdentityErasure_stronglyNormalizing {roots : NativeJudgement.RootRelation} (decreases : roots.DecreasesTree) :
    WellFounded (fun next first : NativeCutProof scope => WithIdentityErasure roots first next) := by
  let rank := fun (p : NativeCutProof scope) => ((sizeOf p.proof.tree, p.proof.explicitCuts), p.proof.conversionCount)
  refine Subrelation.wf ?_ (InvImage.wf rank (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel).wf)
  intro next first step
  rcases step with (structural | compute) | identity
  · cases structural with
    | atProof move =>
      apply Prod.Lex.left
      change Prod.Lex (· < ·) (· < ·) (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
        (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
      rw [move.tree_eq]
      exact Prod.Lex.right _ move.decreases
  · exact Prod.Lex.left _ _ (Prod.Lex.left _ _ (compute.decreases_tree decreases))
  · obtain ⟨tree, cuts, smaller⟩ := identity.identity_invariants
    have unchanged : (sizeOf first.proof.tree, first.proof.explicitCuts) =
        (sizeOf next.proof.tree, next.proof.explicitCuts) := Prod.ext (congrArg sizeOf tree) cuts
    change Prod.Lex (Prod.Lex (· < ·) (· < ·)) (· < ·)
      (((sizeOf next.proof.tree), next.proof.explicitCuts), next.proof.conversionCount)
      (((sizeOf first.proof.tree), first.proof.explicitCuts), first.proof.conversionCount)
    rw [unchanged]
    exact Prod.Lex.right _ smaller

def specializedBoundaryRoots : NativeJudgement.RootRelation :=
  repairedBoundaryRoots.union ordinarySpecializationReplayPackedRoots.align

theorem specializedBoundaryRoots_preservesFormation : specializedBoundaryRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation repairedBoundaryRoots_preservesFormation
    ordinarySpecializationReplay_preservesFormation

theorem specializedBoundaryRoots_decreasesTree : specializedBoundaryRoots.DecreasesTree :=
  NativeJudgement.RootRelation.union_decreasesTree repairedBoundaryRoots_decreasesTree
    ordinarySpecializationReplay_decreasesTree

theorem specializedBoundaryConversion_iff {first next : NativeCutProof scope} :
    SymmetricConversion (ContextualComputation specializedBoundaryRoots) first next ↔
      SymmetricConversion ContextualBoundaryComputation first next :=
  (ordinarySpecialization_conservative (core := repairedBoundaryRoots)
    (fun move => .inl (.inl (.inl (.inr move))))).trans repairedBoundaryConversion_iff

theorem repairedBoundary_in_specialized {first next : NativeCutProof scope}
    (step : RepairedBoundaryComputation first next) : ContextualComputation specializedBoundaryRoots first next :=
  step.imp id (fun root => root.weakenRoots (larger := specializedBoundaryRoots) Or.inl)

abbrev RepairedBoundaryWithIdentity := WithIdentityErasure (scope := scope) specializedBoundaryRoots

theorem repairedBoundaryWithIdentity_preserves_inferredMember {first next : NativeCutProof scope}
    (step : RepairedBoundaryWithIdentity first next) : first.inferredMember = next.inferredMember :=
  withIdentityErasure_preserves_inferredMember specializedBoundaryRoots_preservesFormation step

theorem repairedBoundaryWithIdentity_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof scope => RepairedBoundaryWithIdentity first next) :=
  withIdentityErasure_stronglyNormalizing specializedBoundaryRoots_decreasesTree

section GluePeaks

variable (formed : DependentGlue.Formation context)
  {whole : Section formed.input.base} {side : Section formed.input.part}
  (base : NativeJudgement false scope whole)
  (part : NativeJudgement false (.face scope formed.input.face) side)
  (fit : DependentGlue.Compatible formed.input whole side)
  (formation : base.formation = formed.base)

private def wrappedBase : NativeJudgement false scope whole :=
  .convert formed.base (FibrantIso.identity _) base

private def bareBaseProof : NativeCutProof scope := ⟨_, whole, base.allowCuts⟩

private def wrappedBaseProof : NativeCutProof scope := ⟨_, whole, (wrappedBase formed base).allowCuts⟩

include formation in
private theorem erase_wrappedBase :
    IdentityErasure (wrappedBaseProof formed base) (bareBaseProof formed base) := by
  change IdentityErasure ⟨_, _, .convert formed.base (FibrantIso.identity _) base.allowCuts⟩ ⟨_, _, base.allowCuts⟩
  have form : base.allowCuts.formation = formed.base := by
    rw [← base.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]
    exact formation
  rw [← form]
  exact .erase base.allowCuts

private theorem boundaryMove_in_identity {first next : NativeCutProof scope}
    (step : ContextualBoundaryComputation first next) : RepairedBoundaryWithIdentity first next :=
  .inl (repairedBoundary_in_specialized (boundaryComputation_in_repaired step))

include formation in
/-- Both Glue contractions of the same checked identity-converted
base are present. Erasing the recorded identity joins their targets. -/
theorem glue_identity_root_peak :
    GlueBeta (glueRedex formed (wrappedBase formed base) part fit) (wrappedBaseProof formed base) ∧
    GlueBeta (glueRedex formed (wrappedBase formed base) part fit) (bareBaseProof formed base) ∧
    ReductionJoin RepairedBoundaryWithIdentity (wrappedBaseProof formed base) (bareBaseProof formed base) := by
  exact ⟨.checked formed (wrappedBase formed base) part fit rfl, .identity formed base part fit formation,
    bareBaseProof formed base, .single (.inr (erase_wrappedBase formed base formation).contextual), .refl _⟩

include formation in
/-- Erasing the identity inside the checked Glue base and contracting
the outer unglue rule in either order gives the same native proof. -/
theorem glue_checked_erase_inside_peak :
    GlueBeta (glueRedex formed (wrappedBase formed base) part fit) (wrappedBaseProof formed base) ∧
    Compatible identityRoots (glueRedex formed (wrappedBase formed base) part fit) (glueRedex formed base part fit) ∧
    ReductionJoin RepairedBoundaryWithIdentity (wrappedBaseProof formed base) (glueRedex formed base part fit) := by
  have erase : IdentityErasure (wrappedBaseProof formed base) (bareBaseProof formed base) :=
    erase_wrappedBase formed base formation
  have inside : Compatible identityRoots (glueRedex formed (wrappedBase formed base) part fit)
      (glueRedex formed base part fit) :=
    .atProof (.unglue formed (.glueBase formed part.allowCuts fit (.root erase)))
  have plain : GlueBeta (glueRedex formed base part fit) (bareBaseProof formed base) := .checked formed base part fit formation
  exact ⟨.checked formed (wrappedBase formed base) part fit rfl, inside, bareBaseProof formed base,
    .single (.inr erase.contextual), .single (boundaryMove_in_identity plain.contextual)⟩

end GluePeaks

section ErasureDetection

open ScheduledRussellProducts (Small)

private def formedType {c : Presheaf.{0}} {s : Telescope c n} {type : Small c} {member : Section type}
    (proof : NativeJudgement true s member) : ExpectedType c :=
  ⟨type, proof.formation⟩

/-- An erasable identity requires a node whose formation coincides
with its premise's formation. This test is necessary even if the
conversion's underlying fibrant isomorphism is already the identity. -/
def hasSameFormationConversion :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {type : Small c} → {member : Section type} →
    NativeJudgement true s member → Prop
  | _, _, _, _, _, .supplied _ _ | _, _, _, _, _, .variable _ _ => False
  | _, _, _, _, _, .lambda _ body | _, _, _, _, _, .first _ body | _, _, _, _, _, .second _ body
  | _, _, _, _, _, .substitute _ _ body | _, _, _, _, _, .path body
  | _, _, _, _, _, .pathApply _ _ body _ | _, _, _, _, _, .unglue _ body => hasSameFormationConversion body
  | _, _, _, type, _, .convert goal _ child =>
    (⟨type, goal⟩ : ExpectedType _) = formedType child ∨ hasSameFormationConversion child
  | _, _, _, _, _, .apply _ left right | _, _, _, _, _, .pair _ left right
  | _, _, _, _, _, .glue _ left right _ | _, _, _, _, _, .russell _ left right =>
    hasSameFormationConversion left ∨ hasSameFormationConversion right
  | _, _, _, _, _, .pathAt ends body _ => (∃ side, hasSameFormationConversion (ends side)) ∨ hasSameFormationConversion body
  | _, _, _, _, _, .kan _ _ cap walls _ => hasSameFormationConversion cap ∨ ∃ i, hasSameFormationConversion (walls i)

theorem Compatible.identity_source_hasSameFormationConversion {first next : NativeCutProof scope}
    (step : Compatible identityRoots first next) : hasSameFormationConversion first.proof := by
  cases step with
  | atProof move =>
    induction move
    case root edge =>
      cases edge
      exact .inl rfl
    case pathEndpoint body fit before after side step others ih => exact .inl ⟨side, ih⟩
    case kanWall faces ambient form cap sides base fit before after row step others ih => exact .inr ⟨row, ih⟩
    all_goals simp only [hasSameFormationConversion]; first | assumption | exact .inl (by assumption) | exact .inr (by assumption)

private theorem treeSize_leaf_le (tree : NativeJudgement.RuleTree) :
    sizeOf (NativeJudgement.RuleTree.node .leaf []) ≤ sizeOf tree := by
  cases tree with
  | node rule premises =>
    have listSize : 1 ≤ sizeOf premises := by
      cases premises <;> simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;> omega
    have ruleSize : sizeOf rule = sizeOf NativeJudgement.Rule.leaf := by cases rule <;> rfl
    simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.nil.sizeOf_spec, ruleSize]
    omega

theorem terminalWithIdentity_of_leaf {roots : NativeJudgement.RootRelation} (decreases : roots.DecreasesTree)
    {proof : NativeCutProof scope} (noCuts : proof.proof.explicitCuts = 0) (leaf : proof.proof.tree = .node .leaf [])
    (noIdentity : ¬ hasSameFormationConversion proof.proof) (next : NativeCutProof scope) :
    ¬ WithIdentityErasure roots proof next := by
  rintro ((structural | principal) | identity)
  · cases structural with
    | atProof move => exact (NativeJudgement.InnermostCut.terminal_iff _).mpr noCuts _ move
  · have smaller := principal.decreases_tree decreases
    rw [leaf] at smaller
    exact (Nat.not_lt_of_ge (treeSize_leaf_le next.proof.tree)) smaller
  · exact noIdentity identity.identity_source_hasSameFormationConversion

end ErasureDetection

namespace RetaggedEndpoint

open PresheafNat (terminal fibrantNat)
open DependentPaths (Ambient BoundaryMatches endpointPosition endpointSite siteMap)

private abbrev site := Telescope.empty terminal
private abbrev ambient : Ambient terminal := fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩
private def value : Section ambient := ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def body : NativeJudgement false site.dimension value := .supplied (.given ambient) value
private abbrev ends := DependentPaths.computedEndpoints value
private def boundary (side : Bool) : NativeJudgement false site (ends side) :=
  .convert (.pull body.formation (endpointSite terminal side)) (FibrantIso.identity _)
    (.supplied (.given _) (ends side))

private theorem fit : BoundaryMatches value ends := fun _ => rfl
private def position := endpointPosition terminal false
private def code : MixedSubstitution.Code terminal site.dimension (siteMap position) :=
  .dimension (.parameters (Map.identityMap terminal)) position
private def source := declaredPathRedex boundary body fit position
private def betaTarget := computedPathCut body code
private def betaNormal : NativeCutProof site := ⟨_, _, (body.eliminateAlong site (siteMap position)).allowCuts⟩
private def endpointNormal : NativeCutProof site := ⟨_, _, (boundary false).allowCuts⟩

private def outerPull : ExpectedType terminal → Bool
  | ⟨_, .pull _ _⟩ => true
  | _ => false

private theorem endpointCannotErase : ¬ hasSameFormationConversion endpointNormal.proof := by
  intro eligible
  rcases eligible with same | impossible
  · exact Bool.noConfusion (congrArg outerPull same)
  · exact impossible

/-- The larger native relation still distinguishes a declared
endpoint's formation-changing wrapper from the specialized body.
In this fork both reducts are terminal even with contextual erasure. -/
theorem retagged_endpoint_nonconfluence :
    ∃ (initial left right : NativeCutProof site),
      ReductionPath RepairedBoundaryWithIdentity initial left ∧
      ReductionPath RepairedBoundaryWithIdentity initial right ∧
      left.inferredMember = right.inferredMember ∧
      ¬ ReductionJoin RepairedBoundaryWithIdentity left right := by
  have beta : DeclaredPathRoot source betaTarget := .beta boundary body fit position code
  have endpoint : DeclaredPathRoot source endpointNormal := .endpoint boundary body fit false rfl
  have cut : Step betaTarget betaNormal := .atProof (.contract code body)
  have left : ReductionPath RepairedBoundaryWithIdentity source betaNormal :=
    .more (boundaryMove_in_identity (boundaryComputation_of_principal beta.contextual))
      (.single (.inl (.inl cut)))
  have right : ReductionPath RepairedBoundaryWithIdentity source endpointNormal :=
    .single (boundaryMove_in_identity (boundaryComputation_of_principal endpoint.contextual))
  refine ⟨source, betaNormal, endpointNormal, left, right,
    (repairedBoundaryWithIdentity_preserves_inferredMember (.inl (.inl cut))).symm.trans
      (beta.preserves_inferredMember.symm.trans endpoint.preserves_inferredMember), ?_⟩
  rintro ⟨common, fromBeta, fromEndpoint⟩
  have endsAtBeta := fromBeta.eq_of_normal (terminalWithIdentity_of_leaf specializedBoundaryRoots_decreasesTree rfl rfl id)
  have endsAtEndpoint := fromEndpoint.eq_of_normal
    (terminalWithIdentity_of_leaf specializedBoundaryRoots_decreasesTree rfl rfl endpointCannotErase)
  have counts := congrArg (fun proof : NativeCutProof site => proof.proof.conversionCount) (endsAtBeta.trans endsAtEndpoint.symm)
  exact Nat.noConfusion counts

end RetaggedEndpoint

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
