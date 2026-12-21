import CubicalNativeWrittenAnnotationReplay
import CubicalUnitalCutReadback

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open LexicalRussell.Direct.CutSource (wallWeight_lt_at)

theorem CompatibleStep.preservesTree_decreasesCuts {roots : RootRelation}
    (rootRank : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
      {first next : NativeJudgement true s a},
      roots.moves first next → first.tree = next.tree ∧ next.explicitCuts < first.explicitCuts)
    {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (step : CompatibleStep roots first next) :
    first.tree = next.tree ∧ next.explicitCuts < first.explicitCuts := by
  induction step
  case root edge => exact rootRank edge
  case pathEndpoint body fit before after side edge others ih =>
    cases side
    · have fixed := others true (by decide)
      constructor
      · simp only [tree, ih.1, fixed]
      · simp only [explicitCuts, fixed]
        have smaller : (after false).explicitCuts < (before false).explicitCuts := ih.2
        omega
    · have fixed := others false (by decide)
      constructor
      · simp only [tree, ih.1, fixed]
      · simp only [explicitCuts, fixed]
        have smaller : (after true).explicitCuts < (before true).explicitCuts := ih.2
        omega
  case kanWall faces form cap fit before after row edge others ih =>
    have sameTrees : (fun i => (before i).tree) = fun i => (after i).tree := by
      funext i
      by_cases selected : i = row
      · subst i
        exact ih.1
      · rw [others i selected]
    have less := wallWeight_lt_at (before := fun i => (before i).explicitCuts)
      (after := fun i => (after i).explicitCuts) row ih.2
      (fun i different => congrArg explicitCuts (others i different))
    constructor
    · simp only [tree, sameTrees]
    · simp only [explicitCuts]
      exact Nat.add_lt_add_left less _
  all_goals
    first
    | assumption
    | exact ⟨by simp_all only [tree], by simp only [explicitCuts]; omega⟩

/-- Congruence for native contexts whose root changes are witnessed
only modulo the unital laws of mixed pullback formations. -/
theorem CompatibleStep.preserves_unital_formation {roots : RootRelation}
    (rootSound : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
      {first next : NativeJudgement true s a},
      roots.moves first next → first.formation.unital = next.formation.unital)
    {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (step : CompatibleStep roots first next) :
    first.formation.unital = next.formation.unital := by
  induction step
  case root edge => exact rootSound edge
  all_goals simp_all only [formation, DependentPaths.formPath, FormationCompiler.Derivation.unital]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open NativeJudgement (CompatibleStep)

variable {c middle final : Presheaf.{0}} {n m k : Nat}
  {s : Telescope c n} {mid : Telescope middle m} {target : Telescope final k}

def stagedAscribedCut (input : NativeCutProof s) (mid : Telescope middle m) (target : Telescope final k)
    {outer : Map middle c} {inner : Map final middle}
    (first : MixedSubstitution.Code middle s outer) (next : MixedSubstitution.Code final mid inner)
    {A : Small final} (form : Derivation final A) (iso : FibrantIso ((input.type.reindex outer).reindex inner) A) :
    NativeCutProof target :=
  ⟨_, _, .convert form iso (NativeJudgement.substitute (newScope := target) rfl next
    (NativeJudgement.substitute (newScope := mid) rfl first input.proof))⟩

def fusedAscribedCut (input : NativeCutProof s) (target : Telescope final k)
    {outer : Map middle c} (inner : Map final middle) (first : MixedSubstitution.Code middle s outer)
    {A : Small final} (form : Derivation final A) (iso : FibrantIso ((input.type.reindex outer).reindex inner) A) :
    NativeCutProof target :=
  ⟨_, _, .convert form (fusedCutConversion outer inner iso)
    (NativeJudgement.substitute (newScope := target) rfl (first.precompose inner) input.proof)⟩

/-- Native fusion explicitly checks the two typed codes and retains
the outer ascription. Its target uses Cartesian comparison with the
original ascription, not arbitrary equality of the two readings. -/
inductive LiteralNativeCutFusion : NativeCutProof target → NativeCutProof target → Prop where
  | contract {c middle : Presheaf.{0}} {n m : Nat} {s : Telescope c n} (mid : Telescope middle m)
      (input : NativeCutProof s) {outer : Map middle c} {inner : Map final middle}
      (first : MixedSubstitution.Code middle s outer) (next : MixedSubstitution.Code final mid inner)
      {A : Small final} (form : Derivation final A) (iso : FibrantIso ((input.type.reindex outer).reindex inner) A) :
      LiteralNativeCutFusion (stagedAscribedCut input mid target first next form iso)
        (fusedAscribedCut input target inner first form iso)

theorem LiteralNativeCutFusion.preserves_inferredMember {first next : NativeCutProof target}
    (step : LiteralNativeCutFusion first next) : first.inferredMember = next.inferredMember := by
  cases step with
  | contract mid input first next form iso =>
    exact congrArg (fun member => InferredMember.mk _ member form) (fusedCutConversion_member _ _ input.member iso).symm

theorem LiteralNativeCutFusion.rank {first next : NativeCutProof target}
    (step : LiteralNativeCutFusion first next) :
    first.proof.tree = next.proof.tree ∧ next.proof.explicitCuts + 1 = first.proof.explicitCuts := by
  cases step
  exact ⟨rfl, rfl⟩

def literalNativeCutFusionPackedRoots : PackedRoots := ⟨LiteralNativeCutFusion⟩

def nativeFusionRoots : NativeJudgement.RootRelation :=
  writtenReplayNativeRoots.union literalNativeCutFusionPackedRoots.align

abbrev NativeWithCutFusion := ContextualComputation (scope := target) nativeFusionRoots

theorem LiteralNativeCutFusion.contextual {first next : NativeCutProof target} (step : LiteralNativeCutFusion first next) :
    NativeWithCutFusion first next :=
  .inr ((literalNativeCutFusionPackedRoots.compatible step step.preserves_inferredMember).weakenRoots
    (larger := nativeFusionRoots) Or.inr)

theorem nativeFusionRoots_preservesFormation : nativeFusionRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation
    (NativeJudgement.RootRelation.union_preservesFormation specializedBoundaryRoots_preservesFormation identityRoots_preservesFormation)
    (literalNativeCutFusionPackedRoots.align_preservesFormation LiteralNativeCutFusion.preserves_inferredMember)

theorem nativeWithCutFusion_preserves_inferredMember {first next : NativeCutProof target}
    (step : NativeWithCutFusion first next) : first.inferredMember = next.inferredMember :=
  contextualComputation_preserves_inferredMember nativeFusionRoots_preservesFormation step

theorem nativeWithCutFusion_rank_lt {first next : NativeCutProof target} (step : NativeWithCutFusion first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank := by
  rcases step with structural | compute
  · exact withRankedKanWalls_rank_lt (.inl (.inl (.inl (.inl structural))))
  · cases compute with
    | atProof move =>
      rcases move.splitUnion with old | fusion
      · have original := withIdentityErasure_iff_compatible.mpr (.inr (.atProof old))
        exact withRankedKanWalls_rank_lt (.inl (.inl (include_old_endpoint_computation original)))
      · have smaller := fusion.preservesTree_decreasesCuts (fun edge => by
          have actual : LiteralNativeCutFusion _ _ := edge
          have facts := actual.rank
          exact ⟨facts.1, Nat.lt_of_succ_le (Nat.le_of_eq facts.2)⟩)
        apply Prod.Lex.left
        apply Prod.Lex.left
        change Prod.Lex Nat.lt Nat.lt (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
          (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
        rw [smaller.1]
        exact Prod.Lex.right _ smaller.2

theorem nativeWithCutFusion_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof target => NativeWithCutFusion first next) :=
  Subrelation.wf (fun step => nativeWithCutFusion_rank_lt step) (InvImage.wf endpointSkeletonRank
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

private theorem read_mixed_pull (reading : SurfaceReading s) (target : Telescope final k) (change : Map final c) :
    (reading.pull target change).term.read = reading.term.read.eliminateAlong target change :=
  NativeJudgement.eliminateDecoratedAlong_read reading.term.read target change

theorem stagedAscribedCut_reaches_compiled (reading : SurfaceReading s)
    {outer : Map middle c} {inner : Map final middle}
    (first : MixedSubstitution.Code middle s outer) (next : MixedSubstitution.Code final mid inner)
    {A : Small final} (form : Derivation final A) (iso : FibrantIso ((reading.type.reindex outer).reindex inner) A) :
    ReductionPath Step (stagedAscribedCut (ofReading reading) mid target first next form iso)
      (ofReading (.ofDecorated (.convert form iso ((reading.pull mid outer).pull target inner).term))) := by
  have path := (stagedAscribedCut (ofReading reading) mid target first next form iso).reaches_normalReading
  rw [ofReading_normalReading] at path
  have reading_eq := (read_mixed_pull (reading.pull mid outer) target inner).trans
    (congrArg (fun proof => proof.eliminateAlong target inner) (read_mixed_pull reading mid outer))
  have literal : ofReading (.ofDecorated (.convert form iso ((reading.pull mid outer).pull target inner).term)) =
      ⟨_, _, .convert form iso ((reading.term.read.eliminateAlong mid outer).eliminateAlong target inner).allowCuts⟩ :=
    congrArg (fun proof => NativeCutProof.mk _ _ (NativeJudgement.convert form iso proof.allowCuts)) reading_eq
  rw [literal]
  simpa only [stagedAscribedCut, ofReading, NativeJudgement.normalizeCuts, NativeJudgement.normalizeCuts_allowCuts,
    NativeJudgement.allowCuts] using path

theorem fusedAscribedCut_reaches_compiled (reading : SurfaceReading s)
    {outer : Map middle c} (inner : Map final middle) (first : MixedSubstitution.Code middle s outer)
    {A : Small final} (form : Derivation final A) (iso : FibrantIso ((reading.type.reindex outer).reindex inner) A) :
    ReductionPath Step (fusedAscribedCut (ofReading reading) target inner first form iso)
      (ofReading (.ofDecorated (.convert form (fusedCutConversion outer inner iso)
        (reading.pull target (inner.thenMap outer)).term))) := by
  have path := (fusedAscribedCut (ofReading reading) target inner first form iso).reaches_normalReading
  rw [ofReading_normalReading] at path
  let fusedIso := fusedCutConversion outer inner iso
  have literal : ofReading (.ofDecorated (.convert form fusedIso (reading.pull target (inner.thenMap outer)).term)) =
      ⟨_, _, .convert form fusedIso (reading.term.read.eliminateAlong target (inner.thenMap outer)).allowCuts⟩ :=
    congrArg (fun proof => NativeCutProof.mk _ _ (NativeJudgement.convert form fusedIso proof.allowCuts))
      (read_mixed_pull reading target (inner.thenMap outer))
  change ReductionPath Step _ (ofReading (.ofDecorated (.convert form fusedIso (reading.pull target (inner.thenMap outer)).term)))
  rw [literal]
  simpa only [fusedAscribedCut, ofReading, NativeJudgement.normalizeCuts, NativeJudgement.normalizeCuts_allowCuts,
    NativeJudgement.allowCuts, fusedIso] using path

theorem symmetricNativeFusion_of_structural {first next : NativeCutProof target} (steps : ReductionPath Step first next) :
    SymmetricConversion NativeWithCutFusion first next :=
  SymmetricConversion.of_path (steps.lift (next := NativeWithCutFusion) id (fun step => .single (.inl step)))

theorem symmetricNativeFusion_decode {read : Reading final}
    {first next : SurfaceAt target read.formed.expected.form} (same : first.member = next.member)
    (steps : SymmetricConversion NativeWithCutFusion (ofReading (.ofDecorated first.term)) (ofReading (.ofDecorated next.term))) :
    SymmetricConversion NativeWithCutFusion (ofReading (.ofDecorated (read.atDecodedFormation first).term))
      (ofReading (.ofDecorated (read.atDecodedFormation next).term)) := by
  cases first with
  | mk value firstTerm firstForm =>
    cases next with
    | mk nextValue nextTerm nextForm =>
      change value = nextValue at same
      subst nextValue
      let iso := cast (congrArg (FibrantIso read.formed.expected.type) read.decodes.symm)
        (FibrantIso.identity read.formed.expected.type)
      exact symmetricConversion_underPremise steps (NativeJudgement.convert read.asType.form iso)
        (fun step => .convert read.asType.form iso step)

theorem underSubstitution_inferred_exact (input : NativeCutProof s) (target : Telescope final k)
    {change : Map final c} (code : MixedSubstitution.Code final s change) :
    (input.underSubstitution target code).inferredMember = input.inferredMember.onPullback change :=
  rfl

/-- Bare native cuts identify identity and composite maps, rather
than just their rechecked ascribed images. The comparison preserves
the unital inferred formation of the whole proof. -/
inductive LiteralNativeUnitalCut : NativeCutProof target → NativeCutProof target → Prop where
  | eraseIdentity (body : NativeCutProof target) (code : MixedSubstitution.Code final target (Map.identityMap final)) :
      LiteralNativeUnitalCut (body.underSubstitution target code) body
  | fuse {old midContext : Presheaf.{0}} {oldCount midCount : Nat}
      {source : Telescope old oldCount} (intermediate : Telescope midContext midCount) (body : NativeCutProof source)
      {outer : Map midContext old} {inner : Map final midContext}
      (first : MixedSubstitution.Code midContext source outer) (next : MixedSubstitution.Code final intermediate inner) :
      LiteralNativeUnitalCut ((body.underSubstitution intermediate first).underSubstitution target next)
        (body.underSubstitution target (first.precompose inner))

theorem LiteralNativeUnitalCut.preserves_unital {first next : NativeCutProof target} (step : LiteralNativeUnitalCut first next) :
    first.inferredMember.unital = next.inferredMember.unital := by
  cases step with
  | eraseIdentity body code =>
    rw [underSubstitution_inferred_exact]
    exact InferredMember.unital_pull_identity next.inferredMember
  | fuse intermediate body first next => exact body.inferredMember.unital_pull_compose _ _

theorem LiteralNativeUnitalCut.rank {first next : NativeCutProof target} (step : LiteralNativeUnitalCut first next) :
    first.proof.tree = next.proof.tree ∧ next.proof.explicitCuts + 1 = first.proof.explicitCuts := by
  cases step <;> exact ⟨rfl, rfl⟩

def literalNativeUnitalCutPackedRoots : PackedRoots := ⟨LiteralNativeUnitalCut⟩

theorem LiteralNativeUnitalCut.compatible {first next : NativeCutProof target} (step : LiteralNativeUnitalCut first next) :
    Compatible literalNativeUnitalCutPackedRoots.align first next := by
  cases first with
  | mk type value proof =>
    cases next with
    | mk nextType nextValue nextProof =>
      obtain ⟨sameType, sameValue, _⟩ := InferredMember.mk.inj step.preserves_unital
      change type = nextType at sameType
      subst nextType
      have same : value = nextValue := eq_of_heq sameValue
      subst nextValue
      exact .atProof (.root step)

abbrev NativeWithUnitalCuts (first next : NativeCutProof target) : Prop :=
  NativeWithCutFusion first next ∨ Compatible literalNativeUnitalCutPackedRoots.align first next

theorem nativeWithUnitalCuts_preserves_unital {first next : NativeCutProof target} (step : NativeWithUnitalCuts first next) :
    first.inferredMember.unital = next.inferredMember.unital := by
  rcases step with exact | unital
  · exact congrArg InferredMember.unital (nativeWithCutFusion_preserves_inferredMember exact)
  · cases unital with
    | atProof move =>
      have same := move.preserves_unital_formation (fun {ctx scopeCount scope type value firstProof nextProof} edge => by
        have literal : LiteralNativeUnitalCut ⟨type, value, firstProof⟩ ⟨type, value, nextProof⟩ := edge
        exact eq_of_heq (InferredMember.mk.inj literal.preserves_unital).2.2)
      exact congrArg (InferredMember.mk _ _) same

theorem nativeWithUnitalCuts_rank_lt {first next : NativeCutProof target} (step : NativeWithUnitalCuts first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank := by
  rcases step with exact | unital
  · exact nativeWithCutFusion_rank_lt exact
  · cases unital with
    | atProof move =>
      have smaller := move.preservesTree_decreasesCuts (fun edge => by
        have actual : LiteralNativeUnitalCut _ _ := edge
        have facts := actual.rank
        exact ⟨facts.1, Nat.lt_of_succ_le (Nat.le_of_eq facts.2)⟩)
      apply Prod.Lex.left
      apply Prod.Lex.left
      change Prod.Lex Nat.lt Nat.lt (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
        (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
      rw [smaller.1]
      exact Prod.Lex.right _ smaller.2

theorem nativeWithUnitalCuts_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof target => NativeWithUnitalCuts first next) :=
  Subrelation.wf (fun step => nativeWithUnitalCuts_rank_lt step) (InvImage.wf endpointSkeletonRank
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

private theorem symmetricNativeUnital_of_structural {first next : NativeCutProof target} (steps : ReductionPath Step first next) :
    SymmetricConversion NativeWithUnitalCuts first next :=
  SymmetricConversion.of_path (steps.lift (next := NativeWithUnitalCuts) id (fun step => .single (.inl (.inl step))))

/-- Erasing an actual native identity cut replay ends at the original
literal body emission, irrespective of the body proof's rule tree. -/
theorem native_identity_cut_replays (read : SurfaceReading target)
    (code : MixedSubstitution.Code final target (Map.identityMap final)) :
    SymmetricConversion NativeWithUnitalCuts (ofReading (read.pull target (Map.identityMap final))) (ofReading read) := by
  have ready := (ofReading read).structuralSpecialization_reaches target code
  rw [structuralSpecialization_ofReading] at ready
  exact (symmetricNativeUnital_of_structural ready).reverse.trans
    (.single (.inl (.inr (LiteralNativeUnitalCut.eraseIdentity (ofReading read) code).compatible)))

/-- General staged and composite compiler emissions have a checked
native conversion in the unital-cut extension. The intermediate
and final telescopes may differ arbitrarily. -/
theorem native_composite_cut_replays (read : SurfaceReading s)
    {outer : Map middle c} {inner : Map final middle}
    (first : MixedSubstitution.Code middle s outer) (next : MixedSubstitution.Code final mid inner) :
    SymmetricConversion NativeWithUnitalCuts (ofReading ((read.pull mid outer).pull target inner))
      (ofReading (read.pull target (inner.thenMap outer))) := by
  let body := ofReading read
  let staged := (body.underSubstitution mid first).underSubstitution target next
  let fused := body.underSubstitution target (first.precompose inner)
  have normalize : ReductionPath Step staged (ofReading ((read.pull mid outer).pull target inner)) := by
    have ready := staged.reaches_normalReading
    rw [ofReading_normalReading] at ready
    have reading_eq := (read_mixed_pull (read.pull mid outer) target inner).trans
      (congrArg (fun proof => proof.eliminateAlong target inner) (read_mixed_pull read mid outer))
    have literal : ofReading ((read.pull mid outer).pull target inner) =
        ⟨_, _, ((read.term.read.eliminateAlong mid outer).eliminateAlong target inner).allowCuts⟩ :=
      congrArg (fun proof => NativeCutProof.mk _ _ proof.allowCuts) reading_eq
    rw [literal]
    simpa only [staged, body, ofReading, underSubstitution, NativeJudgement.normalizeCuts,
      NativeJudgement.normalizeCuts_allowCuts] using ready
  have finish : ReductionPath Step fused (ofReading (read.pull target (inner.thenMap outer))) := by
    have ready := body.structuralSpecialization_reaches target (first.precompose inner)
    rw [show body = ofReading read from rfl, structuralSpecialization_ofReading] at ready
    exact ready
  have fuse : LiteralNativeUnitalCut staged fused := .fuse mid body first next
  exact (symmetricNativeUnital_of_structural normalize).reverse.trans
    ((ReductionPath.single (.inl (.inr fuse.compatible))).trans (symmetricNativeUnital_of_structural finish))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open NativeCutProof (ofReading SymmetricConversion NativeWithCutFusion)
open SimpleFunctions (ReductionPath)

variable {first : Lexical.SubstitutionContext} {last : Presheaf.{0}} {n : Nat}
  {target : Telescope last n} {decls : VariableDeclarations target}
  {replacement : LexicalSubstitution first.m first.target.dimensionCount n target.dimensionCount}
  {geometry : LexicalSubstitution.Geometry first.target target replacement}
  {host : Host} {body : CutSource first.source first.sourceDecls} {goal : ExpectedType last}

/-- The original checked staged and fused compiler emissions are
connected through the explicit native frame, with both structural
contraction schedules rechecked at their actual targets. -/
theorem CutFusionPremises.replays_nativeExtension (checked : CutFusionPremises target geometry host body goal) :
    SymmetricConversion NativeWithCutFusion (ofReading (.ofDecorated checked.stagedChecked.term))
      (ofReading (.ofDecorated checked.fusedChecked.term)) := by
  let firstCode := first.geometry.code
  let nextCode := geometry.code
  have toStaged := NativeCutProof.stagedAscribedCut_reaches_compiled checked.initial
    (target := target) firstCode nextCode goal.form checked.stagedIso
  have toFused := NativeCutProof.fusedAscribedCut_reaches_compiled (target := target) checked.initial
    geometry.map firstCode goal.form checked.stagedIso
  have contract := NativeCutProof.LiteralNativeCutFusion.contract (target := target) first.target (ofReading checked.initial)
    firstCode nextCode goal.form checked.stagedIso
  exact (NativeCutProof.symmetricNativeFusion_of_structural toStaged).reverse.trans
    ((ReductionPath.single (.inl contract.contextual)).trans (NativeCutProof.symmetricNativeFusion_of_structural toFused))

theorem writtenCompositeCut_replays_nativeUnital {read : SurfaceReading first.source}
    (checked : Derives host body read) :
    let staged := (read.pull first.target first.geometry.map).pull target geometry.map
    let direct := read.pull target (geometry.map.thenMap first.geometry.map)
    Derives host (stagedCuts target decls geometry body) staged ∧
      Derives host (fusedCut target decls geometry body) direct ∧
      SymmetricConversion NativeCutProof.NativeWithUnitalCuts (ofReading staged) (ofReading direct) := by
  intro staged direct
  exact ⟨.cut (.cut checked), .cut checked, NativeCutProof.native_composite_cut_replays read first.geometry.code geometry.code⟩

section WrittenRoots

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}

/-- Both type and code fusion at the actual written root replay in
the scoped native extension. The original host still supplies the
two exact registry answers. -/
theorem CutFusionRoot.replays_nativeExtension {source destination : CutSource s decls}
    (move : CutFusionRoot host source destination) :
    ∃ actual : PrincipalComputation host source destination,
      SymmetricConversion NativeWithCutFusion (ofReading actual.before) (ofReading actual.after) := by
  cases move with
  | type checked formed => exact ⟨checked.typeAscription formed, checked.replays_nativeExtension⟩
  | code checked formed =>
    exact ⟨checked.codeAscription formed, NativeCutProof.symmetricNativeFusion_decode (read := _) checked.checkedMembers
      checked.replays_nativeExtension⟩

theorem CutFusionRoot.exactTraces_replay_nativeExtension {source destination : CutSource s decls}
    (move : CutFusionRoot host source destination) :
    ∃ actual : PrincipalComputation host source destination,
      ∀ (left : ExactNativeTrace actual.before source.explicitCuts)
        (right : ExactNativeTrace actual.after destination.explicitCuts),
        SymmetricConversion NativeWithCutFusion left.atProof right.atProof := by
  obtain ⟨actual, replay⟩ := move.replays_nativeExtension
  refine ⟨actual, ?_⟩
  intro left right
  exact (NativeCutProof.symmetricNativeFusion_of_structural left.reaches_compiled).trans
    (replay.trans (NativeCutProof.symmetricNativeFusion_of_structural right.reaches_compiled).reverse)

theorem writtenIdentityCut_replays_nativeUnital {source : CutSource s decls} {read : SurfaceReading s}
    (checked : Derives host source read) :
    let specialized := read.pull s (Map.identityMap c)
    Derives host (.cut (identityCutContext decls) source) specialized ∧
      SymmetricConversion NativeCutProof.NativeWithUnitalCuts (ofReading specialized) (ofReading read) :=
  ⟨.cut checked, NativeCutProof.native_identity_cut_replays read (identityCutContext decls).geometry.code⟩

end WrittenRoots

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
