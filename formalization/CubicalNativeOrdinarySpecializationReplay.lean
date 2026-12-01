import CubicalNativeOrdinaryComputation
import CubicalNativePathReplayConservativity

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {c new : Presheaf.{0}} {n m : Nat} {s : Telescope c n} {target : Telescope new m}

/-- The ordinary principal rules start at literal cut-free native proofs,
including the selected formation required by dependent second projection. -/
theorem OrdinaryBeta.cutFree_source {first next : NativeCutProof s} (beta : OrdinaryBeta first next) :
    ∃ ready : NativeJudgement false s first.member, first.proof = ready.allowCuts := by
  cases beta with
  | lambda head premise operand code =>
    exact ⟨.apply premise.formation (.lambda head premise) operand, rfl⟩
  | first tail left right =>
    exact ⟨.first left.formation (.pair tail left right), rfl⟩
  | second tail left right checked =>
    exact ⟨.second tail (.pair tail left right), rfl⟩

/-- Taking a checked outer cut first leaves the literal proof generated
by mixed specialization. The principal-first schedule then computes in
the original telescope and specializes its resulting proof. -/
inductive OrdinarySpecializationReplay : NativeCutProof target → NativeCutProof target → Prop where
  | afterCut {old : Presheaf.{0}} {oldCount : Nat} {source : Telescope old oldCount} {change : Map new old}
      (outer : MixedSubstitution.Code new source change) {first next : NativeCutProof source}
      (beta : OrdinaryBeta first next) :
      OrdinarySpecializationReplay (first.structuralSpecialization target change)
        (next.structuralSpecialization target change)

theorem OrdinarySpecializationReplay.preserves_inferredMember {first next : NativeCutProof target}
    (move : OrdinarySpecializationReplay first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | afterCut outer beta =>
    rw [structuralSpecialization_inferred, structuralSpecialization_inferred]
    exact congrArg (fun read : InferredMember _ =>
      InferredMember.mk _ (read.member.pull _) (.pull read.formation _)) beta.preserves_inferredMember

theorem OrdinarySpecializationReplay.decreases_tree {first next : NativeCutProof target}
    (move : OrdinarySpecializationReplay first next) : sizeOf next.proof.tree < sizeOf first.proof.tree := by
  cases move with
  | afterCut outer beta =>
    rw [structuralSpecialization_tree, structuralSpecialization_tree]
    exact beta.treeSize_lt

theorem OrdinaryBeta.structural_fork {first next : NativeCutProof s} (beta : OrdinaryBeta first next)
    (target : Telescope new m) {change : Map new c} (outer : MixedSubstitution.Code new s change) :
    Step (first.underSubstitution target outer) (first.structuralSpecialization target change) ∧
      Compatible ordinaryPackedRoots.align (first.underSubstitution target outer) (next.underSubstitution target outer) ∧
      ReductionPath Step (next.underSubstitution target outer) (next.structuralSpecialization target change) := by
  obtain ⟨ready, same⟩ := beta.cutFree_source
  refine ⟨?_, (ordinaryPackedRoots.compatible beta beta.preserves_inferredMember).underSubstitution target outer,
    next.structuralSpecialization_reaches target outer⟩
  have reduced : first.structuralSpecialization target change =
      ⟨_, _, (ready.eliminateAlong target change).allowCuts⟩ := by
    change NativeCutProof.mk _ _ (first.proof.normalizeCuts.eliminateAlong target change).allowCuts = _
    rw [same, NativeJudgement.normalizeCuts_allowCuts]
  rw [reduced]
  change Step ⟨_, _, NativeJudgement.substitute rfl outer first.proof⟩ _
  rw [same]
  exact .atProof (.contract outer ready)

/-- Expand a direct specialization replay through the exact original
outer cut, ordinary beta step, and structural contractions. -/
theorem OrdinarySpecializationReplay.witnessed {first next : NativeCutProof target}
    (move : OrdinarySpecializationReplay first next) :
    ∃ source branch : NativeCutProof target, Step source first ∧
      Compatible ordinaryPackedRoots.align source branch ∧ ReductionPath Step branch next := by
  cases move with
  | afterCut outer beta =>
    exact ⟨_, _, beta.structural_fork target outer⟩

def ordinarySpecializationReplayPackedRoots : PackedRoots := ⟨OrdinarySpecializationReplay⟩

theorem ordinarySpecializationReplay_preservesFormation :
    ordinarySpecializationReplayPackedRoots.align.PreservesFormation :=
  ordinarySpecializationReplayPackedRoots.align_preservesFormation
    OrdinarySpecializationReplay.preserves_inferredMember

theorem ordinarySpecializationReplay_decreasesTree :
    ordinarySpecializationReplayPackedRoots.align.DecreasesTree :=
  ordinarySpecializationReplayPackedRoots.align_decreasesTree OrdinarySpecializationReplay.decreases_tree

theorem OrdinarySpecializationReplay.repaired {core : NativeJudgement.RootRelation} {first next : NativeCutProof target}
    (move : OrdinarySpecializationReplay first next) :
    ContextualComputation (core.union ordinarySpecializationReplayPackedRoots.align) first next := by
  have checked := ordinarySpecializationReplayPackedRoots.compatible move move.preserves_inferredMember
  exact .inr (checked.weakenRoots (larger := core.union ordinarySpecializationReplayPackedRoots.align) Or.inr)

/-- The original two ordinary specialization schedules now meet at
the exact native result of doing the principal computation first. -/
theorem ordinarySpecialization_peak_joins {core : NativeJudgement.RootRelation}
    {first next : NativeCutProof s} (beta : OrdinaryBeta first next)
    (target : Telescope new m) {change : Map new c} (outer : MixedSubstitution.Code new s change) :
    let source := first.underSubstitution target outer
    let structural := first.structuralSpecialization target change
    let branch := next.underSubstitution target outer
    Step source structural ∧ Compatible ordinaryPackedRoots.align source branch ∧
      ReductionJoin (ContextualComputation (core.union ordinarySpecializationReplayPackedRoots.align))
        structural branch := by
  intro source structural branch
  obtain ⟨left, right, trail⟩ := beta.structural_fork target outer
  have replay : OrdinarySpecializationReplay structural (next.structuralSpecialization target change) :=
    .afterCut outer beta
  exact ⟨left, right, _, .single replay.repaired, trail.lift id (fun edge => .single (.inl edge))⟩

theorem structuralSpecialization_ofReading (reading : SurfaceReading s)
    (target : Telescope new m) (change : Map new c) :
    (ofReading reading).structuralSpecialization target change = ofReading (reading.pull target change) := by
  change NativeCutProof.mk _ _ (reading.term.read.allowCuts.normalizeCuts.eliminateAlong target change).allowCuts =
    NativeCutProof.mk _ _ (reading.term.pull target change).read.allowCuts
  rw [NativeJudgement.normalizeCuts_allowCuts]
  exact congrArg (fun proof => NativeCutProof.mk _ _ proof.allowCuts)
    (NativeJudgement.eliminateDecoratedAlong_read reading.term.read target change).symm

theorem structuralSpecialization_normalReading (input : NativeCutProof s)
    (target : Telescope new m) (change : Map new c) :
    input.structuralSpecialization target change =
      ofReading (input.normalReading.pull target change) := by
  rw [← structuralSpecialization_ofReading, ofReading_normalReading]
  change _ = NativeCutProof.mk _ _
    (input.proof.normalizeCuts.allowCuts.normalizeCuts.eliminateAlong target change).allowCuts
  rw [NativeJudgement.normalizeCuts_allowCuts]
  rfl

private theorem cut_indexed_source {first next : NativeCutProof s} (move : Step first next) :
    ∃ source : NativeJudgement true s next.member, first = ⟨next.type, next.member, source⟩ ∧
      NativeJudgement.InnermostCut source next.proof := by
  cases move with
  | atProof step => exact ⟨_, rfl, step⟩

private theorem ordinarySpecialization_root_span {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (replay : ordinarySpecializationReplayPackedRoots.align.moves first next) :
    NativeJudgement.ProofSpan (NativeJudgement.innermostCutRoots.union ordinaryPackedRoots.align) first next := by
  change OrdinarySpecializationReplay ⟨A, a, first⟩ ⟨A, a, next⟩ at replay
  obtain ⟨source, branch, cut, compute, finish⟩ := replay.witnessed
  obtain ⟨ancestor, rfl, firstEdge⟩ := cut_indexed_source cut
  have before : ReductionPath (ContextualComputation ordinaryPackedRoots.align) ⟨A, a, ancestor⟩ ⟨A, a, first⟩ :=
    .single (.inl (.atProof firstEdge))
  have after : ReductionPath (ContextualComputation ordinaryPackedRoots.align) ⟨A, a, ancestor⟩ ⟨A, a, next⟩ :=
    .more (.inr compute) (finish.lift id (fun edge => .single (.inl edge)))
  exact ⟨ancestor, contextualComputation_path_atProof_iff.mp before, contextualComputation_path_atProof_iff.mp after⟩

/-- Every contextual ordinary repair records a genuine common
predecessor in the original structural and ordinary computation
relation. The proof transports both paths through the exact premise
tables, leaving all other entries and their boundary data untouched. -/
theorem ordinarySpecialization_contextual_span {first next : NativeCutProof s}
    (move : Compatible ordinarySpecializationReplayPackedRoots.align first next) :
    ∃ ancestor, ReductionPath (ContextualComputation ordinaryPackedRoots.align) ancestor first ∧
      ReductionPath (ContextualComputation ordinaryPackedRoots.align) ancestor next := by
  cases move with
  | atProof step =>
    obtain ⟨ancestor, left, right⟩ := NativeJudgement.compatibleStep_span ordinarySpecialization_root_span step
    exact ⟨⟨_, _, ancestor⟩, contextualComputation_path_atProof_iff.mpr left,
      contextualComputation_path_atProof_iff.mpr right⟩

private theorem ordinaryReplay_extension_forward {core : NativeJudgement.RootRelation}
    {first next : NativeCutProof s} (move : ContextualComputation core first next) :
    ContextualComputation (core.union ordinarySpecializationReplayPackedRoots.align) first next :=
  move.imp id (fun compute => compute.weakenRoots
    (larger := core.union ordinarySpecializationReplayPackedRoots.align) Or.inl)

private theorem ordinaryReplay_extension_conversion {core : NativeJudgement.RootRelation}
    (retainsOrdinary : ordinaryPackedRoots.align.Subset core) {first next : NativeCutProof s}
    (move : ContextualComputation (core.union ordinarySpecializationReplayPackedRoots.align) first next) :
    SymmetricConversion (ContextualComputation core) first next := by
  rcases move with cut | compute
  · exact .single (.inl (.inl cut))
  cases compute with
  | atProof step =>
    rcases step.splitUnion with original | replay
    · exact .single (.inl (.inr (.atProof original)))
    · obtain ⟨ancestor, left, right⟩ := ordinarySpecialization_contextual_span (.atProof replay)
      have includeOld {before after : NativeCutProof s}
          (edge : ContextualComputation ordinaryPackedRoots.align before after) :
          ReductionPath (ContextualComputation core) before after :=
        .single (edge.imp id (fun beta => beta.weakenRoots retainsOrdinary))
      exact ((SymmetricConversion.of_path (left.lift id includeOld)).reverse).trans
        (SymmetricConversion.of_path (right.lift id includeOld))

/-- Adding ordinary specialization replay in all native proof
positions preserves and reflects the symmetric conversion of any
structural-and-contextual calculus retaining the ordinary roots. -/
theorem ordinarySpecialization_conservative {core : NativeJudgement.RootRelation}
    (retainsOrdinary : ordinaryPackedRoots.align.Subset core) {first next : NativeCutProof s} :
    SymmetricConversion (ContextualComputation (core.union ordinarySpecializationReplayPackedRoots.align)) first next ↔
      SymmetricConversion (ContextualComputation core) first next := by
  constructor
  · intro path
    exact path.lift id (fun edge => edge.elim (ordinaryReplay_extension_conversion retainsOrdinary)
      (fun reversed => (ordinaryReplay_extension_conversion retainsOrdinary reversed).reverse))
  · intro path
    exact path.lift id (fun edge => .single (edge.imp ordinaryReplay_extension_forward ordinaryReplay_extension_forward))

namespace OrdinarySpecializationExample

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)

private abbrev destination := Telescope.empty terminal
private abbrev original := destination.dimension
private def outer := LexicalSubstitution.Geometry.singleDimension destination .bottom

private def domain : Small (intervalProduct terminal) :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def head : Derivation (intervalProduct terminal) domain := .given domain

private def body : NativeJudgement false (.term original domain) (variableSection (.term original domain) 0) :=
  .variable (.term original domain) 0

private def seven : Section domain :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def operand : NativeJudgement false original seven := .supplied head seven

private def inner : MixedSubstitution.Code (intervalProduct terminal) (.term original domain) seven.member :=
  MixedSubstitution.Code.factor (.term original domain) seven.member

theorem supplied_lambda_specialization_rejoined :
    let redex := lambdaRedex head body operand
    let contracted := lambdaCut body inner
    let first := redex.structuralSpecialization destination outer.map
    let next := contracted.underSubstitution destination outer.code
    let merged := contracted.structuralSpecialization destination outer.map
    ReductionPath (ContextualComputation (ordinaryPathRoots.union ordinarySpecializationReplayPackedRoots.align)) first merged ∧
      ReductionPath Step next merged ∧
      first.inferredMember = merged.inferredMember ∧
      (merged.member.member.apply (d := 0) ()).2 = (7 : Nat) := by
  intro redex contracted first next merged
  have compute : OrdinaryBeta redex contracted := .lambda head body operand inner
  have replay : OrdinarySpecializationReplay first merged := .afterCut outer.code compute
  exact ⟨.single replay.repaired, contracted.structuralSpecialization_reaches destination outer.code,
    replay.preserves_inferredMember, rfl⟩

end OrdinarySpecializationExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open NativeCutProof (ofReading lambdaRedex lambdaCut ordinarySpecializationReplayPackedRoots)

/-- The lambda specialization peak starts at a checked written
application under its actual outer cut. Both schedules reach the
literal native proof compiled from the written beta target after
performing that same outer substitution. -/
theorem writtenLambda_underCut_specialization {host : Host} {outer : Lexical.SubstitutionContext}
    {domain : Small outer.old} {head : Derivation outer.old domain}
    {body : CutSource (.term outer.source domain) (outer.sourceDecls.termExtension head)}
    {arg : CutSource outer.source outer.sourceDecls}
    {bodyRead : SurfaceReading (.term outer.source domain)} {argRead : SurfaceReading outer.source}
    {used : SurfaceAt outer.source head}
    (bodyAt : Derives host body bodyRead) (argAt : Derives host arg argRead)
    (chosen : argRead.coerce host.lexical.conversions head = some used)
    (argumentCode : LexicalTerm outer.n outer.source.dimensionCount)
    {core : NativeJudgement.RootRelation} :
    let move := principalLambda bodyAt argAt chosen argumentCode
    let framed := move.underCut outer
    let inner := Lexical.SubstitutionContext.singleTerm outer.sourceDecls head argumentCode used.member
    let before := (ofReading move.before).underSubstitution outer.target outer.geometry.code
    let beta := (lambdaCut bodyRead.term.read inner.geometry.code).underSubstitution outer.target outer.geometry.code
    Derives host (.cut outer (.apply (.lambda head body) arg)) framed.before ∧
      Derives host (.cut outer (.cut inner body)) framed.after ∧
      NativeCutProof.Step before (ofReading framed.before) ∧
      NativeCutProof.Compatible NativeCutProof.ordinaryPackedRoots.align before beta ∧
      ReductionPath (NativeCutProof.ContextualComputation (core.union ordinarySpecializationReplayPackedRoots.align))
        (ofReading framed.before) (ofReading framed.after) ∧
      ReductionPath NativeCutProof.Step beta (ofReading framed.after) := by
  intro move framed inner before beta
  let redex := lambdaRedex head bodyRead.term.read used.term.read
  let reduct := lambdaCut bodyRead.term.read inner.geometry.code
  have logical : NativeCutProof.OrdinaryBeta redex reduct := .lambda head bodyRead.term.read used.term.read inner.geometry.code
  have left :
      redex.structuralSpecialization outer.target outer.geometry.map = ofReading framed.before :=
    NativeCutProof.structuralSpecialization_ofReading move.before outer.target outer.geometry.map
  have operand : reduct.normalReading = move.after := by
    change SurfaceReading.ofDecorated
      ((bodyRead.term.read.allowCuts.normalizeCuts.eliminateAlong inner.target inner.geometry.map).quoteDecorated) = _
    rw [NativeJudgement.normalizeCuts_allowCuts]
    rfl
  have right : reduct.structuralSpecialization outer.target outer.geometry.map = ofReading framed.after := by
    rw [NativeCutProof.structuralSpecialization_normalReading, operand]
    rfl
  obtain ⟨outerStep, innerStep, tail⟩ := logical.structural_fork outer.target outer.geometry.code
  have replay : NativeCutProof.OrdinarySpecializationReplay
      (redex.structuralSpecialization outer.target outer.geometry.map)
      (reduct.structuralSpecialization outer.target outer.geometry.map) := .afterCut outer.geometry.code logical
  rw [left, right] at replay
  exact ⟨framed.sourceAt, framed.targetAt, left ▸ outerStep, innerStep, .single replay.repaired, right ▸ tail⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
