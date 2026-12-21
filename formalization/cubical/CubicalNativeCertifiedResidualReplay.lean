import CubicalNativeGeneratedContextualNormalization
import CubicalNativeContextualPathReplay
import CubicalNativeUnifiedSystemCutRows

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CertifiedResidualReplay

open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame Located)
open NativeJudgement (CompatibleStep)
open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open WrittenNat (Recognizer)
open OrdinaryRightFibreSpines (specialize)
open OrdinaryMixedContexts (Checked Replay)
open SimpleFunctions (ReductionPath)

variable {c d : Presheaf.{0}} {n m : Nat} {scope : Telescope c n} {site : Telescope d m}
  {A : Small c} {a : Section A} {B : Small d} {b : Section B}

/-- A positive reply is indexed by the exact native premise, so its
    selected type and section cannot change when it moves to a new frame. -/
structure Receipt (proof : NativeJudgement true site b) where
  reduct : NativeJudgement true site b
  exactStep : CompatibleStep Integrated.searchRoots proof reduct

namespace Receipt

/-- Keep the witness selected by the actual source checker after
    specializing its written substitution. -/
def ofChecked {host : Host} {recognizer : Recognizer} {ctx : SubstitutionContext}
    {body : Source .synth ctx.n ctx.source.dimensionCount}
    (packet : Checked host recognizer ctx body) : Receipt (specialize ctx packet.reading).proof :=
  ⟨packet.replay.reduct, packet.replay.step⟩

theorem ofChecked_source {host : Host} {recognizer : Recognizer} {ctx : SubstitutionContext}
    {body : Source .synth ctx.n ctx.source.dimensionCount}
    (packet : Checked host recognizer ctx body) : Derives host recognizer (_decls := ctx.sourceDecls) body .synth packet.reading :=
  packet.derives

variable {proof : NativeJudgement true site b} (reply : Receipt proof)
  {whole : NativeJudgement true scope a} (frame : Frame proof whole)

/-- Apply the same certified local reply in the frame at the current
    residual. The frame may have changed since the receipt was produced. -/
def inFrame : Receipt whole :=
  ⟨frame.rebuild reply.reduct,
    Eq.mp (congrArg (fun source => CompatibleStep Integrated.searchRoots source (frame.rebuild reply.reduct)) frame.original)
      (frame.carry reply.exactStep)⟩

theorem packed : Integrated.Exact (pack proof) (pack reply.reduct) :=
  Integrated.exact_iff_compatible.mpr (.atProof reply.exactStep)

end Receipt

/-- A source reader can provide a whole positive prefix, including
    structural cuts before and after principal computation. -/
structure PrefixReceipt (proof : NativeJudgement true site b) where
  reduct : NativeJudgement true site b
  trace : ReductionPath (CompatibleStep Integrated.searchRoots) proof reduct
  progress : proof ≠ reduct

namespace PrefixReceipt

variable {proof : NativeJudgement true site b}

private theorem no_exact_self (proof : NativeCutProof site) : ¬ Integrated.Exact proof proof := by
  have accepted := Integrated.exact_stronglyNormalizing.apply proof
  induction accepted with
  | intro node _ smaller => exact fun edge => smaller node edge edge

def ofStep (receipt : Receipt proof) : PrefixReceipt proof where
  reduct := receipt.reduct
  trace := .single receipt.exactStep
  progress := fun same => no_exact_self (pack proof) (by simpa only [← same] using receipt.packed)

/-- Exact inference selects the same dependent type and member throughout
    the accepted prefix. Recover the native proof in that fixed index. -/
def ofPacked {after : NativeCutProof site}
    (path : ReductionPath Integrated.Exact (pack proof) after) (progress : pack proof ≠ after) : PrefixReceipt proof := by
  obtain ⟨type, member, value⟩ := after
  have same := InferredMember.mk.inj (Integrated.trace_reads path)
  have typeEq : B = type := same.1
  subst type
  have memberEq : b = member := eq_of_heq same.2.1
  subst member
  refine ⟨value, NativeCutProof.Compatible.path_atProof_iff.mp ?_, ?_⟩
  · exact path.lift id (fun step => .single (Integrated.exact_iff_compatible.mp step))
  · exact fun equal => progress (congrArg pack equal)

/-- Accept a compiled source prefix at a residual only when its entire
    compiled proof is the actual premise there. -/
def ofWritten {host : Host} {recognizer : Recognizer} {decls : VariableDeclarations site}
    {mode : Judgement} {goal : Goal d mode} {written : Written site decls goal}
    (compiled : NativeTerms.CompiledPrefix host recognizer written) (sourceEq : compiled.source = pack proof)
    (progress : compiled.source ≠ compiled.reduct) : PrefixReceipt proof :=
  ofPacked (sourceEq ▸ compiled.trace) (sourceEq ▸ progress)

variable (reply : PrefixReceipt proof) {whole : NativeJudgement true scope a} (frame : Frame proof whole)

private theorem tailInFrame {before after : NativeJudgement true site b}
    (trace : ReductionPath (CompatibleStep Integrated.searchRoots) before after) :
    ReductionPath Integrated.Exact (pack (frame.rebuild before)) (pack (frame.rebuild after)) :=
  trace.lift (fun value => pack (frame.rebuild value))
    (fun step => .single (Integrated.exact_iff_compatible.mpr (.atProof (frame.carry step))))

theorem inFrame : ReductionPath Integrated.Exact (pack whole) (pack (frame.rebuild reply.reduct)) := by
  have path := tailInFrame frame reply.trace
  rw [frame.original] at path
  exact path

end PrefixReceipt

section Resumption

open Integrated.Partial (Query Run pending)

variable (check : Query)

/-- Resolve positive evidence for the exact typed premise located by
    the current search, with absence recorded as an optional reply. -/
abbrev Supply (scope : Telescope c n) :=
  ∀ (proof : NativeCutProof scope) (position : Located (pending check) proof.proof), Option (PrefixReceipt position.proof)

variable (supply : Supply check scope)

structure Result (source : NativeCutProof scope) where
  search : Run check source
  replies : Nat
  exhausted : match search.stop with
    | .terminal _ => True
    | .pending position => supply search.last position = none

def Result.prepend {first next : NativeCutProof scope} (trace : ReductionPath Integrated.Exact first next)
    (suffix : Result check supply next) : Result check supply first := by
  refine ⟨suffix.search.prepend trace, suffix.replies, ?_⟩
  cases stopped : suffix.search.stop with
  | terminal _ => simp [Run.prepend, stopped]
  | pending position =>
    have absent := suffix.exhausted
    rw [stopped] at absent
    simpa only [Run.prepend, stopped] using absent

private abbrev Earlier (scope : Telescope c n) :=
  Relation.TransGen (fun (after before : NativeCutProof scope) => Integrated.Exact before after)

private theorem earlier_or_equal_of_trace {source current : NativeCutProof scope}
    (path : ReductionPath Integrated.Exact source current) : current = source ∨ Earlier scope current source := by
  induction path with
  | refl => exact .inl rfl
  | more first _ ih =>
    rcases ih with same | rest
    · exact .inr (same.symm ▸ Relation.TransGen.single first)
    · exact .inr (.tail rest first)

private theorem earlier_of_prefix_in_frame {inside : NativeJudgement true site b} {whole : NativeJudgement true scope a}
    (reply : PrefixReceipt inside) (frame : Frame inside whole) :
    Earlier scope (pack (frame.rebuild reply.reduct)) (pack whole) := by
  obtain ⟨reduct, path, distinct⟩ := reply
  cases path with
  | refl => exact (distinct rfl).elim
  | more first rest =>
    let head := (Receipt.mk _ first).inFrame frame
    have after := PrefixReceipt.tailInFrame frame rest
    rcases earlier_or_equal_of_trace after with same | later
    · exact same.symm ▸ Relation.TransGen.single head.packed
    · exact .tail later head.packed

/-- Reindex a positive source prefix into the actual rebuilt frame
    while keeping its positivity, including across several steps. -/
def PrefixReceipt.reframe {inside : NativeJudgement true site b} {whole : NativeJudgement true scope a}
    (reply : PrefixReceipt inside) (frame : Frame inside whole) : PrefixReceipt whole := by
  refine PrefixReceipt.ofPacked (reply.inFrame frame) ?_
  intro same
  have cycle : Earlier scope (pack whole) (pack whole) :=
    same.symm ▸ earlier_of_prefix_in_frame reply frame
  have accepted := Integrated.exact_stronglyNormalizing.transGen.apply (pack whole)
  have noLoop {node : NativeCutProof scope} (entry : Acc (Earlier scope) node) : ¬ Earlier scope node node := by
    induction entry with
    | intro state _ smaller => exact fun edge => smaller state edge edge
  exact noLoop accepted cycle

private def residualLoop (source : NativeCutProof scope) : Result check supply source :=
  Integrated.exact_stronglyNormalizing.transGen.fix (C := Result check supply) (fun before recurse =>
    let searched := Integrated.Partial.run check before
    match stopped : searched.stop with
    | .terminal _ => ⟨searched, 0, by rw [stopped]; trivial⟩
    | .pending position =>
      match received : supply searched.last position with
      | none => ⟨searched, 0, by rw [stopped]; exact received⟩
      | some reply =>
        let next := pack (position.frame.rebuild reply.reduct)
        have accepted : ReductionPath Integrated.Exact searched.last next := reply.inFrame position.frame
        have positive : Earlier scope next searched.last := earlier_of_prefix_in_frame reply position.frame
        have smaller : Earlier scope next before := by
          rcases earlier_or_equal_of_trace searched.trace with same | beforeResult
          · exact same ▸ positive
          · exact positive.trans beforeResult
        let continued := Result.prepend check supply (searched.trace.trans accepted) (recurse next smaller)
        { continued with replies := continued.replies + 1 }) source

/-- Repeat the certified native search on the residual reached after each
    new reply. Termination uses the same strict rank through nonempty
    exact paths, carrying forward the native trace from the original input. -/
def run (source : NativeCutProof scope) : Result check supply source := residualLoop check supply source

/-- Supplying a positive receipt continues from its rebuilt proof. The
    scheduler retains the earlier trace, but future replies are counted
    and chosen at the actual new residual. -/
theorem run_uses_receipt (source : NativeCutProof scope)
    (position : Located (pending check) (Integrated.Partial.run check source).last.proof)
    (stopped : (Integrated.Partial.run check source).stop = .pending position)
    (reply : PrefixReceipt position.proof)
    (received : supply (Integrated.Partial.run check source).last position = some reply) :
    let next := pack (position.frame.rebuild reply.reduct)
    (run check supply source).replies = (run check supply next).replies + 1 ∧
      (run check supply source).search.last = (run check supply next).search.last := by
  let next := pack (position.frame.rebuild reply.reduct)
  have align : run check supply source =
      let resumed := Result.prepend check supply
        ((Integrated.Partial.run check source).trace.trans (reply.inFrame position.frame)) (run check supply next)
      { resumed with replies := resumed.replies + 1 } := by
    conv => lhs; unfold run residualLoop; rw [WellFounded.fix_eq]
    dsimp only
    split
    · rename_i terminal found
      rw [stopped] at found
      cases found
    · rename_i located found
      have same := Integrated.Partial.Stop.pending.inj (found.symm.trans stopped)
      subst located
      split
      · rename_i denied
        rw [received] at denied
        cases denied
      · rename_i selected found
        have same := Option.some.inj (found.symm.trans received)
        subst selected
        rfl
  rw [align]
  exact ⟨rfl, rfl⟩

theorem Result.inferred_member {source : NativeCutProof scope} (result : Result check supply source) :
    result.search.last.inferredMember = source.inferredMember := result.search.reads

/-- Only reachable residuals need a supply. An unresolved test on a
    residual which has no possible native move needs no receipt. -/
def Covered (source : NativeCutProof scope) : Prop :=
  ∀ (current : NativeCutProof scope), ReductionPath Integrated.Exact source current →
    ∀ (position : Located (pending check) current.proof), (∃ next, Integrated.Full current next) →
      (supply current position).isSome = true

theorem Result.terminal_of_covered {source : NativeCutProof scope} (result : Result check supply source)
    (coverage : Covered check supply source) : ∀ next, ¬ Integrated.Full result.search.last next := by
  intro next edge
  cases stopped : result.search.stop with
  | terminal terminal => exact terminal next edge
  | pending position =>
    have found := coverage result.search.last result.search.trace position ⟨next, edge⟩
    have none := result.exhausted
    rw [stopped] at none
    rw [none] at found
    cases found

open NativeTerms (GuardBases CutReader CompiledPrefix readUnderCuts readGeneratedWithContextualKan)
open GeneratedFormation (Names Resolver)

private noncomputable def readPathCut (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (bases : GuardBases) : CutReader host recognizer :=
  fun ctx {mode} {goal} body => match body with
    | .raw source => match mode, goal, source with
      | .synth, .synth, source => ContextualPathReplay.readCut host recognizer resolve ⟨bases⟩ ctx source
      | _, _, _ => none
    | _ => none

/-- The additional source scan uses the exact original Path endpoint
    evidence under the actual contexts, including dependent binders. -/
noncomputable def readContextualPath (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (bases : GuardBases) {mode : Judgement} {goal : Goal c mode}
    {decls : VariableDeclarations scope} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  readUnderCuts (readPathCut host recognizer resolve bases) written

theorem readContextualPath_covered (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) {ctx : SubstitutionContext} {source : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryCompositionalContexts.Trail source} {reading : SurfaceReading ctx.source}
    (covered : ContextualPathReplay.Covers host recognizer resolve ⟨bases⟩ ctx trail reading)
    (complete : resolve.Complete) :
    ∃ start, readContextualPath host recognizer resolve bases (OrdinaryRightFibreSpines.written ctx source) = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨start, found, reads⟩ := ContextualPathReplay.readCut_complete host recognizer resolve ⟨bases⟩ covered complete
  refine ⟨start, (readUnderCuts.eq_1 (readPathCut host recognizer resolve bases) .synth ctx .synth _).trans ?_, reads⟩
  change (ContextualPathReplay.readCut host recognizer resolve ⟨bases⟩ ctx source).orElse _ = _
  rw [found]
  rfl

noncomputable def readInitial (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (bases : GuardBases) {mode : Judgement} {goal : Goal c mode}
    {decls : VariableDeclarations scope} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  (readGeneratedWithContextualKan host recognizer resolve bases written).orElse
    fun _ => readContextualPath host recognizer resolve bases written

theorem readInitial_covered (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) {ctx : SubstitutionContext} {source : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryCompositionalContexts.Trail source} {reading : SurfaceReading ctx.source}
    (covered : ContextualPathReplay.Covers host recognizer resolve ⟨bases⟩ ctx trail reading)
    (complete : resolve.Complete) :
    ∃ start, readInitial host recognizer resolve bases (OrdinaryRightFibreSpines.written ctx source) = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨contextual, found, reads⟩ := readContextualPath_covered host recognizer resolve bases covered complete
  unfold readInitial
  cases readGeneratedWithContextualKan host recognizer resolve bases (OrdinaryRightFibreSpines.written ctx source) with
  | none => exact ⟨contextual, found, reads⟩
  | some selected =>
    have source := Option.some.inj (selected.compiles.symm.trans contextual.compiles)
    exact ⟨selected, rfl, (Integrated.trace_reads selected.trace).symm.trans
      ((congrArg NativeCutProof.inferredMember source).trans ((Integrated.trace_reads contextual.trace).trans reads))⟩

/-- The written entry computes its certified initial prefix once.
    Subsequent evidence is used at the residual of that very native proof. -/
noncomputable def runWritten (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) {mode : Judgement} {goal : Goal c mode} {decls : VariableDeclarations scope}
    (written : Written scope decls goal) : Option ((proof : NativeCutProof scope) × Result check supply proof) :=
  match readInitial host recognizer resolve bases written with
  | none => (NativeTerms.compile host recognizer written).map fun proof => ⟨proof, run check supply proof⟩
  | some start => some ⟨start.source, Result.prepend check supply start.trace (run check supply start.reduct)⟩

theorem runWritten_reads (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) {mode : Judgement} {goal : Goal c mode} {decls : VariableDeclarations scope}
    {written : Written scope decls goal} {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output) (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, runWritten check supply host recognizer resolve bases written = some result ∧
      result.2.search.last.inferredMember = term.inferredMember := by
  obtain ⟨first, compiled, reads⟩ := NativeTerms.compile_checked host recognizer checked selects
  unfold runWritten
  cases chosen : readInitial host recognizer resolve bases written with
  | none =>
    refine ⟨⟨first, run check supply first⟩, ?_, (run check supply first).inferred_member.trans reads⟩
    simp only [compiled, Option.map_some]
  | some start =>
    have exactSource := Option.some.inj (start.compiles.symm.trans compiled)
    let result : Result check supply start.source := Result.prepend check supply start.trace (run check supply start.reduct)
    exact ⟨⟨start.source, result⟩, rfl, result.inferred_member.trans ((congrArg NativeCutProof.inferredMember exactSource).trans reads)⟩

end Resumption

section SystemRow

open BoundSides (Dimension)
open CutBoundary (FullWall)
open MixedKanFull (movedGuard)
open SystemCutRows (rowContext)
open SystemCutRows.Packet (compiledCut resultFrame restoreRow selectedRow selectedRow_reads)

variable {host : Host} {recognizer : Recognizer} {ctx : SubstitutionContext} {width : Nat}
  {formation : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {guards : Fin width → Dimension ctx.source.dimensionCount}
  {rows : Fin width → Source .check ctx.n ctx.source.dimensionCount}
  (packet : SystemReceipts.Packet host recognizer (decls := ctx.sourceDecls) formation guards rows)
  (chain : NestedKanFull.Chain ctx) (index : Fin width) (full : FullWall (movedGuard ctx (guards index)))

private def rowFrame : Frame (packet.table.proofs index) (selectedRow packet chain index full).proof := by
  refine ⟨fun value => (restoreRow packet chain index full value).proof, rfl, ?_⟩
  intro roots first next move
  exact .convert (compiledCut packet chain).proof.formation (resultFrame packet chain index full).identityIso
    (.underCut (rowContext ctx (guards index) full).geometry.code move)

/-- Once a checked row has been recovered at its signed region, every
    positive receipt for its original proof remains usable through the
    exact row cut and the final system formation. -/
def selectedRowContinuation (receipt : PrefixReceipt (packet.table.proofs index)) :
    PrefixReceipt (selectedRow packet chain index full).proof :=
  receipt.reframe (rowFrame packet chain index full)

theorem selectedRowContinuation_reads (receipt : PrefixReceipt (packet.table.proofs index)) :
    (pack (selectedRowContinuation packet chain index full receipt).reduct).inferredMember =
      (compiledCut packet chain).inferredMember :=
  (Integrated.trace_reads (receipt.inFrame (rowFrame packet chain index full))).symm.trans
    (selectedRow_reads packet chain index full)

end SystemRow

section Pair

variable {family : Small A.family.total} {second : Section (family.reindex a.member)}
  (form : Derivation A.family.total family) {left : NativeJudgement true scope a}
  {right : NativeJudgement true scope second} (firstReply : Receipt left) (secondReply : Receipt right)

/-- Updating the original first proof keeps the exact right-hand
    dependent section. The right reply is reused at the new residual. -/
def afterPairLeft : Receipt (.pair form firstReply.reduct right) :=
  secondReply.inFrame ⟨fun proof => .pair form firstReply.reduct proof, rfl, CompatibleStep.pairRight form firstReply.reduct⟩

theorem pair_replay :
    ReductionPath Integrated.Exact (pack (.pair form left right)) (pack (.pair form firstReply.reduct secondReply.reduct)) := by
  let firstStep := firstReply.inFrame ⟨fun proof => .pair form proof right, rfl, CompatibleStep.pairLeft form right⟩
  exact .more firstStep.packed (.single (afterPairLeft form firstReply secondReply).packed)

theorem pair_replay_reads : (pack (.pair form left right)).inferredMember =
    (pack (.pair form firstReply.reduct secondReply.reduct)).inferredMember :=
  Integrated.trace_reads (pair_replay form firstReply secondReply)

end Pair
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CertifiedResidualReplay
