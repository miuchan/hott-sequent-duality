import CubicalNativeUnifiedQuotedPathEndpoint

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.QuotedPathInterior

open BoundSides (Dimension)
open DependentPaths (endpointPosition scopedPosition siteMap)
open ExtendedHeadDecision (GuardBasis)
open FormationCompiler (Comparison)
open GeneratedFormation (Names Resolver)
open Lexical (SubstitutionContext substitutionComparisonThen substitutionSectionThen)
open NativeCutProof (ofReading)
open NestedKanFull (Chain)
open PathGlueRetag (PrincipalRetagComputation principal_retag_is_retag retag_trace_reads)
open QuotedPathEndpoint (Head Packet GuardBases rawSource)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 800000

variable {ctx : SubstitutionContext} {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

/-- Enter the original body declaration at the actual signed
coordinate obtained by composing all the written mixed cuts. -/
def route (head : Head ctx.source) (chain : Chain ctx) : Map ctx.new (Russell.UATransport.intervalProduct ctx.old) :=
  MixedSubstitution.pairDimension ctx.geometry.map (scopedPosition ctx.target (chain.signed head.position))

def routeCode (head : Head ctx.source) (chain : Chain ctx) : MixedSubstitution.Code ctx.new ctx.source.dimension (route head chain) :=
  .dimension ctx.geometry.code (scopedPosition ctx.target (chain.signed head.position))

theorem route_exact (head : Head ctx.source) (chain : Chain ctx) :
    route head chain = ctx.geometry.map.thenMap (siteMap head.direct.position) := by
  have written := WrittenPosition.interpret_scoped ctx.source head.position
  have same : ctx.geometry.map.thenMap head.direct.position = scopedPosition ctx.target (chain.signed head.position) :=
    (congrArg (ctx.geometry.map.thenMap ·) written).trans ((ctx.geometry.position head.position).trans
      (congrArg (scopedPosition ctx.target) (chain.signed_composite head.position).symm))
  apply Map.equal_of_apply_eq
  intro d point
  exact Prod.ext rfl (congrArg (fun (map : Map ctx.new DependentPaths.Interval) => map.apply point) same.symm)

def staged (head : Head ctx.source) (chain : Chain ctx) : NativeCutProof ctx.target := chain.applyNative head.bodyReduct

def signedCut (head : Head ctx.source) (chain : Chain ctx) : NativeCutProof ctx.target :=
  (pack head.inside.term.read.allowCuts).underSubstitution ctx.target (routeCode head chain)

/-- The literal β residual fuses to this exact signed code by the
original native cut-fusion rules. Formation restoration is separate
because bare cut fusion preserves the unital observation. -/
theorem staged_fuses (head : Head ctx.source) (chain : Chain ctx) :
    ReductionPath (NativeCutProof.Compatible NativeCutProof.literalNativeUnitalCutPackedRoots.align)
      (staged head chain) (signedCut head chain) := by
  let body := pack head.inside.term.read.allowCuts
  let first := MixedSubstitution.Code.factor ctx.source.dimension (siteMap head.direct.position)
  let combined := first.precompose ctx.geometry.map
  have same := NativeCutProof.underSubstitution_same_map body ctx.target (route_exact head chain).symm combined (routeCode head chain)
  have fuse := (NativeCutProof.LiteralNativeUnitalCut.fuse (target := ctx.target) ctx.source body first ctx.geometry.code).compatible
  exact (chain.fuses head.bodyReduct).trans (.single (Eq.mp (congrArg (fun next =>
    NativeCutProof.Compatible NativeCutProof.literalNativeUnitalCutPackedRoots.align
      (head.bodyReduct.underSubstitution ctx.target ctx.geometry.code) next) same) fuse))

private def fromStaged (head : Head ctx.source) (chain : Chain ctx) :
    Comparison (staged head chain).type head.ambient (ctx.geometry.map.thenMap (siteMap head.direct.position)) :=
  substitutionComparisonThen (Comparison.canonical head.ambient (siteMap head.direct.position)) (chain.projection head.bodyReduct)

private def fromSigned (head : Head ctx.source) (chain : Chain ctx) :
    Comparison (head.ambient.reindex (route head chain)) head.ambient (ctx.geometry.map.thenMap (siteMap head.direct.position)) :=
  route_exact head chain ▸ Comparison.canonical head.ambient (route head chain)

/-- Compare the one-shot signed reading to the literal nested
formation via their Cartesian maps into the same chosen family. -/
def resultFrame (head : Head ctx.source) (chain : Chain ctx) :
    Comparison (head.ambient.reindex (route head chain)) (staged head chain).type (Map.identityMap ctx.new) :=
  (fromStaged head chain).compareAlong (fromSigned head chain)

private theorem transport_map {X Y : Presheaf.{0}} {A : Small X} {B : Small Y} {first next : Map Y X}
    (same : first = next) (comparison : Comparison B A first) :
    (same ▸ comparison : Comparison B A next).map.value = comparison.map.value := by
  cases same
  rfl

private theorem signed_compares (head : Head ctx.source) (chain : Chain ctx) :
    Section.Compares (fromSigned head chain) head.inside.member (head.inside.member.pull (route head chain)) := by
  intro d point
  let chosen := (head.inside.member.pull (route head chain)).member.apply point
  let native := Comparison.canonical head.ambient (route head chain)
  have moved := congrArg (fun (map : Map (head.ambient.reindex (route head chain)).family.total
      head.ambient.family.total) => map.apply chosen) (transport_map (route_exact head chain) native)
  exact moved.trans ((Section.recover_compares native head.inside.member point).trans
    (congrArg (fun (map : Map ctx.new _) => head.inside.member.member.apply (map.apply point)) (route_exact head chain)))

private theorem staged_compares (head : Head ctx.source) (chain : Chain ctx) :
    Section.Compares (fromStaged head chain) head.inside.member (staged head chain).member :=
  substitutionSectionThen (Section.recover_compares (Comparison.canonical head.ambient (siteMap head.direct.position)) head.inside.member)
    (chain.member_compares head.bodyReduct)

def fused (head : Head ctx.source) (chain : Chain ctx) : NativeCutProof ctx.target :=
  pack (.convert (staged head chain).proof.formation (resultFrame head chain).identityIso
    (signedCut head chain).proof)

theorem fused_formation (head : Head ctx.source) (chain : Chain ctx) :
    (fused head chain).proof.formation = (staged head chain).proof.formation := rfl

theorem fused_reads (head : Head ctx.source) (chain : Chain ctx) : (fused head chain).inferredMember = (staged head chain).inferredMember := by
  let frame := resultFrame head chain
  let moved := head.inside.member.pull (route head chain)
  have compares : Section.Compares frame (staged head chain).member moved :=
    Comparison.compareAlong_sections (change := Map.identityMap ctx.new) (fromStaged head chain) (fromSigned head chain)
      (staged_compares head chain) (signed_compares head chain)
  have equal : convert frame.identityIso moved = (staged head chain).member :=
    section_eq_of_member (Map.equal_of_apply_eq fun site => (frame.identityIso_forward (moved.member.apply site)).trans (compares site))
  exact congrArg (fun value => InferredMember.mk _ value (staged head chain).proof.formation) equal

theorem compiled_reads (head : Head ctx.source) (chain : Chain ctx) :
    (head.compiled chain).inferredMember = (fused head chain).inferredMember :=
  (retag_trace_reads ((head.body_trace chain).lift id (fun step => .single (principal_retag_is_retag step)))).trans
    (fused_reads head chain).symm

private theorem same_structural {first next : NativeCutProof scope} (trace : ReductionPath NativeCutProof.Step first next) :
    first.inferredMember = next.inferredMember := by
  induction trace with
  | refl => rfl
  | more move tail rest => exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl move)).trans rest

private theorem pushed_tree (head : Head ctx.source) (chain : Chain ctx) :
    (head.pushed chain).proof.tree = (head.compiled chain).proof.tree := by
  let input := head.compiled chain
  change (ofReading input.normalReading).proof.tree = input.proof.tree
  rw [NativeCutProof.ofReading_normalReading input]
  change input.proof.normalizeCuts.allowCuts.tree = input.proof.tree
  rw [← input.proof.normalizeCuts.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate, NativeJudgement.normalizeCuts_tree]

private theorem direct_body_decreases (head : Head scope) : sizeOf head.bodyReduct.proof.tree < sizeOf head.direct.native.proof.tree :=
  (NativeCutProof.DeclaredPathRoot.beta head.endpointProof head.inside.term.read head.fits head.direct.position
    (MixedSubstitution.Code.factor scope.dimension (siteMap head.direct.position))).treeSize_lt

theorem fused_decreases (head : Head ctx.source) (chain : Chain ctx) :
    sizeOf (fused head chain).proof.tree < sizeOf (head.compiled chain).proof.tree := by
  unfold QuotedPathEndpoint.Head.compiled
  rw [chain.tree, head.sameTree]
  exact direct_body_decreases head

inductive Root : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    NativeCutProof scope → NativeCutProof scope → Prop where
  | compiled {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) : Root (head.compiled chain) (fused head chain)
  | pushed {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) : Root (head.pushed chain) (fused head chain)

def roots : NativeCutProof.PackedRoots := ⟨Root⟩

theorem Root.reads {first next : NativeCutProof scope} (move : Root first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | compiled head chain => exact compiled_reads head chain
  | pushed head chain => exact (same_structural (head.compiled chain).reaches_normalReading).symm.trans (compiled_reads head chain)

theorem decreasesTree : roots.align.DecreasesTree := by
  apply roots.align_decreasesTree
  intro context count scope first next step
  change Root first next at step
  cases step with
  | compiled head chain => exact fused_decreases head chain
  | pushed head chain => rw [pushed_tree head chain]; exact fused_decreases head chain

theorem Root.replays {first next : NativeCutProof scope} (move : Root first next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital move.reads)

private theorem exposed_path (head : Head ctx.source) (chain : Chain ctx) :
    MixedPathEndpoint.mixedPathHead (head.compiled chain) = true := by
  unfold MixedPathEndpoint.mixedPathHead QuotedPathEndpoint.Head.compiled
  rw [chain.tree, head.sameTree]
  rfl

theorem Root.mixedPathHead {first next : NativeCutProof scope} (move : Root first next) : MixedPathEndpoint.mixedPathHead first = true := by
  cases move with
  | compiled head chain => exact exposed_path head chain
  | pushed head chain => unfold MixedPathEndpoint.mixedPathHead; rw [pushed_tree head chain]; exact exposed_path head chain

/-- Exhibit the two original contextual β premises and the actual
one-shot cut separately from the final formation comparison. -/
theorem Root.expands {first next : NativeCutProof scope} (move : Root first next) :
    ∃ literal signed : NativeCutProof scope,
      NativeCutProof.SymmetricConversion PrincipalRetagComputation first literal ∧
      ReductionPath (NativeCutProof.Compatible NativeCutProof.literalNativeUnitalCutPackedRoots.align) literal signed ∧
      next.inferredMember = literal.inferredMember := by
  have old {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) :
      NativeCutProof.SymmetricConversion PrincipalRetagComputation (head.compiled chain) (staged head chain) :=
    (head.body_trace chain).lift id (fun move => .single (.inl move))
  cases move with
  | compiled head chain => exact ⟨_, _, old head chain, staged_fuses head chain, fused_reads head chain⟩
  | pushed head chain =>
    have structural : NativeCutProof.SymmetricConversion PrincipalRetagComputation (head.compiled chain) (head.pushed chain) :=
      (head.compiled chain).reaches_normalReading.lift id (fun step => .single (.inl (.inl step)))
    exact ⟨_, _, structural.reverse.trans (old head chain), staged_fuses head chain, fused_reads head chain⟩

section Source

variable {host : Host} {recognizer : Recognizer} {decls : VariableDeclarations scope}
  {outer : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {sourceCode : Source (.russell .code) ctx.n ctx.source.dimensionCount}
  {body : Source .check ctx.n (ctx.source.dimensionCount + 1)} {position : Dimension ctx.source.dimensionCount}

structure Candidate (host : Host) (recognizer : Recognizer) {mode : Judgement} {goal : Goal c mode}
    (source : Written scope decls goal) where
  initial : NativeCutProof scope
  target : NativeCutProof scope
  compiles : NativeTerms.compile host recognizer source = some initial
  reduction : Root initial target
  literal : NativeCutProof scope
  literalTrace : ReductionPath PrincipalRetagComputation initial literal
  fusedReading : target.inferredMember = literal.inferredMember

def Candidate.ofPacket (packet : Packet host recognizer ctx.sourceDecls outer sourceCode body position) (chain : Chain ctx) :
    Candidate host recognizer (QuotedPathEndpoint.written chain outer sourceCode body position) :=
  ⟨packet.head.compiled chain, fused packet.head chain, packet.compiles chain, .compiled packet.head chain,
    staged packet.head chain, packet.head.body_trace chain, fused_reads packet.head chain⟩

/-- Select the fused body computation only after proving that neither
side is selected at this actual signed target coordinate. -/
def openCandidate (packet : Packet host recognizer ctx.sourceDecls outer sourceCode body position) (chain : Chain ctx)
    (basis : GuardBasis ctx.target) : Option {_selected : Candidate host recognizer
      (QuotedPathEndpoint.written chain outer sourceCode body position) //
        ∀ side, ctx.geometry.map.thenMap packet.head.direct.position ≠ endpointPosition ctx.new side} :=
  match packet.head.select chain basis with
  | .endpoint _ _ => none
  | .openPosition absent => some ⟨Candidate.ofPacket packet chain, absent⟩

theorem openCandidate_iff (packet : Packet host recognizer ctx.sourceDecls outer sourceCode body position) (chain : Chain ctx)
    (basis : GuardBasis ctx.target) : (openCandidate packet chain basis).isSome = true ↔
      ∀ side, ctx.geometry.map.thenMap packet.head.direct.position ≠ endpointPosition ctx.new side := by
  unfold openCandidate
  split
  · rename_i side checked branch
    exact ⟨fun impossible => by contradiction, fun absent => (absent side checked).elim⟩
  · rename_i absent branch
    exact ⟨fun _ => absent, fun _ => rfl⟩

private noncomputable def cutCandidate {names : Names} (resolve : Resolver names) (host : Host) (recognizer : Recognizer)
    (chain : Chain ctx) (term : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (Candidate host recognizer (chain.applyWritten (.raw term))) :=
  match term with
  | .pathApply (.ascribe outer (.convert (.ascribeCode sourceCode (.path body)))) position =>
    (QuotedPathEndpoint.read resolve host recognizer ctx.sourceDecls outer sourceCode body position).map (Candidate.ofPacket · chain)
  | _ => none

/-- Locate and contract the original checked converted Path under
all its written cuts. The body computation is valid at every
coordinate and requires no finite guard basis. -/
noncomputable def readWritten {names : Names} (resolve : Resolver names) (host : Host) (recognizer : Recognizer)
    {mode : Judgement} {goal : Goal c mode} (source : Written scope decls goal) : Option (Candidate host recognizer source) :=
  (WrittenCutSpine.read source).bind fun found =>
    match found with
    | .raw _ => none
    | .cuts chain term => cutCandidate resolve host recognizer chain term

theorem readWritten_complete {names : Names} (resolve : Resolver names) (chain : Chain ctx)
    {packet : Packet host recognizer ctx.sourceDecls outer sourceCode body position}
    (checked : QuotedPathEndpoint.read resolve host recognizer ctx.sourceDecls outer sourceCode body position = some packet) :
    readWritten resolve host recognizer (QuotedPathEndpoint.written chain outer sourceCode body position) =
      some (Candidate.ofPacket packet chain) := by
  unfold readWritten
  rw [WrittenCutSpine.read_chain, Option.bind_some]
  simp only [cutCandidate, checked, Option.map_some]

end Source

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.QuotedPathInterior
