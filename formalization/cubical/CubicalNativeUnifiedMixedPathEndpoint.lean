import CubicalNativeUnifiedNestedKanFull
import CubicalLexicalDirectNormalizedPrincipal
import CubicalNativeUnifiedPathGlueExposure

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.MixedPathEndpoint

open BoundSides (Dimension)
open DependentPaths (Ambient BoundaryMatches Endpoints Interval endpointPosition endpointSite evaluationSite line siteMap)
open ExtendedHeadDecision (GuardBasis)
open FormationCompiler (Comparison Derivation)
open Lexical (SubstitutionContext)
open NativeCutProof (ofReading declaredPathRedex)
open NestedKanFull (Chain)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 800000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer} {ctx : SubstitutionContext}

/-- Test a scoped endpoint at finite generators of the underlying
dimension context. Across a split term declaration the dimension
expression is unchanged, even when the whole extension is infinite. -/
def endpointTest : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    GuardBasis scope → Dimension scope.dimensionCount → Bool → Bool
  | _, _, scope, .finite probes, expression, side =>
    compareIntervalMaps probes (DependentPaths.scopedPosition scope expression) (endpointPosition _ side)
  | _, _, _, .split prior _, expression, side => endpointTest prior expression side

theorem endpointTest_exact (basis : GuardBasis scope) (expression : Dimension scope.dimensionCount) (side : Bool) :
    endpointTest basis expression side = true ↔ DependentPaths.scopedPosition scope expression = endpointPosition c side := by
  induction basis with
  | @finite context count telescope probes =>
    exact compareIntervalMaps_exact probes (DependentPaths.scopedPosition telescope expression) (endpointPosition context side)
  | @split old oldCount earlier A prior member ih =>
    change endpointTest prior expression side = true ↔
      DependentPaths.scopedPosition (.term earlier A) expression = endpointPosition A.family.total side
    refine (ih expression).trans ?_
    constructor
    · intro previous
      apply Map.equal_of_apply_eq
      intro d site
      exact congrArg (fun (map : Map old Interval) => map.apply site.1) previous
    · intro localSame
      apply Map.equal_of_apply_eq
      intro d site
      have atMember :
          (DependentPaths.scopedPosition earlier expression).apply (member.member.apply site).1 =
            (endpointPosition old side).apply site :=
        congrArg (fun (map : Map A.family.total Interval) => map.apply (member.member.apply site)) localSame
      exact (congrArg (DependentPaths.scopedPosition earlier expression).apply (member.indexed site)).symm.trans atMember

/-- Material retained from an actual checked declared Path
introduction, including both original endpoint derivations. -/
structure Head (scope : Telescope c n) where
  ambient : Ambient c
  body : Section ambient
  ends : Endpoints ambient
  boundary : ∀ side, NativeJudgement false scope (ends side)
  checkedBody : NativeJudgement false scope.dimension body
  fits : BoundaryMatches body ends
  position : Map c Interval

namespace Head

def native (head : Head scope) : NativeCutProof scope :=
  declaredPathRedex head.boundary head.checkedBody head.fits head.position

abbrev oldSite (head : Head scope) := evaluationSite (line head.ends) head.position

def compiled (chain : Chain ctx) (head : Head ctx.source) : NativeCutProof ctx.target :=
  chain.applyNative head.native

def pushed (chain : Chain ctx) (head : Head ctx.source) : NativeCutProof ctx.target :=
  ofReading (head.compiled chain).normalReading

theorem reaches_pushed (chain : Chain ctx) (head : Head ctx.source) :
    ReductionPath NativeCutProof.Step (head.compiled chain) (head.pushed chain) :=
  (head.compiled chain).reaches_normalReading

private theorem selectedSites (head : Head ctx.source) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side) :
    ctx.geometry.map.thenMap (endpointSite ctx.old side) = ctx.geometry.map.thenMap head.oldSite := by
  rw [Head.oldSite, DependentPaths.expectedSite]
  apply Map.equal_of_apply_eq
  intro d site
  exact Prod.ext rfl (congrArg (fun (map : Map ctx.new Interval) => map.apply site) selected).symm

private def sourceFrame (head : Head ctx.source) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side) :
    Comparison ((head.ambient.reindex (endpointSite ctx.old side)).reindex ctx.geometry.map)
      head.ambient (ctx.geometry.map.thenMap head.oldSite) :=
  selectedSites head side selected ▸ successiveProjection head.ambient (endpointSite ctx.old side) ctx.geometry.map

private theorem moved_comparison_map {X Y : Presheaf.{0}} {A : Small X} {B : Small Y}
    {left right : Map Y X} (maps : left = right) (comparison : Comparison B A left) :
    (maps ▸ comparison : Comparison B A right).map.value = comparison.map.value := by
  cases maps
  rfl

/-- Compare the pulled old Path result and the pulled declared
endpoint after the actual positions have been identified. -/
def frame (head : Head ctx.source) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side) :
    Comparison ((head.ambient.reindex (endpointSite ctx.old side)).reindex ctx.geometry.map)
      ((head.ambient.reindex head.oldSite).reindex ctx.geometry.map) (Map.identityMap ctx.new) :=
  (successiveProjection head.ambient head.oldSite ctx.geometry.map).compareAlong (sourceFrame head side selected)

/-- The old declared endpoint, not a synthesized new boundary, gives
the exact dependent section selected by the actual substituted Path
application. -/
theorem endpoint_exact (head : Head ctx.source) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side) :
    convert (head.frame side selected).identityIso ((head.ends side).pull ctx.geometry.map) =
      head.native.member.pull ctx.geometry.map := by
  let target := successiveProjection head.ambient head.oldSite ctx.geometry.map
  let endpoint := (head.ends side).pull ctx.geometry.map
  let computed := head.native.member.pull ctx.geometry.map
  let comparison := head.frame side selected
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  let oldSite := ctx.geometry.map.apply site
  let value := endpoint.member.apply site
  have moved := Comparison.compareAlong_projects (change := Map.identityMap ctx.new) target
    (sourceFrame head side selected) value
  have literal := congrArg (fun (map : Map
      ((head.ambient.reindex (endpointSite ctx.old side)).reindex ctx.geometry.map).family.total head.ambient.family.total) =>
    map.apply value) (moved_comparison_map (selectedSites head side selected)
      (successiveProjection head.ambient (endpointSite ctx.old side) ctx.geometry.map))
  have endpointProjects :
      target.map.value.apply ((convert comparison.identityIso endpoint).member.apply site) =
        ((line head.ends).endpoint side).apply oldSite := by
    exact (congrArg target.map.value.apply (comparison.identityIso_forward value)).trans (moved.trans (literal.trans
      (congrArg (head.ambient.family.reindexFamilyMap (endpointSite ctx.old side)).value.apply
        (Section.recover_value (Comparison.canonical (head.ambient.reindex (endpointSite ctx.old side)) ctx.geometry.map)
          ((head.ends side).along ctx.geometry.map) site))))
  let path := DependentPaths.abstractAt head.body head.ends head.fits
  have positionAt : head.position.apply oldSite = (endpointPosition ctx.new side).apply site :=
    congrArg (fun (map : Map ctx.new Interval) => map.apply site) selected
  have computedProjects :
      target.map.value.apply (computed.member.apply site) = ((line head.ends).endpoint side).apply oldSite := by
    have recovered := Section.recover_value (Comparison.canonical (head.ambient.reindex head.oldSite) ctx.geometry.map)
      (head.native.member.along ctx.geometry.map) site
    have evaluated := DependentPaths.applyHead_value (line head.ends) path head.position oldSite
    exact (congrArg (head.ambient.family.reindexFamilyMap head.oldSite).value.apply recovered).trans
      (evaluated.trans ((congrArg (DependentPaths.evaluate (path.member.apply oldSite).2) positionAt).trans
        ((DependentPaths.evaluate_endpoint (path.member.apply oldSite).2 side).trans
          (congrArg ((line head.ends).endpoint side).apply (path.indexed oldSite)))))
  exact target.lift.ext (((convert comparison.identityIso endpoint).indexed site).trans (computed.indexed site).symm)
    (endpointProjects.trans computedProjects.symm)

def compositeReduct (head : Head ctx.source) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side) : NativeCutProof ctx.target :=
  pack (.convert (.pull head.native.proof.formation ctx.geometry.map) (head.frame side selected).identityIso
    (.substitute rfl ctx.geometry.code (head.boundary side).allowCuts))

/-- Restore the complete literal formation of the original nested
compiler input after selecting the old endpoint proof under the
actual composite map. -/
def reduct (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side) : NativeCutProof ctx.target :=
  chain.retag head.native (head.compositeReduct side selected).proof

theorem reduct_reads (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side) :
    (head.compiled chain).inferredMember = (head.reduct chain side selected).inferredMember := by
  have same := (congrArg (convert (chain.restoreFrame head.native).identityIso)
    (head.endpoint_exact side selected)).trans (chain.restore_member head.native)
  exact congrArg (fun member => InferredMember.mk _ member (chain.applyNative head.native).proof.formation) same.symm

end Head

private theorem exact_structural {first next : NativeCutProof scope}
    (trace : ReductionPath NativeCutProof.Step first next) : first.inferredMember = next.inferredMember := by
  induction trace with
  | refl => rfl
  | more move tail agrees =>
    exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl move)).trans agrees

theorem Head.pushed_reads (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side) :
    (head.pushed chain).inferredMember = (head.reduct chain side selected).inferredMember :=
  (exact_structural (head.reaches_pushed chain)).symm.trans (head.reduct_reads chain side selected)

private theorem Head.pushed_tree (head : Head ctx.source) (chain : Chain ctx) :
    (head.pushed chain).proof.tree = (head.compiled chain).proof.tree := by
  let original := head.compiled chain
  change (ofReading original.normalReading).proof.tree = original.proof.tree
  rw [NativeCutProof.ofReading_normalReading original]
  change original.proof.normalizeCuts.allowCuts.tree = original.proof.tree
  rw [← original.proof.normalizeCuts.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate,
    NativeJudgement.normalizeCuts_tree]

private theorem Head.reduct_decreases (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side) :
    sizeOf (head.reduct chain side selected).proof.tree < sizeOf (head.compiled chain).proof.tree := by
  have literal := chain.tree head.native
  change (head.compiled chain).proof.tree = head.native.proof.tree at literal
  rw [literal]
  change sizeOf (head.boundary side).allowCuts.tree <
    sizeOf (NativeJudgement.RuleTree.node .pathApply [.node .pathAt
      [(head.boundary false).allowCuts.tree, (head.boundary true).allowCuts.tree, head.checkedBody.allowCuts.tree]])
  cases side <;> simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;> omega

/-- Substitution can enable an endpoint that the original Path head
does not yet have. The original declared endpoint is selected at
either side of native structural cut elimination. -/
inductive Root : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    NativeCutProof scope → NativeCutProof scope → Prop where
  | compiled {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
      (selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side) :
      Root (head.compiled chain) (head.reduct chain side selected)
  | pushed {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
      (selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side) :
      Root (head.pushed chain) (head.reduct chain side selected)

theorem Root.reads {first next : NativeCutProof scope} (move : Root first next) :
    first.inferredMember = next.inferredMember := by
  cases move with
  | compiled head chain side selected => exact head.reduct_reads chain side selected
  | pushed head chain side selected => exact head.pushed_reads chain side selected

def roots : NativeCutProof.PackedRoots := ⟨Root⟩

theorem decreasesTree : roots.align.DecreasesTree := by
  apply roots.align_decreasesTree
  intro context count scope first next step
  change Root first next at step
  cases step with
  | compiled head chain side selected => exact head.reduct_decreases chain side selected
  | pushed head chain side selected =>
    rw [head.pushed_tree]
    exact head.reduct_decreases chain side selected

theorem Root.replays {first next : NativeCutProof scope} (move : Root first next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital move.reads)

def mixedPathHead (proof : NativeCutProof scope) : Bool :=
  match proof.proof.tree with
  | .node .pathApply [.node .pathAt _] => true
  | _ => false

theorem Root.mixedPathHead {first next : NativeCutProof scope} (move : Root first next) : mixedPathHead first = true := by
  cases move with
  | compiled head chain side selected =>
    change (MixedPathEndpoint.mixedPathHead (chain.applyNative head.native)) = true
    unfold MixedPathEndpoint.mixedPathHead
    rw [chain.tree]
    rfl
  | pushed head chain side selected =>
    unfold MixedPathEndpoint.mixedPathHead
    rw [head.pushed_tree]
    change (MixedPathEndpoint.mixedPathHead (chain.applyNative head.native)) = true
    unfold MixedPathEndpoint.mixedPathHead
    rw [chain.tree]
    rfl

private def packedPosition {A : Small c} {a : Section A} :
    NativeJudgement true scope a → Option (Map c Interval)
  | .pathApply _ _ _ position => some position
  | _ => none

private theorem selected_position {operand output : SurfaceReading scope} (position : Dimension scope.dimensionCount)
    (selected : operand.pathApplyScoped position = some output) :
    packedPosition (ofReading output).proof = some (WrittenPosition.ofScoped scope position).interpret := by
  obtain ⟨_, _, _, _, _, _, _, same⟩ :=
    SurfaceReading.pathApply_operand (WrittenPosition.ofScoped scope position) selected
  subst output
  rfl

private theorem inferred_position {source : Source .synth n scope.dimensionCount} {output : SurfaceReading scope}
    (position : Dimension scope.dimensionCount)
    (checked : Derives host recognizer (_decls := decls) (.pathApply source position) .synth output) :
    packedPosition (ofReading output).proof = some (DependentPaths.scopedPosition scope position) := by
  cases checked with
  | pathApply accepts selected =>
    exact (selected_position position selected).trans
      (congrArg some (WrittenPosition.interpret_scoped scope position))

private def fromEvidence {A : Small c} {a : Section A} {p : NativeJudgement true scope a} :
    PathGlueExposure.Evidence p → Option {head : Head scope // head.native = pack p}
  | .path boundary checked fits position => some ⟨⟨_, _, _, boundary, checked, fits, position⟩, rfl⟩
  | .glue _ _ _ _ => none

private theorem fromEvidence_complete {A : Small c} {a : Section A} {p : NativeJudgement true scope a}
    (exposure : PathGlueExposure.Evidence p) (isPath : (packedPosition p).isSome = true) :
    (fromEvidence exposure).isSome = true := by
  cases exposure with
  | path => rfl
  | glue => contradiction

variable {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {body : Source .check ctx.n (ctx.source.dimensionCount + 1)}
  {position : Dimension ctx.source.dimensionCount}

abbrev rawSource (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (body : Source .check ctx.n (ctx.source.dimensionCount + 1)) (position : Dimension ctx.source.dimensionCount) :=
  Source.pathApply (.ascribe type (.path body)) position

def written (chain : Chain ctx) (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (body : Source .check ctx.n (ctx.source.dimensionCount + 1)) (position : Dimension ctx.source.dimensionCount) :
    Written ctx.target ctx.targetDecls .synth :=
  chain.applyWritten (.raw (rawSource type body position))

structure Candidate (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (body : Source .check ctx.n (ctx.source.dimensionCount + 1)) (position : Dimension ctx.source.dimensionCount) where
  source : PathGlueExposure.Packet host recognizer ctx.sourceDecls (rawSource type body position)
  head : Head ctx.source
  original : head.native = ofReading source.reading
  argument : head.position = DependentPaths.scopedPosition ctx.source position

def Candidate.fromExposed (source : PathGlueExposure.Packet host recognizer ctx.sourceDecls (rawSource type body position)) :
    Option (Candidate host recognizer ctx type body position) := do
  let obtained ← fromEvidence source.evidence
  have read : packedPosition obtained.val.native.proof = some (DependentPaths.scopedPosition ctx.source position) :=
    (congrArg (fun p => packedPosition p.proof) obtained.property).trans (inferred_position position source.accepts)
  have exact : obtained.val.position = DependentPaths.scopedPosition ctx.source position := Option.some.inj read
  return ⟨source, obtained.val, obtained.property, exact⟩

theorem Candidate.fromExposed_complete
    (source : PathGlueExposure.Packet host recognizer ctx.sourceDecls (rawSource type body position)) :
    (Candidate.fromExposed source).isSome = true := by
  have known : (packedPosition (ofReading source.reading).proof).isSome = true := by
    rw [inferred_position position source.accepts]
    rfl
  have available := fromEvidence_complete source.evidence known
  obtain ⟨head, reads⟩ := Option.isSome_iff_exists.mp available
  unfold Candidate.fromExposed
  rw [reads]
  rfl

noncomputable def readCandidate (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (body : Source .check ctx.n (ctx.source.dimensionCount + 1)) (position : Dimension ctx.source.dimensionCount) :
    Option (Candidate host recognizer ctx type body position) :=
  (PathGlueExposure.readPath host recognizer ctx.sourceDecls type body position).bind Candidate.fromExposed

theorem Candidate.compiles (found : Candidate host recognizer ctx type body position) (chain : Chain ctx) :
    NativeTerms.compile host recognizer (written chain type body position) = some (found.head.compiled chain) := by
  have exact := chain.compiles host recognizer (Written.raw (rawSource type body position))
  unfold written
  rw [exact, found.source.compiled, Option.map_some]
  exact congrArg some (congrArg chain.applyNative found.original).symm

theorem Candidate.argument_along (found : Candidate host recognizer ctx type body position) (chain : Chain ctx) :
    ctx.geometry.map.thenMap found.head.position = DependentPaths.scopedPosition ctx.target (chain.signed position) :=
  (congrArg (ctx.geometry.map.thenMap ·) found.argument).trans
    ((ctx.geometry.position position).trans (congrArg (DependentPaths.scopedPosition ctx.target) (chain.signed_composite position).symm))

inductive Selection (found : Candidate host recognizer ctx type body position) where
  | endpoint (side : Bool) (selected : ctx.geometry.map.thenMap found.head.position = endpointPosition ctx.new side)
  | openPosition (absent : ∀ side, ctx.geometry.map.thenMap found.head.position ≠ endpointPosition ctx.new side)

def Candidate.decide (found : Candidate host recognizer ctx type body position)
    (chain : Chain ctx) (basis : GuardBasis ctx.target) : Selection found :=
  let signed := chain.signed position
  let exact := fun side => (endpointTest_exact basis signed side).trans
    ⟨fun selected => (found.argument_along chain).trans selected, fun selected => (found.argument_along chain).symm.trans selected⟩
  if zero : endpointTest basis signed false = true then .endpoint false ((exact false).mp zero)
  else if one : endpointTest basis signed true = true then .endpoint true ((exact true).mp one)
  else .openPosition fun side selected => by
    cases side
    · exact zero ((exact false).mpr selected)
    · exact one ((exact true).mpr selected)

structure Packet (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (body : Source .check ctx.n (ctx.source.dimensionCount + 1)) (position : Dimension ctx.source.dimensionCount) where
  candidate : Candidate host recognizer ctx type body position
  choice : Selection candidate

noncomputable def read (host : Host) (recognizer : Recognizer) (chain : Chain ctx)
    (basis : GuardBasis ctx.target) (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (body : Source .check ctx.n (ctx.source.dimensionCount + 1)) (position : Dimension ctx.source.dimensionCount) :
    Option (Packet host recognizer ctx type body position) :=
  (readCandidate host recognizer ctx type body position).map fun found => ⟨found, found.decide chain basis⟩

def Packet.reduct (packet : Packet host recognizer ctx type body position) (chain : Chain ctx) :
    Option {next // Root (packet.candidate.head.compiled chain) next} :=
  match packet.choice with
  | .endpoint side selected => some ⟨_, .compiled packet.candidate.head chain side selected⟩
  | .openPosition _ => none

def Packet.pushedReduct (packet : Packet host recognizer ctx type body position) (chain : Chain ctx) :
    Option {next // Root (packet.candidate.head.pushed chain) next} :=
  match packet.choice with
  | .endpoint side selected => some ⟨_, .pushed packet.candidate.head chain side selected⟩
  | .openPosition _ => none

theorem Packet.reduct_iff (packet : Packet host recognizer ctx type body position) (chain : Chain ctx) :
    (packet.reduct chain).isSome = true ↔
      ∃ side, ctx.geometry.map.thenMap packet.candidate.head.position = endpointPosition ctx.new side := by
  unfold Packet.reduct
  split
  · rename_i side selected branch
    exact ⟨fun _ => ⟨side, selected⟩, fun _ => rfl⟩
  · rename_i absent branch
    exact ⟨fun impossible => by contradiction, fun ⟨side, selected⟩ => (absent side selected).elim⟩

theorem Packet.compiles (packet : Packet host recognizer ctx type body position) (chain : Chain ctx) :
    NativeTerms.compile host recognizer (written chain type body position) = some (packet.candidate.head.compiled chain) :=
  packet.candidate.compiles chain

theorem read_iff (basis : GuardBasis ctx.target) (chain : Chain ctx) :
    (read host recognizer chain basis type body position).isSome = true ↔
      (PathGlueExposure.readPath host recognizer ctx.sourceDecls type body position).isSome = true := by
  unfold read readCandidate
  rcases PathGlueExposure.readPath host recognizer ctx.sourceDecls type body position with _ | source
  · rfl
  · obtain ⟨found, decoder⟩ := Option.isSome_iff_exists.mp (Candidate.fromExposed_complete source)
    rw [Option.bind_some, decoder, Option.map_some]
    rfl

section Parser

/-- A direct declared Path application below any number of actual
written cuts. Each constructor recovers an actual source derivation. -/
inductive Parsed (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1
  | application {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Source (.russell .formation) n scope.dimensionCount}
      {body : Source .check n (scope.dimensionCount + 1)} {position : Dimension scope.dimensionCount}
      (exposure : PathGlueExposure.Packet host recognizer decls (.pathApply (.ascribe type (.path body)) position)) :
      Parsed host recognizer (Written.raw (.pathApply (.ascribe type (.path body)) position) : Written scope decls .synth)
  | cut (cut : SubstitutionContext) {mode : Judgement} {goal : Goal cut.old mode}
      {body : Written cut.source cut.sourceDecls goal} (prior : Parsed host recognizer body) :
      Parsed host recognizer (.cut cut body)

private noncomputable def parseRaw (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} :
    {mode : Judgement} → (goal : Goal c mode) → (source : Source mode n scope.dimensionCount) →
      Option (Parsed host recognizer (Written.raw source : Written scope decls goal))
  | _, .synth, .pathApply (.ascribe type (.path body)) position =>
    (PathGlueExposure.readPath host recognizer decls type body position).map Parsed.application
  | _, _, _ => none

noncomputable def parse (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) →
      Option (Parsed host recognizer written)
  | _, _, _, _, _, goal, .raw source => parseRaw host recognizer goal source
  | _, _, _, _, _, _, .original _ => none
  | _, _, _, _, _, _, @Written.cut _ ctx _ body => (parse host recognizer body).map (Parsed.cut ctx)
termination_by structural _ _ _ _ _ _ written => written

theorem Parsed.accepted {mode : Judgement} {goal : Goal c mode} {source : Written scope decls goal}
    (parsed : Parsed host recognizer source) : ∃ output, Written.Checks host recognizer source output := by
  induction parsed with
  | application exposure => exact ⟨_, .raw exposure.accepts⟩
  | cut cut prior ih =>
    obtain ⟨entry, checked⟩ := ih
    exact ⟨_, .cut checked⟩

theorem parse_of_chain (chain : Chain ctx)
    (exposed : (PathGlueExposure.readPath host recognizer ctx.sourceDecls type body position).isSome = true) :
    (parse host recognizer (written chain type body position)).isSome = true := by
  induction chain with
  | single cut =>
    obtain ⟨source, checks⟩ := Option.isSome_iff_exists.mp exposed
    simp only [written, Chain.applyWritten, parse, parseRaw, checks, Option.map_some]
    rfl
  | @append priorCtx prior new k target targetDecls nextWritten geometry ih =>
    obtain ⟨found, reads⟩ := Option.isSome_iff_exists.mp (ih exposed)
    let next := priorCtx.next target targetDecls geometry
    exact Option.isSome_iff_exists.mpr
      ⟨Parsed.cut next found, congrArg (Option.map (Parsed.cut next)) reads⟩

end Parser

namespace SuccessiveEndpoint

private def empty : Telescope PresheafNat.terminal 0 := .empty PresheafNat.terminal
private def middle := empty.dimension
private def first : SubstitutionContext := SubstitutionContext.singleDimension (VariableDeclarations.default middle) .bottom
private def second := LexicalSubstitution.Geometry.singleDimension empty .top

def context : SubstitutionContext := first.thenDo empty (VariableDeclarations.default empty) second

def chain : Chain context := .append (.single first) empty (VariableDeclarations.default empty) second

def expression : Dimension context.source.dimensionCount :=
  .meet (.literal ⟨0, by decide⟩ false) (.literal ⟨1, by decide⟩ true)

theorem before_cuts : ∀ side, DependentPaths.scopedPosition context.source expression ≠ endpointPosition context.old side := by
  intro side same
  have checked := (endpointTest_exact (.finite FiniteGenerators.terminal.interval.interval) expression side).mpr same
  cases side <;> contradiction

theorem after_first : ∀ side,
    DependentPaths.scopedPosition first.target ((Chain.single first).signed expression) ≠ endpointPosition first.new side := by
  intro side same
  have checked := (endpointTest_exact (.finite FiniteGenerators.terminal.interval) ((Chain.single first).signed expression) side).mpr same
  cases side <;> contradiction

theorem after_both :
    DependentPaths.scopedPosition context.target (chain.signed expression) = endpointPosition context.new true :=
  (endpointTest_exact (.finite FiniteGenerators.terminal) (chain.signed expression) true).mp rfl

end SuccessiveEndpoint
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.MixedPathEndpoint
