import CubicalNativeUnifiedSystemCutRows

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CoveringKan

open BoundSides (Dimension)
open CutBoundary (FullWall)
open ExtendedHeadDecision (GuardBasis KanHead)
open FormationCompiler (Comparison)
open Lexical (SubstitutionContext)
open NestedKanFull (Chain)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 1100000

variable {ctx : SubstitutionContext} {width : Nat} {host : Host} {recognizer : Recognizer}
  {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
  {cap : Source .synth ctx.n ctx.source.dimensionCount}
  {guards : Fin width → Dimension ctx.source.dimensionCount}
  {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}

abbrev moved (ctx : SubstitutionContext) (guards : Fin width → Dimension ctx.source.dimensionCount) :=
  fun i => MixedKanFull.movedGuard ctx (guards i)

abbrev region (ctx : SubstitutionContext) (guards : Fin width → Dimension ctx.source.dimensionCount) (i : Fin width) :=
  (moved ctx guards i).interpret.face

def row (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (i : Fin width) :
    NativeCutProof (.face ctx.target (region ctx guards i)) :=
  NestedKanFull.wallReduct (ctx := SystemCutRows.regionContext ctx (region ctx guards i))
    (SystemCutRows.regionChain chain (region ctx guards i)) head i (SystemCutRows.movedFace_full (ctx := ctx) (guards i))

theorem row_reads (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (i : Fin width) :
    (row chain head i).inferredMember =
      (NestedKanFull.compiled chain head).inferredMember.onPullback (forgetFace (region ctx guards i)) :=
  (NestedKanFull.wallReduct_reads (ctx := SystemCutRows.regionContext ctx (region ctx guards i))
    (SystemCutRows.regionChain chain (region ctx guards i)) head i (SystemCutRows.movedFace_full (ctx := ctx) (guards i))).symm

private abbrev oldFace (i : Fin width) := SystemCutRows.sourceFace ctx (guards i)

private def upperContext (i : Fin width) : SubstitutionContext :=
  let regionCtx := SystemCutRows.regionContext ctx (region ctx guards i)
  let rowCtx := SystemCutRows.rowContext regionCtx (guards i) (SystemCutRows.movedFace_full (ctx := ctx) (guards i))
  let close := SubstitutionContext.singleDimension (ctx.sourceDecls.faceExtension (oldFace (ctx := ctx) (guards := guards) i)) .top
  close.thenDo rowCtx.target rowCtx.targetDecls rowCtx.geometry

private theorem upperContext_route (i : Fin width) :
    (upperContext (ctx := ctx) (guards := guards) i).geometry.map =
      MixedKanFull.route (SystemCutRows.regionContext ctx (region ctx guards i)) (guards i)
        (SystemCutRows.movedFace_full (ctx := ctx) (guards i)) := by
  apply Map.equal_of_apply_eq
  intro d site
  exact Prod.ext (Subtype.ext rfl) rfl

private abbrev wallGoal (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (i : Fin width) :
    Lexical.TypeReading (Russell.UATransport.intervalProduct (oldFace (ctx := ctx) (guards := guards) i).context) :=
  ⟨⟨_, .pull head.ambient.expected.form (WrittenFace.ofScoped ctx.source (guards i)).interpret.includeInterval⟩, none⟩

/-- Use the independently checked original wall and its original
formation conversion. The typed cut sets only its composition
coordinate to the upper end and enters the actual moved row. -/
def rowSource (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (i : Fin width) :
    Written (.face ctx.target (region ctx guards i)) (ctx.targetDecls.faceExtension (region ctx guards i))
      (pullGoal (upperContext (ctx := ctx) (guards := guards) i).geometry.map (.check (wallGoal head i))) :=
  .cut (upperContext (ctx := ctx) (guards := guards) i) (.raw (.convert (walls i)))

theorem rowSource_checks (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (i : Fin width) :
    ∃ observed, Written.Checks host recognizer (rowSource head i) observed :=
  ⟨_, .cut (.raw (.convert (head.wallsAt i) (head.boundary.wallsChecked i)))⟩

def upperProof (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (i : Fin width) :
    NativeCutProof (.face ctx.target (region ctx guards i)) :=
  (pack (head.boundary.walls i).term.read.allowCuts).underSubstitution _
    (MixedKanFull.routeCode (SystemCutRows.regionContext ctx (region ctx guards i)) (guards i)
      (SystemCutRows.movedFace_full (ctx := ctx) (guards i)))

theorem rowSource_compiles (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (i : Fin width) :
    NativeTerms.compile host recognizer (rowSource head i) = some (upperProof head i) := by
  let selected := (upperContext (ctx := ctx) (guards := guards) i)
  let original := Written.raw (.convert (walls i)) (goal := .check (wallGoal head i)) (decls := selected.sourceDecls)
  have checked : Derives host recognizer (_decls := selected.sourceDecls) (.convert (walls i)) (.check (wallGoal head i))
      (head.boundary.walls i) := .convert (head.wallsAt i) (head.boundary.wallsChecked i)
  have compiled : NativeTerms.compile host recognizer original = some (pack (head.boundary.walls i).term.read.allowCuts) := by
    change ((run host recognizer selected.source selected.sourceDecls (.convert (walls i)) (.check (wallGoal head i))).bind
      (NativeTerms.termReading (.check (wallGoal head i)))).map NativeCutProof.ofReading = _
    rw [(run_iff _ _ _ _ _).mpr checked]
    rfl
  have cut := congrArg (Option.map (fun (proof : NativeCutProof selected.source) => proof.underSubstitution selected.target selected.geometry.code)) compiled
  exact cut.trans (congrArg some (NativeCutProof.underSubstitution_same_map (pack (head.boundary.walls i).term.read.allowCuts) _
    (upperContext_route (ctx := ctx) (guards := guards) i) _ _))

private theorem row_formation (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (i : Fin width) :
    (row chain head i).proof.formation =
      .pull (NestedKanFull.compiled chain head).proof.formation (forgetFace (region ctx guards i)) := rfl

private theorem row_overlap (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (i j : Fin width) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (s := .face ctx.target (CheckedTermSystems.intersection (region ctx guards i) (region ctx guards j)))
      (NativeSystemProofTables.cutOn (row chain head i).proof fun active => active.1)
      (NativeSystemProofTables.cutOn (row chain head j).proof fun active => active.2) := by
  let left := forgetFace (region ctx guards i)
  let right := forgetFace (region ctx guards j)
  let common := CheckedTermSystems.intersection (region ctx guards i) (region ctx guards j)
  let intoLeft := CheckedTermSystems.inclusion common (region ctx guards i) (fun active => active.1)
  let intoRight := CheckedTermSystems.inclusion common (region ctx guards j) (fun active => active.2)
  let whole := (NestedKanFull.compiled chain head).inferredMember
  apply NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
  change (((row chain head i).inferredMember).onPullback intoLeft).unital =
    (((row chain head j).inferredMember).onPullback intoRight).unital
  rw [row_reads chain head i, row_reads chain head j]
  have square : intoLeft.thenMap left = intoRight.thenMap right := Map.equal_of_apply_eq (fun _ => rfl)
  exact (whole.unital_pull_compose left intoLeft).trans
    ((congrArg (fun map => (whole.onPullback map).unital) square).trans (whole.unital_pull_compose right intoRight).symm)

def table (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (covers : ∀ {d} (point : ctx.new.At d), ∃ i, (region ctx guards i).holds point) :
    NativeSystemProofTables.Table ctx.target (NestedKanFull.compiled chain head).proof.formation (moved ctx guards) where
  members i := (row chain head i).member
  proofs i := (row chain head i).proof
  reads := row_formation chain head
  covers := covers
  overlap := row_overlap chain head

/-- Local upper wall reads agree on their actual intersections by
the original Kan face rule, so assembly gives the exact composite
throughout a joint cover, even without a globally full row. -/
theorem assembled_exact (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (covers : ∀ {d} (point : ctx.new.At d), ∃ i, (region ctx guards i).holds point) :
    NativeSystemProofTables.assemble (table chain head covers) = (NestedKanFull.compiled chain head).member := by
  let whole := NestedKanFull.compiled chain head
  let checked := table chain head covers
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨i, active⟩ := covers point
  let inside : (region ctx guards i).context.At d := ⟨point, active⟩
  let forget := forgetFace (region ctx guards i)
  have exactMember : (row chain head i).member = whole.member.pull forget :=
    eq_of_heq (InferredMember.mk.inj (row_reads chain head i)).2.1
  have original := Section.recover_value (Comparison.canonical whole.type forget) (whole.member.along forget) inside
  exact (NativeSystemProofTables.branch_read checked i inside).trans
    ((congrArg (fun member : Section (whole.type.reindex forget) =>
      (whole.type.family.reindexFamilyMap forget).value.apply (member.member.apply inside)) exactMember).trans original)

def assembled (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (covers : ∀ {d} (point : ctx.new.At d), ∃ i, (region ctx guards i).holds point) : NativeCutProof ctx.target :=
  NativeSystemProofTables.compiled (table chain head covers)

theorem assembled_reads (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (covers : ∀ {d} (point : ctx.new.At d), ∃ i, (region ctx guards i).holds point) :
    (assembled chain head covers).inferredMember = (NestedKanFull.compiled chain head).inferredMember :=
  congrArg (fun member => InferredMember.mk _ member (NestedKanFull.compiled chain head).proof.formation)
    (assembled_exact chain head covers)

theorem assembled_decreases (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (covers : ∀ {d} (point : ctx.new.At d), ∃ i, (region ctx guards i).holds point) :
    sizeOf (assembled chain head covers).proof.tree < sizeOf (NestedKanFull.compiled chain head).proof.tree := by
  unfold NestedKanFull.compiled
  rw [chain.tree]
  change sizeOf (NativeJudgement.RuleTree.node .leaf []) < sizeOf (NativeJudgement.RuleTree.node .kan
    (head.boundary.lower.term.read.allowCuts.tree :: List.ofFn (fun i => (head.boundary.walls i).term.read.allowCuts.tree)))
  have same : sizeOf NativeJudgement.Rule.kan = sizeOf NativeJudgement.Rule.leaf := rfl
  have positive (tree : NativeJudgement.RuleTree) : 0 < sizeOf tree := by
    cases tree
    simp only [NativeJudgement.RuleTree.node.sizeOf_spec]
    omega
  have capPositive := positive head.boundary.lower.term.read.allowCuts.tree
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec, same]
  omega

private theorem same_readback {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}
    (trace : ReductionPath NativeCutProof.Step first next) : first.inferredMember = next.inferredMember := by
  induction trace with
  | refl => rfl
  | more move tail ih => exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl move)).trans ih

private theorem pushed_tree (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    (NestedKanFull.pushed chain head).proof.tree = (NestedKanFull.compiled chain head).proof.tree := by
  let input := NestedKanFull.compiled chain head
  change (NativeCutProof.ofReading input.normalReading).proof.tree = input.proof.tree
  rw [NativeCutProof.ofReading_normalReading input]
  change input.proof.normalizeCuts.allowCuts.tree = input.proof.tree
  rw [← input.proof.normalizeCuts.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate, NativeJudgement.normalizeCuts_tree]

inductive Root : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → NativeCutProof scope → NativeCutProof scope → Prop where
  | compiled {ctx : SubstitutionContext} {width : Nat} {host : Host} {recognizer : Recognizer}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)} {cap : Source .synth ctx.n ctx.source.dimensionCount}
      {guards : Fin width → Dimension ctx.source.dimensionCount} {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
      (covers : ∀ {d} (point : ctx.new.At d), ∃ i, (region ctx guards i).holds point) :
      Root (NestedKanFull.compiled chain head) (assembled chain head covers)
  | pushed {ctx : SubstitutionContext} {width : Nat} {host : Host} {recognizer : Recognizer}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)} {cap : Source .synth ctx.n ctx.source.dimensionCount}
      {guards : Fin width → Dimension ctx.source.dimensionCount} {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
      (covers : ∀ {d} (point : ctx.new.At d), ∃ i, (region ctx guards i).holds point) :
      Root (NestedKanFull.pushed chain head) (assembled chain head covers)

theorem Root.reads {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}
    (move : Root first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | compiled chain head covers => exact (assembled_reads chain head covers).symm
  | pushed chain head covers =>
    exact (same_readback (NestedKanFull.reaches_pushed chain head)).symm.trans (assembled_reads chain head covers).symm

def roots : NativeCutProof.PackedRoots := ⟨Root⟩

theorem decreasesTree : roots.align.DecreasesTree := by
  apply roots.align_decreasesTree
  intro c count scope first next move
  change Root first next at move
  cases move with
  | compiled chain head covers => exact assembled_decreases chain head covers
  | pushed chain head covers => rw [pushed_tree chain head]; exact assembled_decreases chain head covers

theorem Root.replays {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}
    (move : Root first next) : NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital move.reads)

private theorem compiled_head (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    NestedKanFull.mixedKanHead (NestedKanFull.compiled chain head) = true := by
  unfold NestedKanFull.compiled NestedKanFull.mixedKanHead
  rw [chain.tree]
  rfl

theorem Root.mixedKanHead {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}
    (move : Root first next) : NestedKanFull.mixedKanHead first = true := by
  cases move with
  | compiled chain head covers => exact compiled_head chain head
  | pushed chain head covers => unfold NestedKanFull.mixedKanHead; rw [pushed_tree chain head]; exact compiled_head chain head

structure JointCover (ctx : SubstitutionContext) (guards : Fin width → Dimension ctx.source.dimensionCount) : Prop where
  covers : ∀ {d} (point : ctx.new.At d), ∃ i, (region ctx guards i).holds point
  noFull : ∀ i, ¬ FullWall (moved ctx guards i)

/-- This test checks a union of written walls on finite generalized
generators, then verifies that no individual wall is full. -/
def testJoint (ctx : SubstitutionContext) (guards : Fin width → Dimension ctx.source.dimensionCount) (basis : FiniteGenerators ctx.new) :
    Option (PLift (JointCover ctx guards)) :=
  if covered : SystemReceipts.coverTest basis ctx.target (fun i => (guards i).subst ctx.written.dimension) = true then
    match MixedKanFull.decide ctx guards (.finite basis) with
    | .full _ _ => none
    | .none noFull => some ⟨⟨(SystemReceipts.coverTest_exact basis ctx.target _).mp covered, noFull⟩⟩
  else none

theorem testJoint_exact (ctx : SubstitutionContext) (guards : Fin width → Dimension ctx.source.dimensionCount) (basis : FiniteGenerators ctx.new) :
    (testJoint ctx guards basis).isSome = true ↔ JointCover ctx guards := by
  constructor
  · intro available
    obtain ⟨proof, _⟩ := Option.isSome_iff_exists.mp available
    exact proof.down
  · intro joint
    unfold testJoint
    rw [dite_eq_left ((SystemReceipts.coverTest_exact basis ctx.target (fun i => (guards i).subst ctx.written.dimension)).mpr joint.covers)]
    cases MixedKanFull.decide ctx guards (.finite basis) with
    | full i full => exact (joint.noFull i full).elim
    | none absent => rfl

abbrev Bases := ∀ {c : Presheaf.{0}} {n : Nat} (_scope : Telescope c n), Option (FiniteGenerators c)

inductive Candidate (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1 where
  | checked {ctx : SubstitutionContext} {width : Nat}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)} {cap : Source .synth ctx.n ctx.source.dimensionCount}
      {guards : Fin width → Dimension ctx.source.dimensionCount} {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (cover : JointCover ctx guards) :
      Candidate host recognizer (NestedKanFull.written chain family cap guards walls)

private noncomputable def readCut (host : Host) (recognizer : Recognizer) (bases : Bases) (chain : Chain ctx)
    (term : Source .synth ctx.n ctx.source.dimensionCount) : Option (Candidate host recognizer (chain.applyWritten (.raw term))) :=
  match term with
  | .compose family cap guards walls =>
    match bases ctx.target with
    | none => none
    | some basis =>
      match testJoint ctx guards basis with
      | none => none
      | some cover => (KanHead.check host recognizer ctx.sourceDecls family cap guards walls).map (.checked chain · cover.down)
  | _ => none

/-- The original written Kan head under all of its literal mixed
cuts, with actual checked walls and a finite proper cover. -/
noncomputable def readWritten (host : Host) (recognizer : Recognizer) (bases : Bases)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} (source : Written scope decls goal) : Option (Candidate host recognizer source) :=
  (WrittenCutSpine.read source).bind fun spine =>
    match spine with
    | .raw _ => none
    | .cuts chain term => readCut host recognizer bases chain term

theorem readWritten_exact (bases : Bases) (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (basis : FiniteGenerators ctx.new) (available : bases ctx.target = some basis) :
    (readWritten host recognizer bases (NestedKanFull.written chain family cap guards walls)).isSome = true ↔ JointCover ctx guards := by
  unfold readWritten NestedKanFull.written
  rw [WrittenCutSpine.read_chain, Option.bind_some]
  simp only [readCut, available]
  cases tested : testJoint ctx guards basis with
  | none =>
    constructor
    · intro impossible
      contradiction
    · intro joint
      have detected := (testJoint_exact ctx guards basis).mpr joint
      rw [tested] at detected
      contradiction
  | some cover =>
    rw [KanHead.check_complete head]
    exact ⟨fun _ => cover.down, fun _ => rfl⟩

def Candidate.initial {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {source : Written scope decls goal} : Candidate host recognizer source → NativeCutProof scope
  | .checked chain head _ => NestedKanFull.compiled chain head

def Candidate.target {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {source : Written scope decls goal} : Candidate host recognizer source → NativeCutProof scope
  | .checked chain head cover => assembled chain head cover.covers

theorem Candidate.compiles {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {source : Written scope decls goal} (candidate : Candidate host recognizer source) :
    NativeTerms.compile host recognizer source = some candidate.initial := by
  cases candidate with
  | checked chain head cover => exact NestedKanFull.compiles chain head

theorem Candidate.reduction {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {source : Written scope decls goal} (candidate : Candidate host recognizer source) :
    Root candidate.initial candidate.target := by
  cases candidate with
  | checked chain head cover => exact .compiled chain head cover.covers

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CoveringKan
