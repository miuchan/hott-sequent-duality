import CubicalNativeContextualPathReplay
import CubicalNativeUniformNatHead

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualNatReplay

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open WrittenNat (Recognizer)
open ExtendedHeadDecision (RecursorHead)
open NatCutHeads (RecursorCut)
open OrdinaryRightFibreSpines (specialize)
open OrdinaryLambdaBodyReplay (binder)
open OrdinaryRightFibreReplay.NativeFrame (specializeConvert through)
open NativeCutProof (Step Compatible PackedRoots SymmetricConversion ofReading ofReading_normalReading
  EndpointSkeletonOrder endpointSkeletonRank)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame)
open NativeJudgement (CompatibleStep)
open SimpleFunctions (ReductionPath)

noncomputable section

def pushed {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
    (plan : RecursorCut host recognizer ctx) : NativeCutProof ctx.target :=
  ofReading plan.compiled.normalReading

theorem pushed_single {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
    {motive : Source (.russell .formation) (ctx.n + 1) ctx.source.dimensionCount}
    {base : Source .check ctx.n ctx.source.dimensionCount}
    {step : Source .check (ctx.n + 2) ctx.source.dimensionCount}
    {operand : Source .synth ctx.n ctx.source.dimensionCount}
    (head : RecursorHead host recognizer ctx.sourceDecls motive base step operand) :
    pushed ⟨.single ctx, motive, base, step, operand, head⟩ = specialize ctx head.reading :=
  ofReading_normalReading _

private theorem pushed_tree {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
    (plan : RecursorCut host recognizer ctx) : (pushed plan).proof.tree = plan.compiled.proof.tree := by
  unfold pushed
  rw [ofReading_normalReading]
  rw [← plan.compiled.proof.normalizeCuts.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate,
    NativeJudgement.normalizeCuts_tree]

/-- This conservative root is witnessed by the original checked
    selected-method reduction before the structural specialization. -/
inductive Root : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    NativeCutProof scope → NativeCutProof scope → Prop where
  | afterCut {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
      (plan : RecursorCut host recognizer ctx) {next : NativeCutProof ctx.target}
      (chosen : NatCutHeads.Root plan.compiled next) : Root (pushed plan) next

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}

private theorem structural_exact {step : Step first next} : Integrated.Exact first next :=
  .inl (.inl (.inl step))

theorem Root.original_paths (move : Root first next) :
    ∃ original, ReductionPath Integrated.Exact original first ∧ ReductionPath Integrated.Exact original next := by
  cases move with
  | afterCut plan chosen =>
    exact ⟨plan.compiled, plan.compiled.reaches_normalReading.lift id
        (fun step => .single (structural_exact (step := step))),
      .single (Integrated.includes_movedNat chosen)⟩

theorem Root.reads (move : Root first next) : first.inferredMember = next.inferredMember := by
  obtain ⟨_, structural, chosen⟩ := move.original_paths
  exact (Integrated.trace_reads structural).symm.trans (Integrated.trace_reads chosen)

theorem Root.decreases (move : Root first next) : sizeOf next.proof.tree < sizeOf first.proof.tree := by
  cases move with
  | afterCut plan chosen =>
    rw [pushed_tree]
    exact (NatCutHeads.roots.compatible chosen chosen.reads).decreases_tree NatCutHeads.decreasesTree

def roots : PackedRoots := ⟨Root⟩

def searchRoots : NativeJudgement.RootRelation := Integrated.searchRoots.union roots.align

abbrev Exact (first next : NativeCutProof scope) := Compatible searchRoots first next

theorem includes (step : Integrated.Exact first next) : Exact first next :=
  (Integrated.exact_iff_compatible.mp step).weakenRoots Or.inl

theorem exact_reads (step : Exact first next) : first.inferredMember = next.inferredMember := by
  rcases NativeCutProof.compatible_union_iff.mp step with previous | moved
  · exact Integrated.exact_reads (Integrated.exact_iff_compatible.mpr previous)
  · exact moved.preserves_inferredMember (roots.align_preservesFormation Root.reads)

theorem exact_rank (step : Exact first next) : EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank := by
  rcases NativeCutProof.compatible_union_iff.mp step with previous | moved
  · exact Integrated.exact_rank (Integrated.exact_iff_compatible.mpr previous)
  · exact Prod.Lex.left _ _ (Prod.Lex.left _ _ (Prod.Lex.left _ _
      (moved.decreases_tree (roots.align_decreasesTree Root.decreases))))

theorem exact_stronglyNormalizing : WellFounded (fun next first : NativeCutProof scope => Exact first next) :=
  Subrelation.wf (fun move => exact_rank move) (InvImage.wf endpointSkeletonRank
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

private theorem expand_root {A : Small c} {a : Section A}
    {first next : NativeJudgement true scope a} (move : searchRoots.moves first next) :
    ReductionPath (NativeJudgement.SignedCompatibleStep Integrated.searchRoots) first next := by
  rcases move with prior | pushed
  · exact .single (.inl (.root prior))
  obtain ⟨_, structural, chosen⟩ := Root.original_paths pushed
  have before := structural.lift id fun step => .single (Integrated.exact_iff_compatible.mp step)
  have after := chosen.lift id fun step => .single (Integrated.exact_iff_compatible.mp step)
  exact Compatible.symmetricConversion_atProof_iff.mp
    ((SymmetricConversion.of_path before).reverse.trans (SymmetricConversion.of_path after))

/-- Every new directed step, also under any existing native compatible
    frame, is an original finite zigzag of exact reductions. -/
theorem exact_replays (step : Exact first next) : SymmetricConversion Integrated.Exact first next :=
  (step.expand_conversion expand_root).lift id fun edge =>
    .single (edge.imp Integrated.exact_iff_compatible.mpr Integrated.exact_iff_compatible.mpr)

theorem conversion_iff : SymmetricConversion Exact first next ↔ SymmetricConversion Integrated.Exact first next :=
  ⟨fun trace => trace.lift id (fun edge => edge.elim exact_replays (fun step => (exact_replays step).reverse)),
    fun trace => trace.lift id (fun edge => .single (edge.imp includes includes))⟩

theorem trace_reads (trace : ReductionPath Exact first next) : first.inferredMember = next.inferredMember := by
  induction trace with
  | refl => rfl
  | more step _ ih => exact (exact_reads step).trans ih

/-- A selected moved-Nat contraction, indexed by the exact result section of
    its structural specialization. -/
structure Replay (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) where
  reduct : NativeJudgement true ctx.target (specialize ctx reading).member
  step : CompatibleStep searchRoots (specialize ctx reading).proof reduct

namespace Replay

variable {ctx innerCtx : SubstitutionContext} {reading : SurfaceReading ctx.source}
  {inside : SurfaceReading innerCtx.source}

def fromExact {next : NativeCutProof ctx.target} (step : Exact (specialize ctx reading) next) :
    Replay ctx reading := by
  obtain ⟨type, member, proof⟩ := next
  have same := InferredMember.mk.inj (exact_reads step)
  have equalType : (specialize ctx reading).type = type := same.1
  subst type
  have equalMember : (specialize ctx reading).member = member := eq_of_heq same.2.1
  subst member
  have moves : CompatibleStep searchRoots (specialize ctx reading).proof proof := by
    cases step with
    | atProof moved => exact moved
  exact ⟨proof, moves⟩

/-- Move the selected reduction through any existing typed native frame,
    including frames between distinct telescopes. -/
def inFrame (step : Replay innerCtx inside)
    (frame : Frame (specialize innerCtx inside).proof (specialize ctx reading).proof) : Replay ctx reading :=
  ⟨frame.rebuild step.reduct,
    Eq.mp (congrArg (fun first => CompatibleStep searchRoots first (frame.rebuild step.reduct)) frame.original)
      (frame.carry step.step)⟩

theorem schedule (step : Replay ctx reading) :
    ReductionPath Exact (OrdinaryRightFibreSpines.Plan.source reading) (pack step.reduct) :=
  ((ofReading reading).structuralSpecialization_reaches ctx.target ctx.geometry.code).lift id
    (fun edge => .single (includes (structural_exact (step := edge)))) |>.trans (.single (.atProof step.step))

end Replay

private theorem specialize_proof (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) :
    (specialize ctx reading).proof =
      (reading.term.read.eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  change (reading.term.read.allowCuts.normalizeCuts.eliminateAlong ctx.target ctx.geometry.map).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]

def underLambda {ctx : SubstitutionContext} {domain : Small ctx.old} {family : Small domain.family.total}
    (head : Derivation ctx.old domain) (tail : Derivation domain.family.total family)
    {inside : SurfaceReading (binder ctx head).source} (iso : FibrantIso inside.type family)
    (step : Replay (binder ctx head) inside) :
    Replay ctx (OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso) := by
  apply step.inFrame
  rw [specialize_proof, specialize_proof]
  let moved := binder ctx head
  let convert := specializeConvert moved.target moved.geometry.map tail iso inside.term.read
  let enclose := OrdinaryLambdaBodyReplay.lambdaFrame ctx head (.convert tail iso inside.term.read)
  exact ⟨fun replacement => enclose.rebuild (convert.rebuild replacement),
    (congrArg enclose.rebuild convert.original).trans enclose.original,
    fun branch => enclose.carry (convert.carry branch)⟩

def underArgument {ctx : SubstitutionContext} {inside : SurfaceReading ctx.source}
    (product : SurfaceReading.ProductHead ctx.source) (iso : FibrantIso inside.type product.domain)
    (step : Replay ctx inside) : Replay ctx (OrdinaryApplicationArgumentReplay.Plan.applicationReading product iso) := by
  apply step.inFrame
  rw [specialize_proof, specialize_proof]
  exact through (specializeConvert ctx.target ctx.geometry.map product.head iso inside.term.read)
    (OrdinaryApplicationArgumentReplay.applicationFrame ctx product.tail product.term.read
      (.convert product.head iso inside.term.read))

def underAscribe {ctx : SubstitutionContext} {inside : SurfaceReading ctx.source}
    {type : Small ctx.old} (form : Derivation ctx.old type) (iso : FibrantIso inside.type type)
    (step : Replay ctx inside) : Replay ctx (OrdinaryProjectionContexts.convertReading form iso) := by
  apply step.inFrame
  rw [specialize_proof, specialize_proof]
  exact specializeConvert ctx.target ctx.geometry.map form iso inside.term.read

structure Checked (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (body : Source .synth ctx.n ctx.source.dimensionCount) where
  reading : SurfaceReading ctx.source
  accepted : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading
  replay : Replay ctx reading

/-- A prefix over the conservative contextual extension. Its
    reduction trace can be expanded into the old symmetric relation. -/
structure Prefix (host : Host) (recognizer : Recognizer) {ctx : SubstitutionContext}
    (written : Written ctx.target ctx.targetDecls .synth) where
  source : NativeCutProof ctx.target
  reduct : NativeCutProof ctx.target
  compiles : NativeTerms.compile host recognizer written = some source
  trace : ReductionPath Exact source reduct

theorem Prefix.replays {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
    {written : Written ctx.target ctx.targetDecls .synth} (start : Prefix host recognizer written) :
    SymmetricConversion Integrated.Exact start.source start.reduct :=
  conversion_iff.mp (SymmetricConversion.of_path start.trace)

def Checked.prefix {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
    {body : Source .synth ctx.n ctx.source.dimensionCount} (checked : Checked host recognizer ctx body) :
    Prefix host recognizer (OrdinaryRightFibreSpines.written ctx body) :=
  ⟨OrdinaryRightFibreSpines.Plan.source checked.reading, pack checked.replay.reduct,
    by simp only [NativeTerms.compile, (run_iff host recognizer body .synth checked.reading).mpr checked.accepted,
      Option.bind_some, NativeTerms.termReading, Option.map_some, OrdinaryRightFibreSpines.Plan.source],
    checked.replay.schedule⟩

structure Generators where
  atScope : ∀ {c : Presheaf.{0}} {n : Nat}, Telescope c n → Option (FiniteGenerators c)

section Leaf

variable (host : Host) (recognizer : Recognizer) (generators : Generators) {ctx : SubstitutionContext}
  (motive : Source (.russell .formation) (ctx.n + 1) ctx.source.dimensionCount)
  (base : Source .check ctx.n ctx.source.dimensionCount)
  (method : Source .check (ctx.n + 2) ctx.source.dimensionCount)
  (operand : Source .synth ctx.n ctx.source.dimensionCount)

abbrev plan (head : RecursorHead host recognizer ctx.sourceDecls motive base method operand) :
    RecursorCut host recognizer ctx := ⟨.single ctx, motive, base, method, operand, head⟩

def readNat : Option (Checked host recognizer ctx (.recursor motive base method operand)) := do
  let head ← RecursorHead.check host recognizer ctx.sourceDecls motive base method operand
  let result ← UniformNatHead.ranked (plan host recognizer motive base method operand head) (generators.atScope ctx.target)
  have step : Exact (specialize ctx head.reading) result.val := by
    rw [← pushed_single head]
    exact roots.compatible (.afterCut _ result.property) (Root.reads (.afterCut _ result.property))
      |>.weakenRoots Or.inr
  return ⟨head.reading, head.accepts, Replay.fromExact step⟩

/-- The two ways to decide the selected constructor of the actual moved
    argument. The first uses original written zero/successor; the second
    permits an arbitrary operand with a finite generating target. -/
inductive Positive (plan : RecursorCut host recognizer ctx) : Prop where
  | source (head : NatCutHeads.Head host recognizer ctx.sourceDecls plan.operand)
      (active : (NatCutHeads.select ctx.target ctx.geometry.code 0 head).active = true) : Positive plan
  | finite (basis : FiniteGenerators ctx.new) (offered : generators.atScope ctx.target = some basis)
      (active : UniformNatHead.ConstructorCase plan.moved) : Positive plan

theorem readNat_complete (head : RecursorHead host recognizer ctx.sourceDecls motive base method operand)
    (positive : Positive host recognizer generators (plan host recognizer motive base method operand head)) :
    ∃ checked, readNat host recognizer generators motive base method operand = some checked ∧
      checked.reading = head.reading := by
  have found : (UniformNatHead.ranked (plan host recognizer motive base method operand head)
      (generators.atScope ctx.target)).isSome := by
    cases positive with
    | source detected active =>
      have done := (UniformNatHead.rankedFromSource_available _ detected).trans active
      unfold UniformNatHead.ranked
      cases source : UniformNatHead.rankedFromSource (plan host recognizer motive base method operand head) with
      | none => simp only [source, Option.isSome_none] at done; contradiction
      | some answer => rfl
    | finite probes offered active =>
      rw [offered]
      exact (UniformNatHead.ranked_exact _ probes).mpr active
  obtain ⟨result, computed⟩ := Option.isSome_iff_exists.mp found
  simp only [readNat, RecursorHead.check_complete head, Option.bind_eq_bind,
    Option.bind_some, computed, Option.pure_def]
  exact ⟨_, rfl, rfl⟩

theorem Positive.writtenZero
    (head : RecursorHead host recognizer ctx.sourceDecls motive base method (.zero : Source .synth ctx.n ctx.source.dimensionCount)) :
    Positive host recognizer generators (plan host recognizer motive base method .zero head) :=
  .source .zero rfl

theorem Positive.writtenSuccessor
    (head : RecursorHead host recognizer ctx.sourceDecls motive base method (.succ operand))
    {reading : SurfaceReading ctx.source} {predecessor : Scoped.Read ctx.source}
    (argAt : Derives host recognizer (_decls := ctx.sourceDecls) operand .synth reading)
    (chosen : WrittenNat.checkNat recognizer reading = some predecessor) :
    Positive host recognizer generators (plan host recognizer motive base method (.succ operand) head) :=
  .source (.successor reading predecessor argAt chosen) rfl

end Leaf

private def withRead {A : Type u} {B : Type v} (available : Option A)
    (use : (item : A) → available = some item → Option B) : Option B :=
  match available with
  | none => none
  | some item => use item rfl

private theorem withRead_some {A : Type u} {B : Type v} {available : Option A}
    {use : (item : A) → available = some item → Option B} {item : A} (found : available = some item) :
    withRead available use = use item found := by
  cases found
  rfl

section ContextReaders

variable (host : Host) (recognizer : Recognizer) {ctx : SubstitutionContext}
  {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {fn body : Source .synth ctx.n ctx.source.dimensionCount}
  {inside : Source .synth (ctx.n + 1) ctx.source.dimensionCount}

private theorem converted {scope : Telescope c n} {A : Small c} (form : Derivation c A)
    (reading : SurfaceReading scope) {iso : FibrantIso reading.type A}
    (offered : host.lexical.conversions.query reading.formation form = some iso) :
    reading.coerce host.lexical.conversions form =
      some ⟨DependentPiSigma.convert iso reading.member, .convert form iso reading.term, rfl⟩ :=
  (reading.coerce_exact _ _ _).mpr ⟨iso, offered, rfl⟩

private def readLambda
    (readBody : ∀ {domain : Small ctx.old} (head : Derivation ctx.old domain),
      Option (Checked host recognizer (binder ctx head) inside)) :
    Option (Checked host recognizer ctx (.ascribe type (.lambda (.convert inside)))) :=
  withRead (run host recognizer ctx.source ctx.sourceDecls type (.russell .formation)) fun
  | ⟨⟨_, .pi head tail⟩, metadata⟩, formed =>
    (readBody head).bind fun child =>
      withRead (host.lexical.conversions.query child.reading.formation tail) fun iso offered =>
        let goal : Lexical.TypeReading ctx.old := ⟨⟨_, .pi head tail⟩, metadata⟩
        some ⟨OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso,
          .ascribe ((run_iff host recognizer type (.russell .formation) goal).mp formed)
            (Derives.lambda (goal := goal) (site := Lexical.IntroductionSite.direct) rfl
              (.convert child.accepted (converted host tail child.reading offered))),
          underLambda head tail iso child.replay⟩
  | _, _ => none

private def readArgument (child : Checked host recognizer ctx body) :
    Option (Checked host recognizer ctx (.apply fn (.convert body))) :=
  withRead (run host recognizer ctx.source ctx.sourceDecls fn .synth) fun function inferred =>
    withRead function.productHead fun product chosen =>
      withRead (host.lexical.conversions.query child.reading.formation product.head) fun iso offered =>
        some ⟨OrdinaryApplicationArgumentReplay.Plan.applicationReading product iso,
          .apply ((run_iff host recognizer fn .synth function).mp inferred) chosen
            (.convert child.accepted (converted host product.head child.reading offered)),
          underArgument product iso child.replay⟩

private def readAscribe (child : Checked host recognizer ctx body) :
    Option (Checked host recognizer ctx (.ascribe type (.convert body))) :=
  withRead (run host recognizer ctx.source ctx.sourceDecls type (.russell .formation)) fun goal formed =>
    withRead (host.lexical.conversions.query child.reading.formation goal.expected.form) fun iso offered =>
      some ⟨OrdinaryProjectionContexts.convertReading goal.expected.form iso,
        .ascribe ((run_iff host recognizer type (.russell .formation) goal).mp formed)
          (.convert child.accepted (converted host goal.expected.form child.reading offered)),
        underAscribe goal.expected.form iso child.replay⟩

end ContextReaders

/-- A moved Nat occurrence can lie under any chain of dependent λ bodies,
    converted application arguments, and original formation ascriptions. -/
inductive Trail : {k d : Nat} → Source .synth k d → Type where
  | recursor {k d : Nat} (motive : Source (.russell .formation) (k + 1) d)
      (base : Source .check k d) (method : Source .check (k + 2) d) (operand : Source .synth k d) :
      Trail (.recursor motive base method operand)
  | lambda {k d : Nat} (type : Source (.russell .formation) k d)
      {inside : Source .synth (k + 1) d} (child : Trail inside) :
      Trail (.ascribe type (.lambda (.convert inside)))
  | argument {k d : Nat} (fn : Source .synth k d) {body : Source .synth k d} (child : Trail body) :
      Trail (.apply fn (.convert body))
  | ascribe {k d : Nat} (type : Source (.russell .formation) k d)
      {body : Source .synth k d} (child : Trail body) : Trail (.ascribe type (.convert body))

namespace Trail

def parse : {k d : Nat} → (term : Source .synth k d) → Option (Trail term)
  | _, _, .recursor motive base method operand => some (.recursor motive base method operand)
  | _, _, .ascribe type (.lambda (.convert inside)) => (parse inside).map (.lambda type)
  | _, _, .apply fn (.convert body) => (parse body).map (.argument fn)
  | _, _, .ascribe type (.convert body) => (parse body).map (.ascribe type)
  | _, _, _ => none
termination_by _ _ term => term.nodes
decreasing_by
  all_goals simp only [Source.nodes]
  all_goals omega

def depth : {k d : Nat} → {term : Source .synth k d} → Trail term → Nat
  | _, _, _, .recursor _ _ _ _ => 0
  | _, _, _, .lambda _ child | _, _, _, .argument _ child | _, _, _, .ascribe _ child => child.depth + 1
termination_by structural _ _ _ trail => trail

end Trail

variable (host : Host) (recognizer : Recognizer) (generators : Generators)

def readTrail : (ctx : SubstitutionContext) → {body : Source .synth ctx.n ctx.source.dimensionCount} →
    Trail body → Option (Checked host recognizer ctx body)
  | ctx, _, .recursor motive base method operand => readNat host recognizer generators motive base method operand
  | ctx, _, .lambda _ child => readLambda host recognizer (fun head => readTrail (binder ctx head) child)
  | ctx, _, .argument _ child => (readTrail ctx child).bind (readArgument host recognizer)
  | ctx, _, .ascribe _ child => (readTrail ctx child).bind (readAscribe host recognizer)
termination_by _ _ trail => trail.depth
decreasing_by
  all_goals simp only [Trail.depth]
  all_goals exact Nat.lt_succ_self _

/-- Coverage is specified by actual formation/term checks, with the
    constructor decision made at the current lifted target context. -/
inductive Covers (host : Host) (recognizer : Recognizer) (generators : Generators) :
    (ctx : SubstitutionContext) → {body : Source .synth ctx.n ctx.source.dimensionCount} →
      Trail body → SurfaceReading ctx.source → Prop where
  | recursor {ctx : SubstitutionContext}
      {motive : Source (.russell .formation) (ctx.n + 1) ctx.source.dimensionCount}
      {base : Source .check ctx.n ctx.source.dimensionCount}
      {method : Source .check (ctx.n + 2) ctx.source.dimensionCount}
      {operand : Source .synth ctx.n ctx.source.dimensionCount}
      (head : RecursorHead host recognizer ctx.sourceDecls motive base method operand)
      (positive : Positive host recognizer generators (plan host recognizer motive base method operand head)) :
      Covers host recognizer generators ctx (.recursor motive base method operand) head.reading
  | lambda {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {inside : Source .synth (ctx.n + 1) ctx.source.dimensionCount} {child : Trail inside}
      {domain : Small ctx.old} {family : Small domain.family.total}
      {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
      {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi family, .pi head tail⟩)}
      {reading : SurfaceReading (binder ctx head).source} {iso : FibrantIso reading.type family}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
        ⟨⟨_, .pi head tail⟩, metadata⟩)
      (covered : Covers host recognizer generators (binder ctx head) child reading)
      (offered : host.lexical.conversions.query reading.formation tail = some iso) :
      Covers host recognizer generators ctx (.lambda type child) (OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso)
  | argument {ctx : SubstitutionContext} {fn body : Source .synth ctx.n ctx.source.dimensionCount}
      {child : Trail body} {function reading : SurfaceReading ctx.source}
      {product : SurfaceReading.ProductHead ctx.source} {iso : FibrantIso reading.type product.domain}
      (accepted : Derives host recognizer (_decls := ctx.sourceDecls) fn .synth function)
      (selected : function.productHead = some product)
      (covered : Covers host recognizer generators ctx child reading)
      (offered : host.lexical.conversions.query reading.formation product.head = some iso) :
      Covers host recognizer generators ctx (.argument fn child)
        (OrdinaryApplicationArgumentReplay.Plan.applicationReading product iso)
  | ascribe {ctx : SubstitutionContext} {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {body : Source .synth ctx.n ctx.source.dimensionCount} {child : Trail body}
      {goal : Lexical.TypeReading ctx.old} {reading : SurfaceReading ctx.source}
      {iso : FibrantIso reading.type goal.expected.type}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) goal)
      (covered : Covers host recognizer generators ctx child reading)
      (offered : host.lexical.conversions.query reading.formation goal.expected.form = some iso) :
      Covers host recognizer generators ctx (.ascribe type child)
        (OrdinaryProjectionContexts.convertReading goal.expected.form iso)

theorem Covers.parsed {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {reading : SurfaceReading ctx.source}
    (covered : Covers host recognizer generators ctx trail reading) : Trail.parse body = some trail := by
  induction covered with
  | recursor _ _ => rw [Trail.parse]
  | lambda _ _ _ ih =>
    rw [Trail.parse]
    exact congrArg (Option.map (Trail.lambda _)) ih
  | argument _ _ _ _ ih | ascribe _ _ _ ih =>
    rw [Trail.parse, ih]
    rfl

theorem readTrail_complete {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {reading : SurfaceReading ctx.source}
    (covered : Covers host recognizer generators ctx trail reading) :
    ∃ checked, readTrail host recognizer generators ctx trail = some checked ∧ checked.reading = reading := by
  induction covered with
  | recursor head positive =>
    rw [readTrail]
    exact readNat_complete host recognizer generators _ _ _ _ head positive
  | lambda formed _ offered ih =>
    obtain ⟨⟨inner, accepted, replay⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    have own := (run_iff host recognizer _ _ _).mpr formed
    rw [readTrail]
    unfold readLambda
    rw [withRead_some own]
    simp only [found, Option.bind_some]
    rw [withRead_some offered]
    exact ⟨_, rfl, rfl⟩
  | argument accepted selected _ offered ih =>
    obtain ⟨⟨inner, derived, replay⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    have own := (run_iff host recognizer _ _ _).mpr accepted
    simp only [readTrail, found, Option.bind_some, readArgument]
    rw [withRead_some own, withRead_some selected, withRead_some offered]
    exact ⟨_, rfl, rfl⟩
  | ascribe formed _ offered ih =>
    obtain ⟨⟨inner, accepted, replay⟩, found, same⟩ := ih
    change inner = _ at same
    subst inner
    have own := (run_iff host recognizer _ _ _).mpr formed
    simp only [readTrail, found, Option.bind_some, readAscribe]
    rw [withRead_some own, withRead_some offered]
    exact ⟨_, rfl, rfl⟩

def readCut (ctx : SubstitutionContext) (body : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (Prefix host recognizer (OrdinaryRightFibreSpines.written ctx body)) :=
  (Trail.parse body).bind fun trail => (readTrail host recognizer generators ctx trail).map Checked.prefix

theorem readCut_complete {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : Trail body} {reading : SurfaceReading ctx.source}
    (covered : Covers host recognizer generators ctx trail reading) :
    Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading ∧
      ∃ start, readCut host recognizer generators ctx body = some start ∧
        start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨checked, found, same⟩ := readTrail_complete host recognizer generators covered
  refine ⟨same ▸ checked.accepted, checked.prefix, ?_, ?_⟩
  · simp only [readCut, covered.parsed, Option.bind_some, found, Option.map_some]
  · refine (trace_reads checked.replay.schedule).symm.trans ?_
    rw [OrdinaryRightFibreSpines.Plan.source, NativeCutProof.underSubstitution_inferred_exact,
      NativeCutProof.ofReading_inferred_exact, same]

/-- The actual λ body contains the moved recursor, and the chosen method
    is read at the pulled binder while the whole Π reading is retained. -/
theorem readCut_lambda_nat {ctx : SubstitutionContext}
    {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {domain : Small ctx.old} {family : Small domain.family.total}
    {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain.pi family, .pi head tail⟩)}
    {motive : Source (.russell .formation) ((ctx.n + 1) + 1) ctx.source.dimensionCount}
    {base : Source .check (ctx.n + 1) ctx.source.dimensionCount}
    {method : Source .check ((ctx.n + 1) + 2) ctx.source.dimensionCount}
    {operand : Source .synth (ctx.n + 1) ctx.source.dimensionCount}
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨_, .pi head tail⟩, metadata⟩)
    (recursor : RecursorHead host recognizer (binder ctx head).sourceDecls motive base method operand)
    (positive : Positive host recognizer generators (plan host recognizer (ctx := binder ctx head) motive base method operand recursor))
    {iso : FibrantIso recursor.reading.type family}
    (offered : host.lexical.conversions.query recursor.reading.formation tail = some iso) :
    let body := Source.ascribe type (.lambda (.convert (.recursor motive base method operand)))
    let reading := OrdinaryLambdaBodyReplay.Plan.lambdaReading ctx head tail iso
    Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading ∧
      ∃ start, readCut host recognizer generators ctx body = some start ∧
        start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map :=
  readCut_complete host recognizer generators (.lambda formed (.recursor recursor positive) offered)

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualNatReplay
