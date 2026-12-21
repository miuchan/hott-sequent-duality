import CubicalNativeUnifiedSystemReceipts
import CubicalNativeWrittenCutSpine

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.SystemCutRows

open BoundSides (Dimension)
open CutBoundary (FullWall)
open ExtendedHeadDecision (GuardBasis)
open FormationCompiler (Comparison)
open Lexical (SubstitutionContext)
open MixedNat (rowScope rowForm)
open NativeCutProof (Compatible)
open NestedKanFull (Chain)
open ScheduledRussellProducts (Small)
open SystemReceipts (Packet)
open WrittenNat (Recognizer)

set_option maxHeartbeats 850000

variable {ctx : SubstitutionContext} {width : Nat} {host : Host} {recognizer : Recognizer}
  {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {guards : Fin width → Dimension ctx.source.dimensionCount}
  {rows : Fin width → Source .check ctx.n ctx.source.dimensionCount}

abbrev sourceFace (ctx : SubstitutionContext) (guard : Dimension ctx.source.dimensionCount) :=
  (WrittenFace.ofScoped ctx.source guard).interpret.face

private theorem active (guard : Dimension ctx.source.dimensionCount)
    (full : FullWall (MixedKanFull.movedGuard ctx guard)) (point : ctx.new.At d) :
    (sourceFace ctx guard).holds (ctx.geometry.map.apply point) :=
  Eq.rec (motive := fun face _ => face.face.holds point) (full point) (MixedKanFull.movedGuard_pull ctx guard)

/-- Enter the actual original written branch from the whole final
context, when its signed guard is full after the mixed substitution. -/
def rowContext (ctx : SubstitutionContext) (guard : Dimension ctx.source.dimensionCount)
    (full : FullWall (MixedKanFull.movedGuard ctx guard)) : SubstitutionContext :=
  ⟨rowScope ctx.source guard, ctx.target, ctx.written,
    { map := MixedSubstitution.insertFace ctx.geometry.map (sourceFace ctx guard) (active guard full)
      code := .face ctx.geometry.code (active guard full)
      coordinate_eq := ctx.geometry.coordinate_eq },
    ctx.sourceDecls.faceExtension (sourceFace ctx guard), ctx.targetDecls⟩

theorem rowContext_projects (guard : Dimension ctx.source.dimensionCount)
    (full : FullWall (MixedKanFull.movedGuard ctx guard)) :
    (rowContext ctx guard full).geometry.map.thenMap (forgetFace (sourceFace ctx guard)) = ctx.geometry.map :=
  Map.equal_of_apply_eq (fun _ => rfl)

abbrev written (chain : Chain ctx) (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (guards : Fin width → Dimension ctx.source.dimensionCount) (rows : Fin width → Source .check ctx.n ctx.source.dimensionCount) :=
  chain.applyWritten (.raw (.system type guards rows))

namespace Packet

variable (packet : Packet host recognizer (decls := ctx.sourceDecls) type guards rows)

def compiledCut (chain : Chain ctx) : NativeCutProof ctx.target := chain.applyNative packet.compiled

theorem compilesCut (chain : Chain ctx) : NativeTerms.compile host recognizer (written chain type guards rows) = some (compiledCut packet chain) :=
  (chain.compiles host recognizer _).trans (congrArg (Option.map chain.applyNative) packet.compiles)

def rowSyntax (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index)))
    (expression : Source .check ctx.n ctx.source.dimensionCount) :
    Written ctx.target ctx.targetDecls
      (pullGoal (rowContext ctx (guards index) full).geometry.map (.check ⟨⟨_, rowForm packet.formation.expected.form ctx.source (guards index)⟩, none⟩)) :=
  .cut (rowContext ctx (guards index) full) (.raw expression)

def rowSource (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :=
  rowSyntax packet index full (rows index)

theorem rowSource_checks (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
    ∃ output, Written.Checks host recognizer (rowSource packet index full) output :=
  ⟨_, .cut (.raw (packet.checked index))⟩

def rowProof (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) : NativeCutProof ctx.target :=
  (NativeSystemProofTables.branchProof packet.table index).underSubstitution ctx.target (rowContext ctx (guards index) full).geometry.code

theorem rowSource_compiles (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
    NativeTerms.compile host recognizer (rowSource packet index full) = some (rowProof packet index full) := by
  exact congrArg (Option.map (fun proof => proof.underSubstitution ctx.target (rowContext ctx (guards index) full).geometry.code))
    (packet.branch_compiles index)

private theorem transportProjection {X Y : Presheaf.{0}} {A : Small X} {B : Small Y}
    {first next : Map Y X} (same : first = next) (comparison : Comparison B A first) :
    (same ▸ comparison : Comparison B A next).map.value = comparison.map.value := by
  cases same
  rfl

private def rowProjection (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
    Comparison (rowProof packet index full).type packet.compiled.type ctx.geometry.map :=
  rowContext_projects (guards index) full ▸
    successiveProjection packet.compiled.type (forgetFace (sourceFace ctx (guards index))) (rowContext ctx (guards index) full).geometry.map

private theorem row_projects (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
    Section.Compares (rowProjection packet index full) packet.compiled.member (rowProof packet index full).member := by
  intro d point
  let route := (rowContext ctx (guards index) full).geometry.map
  let oldFace := forgetFace (sourceFace ctx (guards index))
  let specific := successiveProjection packet.compiled.type oldFace route
  let member := (packet.rows index).member
  let wanted := (rowProof packet index full).member.member.apply point
  have literal := congrArg (fun (map : Map (rowProof packet index full).type.family.total packet.compiled.type.family.total) =>
    map.apply wanted) (transportProjection (rowContext_projects (guards index) full) specific)
  have native := Section.recover_value (Comparison.canonical (packet.compiled.type.reindex oldFace) route) (member.along route) point
  exact literal.trans ((congrArg (packet.compiled.type.family.reindexFamilyMap oldFace).value.apply native).trans
    (NativeSystemProofTables.branch_read packet.table index (route.apply point)).symm)

/-- The rechecked row and the compiled whole system have Cartesian
presentations over the same actual parameter map. -/
def resultFrame (chain : Chain ctx) (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
    Comparison (rowProof packet index full).type (compiledCut packet chain).type (Map.identityMap ctx.new) :=
  (chain.projection packet.compiled).compareAlong (rowProjection packet index full)

def restoreRow (chain : Chain ctx) (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index)))
    {member : Section ((packet.formation.expected.type).reindex (forgetFace (sourceFace ctx (guards index))))}
    (proof : NativeJudgement true (rowScope ctx.source (guards index)) member) : NativeCutProof ctx.target :=
  pack (.convert (compiledCut packet chain).proof.formation (resultFrame packet chain index full).identityIso
    (.substitute rfl (rowContext ctx (guards index) full).geometry.code proof))

def selectedRow (chain : Chain ctx) (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) : NativeCutProof ctx.target :=
  restoreRow packet chain index full (packet.table.proofs index)

theorem selectedRow_reads (chain : Chain ctx) (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
    (selectedRow packet chain index full).inferredMember = (compiledCut packet chain).inferredMember := by
  let frame := resultFrame packet chain index full
  let member := (rowProof packet index full).member
  have agrees : Section.Compares frame (compiledCut packet chain).member member :=
    Comparison.compareAlong_sections (change := Map.identityMap ctx.new) (chain.projection packet.compiled) (rowProjection packet index full)
      (chain.member_compares packet.compiled) (row_projects packet index full)
  have same : convert frame.identityIso member = (compiledCut packet chain).member :=
    section_eq_of_member (Map.equal_of_apply_eq fun site => (frame.identityIso_forward (member.member.apply site)).trans (agrees site))
  exact congrArg (fun value => InferredMember.mk _ value (compiledCut packet chain).proof.formation) same

theorem selectedRow_replays (chain : Chain ctx) (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index))) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (compiledCut packet chain) (selectedRow packet chain index full) :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital (selectedRow_reads packet chain index full).symm)

/-- A genuine original row step persists through the exact signed
row cut and the final result formation. -/
theorem transportRowStep (chain : Chain ctx) (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index)))
    {roots : NativeJudgement.RootRelation} {next : NativeJudgement true (rowScope ctx.source (guards index)) (packet.rows index).member}
    (move : NativeJudgement.CompatibleStep roots (packet.table.proofs index) next) :
    Compatible roots (selectedRow packet chain index full) (restoreRow packet chain index full next) :=
  .atProof (.convert (compiledCut packet chain).proof.formation (resultFrame packet chain index full).identityIso
    (.underCut (rowContext ctx (guards index) full).geometry.code move))

theorem rowStep_reads (chain : Chain ctx) (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index)))
    {roots : NativeJudgement.RootRelation} {next : NativeJudgement true (rowScope ctx.source (guards index)) (packet.rows index).member}
    (move : NativeJudgement.CompatibleStep roots (packet.table.proofs index) next) (sound : roots.PreservesFormation) :
    (restoreRow packet chain index full next).inferredMember = (compiledCut packet chain).inferredMember :=
  ((transportRowStep packet chain index full move).preserves_inferredMember sound).symm.trans (selectedRow_reads packet chain index full)

private theorem restoreCompatible (chain : Chain ctx) (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index)))
    {roots : NativeJudgement.RootRelation}
    {a b : Section (packet.formation.expected.type.reindex (forgetFace (sourceFace ctx (guards index))))}
    {first : NativeJudgement true (rowScope ctx.source (guards index)) a} {next : NativeJudgement true (rowScope ctx.source (guards index)) b}
    (move : Compatible roots (pack first) (pack next)) :
    Compatible roots (restoreRow packet chain index full first) (restoreRow packet chain index full next) := by
  cases move with
  | atProof step =>
    exact .atProof (.convert (compiledCut packet chain).proof.formation (resultFrame packet chain index full).identityIso
      (.underCut (rowContext ctx (guards index) full).geometry.code step))

/-- Independently check the actual written reduct of a certified
early row step, then recheck that same expression under the row cut.
The moved native computation still targets the whole system formation. -/
theorem checkedReplacement (chain : Chain ctx) (index : Fin width) (full : FullWall (MixedKanFull.movedGuard ctx (guards index)))
    {roots : NativeJudgement.RootRelation} {replacement : Source .check ctx.n ctx.source.dimensionCount}
    {output : SurfaceAt (rowScope ctx.source (guards index)) (rowForm packet.formation.expected.form ctx.source (guards index))}
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls.faceExtension (sourceFace ctx (guards index)))
      replacement (.check ⟨⟨_, rowForm packet.formation.expected.form ctx.source (guards index)⟩, none⟩) output)
    (move : Compatible roots (NativeSystemProofTables.branchProof packet.table index) (pack output.term.read.allowCuts))
    (sound : roots.PreservesFormation) :
    (∃ read, Written.Checks host recognizer (rowSyntax packet index full replacement) read) ∧
    NativeTerms.compile host recognizer (rowSyntax packet index full replacement) =
      some ((pack output.term.read.allowCuts).underSubstitution ctx.target (rowContext ctx (guards index) full).geometry.code) ∧
    Compatible roots (selectedRow packet chain index full) (restoreRow packet chain index full output.term.read.allowCuts) ∧
    (restoreRow packet chain index full output.term.read.allowCuts).inferredMember = (compiledCut packet chain).inferredMember := by
  have original : NativeTerms.compile host recognizer
      (.raw replacement : Written (rowScope ctx.source (guards index)) (ctx.sourceDecls.faceExtension (sourceFace ctx (guards index)))
        (.check ⟨⟨_, rowForm packet.formation.expected.form ctx.source (guards index)⟩, none⟩)) =
        some (pack output.term.read.allowCuts) := by
    let goal : Lexical.TypeReading (sourceFace ctx (guards index)).context :=
      ⟨⟨_, rowForm packet.formation.expected.form ctx.source (guards index)⟩, none⟩
    change ((run host recognizer (rowScope ctx.source (guards index)) (ctx.sourceDecls.faceExtension (sourceFace ctx (guards index)))
      replacement (.check goal)).bind (NativeTerms.termReading (.check goal))).map NativeCutProof.ofReading = _
    rw [(run_iff _ _ _ _ _).mpr accepted]
    rfl
  have moved := restoreCompatible packet chain index full move
  have sourceCompiles := congrArg (Option.map (fun (proof : NativeCutProof (rowScope ctx.source (guards index))) =>
    proof.underSubstitution ctx.target (rowContext ctx (guards index) full).geometry.code)) original
  exact ⟨⟨_, .cut (.raw accepted)⟩, sourceCompiles, moved,
    (moved.preserves_inferredMember sound).symm.trans (selectedRow_reads packet chain index full)⟩

end Packet

section Region

/-- Restrict the actual final context to any face region while
keeping every ordinary and signed lexical coordinate as written. -/
def regionGeometry (ctx : SubstitutionContext) (region : Face ctx.new) :
    LexicalSubstitution.Geometry ctx.target (.face ctx.target region) LexicalSubstitution.identity :=
  LexicalSubstitution.Geometry.ofMap (forgetFace region) fun index =>
    (LexicalSubstitution.position_literal (.face ctx.target region) index).symm

abbrev regionContext (ctx : SubstitutionContext) (region : Face ctx.new) :=
  ctx.thenDo (.face ctx.target region) (ctx.targetDecls.faceExtension region) (regionGeometry ctx region)

def regionChain (chain : Chain ctx) (region : Face ctx.new) : Chain (regionContext ctx region) :=
  .append chain (.face ctx.target region) (ctx.targetDecls.faceExtension region) (regionGeometry ctx region)

/-- A guard may be partial globally. On every declared subregion
contained in its moved face the old row has a total typed route. -/
theorem region_full (region : Face ctx.new) (guard : Dimension ctx.source.dimensionCount)
    (inside : ∀ {d} {point : ctx.new.At d}, region.holds point → (MixedKanFull.movedGuard ctx guard).interpret.face.holds point) :
    FullWall (MixedKanFull.movedGuard (regionContext ctx region) guard) := by
  intro d point
  have original : (sourceFace ctx guard).holds (ctx.geometry.map.apply point.val) :=
    Eq.rec (motive := fun face _ => face.face.holds point.val) (inside point.property) (MixedKanFull.movedGuard_pull ctx guard)
  have onRegion : ((WrittenFace.ofScoped ctx.source guard).interpret.pull
      (regionContext ctx region).geometry.map).face.holds point := original
  exact Eq.rec (motive := fun face _ => face.face.holds point) onRegion
    (MixedKanFull.movedGuard_pull (regionContext ctx region) guard).symm

theorem movedFace_full (guard : Dimension ctx.source.dimensionCount) :
    FullWall (MixedKanFull.movedGuard (regionContext ctx (MixedKanFull.movedGuard ctx guard).interpret.face) guard) :=
  region_full _ guard (fun atPoint => atPoint)

/-- Read and recheck a row on its actual moved face after any number
of mixed cuts. Even a partial row satisfies this exact local law. -/
theorem Packet.onMovedFace (packet : Packet host recognizer (decls := ctx.sourceDecls) type guards rows)
    (chain : Chain ctx) (index : Fin width) :
    let region := (MixedKanFull.movedGuard ctx (guards index)).interpret.face
    let chain' := regionChain chain region
    (Packet.selectedRow (ctx := regionContext ctx region) packet chain' index (movedFace_full (ctx := ctx) (guards index))).inferredMember =
      (Packet.compiledCut (ctx := regionContext ctx region) packet chain').inferredMember :=
  Packet.selectedRow_reads (ctx := regionContext ctx _) packet (regionChain chain _) index (movedFace_full (ctx := ctx) (guards index))

end Region

section Selection

structure FullRow (ctx : SubstitutionContext) (guards : Fin width → Dimension ctx.source.dimensionCount) : Type 1 where
  index : Fin width
  full : FullWall (MixedKanFull.movedGuard ctx (guards index))

def selectFull (ctx : SubstitutionContext) (guards : Fin width → Dimension ctx.source.dimensionCount) (basis : GuardBasis ctx.target) :
    Option (FullRow ctx guards) :=
  match MixedKanFull.decide ctx guards basis with
  | .full index full => some ⟨index, full⟩
  | .none _ => none

theorem selectFull_exact (ctx : SubstitutionContext) (guards : Fin width → Dimension ctx.source.dimensionCount) (basis : GuardBasis ctx.target) :
    (selectFull ctx guards basis).isSome = true ↔ ∃ i, FullWall (MixedKanFull.movedGuard ctx (guards i)) := by
  unfold selectFull
  cases MixedKanFull.decide ctx guards basis with
  | full i full => exact ⟨fun _ => ⟨i, full⟩, fun _ => rfl⟩
  | none absent => exact ⟨fun impossible => by contradiction, fun ⟨i, full⟩ => (absent i full).elim⟩

abbrev GuardBases := ∀ {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n), Option (GuardBasis scope)

/-- The receipt keeps the original source rows, the checked written
cut sequence and the specific certified full row by construction. -/
inductive Receipt (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1 where
  | selected {ctx : SubstitutionContext} {width : Nat}
      {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {guards : Fin width → Dimension ctx.source.dimensionCount} {rows : Fin width → Source .check ctx.n ctx.source.dimensionCount}
      (chain : Chain ctx) (packet : Packet host recognizer (decls := ctx.sourceDecls) type guards rows) (row : FullRow ctx guards) :
      Receipt host recognizer (written chain type guards rows)

private noncomputable def readCut (host : Host) (recognizer : Recognizer) (bases : GuardBases) (chain : Chain ctx)
    (term : Source .synth ctx.n ctx.source.dimensionCount) : Option (Receipt host recognizer (chain.applyWritten (.raw term))) :=
  match term with
  | .system type guards rows => do
    let basis ← bases ctx.target
    let row ← selectFull ctx guards basis
    let packet ← SystemReceipts.read host recognizer (decls := ctx.sourceDecls) type guards rows
    some (.selected chain packet row)
  | _ => none

noncomputable def readWritten (host : Host) (recognizer : Recognizer) (bases : GuardBases)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} (term : Written scope decls goal) : Option (Receipt host recognizer term) :=
  (WrittenCutSpine.read term).bind fun found =>
    match found with
    | .raw _ => none
    | .cuts chain term => readCut host recognizer bases chain term

theorem readWritten_iff (bases : GuardBases) (chain : Chain ctx)
    (basis : GuardBasis ctx.target) (available : bases ctx.target = some basis)
    (packet : Packet host recognizer (decls := ctx.sourceDecls) type guards rows) :
    (readWritten host recognizer bases (written chain type guards rows)).isSome = true ↔
      ∃ i, FullWall (MixedKanFull.movedGuard ctx (guards i)) := by
  unfold readWritten
  rw [WrittenCutSpine.read_chain, Option.bind_some]
  simp only [readCut, available, Option.bind_eq_bind, Option.bind_some, SystemReceipts.read_packet host recognizer type guards rows packet]
  rw [← selectFull_exact ctx guards basis]
  cases selectFull ctx guards basis <;> rfl

def Receipt.initial {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {term : Written scope decls goal} : Receipt host recognizer term → NativeCutProof scope
  | .selected chain packet _ => Packet.compiledCut packet chain

def Receipt.selectedRow {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {term : Written scope decls goal} : Receipt host recognizer term → NativeCutProof scope
  | .selected chain packet row => Packet.selectedRow packet chain row.index row.full

theorem Receipt.compiles {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {term : Written scope decls goal} (receipt : Receipt host recognizer term) :
    NativeTerms.compile host recognizer term = some receipt.initial := by
  cases receipt with
  | selected chain packet row => exact Packet.compilesCut packet chain

theorem Receipt.reads {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {term : Written scope decls goal} (receipt : Receipt host recognizer term) :
    receipt.selectedRow.inferredMember = receipt.initial.inferredMember := by
  cases receipt with
  | selected chain packet row => exact Packet.selectedRow_reads packet chain row.index row.full

/-- The term compiler stores the complete assembly as a supplied
leaf. Recovering a row is a source-level operation, and no native
proof tree can be strictly smaller than this compiled leaf. -/
theorem Receipt.no_tree_decrease {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {term : Written scope decls goal} (receipt : Receipt host recognizer term)
    (next : NativeCutProof scope) : ¬ sizeOf next.proof.tree < sizeOf receipt.initial.proof.tree := by
  have initialTree : receipt.initial.proof.tree = .node .leaf [] := by
    cases receipt with
    | selected chain packet row => exact chain.tree packet.compiled
  rw [initialTree]
  generalize next.proof.tree = tree
  cases tree with
  | node rule premises =>
    have ruleSize : sizeOf rule = sizeOf NativeJudgement.Rule.leaf := by cases rule <;> rfl
    cases premises <;>
      simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec, ruleSize] <;> omega

end Selection

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.SystemCutRows
