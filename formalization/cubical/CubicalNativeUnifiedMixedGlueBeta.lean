import CubicalNativeUnifiedMixedPathEndpoint

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.MixedGlueBeta

open BoundSides (Dimension)
open CutBoundary (FullWall)
open ExtendedHeadDecision (GuardBasis)
open FormationCompiler (Comparison Derivation)
open Lexical (SubstitutionContext substitutionComparisonThen substitutionSectionThen)
open NativeCutProof (Compatible GlueBeta ofReading glueRedex)
open NestedKanFull (Chain)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 800000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
  {decls : VariableDeclarations scope} {host : Host} {recognizer : Recognizer} {ctx : SubstitutionContext}

/-- The introduced term retains both independent checked members
at the literal base and face-local formations from its Glue type. -/
structure Head (scope : Telescope c n) where
  formed : DependentGlue.Formation c
  whole : SurfaceAt scope formed.base
  part : SurfaceAt (.face scope formed.input.face) formed.part
  fits : DependentGlue.Compatible formed.input whole.member part.member

namespace Head

def native (head : Head scope) : NativeCutProof scope :=
  glueRedex head.formed head.whole.term.read head.part.term.read head.fits

def baseProof (head : Head scope) : NativeCutProof scope :=
  pack head.whole.term.read.allowCuts

theorem beta (head : Head scope) : GlueBeta head.native head.baseProof :=
  .checked head.formed head.whole.term.read head.part.term.read head.fits head.whole.formation

def compiled (head : Head ctx.source) (chain : Chain ctx) : NativeCutProof ctx.target :=
  chain.applyNative head.native

def reduct (head : Head ctx.source) (chain : Chain ctx) : NativeCutProof ctx.target :=
  chain.applyNative head.baseProof

def pushed (head : Head ctx.source) (chain : Chain ctx) : NativeCutProof ctx.target :=
  ofReading (head.compiled chain).normalReading

theorem reaches_pushed (head : Head ctx.source) (chain : Chain ctx) :
    ReductionPath NativeCutProof.Step (head.compiled chain) (head.pushed chain) :=
  (head.compiled chain).reaches_normalReading

private theorem compatible_along {roots : NativeJudgement.RootRelation} (chain : Chain ctx)
    {first next : NativeCutProof ctx.source} (step : Compatible roots first next) :
    Compatible roots (chain.applyNative first) (chain.applyNative next) := by
  induction chain with
  | single ctx => exact step.underSubstitution ctx.target ctx.geometry.code
  | append prior target targetDecls geometry ih =>
    exact (ih step).underSubstitution target geometry.code

/-- Before pushing cuts, this is an existing contextual Glue step
at the redex below the entire literal chain. -/
theorem compiled_beta (head : Head ctx.source) (chain : Chain ctx) :
    Compatible NativeCutProof.gluePackedRoots.align (head.compiled chain) (head.reduct chain) :=
  compatible_along chain (NativeCutProof.gluePackedRoots.compatible head.beta head.beta.preserves_inferredMember)

theorem compiled_reads (head : Head ctx.source) (chain : Chain ctx) :
    (head.compiled chain).inferredMember = (head.reduct chain).inferredMember := by
  induction chain with
  | single ctx =>
    exact congrArg (·.onPullback ctx.geometry.map) head.beta.preserves_inferredMember
  | append prior target targetDecls geometry ih =>
    exact congrArg (·.onPullback geometry.map) (ih head)

private theorem exact_structural {first next : NativeCutProof scope}
    (trace : ReductionPath NativeCutProof.Step first next) : first.inferredMember = next.inferredMember := by
  induction trace with
  | refl => rfl
  | more move tail agrees =>
    exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl move)).trans agrees

theorem pushed_reads (head : Head ctx.source) (chain : Chain ctx) :
    (head.pushed chain).inferredMember = (head.reduct chain).inferredMember :=
  (exact_structural (head.reaches_pushed chain)).symm.trans (head.compiled_reads chain)

theorem pushed_tree (head : Head ctx.source) (chain : Chain ctx) :
    (head.pushed chain).proof.tree = (head.compiled chain).proof.tree := by
  let original := head.compiled chain
  change (ofReading original.normalReading).proof.tree = original.proof.tree
  rw [NativeCutProof.ofReading_normalReading original]
  change original.proof.normalizeCuts.allowCuts.tree = original.proof.tree
  rw [← original.proof.normalizeCuts.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate,
    NativeJudgement.normalizeCuts_tree]

theorem reduct_decreases (head : Head ctx.source) (chain : Chain ctx) :
    sizeOf (head.reduct chain).proof.tree < sizeOf (head.compiled chain).proof.tree := by
  unfold reduct compiled
  rw [chain.tree, chain.tree]
  exact head.beta.treeSize_lt

end Head

/-- The additional root covers the exact structurally pushed proof
as well as the old contextual computation under the literal cuts. -/
inductive Root : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    NativeCutProof scope → NativeCutProof scope → Prop where
  | compiled {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) :
      Root (head.compiled chain) (head.reduct chain)
  | pushed {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) :
      Root (head.pushed chain) (head.reduct chain)

theorem Root.reads {first next : NativeCutProof scope} (move : Root first next) :
    first.inferredMember = next.inferredMember := by
  cases move with
  | compiled head chain => exact head.compiled_reads chain
  | pushed head chain => exact head.pushed_reads chain

def roots : NativeCutProof.PackedRoots := ⟨Root⟩

theorem decreasesTree : roots.align.DecreasesTree := by
  apply roots.align_decreasesTree
  intro context count scope first next step
  change Root first next at step
  cases step with
  | compiled head chain => exact head.reduct_decreases chain
  | pushed head chain =>
    rw [head.pushed_tree]
    exact head.reduct_decreases chain

theorem Root.replays {first next : NativeCutProof scope} (move : Root first next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital move.reads)

def mixedGlueHead (proof : NativeCutProof scope) : Bool :=
  match proof.proof.tree with
  | .node .unglue [.node .glue _] => true
  | _ => false

private theorem compiled_head (head : Head ctx.source) (chain : Chain ctx) :
    mixedGlueHead (head.compiled chain) = true := by
  unfold mixedGlueHead Head.compiled
  rw [chain.tree]
  rfl

theorem Root.mixedGlueHead {first next : NativeCutProof scope} (move : Root first next) : mixedGlueHead first = true := by
  cases move with
  | compiled head chain => exact compiled_head head chain
  | pushed head chain =>
    unfold MixedGlueBeta.mixedGlueHead
    rw [head.pushed_tree]
    exact compiled_head head chain

private def decode {A : Small c} {a : Section A} {p : NativeJudgement true scope a} :
    PathGlueExposure.Evidence p → Option {head : Head scope // head.native = pack p}
  | .path _ _ _ _ => none
  | .glue formed whole part fits => some ⟨⟨formed, whole, part, fits⟩, rfl⟩

private theorem decode_iff {A : Small c} {a : Section A} {p : NativeJudgement true scope a}
    (evidence : PathGlueExposure.Evidence p) : (decode evidence).isSome = mixedGlueHead (pack p) := by
  cases evidence <;> rfl

private theorem checked_head {input : Source .synth n scope.dimensionCount} {entry : SurfaceReading scope}
    (checked : Derives host recognizer (_decls := decls) (.unglue input) .synth entry) :
    (match (ofReading entry).proof.tree with | .node .unglue _ => true | _ => false) = true := by
  cases checked with
  | unglue read selected =>
    obtain ⟨_, _, _, _, rfl⟩ := SurfaceReading.unglue_operand selected
    rfl

private theorem decoded_if_unglue {A : Small c} {a : Section A} {p : NativeJudgement true scope a}
    (evidence : PathGlueExposure.Evidence p)
    (head : (match p.tree with | .node .unglue _ => true | _ => false) = true) :
    (decode evidence).isSome = true := by
  cases evidence with
  | glue => rfl
  | path => contradiction

variable {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {base part : Source .check ctx.n ctx.source.dimensionCount}

abbrev rawSource (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (base part : Source .check ctx.n ctx.source.dimensionCount) :=
  Source.unglue (.ascribe type (.glue base part))

def written (chain : Chain ctx) (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (base part : Source .check ctx.n ctx.source.dimensionCount) : Written ctx.target ctx.targetDecls .synth :=
  chain.applyWritten (.raw (rawSource type base part))

structure Packet (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (base part : Source .check ctx.n ctx.source.dimensionCount) where
  source : PathGlueExposure.Packet host recognizer ctx.sourceDecls (rawSource type base part)
  head : Head ctx.source
  original : head.native = ofReading source.reading

def Packet.fromExposed (source : PathGlueExposure.Packet host recognizer ctx.sourceDecls (rawSource type base part)) :
    Option (Packet host recognizer ctx type base part) := do
  let obtained ← decode source.evidence
  return ⟨source, obtained.val, obtained.property⟩

theorem Packet.fromExposed_complete
    (source : PathGlueExposure.Packet host recognizer ctx.sourceDecls (rawSource type base part)) :
    (Packet.fromExposed source).isSome = true := by
  obtain ⟨found, checked⟩ := Option.isSome_iff_exists.mp (decoded_if_unglue source.evidence (checked_head source.accepts))
  unfold Packet.fromExposed
  rw [checked]
  rfl

noncomputable def read (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (base part : Source .check ctx.n ctx.source.dimensionCount) : Option (Packet host recognizer ctx type base part) :=
  (PathGlueExposure.readGlue host recognizer ctx.sourceDecls type base part).bind Packet.fromExposed

theorem read_iff : (read host recognizer ctx type base part).isSome = true ↔
      (PathGlueExposure.readGlue host recognizer ctx.sourceDecls type base part).isSome = true := by
  unfold read
  rcases PathGlueExposure.readGlue host recognizer ctx.sourceDecls type base part with _ | source
  · rfl
  · exact ⟨fun _ => rfl, fun _ => Packet.fromExposed_complete source⟩

theorem Packet.compiles (packet : Packet host recognizer ctx type base part) (chain : Chain ctx) :
    NativeTerms.compile host recognizer (written chain type base part) = some (packet.head.compiled chain) := by
  have compiler := chain.compiles host recognizer (Written.raw (rawSource type base part))
  unfold written
  rw [compiler, packet.source.compiled, Option.map_some]
  exact congrArg some (congrArg chain.applyNative packet.original).symm

def Packet.reduct (packet : Packet host recognizer ctx type base part) (chain : Chain ctx) :
    {next // Root (packet.head.compiled chain) next} := ⟨_, .compiled packet.head chain⟩

def Packet.pushedReduct (packet : Packet host recognizer ctx type base part) (chain : Chain ctx) :
    {next // Root (packet.head.pushed chain) next} := ⟨_, .pushed packet.head chain⟩

section FullFace

/-- A generated Glue head keeps its original checked forward
function. It can be applied to the original checked face operand. -/
structure GeneratedHead (scope : Telescope c n) (guard : Dimension scope.dimensionCount) where
  formed : LexicalGlueSource.Reading scope guard
  whole : SurfaceAt scope formed.formation.base
  part : SurfaceAt (.face scope formed.formation.input.face) formed.formation.part
  fits : DependentGlue.Compatible formed.formation.input whole.member part.member

namespace GeneratedHead

variable {guard : Dimension ctx.source.dimensionCount}

def head (generated : GeneratedHead ctx.source guard) : Head ctx.source :=
  ⟨generated.formed.formation, generated.whole, generated.part, generated.fits⟩

private abbrev face (generated : GeneratedHead ctx.source guard) := generated.formed.formation.input.face
private abbrev inclusion (generated : GeneratedHead ctx.source guard) := generated.formed.formation.input.includeFace
private abbrev lateralType (generated : GeneratedHead ctx.source guard) :=
  generated.formed.formation.input.base.reindex generated.inclusion
private abbrev lateralForm (generated : GeneratedHead ctx.source guard) : Derivation generated.face.context generated.lateralType :=
  .pull generated.formed.formation.base generated.inclusion

/-- This proof genuinely applies the checked face-local forward
function. Both proof trees survive in the resulting application. -/
def faceApplication (generated : GeneratedHead ctx.source guard) : NativeCutProof (.face ctx.source generated.face) :=
  pack (.apply (.pull generated.lateralForm generated.formed.formation.input.part.family.projection)
    generated.formed.forward.term.read.allowCuts generated.part.term.read.allowCuts)

private def localComposite (generated : GeneratedHead ctx.source guard) :=
  generated.part.member.member.thenMap generated.formed.formation.input.part.family.projection

private theorem localMap (generated : GeneratedHead ctx.source guard) :
    generated.localComposite.thenMap generated.inclusion = generated.inclusion :=
  Map.equal_of_apply_eq (fun site => congrArg generated.inclusion.apply (generated.part.member.indexed site))

private def localComparison (generated : GeneratedHead ctx.source guard) :
    Comparison generated.faceApplication.type generated.head.native.type generated.inclusion :=
  generated.localMap ▸ substitutionComparisonThen
    (Comparison.canonical generated.formed.formation.input.base generated.inclusion)
    (successiveProjection generated.lateralType generated.formed.formation.input.part.family.projection generated.part.member.member)

private theorem transport_map {X Y : Presheaf.{0}} {A : Small X} {B : Small Y} {before after : Map Y X}
    (same : before = after) (comparison : Comparison B A before) :
    (same ▸ comparison : Comparison B A after).map.value = comparison.map.value := by
  cases same
  rfl

private theorem application_projects (generated : GeneratedHead ctx.source guard) (site : generated.face.context.At d) :
    generated.localComparison.map.value.apply (generated.faceApplication.member.member.apply site) =
      generated.whole.member.member.apply site.val := by
  unfold localComparison
  rw [transport_map]
  let domain := generated.formed.formation.input.part
  let body := generated.lateralType.reindex domain.family.projection
  let fn := generated.formed.forward.member
  let part := generated.part.member
  let projection := (generated.lateralType.family.reindexFamilyMap domain.family.projection).value.thenMap
    (generated.formed.formation.input.base.family.reindexFamilyMap generated.inclusion).value
  have applied := Section.recover_value (Comparison.canonical body part.member) ((openBody fn).along part.member) site
  exact (congrArg projection.apply applied).trans
    ((DependentGlue.compatible_iff _ _ _).mp generated.fits site)

private theorem active (generated : GeneratedHead ctx.source guard)
    (full : FullWall (MixedKanFull.movedGuard ctx guard)) (site : ctx.new.At d) :
    generated.face.holds (ctx.geometry.map.apply site) := by
  have named : (WrittenFace.ofScoped ctx.source guard).interpret.face.holds (ctx.geometry.map.apply site) :=
    Eq.rec (motive := fun face _ => face.face.holds site) (full site) (MixedKanFull.movedGuard_pull ctx guard)
  rw [WrittenFace.interpret_scoped] at named
  exact named

/-- The actual mixed route enters the original declared Glue face
at every site, even when it was not globally full before the cuts. -/
def route (generated : GeneratedHead ctx.source guard) (full : FullWall (MixedKanFull.movedGuard ctx guard)) :
    Map ctx.new generated.face.context :=
  MixedSubstitution.insertFace ctx.geometry.map generated.face (generated.active full)

def routeCode (generated : GeneratedHead ctx.source guard) (full : FullWall (MixedKanFull.movedGuard ctx guard)) :
    MixedSubstitution.Code ctx.new (.face ctx.source generated.face) (generated.route full) :=
  .face ctx.geometry.code (generated.active full)

theorem route_projects (generated : GeneratedHead ctx.source guard) (full : FullWall (MixedKanFull.movedGuard ctx guard)) :
    (generated.route full).thenMap generated.inclusion = ctx.geometry.map :=
  Map.equal_of_apply_eq (fun _ => rfl)

private def pulledComparison (generated : GeneratedHead ctx.source guard) (full : FullWall (MixedKanFull.movedGuard ctx guard)) :
    Comparison (generated.faceApplication.type.reindex (generated.route full)) generated.head.native.type ctx.geometry.map :=
  generated.route_projects full ▸ substitutionComparisonThen generated.localComparison
    (Comparison.canonical _ (generated.route full))

private theorem pulled_projects (generated : GeneratedHead ctx.source guard) (full : FullWall (MixedKanFull.movedGuard ctx guard)) :
    Section.Compares (generated.pulledComparison full) generated.head.native.member
      (generated.faceApplication.member.pull (generated.route full)) := by
  intro d site
  let member := generated.faceApplication.member
  let route := generated.route full
  let projected := substitutionComparisonThen generated.localComparison (Comparison.canonical generated.faceApplication.type route)
  have concrete := congrArg (fun (map : Map (generated.faceApplication.type.reindex route).family.total
      generated.head.native.type.family.total) => map.apply ((member.pull route).member.apply site))
    (transport_map (generated.route_projects full) projected)
  have pulled := Section.recover_value (Comparison.canonical generated.faceApplication.type route) (member.along route) site
  have same := congrArg (fun (value : Section generated.formed.formation.input.base) => value.member.apply (ctx.geometry.map.apply site))
    (section_eq_of_member (DependentGlue.unglue_beta _ generated.formed.formation.extension _ _ generated.fits))
  exact concrete.trans ((congrArg generated.localComparison.map.value.apply pulled).trans
    ((generated.application_projects (route.apply site)).trans same.symm))

def resultFrame (generated : GeneratedHead ctx.source guard) (chain : Chain ctx)
    (full : FullWall (MixedKanFull.movedGuard ctx guard)) :
    Comparison (generated.faceApplication.type.reindex (generated.route full))
      (generated.head.compiled chain).type (Map.identityMap ctx.new) :=
  (chain.projection generated.head.native).compareAlong (generated.pulledComparison full)

/-- At a full guard, move the checked application of the original
forward function to the original face operand into the exact
formation selected by the literal chain of cuts. -/
def faceReduct (generated : GeneratedHead ctx.source guard) (chain : Chain ctx)
    (full : FullWall (MixedKanFull.movedGuard ctx guard)) : NativeCutProof ctx.target :=
  pack (.convert (generated.head.compiled chain).proof.formation (generated.resultFrame chain full).identityIso
    (.substitute rfl (generated.routeCode full) generated.faceApplication.proof))

theorem faceReduct_reads (generated : GeneratedHead ctx.source guard) (chain : Chain ctx)
    (full : FullWall (MixedKanFull.movedGuard ctx guard)) :
    (generated.head.compiled chain).inferredMember = (generated.faceReduct chain full).inferredMember := by
  let frame := generated.resultFrame chain full
  let moved := generated.faceApplication.member.pull (generated.route full)
  have compares : Section.Compares frame (generated.head.compiled chain).member moved :=
    Comparison.compareAlong_sections (change := Map.identityMap ctx.new)
    (chain.projection generated.head.native) (generated.pulledComparison full)
    (chain.member_compares generated.head.native) (generated.pulled_projects full)
  have exact : convert frame.identityIso moved = (generated.head.compiled chain).member :=
    section_eq_of_member (Map.equal_of_apply_eq fun site => (frame.identityIso_forward (moved.member.apply site)).trans (compares site))
  exact congrArg (fun member => InferredMember.mk _ member (generated.head.compiled chain).proof.formation) exact.symm

theorem faceReduct_agrees (generated : GeneratedHead ctx.source guard) (chain : Chain ctx)
    (full : FullWall (MixedKanFull.movedGuard ctx guard)) :
    (generated.head.reduct chain).inferredMember = (generated.faceReduct chain full).inferredMember :=
  (generated.head.compiled_reads chain).symm.trans (generated.faceReduct_reads chain full)

def fullGuard (chain : Chain ctx) (basis : GuardBasis ctx.target) (guard : Dimension ctx.source.dimensionCount) : Bool :=
  (basis.quotient (chain.signed guard)).test

theorem fullGuard_exact (chain : Chain ctx) (basis : GuardBasis ctx.target) (guard : Dimension ctx.source.dimensionCount) :
    fullGuard chain basis guard = true ↔ FullWall (MixedKanFull.movedGuard ctx guard) := by
  rw [chain.moved_guard_signed guard]
  exact (basis.quotient (chain.signed guard)).test_exact

end GeneratedHead
end FullFace

section GeneratedSource

variable {guard : Dimension ctx.source.dimensionCount}
  {baseType partType : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {forward : Source .check ctx.n ctx.source.dimensionCount} {label : Nat}

abbrev generatedType (guard : Dimension ctx.source.dimensionCount)
    (baseType partType : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (forward : Source .check ctx.n ctx.source.dimensionCount) (label : Nat) :=
  Source.glueType guard baseType partType forward label

def GeneratedHead.reading (generated : GeneratedHead ctx.source guard) : SurfaceReading ctx.source :=
  SurfaceReading.ofDecorated (.unglue generated.formed.formation
    (ExpectedType.introduceGlue generated.formed.formation generated.whole generated.part generated.fits).term)

structure GeneratedPacket (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (guard : Dimension ctx.source.dimensionCount)
    (baseType partType : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (forward : Source .check ctx.n ctx.source.dimensionCount) (label : Nat)
    (base part : Source .check ctx.n ctx.source.dimensionCount) where
  head : GeneratedHead ctx.source guard
  accepted : Derives host recognizer (_decls := ctx.sourceDecls)
    (rawSource (generatedType guard baseType partType forward label) base part) .synth head.reading

theorem GeneratedPacket.compiles (packet : GeneratedPacket host recognizer ctx guard baseType partType forward label base part)
    (chain : Chain ctx) : NativeTerms.compile host recognizer
      (written chain (generatedType guard baseType partType forward label) base part) = some (packet.head.head.compiled chain) := by
  exact (Packet.mk ⟨packet.head.reading, packet.accepted,
    .glue packet.head.formed.formation packet.head.whole packet.head.part packet.head.fits⟩ packet.head.head rfl).compiles chain

private def assembleGenerated (formed : LexicalGlueSource.Reading ctx.source guard)
    (formedAt : Derives host recognizer (_decls := ctx.sourceDecls)
      (generatedType guard baseType partType forward label) (.russell .formation) formed.asType)
    (whole : SurfaceAt ctx.source formed.formation.base)
    (localPart : SurfaceAt (.face ctx.source formed.formation.input.face) formed.formation.part)
    (baseAt : Derives host recognizer (_decls := ctx.sourceDecls) base (.check ⟨⟨_, formed.formation.base⟩, none⟩) whole)
    (partAt : Derives host recognizer (_decls := ctx.sourceDecls.faceExtension formed.formation.input.face)
      part (.check ⟨⟨_, formed.formation.part⟩, none⟩) localPart)
    {test : DependentGlue.BoundaryCheck formed.formation.input}
    (offered : host.lexical.glueBoundary formed.formation.input = some test)
    (fits : DependentGlue.Compatible formed.formation.input whole.member localPart.member) :
    GeneratedPacket host recognizer ctx guard baseType partType forward label base part :=
  let intro := ExpectedType.introduceGlue formed.formation whole localPart fits
  ⟨⟨formed, whole, localPart, fits⟩,
    .unglue (.ascribe formedAt (.glue formed.selected baseAt partAt offered fits))
      (SurfaceReading.unglue_visible formed.formation intro.term rfl)⟩

private noncomputable def readGeneratedOperands (formed : LexicalGlueSource.Reading ctx.source guard)
    (formedAt : Derives host recognizer (_decls := ctx.sourceDecls)
      (generatedType guard baseType partType forward label) (.russell .formation) formed.asType)
    (base part : Source .check ctx.n ctx.source.dimensionCount) :
    Option (GeneratedPacket host recognizer ctx guard baseType partType forward label base part) := do
  let scope := ctx.source
  let decls := ctx.sourceDecls
  let shape := formed.formation
  let selectedBase ← (run host recognizer scope decls base (.check ⟨⟨_, shape.base⟩, none⟩)).attach
  let selectedPart ← (run host recognizer (.face scope shape.input.face) (decls.faceExtension shape.input.face)
    part (.check ⟨⟨_, shape.part⟩, none⟩)).attach
  match (host.lexical.glueBoundary shape.input).attach with
  | none => none
  | some boundary =>
    if checked : boundary.val.test selectedBase.val.member selectedPart.val.member = true then
      some (assembleGenerated formed formedAt selectedBase.val selectedPart.val
        ((run_iff host recognizer _ _ _).mp selectedBase.property)
        ((run_iff host recognizer _ _ _).mp selectedPart.property) boundary.property ((boundary.val.exact _ _).mp checked))
    else none

/-- Re-read the actual generated formation, including its checked
forward source and its offered extension. Then re-read both written
introduction operands in their exact expected formations. -/
noncomputable def readGenerated (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (guard : Dimension ctx.source.dimensionCount)
    (baseType partType : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (forward : Source .check ctx.n ctx.source.dimensionCount) (label : Nat)
    (base part : Source .check ctx.n ctx.source.dimensionCount) :
    Option (GeneratedPacket host recognizer ctx guard baseType partType forward label base part) := do
  let scope := ctx.source
  let decls := ctx.sourceDecls
  let exterior := LexicalGlueSource.exterior scope guard
  let localScope := scope.face exterior.face
  let localDecls := decls.faceExtension exterior.face
  let formedBase ← (run host recognizer scope decls baseType (.russell .formation)).attach
  let formedPart ← (run host recognizer localScope localDecls partType (.russell .formation)).attach
  let checkedForward ← (run host recognizer localScope localDecls forward
    (.check (LexicalGlueSource.forwardGoal exterior formedBase.val.expected formedPart.val.expected))).attach
  match (host.extension localScope (LexicalGlueSource.forwardMap checkedForward.val.member) label).attach with
  | none => none
  | some extension =>
    let formed : LexicalGlueSource.Reading scope guard := ⟨formedBase.val, formedPart.val, checkedForward.val, extension.val⟩
    have checked : Derives host recognizer (_decls := decls) (generatedType guard baseType partType forward label)
        (.russell .formation) formed.asType :=
      .glueType ((run_iff host recognizer _ _ _).mp formedBase.property) ((run_iff host recognizer _ _ _).mp formedPart.property)
        ((run_iff host recognizer _ _ _).mp checkedForward.property) extension.property
    readGeneratedOperands formed checked base part

theorem readGenerated_complete (formed : LexicalGlueSource.Reading ctx.source guard)
    (baseTypeAt : Derives host recognizer (_decls := ctx.sourceDecls) baseType (.russell .formation) formed.base)
    (partTypeAt : Derives host recognizer (_decls := ctx.sourceDecls.faceExtension (LexicalGlueSource.exterior ctx.source guard).face)
      partType (.russell .formation) formed.part)
    (forwardAt : Derives host recognizer (_decls := ctx.sourceDecls.faceExtension (LexicalGlueSource.exterior ctx.source guard).face)
      forward (.check (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior ctx.source guard)
        formed.base.expected formed.part.expected)) formed.forward)
    (extension : host.extension (ctx.source.face (LexicalGlueSource.exterior ctx.source guard).face)
      (LexicalGlueSource.forwardMap formed.forward.member) label = some formed.extension)
    (whole : SurfaceAt ctx.source formed.formation.base)
    (localPart : SurfaceAt (.face ctx.source formed.formation.input.face) formed.formation.part)
    (baseAt : Derives host recognizer (_decls := ctx.sourceDecls) base (.check ⟨⟨_, formed.formation.base⟩, none⟩) whole)
    (partAt : Derives host recognizer (_decls := ctx.sourceDecls.faceExtension formed.formation.input.face)
      part (.check ⟨⟨_, formed.formation.part⟩, none⟩) localPart)
    {test : DependentGlue.BoundaryCheck formed.formation.input}
    (boundary : host.lexical.glueBoundary formed.formation.input = some test)
    (fits : DependentGlue.Compatible formed.formation.input whole.member localPart.member) :
    ∃ packet, readGenerated host recognizer ctx guard baseType partType forward label base part = some packet := by
  unfold readGenerated
  dsimp only
  rw [Option.attach_eq_some _ ⟨formed.base, (run_iff _ _ _ _ _).mpr baseTypeAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨formed.part, (run_iff _ _ _ _ _).mpr partTypeAt⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨formed.forward, (run_iff _ _ _ _ _).mpr forwardAt⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨formed.extension, extension⟩]
  unfold readGeneratedOperands
  dsimp only
  rw [Option.attach_eq_some _ ⟨whole, (run_iff _ _ _ _ _).mpr baseAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨localPart, (run_iff _ _ _ _ _).mpr partAt⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨test, boundary⟩]
  simp only [dite_eq_left ((test.exact _ _).mpr fits)]
  exact ⟨_, rfl⟩

def GeneratedPacket.faceResult (packet : GeneratedPacket host recognizer ctx guard baseType partType forward label base part)
    (chain : Chain ctx) (basis : GuardBasis ctx.target) :
    Option {next : NativeCutProof ctx.target // (packet.head.head.compiled chain).inferredMember = next.inferredMember} :=
  if full : GeneratedHead.fullGuard chain basis guard = true then
    let active : FullWall (MixedKanFull.movedGuard ctx guard) := (GeneratedHead.fullGuard_exact chain basis guard).mp full
    some ⟨packet.head.faceReduct chain active, packet.head.faceReduct_reads chain active⟩
  else none

theorem GeneratedPacket.faceResult_iff (packet : GeneratedPacket host recognizer ctx guard baseType partType forward label base part)
    (chain : Chain ctx) (basis : GuardBasis ctx.target) :
    (packet.faceResult chain basis).isSome = true ↔ FullWall (MixedKanFull.movedGuard ctx guard) := by
  unfold faceResult
  split
  · rename_i full
    exact ⟨fun _ => (GeneratedHead.fullGuard_exact chain basis guard).mp full, fun _ => rfl⟩
  · rename_i absent
    exact ⟨fun impossible => by contradiction,
      fun active => (absent ((GeneratedHead.fullGuard_exact chain basis guard).mpr active)).elim⟩

end GeneratedSource

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.MixedGlueBeta
