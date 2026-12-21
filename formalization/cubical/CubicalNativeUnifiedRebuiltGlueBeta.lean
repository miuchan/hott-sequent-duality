import CubicalNativeUnifiedMixedGlueBeta
import CubicalNativeUnifiedPathGlueRetag
import CubicalNativeEndpointSkeletonReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RebuiltGlueBeta

open ExpectedType (introduceGlue)
open Lexical (IntroductionSite SubstitutionContext TypeReading chooseGlue)
open NativeCutProof (Compatible EndpointSkeletonOrder endpointSkeletonRank ofReading)
open PathGlueRetag (CancelRoundtrip rebuiltGoal rebuiltSite rebuildIso reexposedTerm roundtripPacked)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 800000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer}

/-- The Glue introduction checked at the actual rebuilt goal,
with the original pulled formation retained for cancellation. -/
structure Head (scope : Telescope c n) where
  direct : MixedGlueBeta.Head scope
  prior : ExpectedType c
  rebuilt : (⟨direct.formed.type, direct.formed.tree⟩ : ExpectedType c) = rebuiltGoal prior

namespace Head

def introduction (head : Head scope) : SurfaceAt scope head.direct.formed.tree :=
  introduceGlue head.direct.formed head.direct.whole head.direct.part head.direct.fits

def reading (head : Head scope) : SurfaceReading scope :=
  .ofDecorated (.unglue head.direct.formed (reexposedTerm head.rebuilt head.introduction))

def native (head : Head scope) : NativeCutProof scope := ofReading head.reading

private theorem underUnglue (formed : DependentGlue.Formation c) {a b : Section formed.type}
    {before : NativeJudgement true scope a} {after : NativeJudgement true scope b}
    (step : Compatible roundtripPacked.align (pack before) (pack after)) :
    Compatible roundtripPacked.align (pack (.unglue formed before)) (pack (.unglue formed after)) := by
  cases step with
  | atProof move => exact .atProof (.unglue formed move)

/-- Use the old literal pair cancellation under `unglue`. The exact
outer formation comes from the same actual checked introduction. -/
theorem cancels (head : Head scope) : Compatible roundtripPacked.align head.native head.direct.native := by
  let term := head.introduction.term.read.allowCuts
  let paired := CancelRoundtrip.cancel (rebuildIso head.rebuilt) head.prior.form head.direct.formed.tree term rfl
  exact underUnglue head.direct.formed (roundtripPacked.compatible paired paired.reads)

theorem beta (head : Head scope) : Compatible NativeCutProof.gluePackedRoots.align head.direct.native head.direct.baseProof :=
  NativeCutProof.gluePackedRoots.compatible head.direct.beta head.direct.beta.preserves_inferredMember

theorem tree_eq (head : Head scope) : head.native.proof.tree = head.direct.native.proof.tree := rfl

end Head

/-- A checked rebuilt head under a literal sequence of written cuts.
Each layer carries its own typed geometry and can change both the
dimension and declaration telescopes. -/
inductive Spine : {c : Presheaf.{0}} → {n : Nat} → Telescope c n → Type 1 where
  | raw {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} (head : Head scope) : Spine scope
  | cut (ctx : SubstitutionContext) (inner : Spine ctx.source) : Spine ctx.target

structure Proofs (scope : Telescope c n) where
  initial : NativeCutProof scope
  exposed : NativeCutProof scope
  base : NativeCutProof scope

def Spine.proofs : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → Spine scope → Proofs scope
  | _, _, _, .raw head => ⟨head.native, head.direct.native, head.direct.baseProof⟩
  | _, _, _, .cut ctx inner =>
    let before := inner.proofs
    ⟨before.initial.underSubstitution ctx.target ctx.geometry.code,
      before.exposed.underSubstitution ctx.target ctx.geometry.code,
      before.base.underSubstitution ctx.target ctx.geometry.code⟩

theorem Spine.cancels (spine : Spine scope) :
    Compatible roundtripPacked.align spine.proofs.initial spine.proofs.exposed := by
  induction spine with
  | raw head => exact head.cancels
  | cut ctx inner ih => exact ih.underSubstitution ctx.target ctx.geometry.code

theorem Spine.beta (spine : Spine scope) :
    Compatible NativeCutProof.gluePackedRoots.align spine.proofs.exposed spine.proofs.base := by
  induction spine with
  | raw head => exact head.beta
  | cut ctx inner ih => exact ih.underSubstitution ctx.target ctx.geometry.code

private theorem cancellation_parts {first next : NativeCutProof scope} (move : CancelRoundtrip first next) :
    (first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts) ∧
      next.proof.conversionCount < first.proof.conversionCount := by
  cases move with
  | cancel iso middle outer body reads =>
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    change body.conversionCount < body.conversionCount + 1 + 1
    omega

private theorem compatible_cancellation_parts {first next : NativeCutProof scope}
    (move : Compatible roundtripPacked.align first next) :
    first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts ∧
      next.proof.conversionCount < first.proof.conversionCount := by
  cases move with
  | atProof step =>
    have keeps := step.preserves_tree_and_cuts (fun root => (cancellation_parts root).1)
    have less := step.decreases_conversions (fun root => (cancellation_parts root).2)
    exact ⟨keeps.1, keeps.2, less⟩

theorem cancellation_rank {first next : NativeCutProof scope} (move : Compatible roundtripPacked.align first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank := by
  obtain ⟨tree, cuts, less⟩ := compatible_cancellation_parts move
  apply Prod.Lex.left
  change Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt
    ((sizeOf next.proof.tree, next.proof.explicitCuts), next.proof.conversionCount)
    ((sizeOf first.proof.tree, first.proof.explicitCuts), first.proof.conversionCount)
  rw [tree, cuts]
  exact Prod.Lex.right _ less

private theorem glue_decreases : NativeCutProof.gluePackedRoots.align.DecreasesTree :=
  NativeCutProof.gluePackedRoots.align_decreasesTree NativeCutProof.GlueBeta.treeSize_lt

theorem beta_rank {first next : NativeCutProof scope} (move : Compatible NativeCutProof.gluePackedRoots.align first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank :=
  .left _ _ (.left _ _ (.left _ _ (move.decreases_tree glue_decreases)))

def traceRoots : NativeJudgement.RootRelation := roundtripPacked.align.union NativeCutProof.gluePackedRoots.align

theorem trace_rank {first next : NativeCutProof scope} (move : Compatible traceRoots first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank :=
  (NativeCutProof.compatible_union_iff.mp move).elim cancellation_rank beta_rank

theorem trace_sound : traceRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation
    (roundtripPacked.align_preservesFormation CancelRoundtrip.reads)
    (NativeCutProof.gluePackedRoots.align_preservesFormation NativeCutProof.GlueBeta.preserves_inferredMember)

/-- The two old steps occur at the original source head inside all of
the actual written cuts, and both strictly lower the native rank. -/
theorem Spine.forward (spine : Spine scope) :
    ReductionPath (Compatible traceRoots) spine.proofs.initial spine.proofs.base :=
  .more (spine.cancels.weakenRoots (larger := traceRoots) Or.inl)
    (.single (spine.beta.weakenRoots (larger := traceRoots) Or.inr))

theorem Spine.reads (spine : Spine scope) : spine.proofs.initial.inferredMember = spine.proofs.base.inferredMember :=
  (spine.cancels.preserves_inferredMember (roundtripPacked.align_preservesFormation CancelRoundtrip.reads)).trans
    (spine.beta.preserves_inferredMember
      (NativeCutProof.gluePackedRoots.align_preservesFormation NativeCutProof.GlueBeta.preserves_inferredMember))

def pushed (prior : NativeCutProof scope) : NativeCutProof scope := ofReading prior.normalReading

private theorem pushed_reads (prior : NativeCutProof scope) : prior.inferredMember = (pushed prior).inferredMember := by
  have sound {first next : NativeCutProof scope} (trace : ReductionPath NativeCutProof.Step first next) :
      first.inferredMember = next.inferredMember := by
    induction trace with
    | refl => rfl
    | more move tail previous => exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl move)).trans previous
  exact sound prior.reaches_normalReading

private theorem pushed_tree (prior : NativeCutProof scope) : (pushed prior).proof.tree = prior.proof.tree := by
  unfold pushed
  rw [NativeCutProof.ofReading_normalReading prior]
  change prior.proof.normalizeCuts.allowCuts.tree = prior.proof.tree
  rw [← prior.proof.normalizeCuts.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate,
    NativeJudgement.normalizeCuts_tree]

private theorem spine_decreases (spine : Spine scope) :
    sizeOf spine.proofs.base.proof.tree < sizeOf spine.proofs.initial.proof.tree := by
  induction spine with
  | raw head =>
    change sizeOf head.direct.baseProof.proof.tree < sizeOf head.native.proof.tree
    rw [head.tree_eq]
    exact head.direct.beta.treeSize_lt
  | cut ctx inner ih => exact ih

/-- The same whole-base contraction after structural normalization.
The result is already structurally normalized, so the root does not
reintroduce cuts that had been pushed. -/
inductive Root : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    NativeCutProof scope → NativeCutProof scope → Prop where
  | compiled {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
      (spine : Spine scope) : Root spine.proofs.initial spine.proofs.base
  | pushed {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
      (spine : Spine scope) : Root (RebuiltGlueBeta.pushed spine.proofs.initial) (RebuiltGlueBeta.pushed spine.proofs.base)

theorem Root.reads {first next : NativeCutProof scope} (move : Root first next) :
    first.inferredMember = next.inferredMember := by
  cases move with
  | compiled spine => exact spine.reads
  | pushed spine => exact (pushed_reads _).symm.trans (spine.reads.trans (pushed_reads _))

def roots : NativeCutProof.PackedRoots := ⟨Root⟩

theorem decreasesTree : roots.align.DecreasesTree := by
  apply roots.align_decreasesTree
  intro context count scope first next step
  change Root first next at step
  cases step with
  | compiled spine => exact spine_decreases spine
  | pushed spine => rw [pushed_tree, pushed_tree]; exact spine_decreases spine

private theorem spine_head (spine : Spine scope) : MixedGlueBeta.mixedGlueHead spine.proofs.initial = true := by
  induction spine with
  | raw head => rfl
  | cut ctx inner ih => exact ih

theorem Root.mixedGlueHead {first next : NativeCutProof scope} (move : Root first next) :
    MixedGlueBeta.mixedGlueHead first = true := by
  cases move with
  | compiled spine => exact spine_head spine
  | pushed spine =>
    unfold MixedGlueBeta.mixedGlueHead
    rw [pushed_tree]
    exact spine_head spine

theorem Root.replays {first next : NativeCutProof scope} (move : Root first next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital move.reads)

/-- Expand the new atomic root to the actual original operations.
The pushed case traverses the initial structural path backwards,
then cancels the same pair and contracts the actual Glue base. -/
theorem Root.expands {first next : NativeCutProof scope} (move : Root first next) :
    NativeCutProof.SymmetricConversion (NativeCutProof.ContextualComputation traceRoots) first next := by
  have oldTrace (spine : Spine scope) := spine.forward.lift id
    (next := fun left right => NativeCutProof.ContextualComputation traceRoots left right ∨
      NativeCutProof.ContextualComputation traceRoots right left)
    (fun step => .single (.inl (.inr step)))
  have structural (prior : NativeCutProof scope) :
      NativeCutProof.SymmetricConversion (NativeCutProof.ContextualComputation traceRoots) prior (RebuiltGlueBeta.pushed prior) :=
    prior.reaches_normalReading.lift id (fun step => .single (.inl (.inl step)))
  cases move with
  | compiled spine => exact oldTrace spine
  | pushed spine =>
    exact (structural spine.proofs.initial).reverse.trans ((oldTrace spine).trans (structural spine.proofs.base))

section Checker

variable {type : Source (.russell .formation) n scope.dimensionCount}
  {base part : Source .check n scope.dimensionCount}

structure Packet (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (type : Source (.russell .formation) n scope.dimensionCount) (base part : Source .check n scope.dimensionCount) where
  head : Head scope
  original : PathGlueRetag.Packet host recognizer decls (.unglue (.ascribe type (.glue base part)))
  originalReading : original.reading = head.reading
  originalReduct : original.reduct = head.direct.baseProof

private def assemble {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    (formed : DependentGlue.Formation c)
    (same : (⟨formed.type, formed.tree⟩ : ExpectedType c) = rebuiltGoal typeRead.expected)
    (hidden : typeRead.expected.form.rootIsPull = true)
    (chosen : chooseGlue typeRead.expected = some ⟨_, rebuiltSite same, .formed formed⟩)
    (whole : SurfaceAt scope formed.base) (localPart : SurfaceAt (scope.face formed.input.face) formed.part)
    (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, formed.base⟩, none⟩) whole)
    (partAt : Derives host recognizer (_decls := decls.faceExtension formed.input.face)
      part (.check ⟨⟨_, formed.part⟩, none⟩) localPart)
    {test : DependentGlue.BoundaryCheck formed.input} (boundary : host.lexical.glueBoundary formed.input = some test)
    (fits : DependentGlue.Compatible formed.input whole.member localPart.member) :
    Packet host recognizer decls type base part :=
  ⟨⟨⟨formed, whole, localPart, fits⟩, typeRead.expected, same⟩,
    PathGlueRetag.rebuiltGluePacket typeAt formed same hidden chosen whole localPart baseAt partAt boundary fits,
    rfl, rfl⟩

private structure RebuiltChoice {original selected : ExpectedType c} (site : IntroductionSite original selected) : Type 1 where
  goal : selected = rebuiltGoal original
  checked : site = rebuiltSite goal

private def rebuiltChoice {original selected : ExpectedType c} (site : IntroductionSite original selected) : Option (RebuiltChoice site) :=
  match site with
  | .direct => none
  | .rebuilt => some ⟨rfl, rfl⟩

private theorem rebuiltChoice_exact {original selected : ExpectedType c} (same : selected = rebuiltGoal original) :
    rebuiltChoice (rebuiltSite same) = some ⟨same, rfl⟩ := by
  cases same
  rfl

private noncomputable def readSelected {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    (base part : Source .check n scope.dimensionCount) {selected : ExpectedType c}
    (shape : ExpectedType.GlueHead selected) (site : IntroductionSite typeRead.expected selected)
    (chosen : chooseGlue typeRead.expected = some ⟨_, site, shape⟩) : Option (Packet host recognizer decls type base part) :=
  match shape, site, chosen with
  | .formed formed, site, chosen =>
    if hidden : typeRead.expected.form.rootIsPull = true then do
      let actual ← rebuiltChoice site
      let whole ← (run host recognizer scope decls base (.check ⟨⟨_, formed.base⟩, none⟩)).attach
      let localPart ← (run host recognizer (scope.face formed.input.face) (decls.faceExtension formed.input.face)
        part (.check ⟨⟨_, formed.part⟩, none⟩)).attach
      match (host.lexical.glueBoundary formed.input).attach with
      | none => none
      | some boundary =>
        if fits : boundary.val.test whole.val.member localPart.val.member = true then
          have canonical : chooseGlue typeRead.expected = some ⟨_, rebuiltSite actual.goal, .formed formed⟩ :=
            chosen.trans (congrArg (fun entry => some (Lexical.Introduction.mk _ entry (ExpectedType.GlueHead.formed formed))) actual.checked)
          some (assemble typeAt formed actual.goal hidden canonical whole.val localPart.val
            ((run_iff host recognizer _ _ _).mp whole.property) ((run_iff host recognizer _ _ _).mp localPart.property)
            boundary.property ((boundary.val.exact _ _).mp fits))
        else none
    else none

/-- Reuse actual source formation checking and the original Glue
selection, then retain the checked whole base, the face-local part,
and the original rebuilt compiler packet. -/
noncomputable def read (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (type : Source (.russell .formation) n scope.dimensionCount) (base part : Source .check n scope.dimensionCount) :
    Option (Packet host recognizer decls type base part) := do
  let found ← (run host recognizer scope decls type (.russell .formation)).attach
  let selected ← (chooseGlue found.val.expected).attach
  readSelected ((run_iff host recognizer _ _ _).mp found.property) base part
    selected.val.head selected.val.site selected.property

theorem read_complete {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    (formed : DependentGlue.Formation c)
    (same : (⟨formed.type, formed.tree⟩ : ExpectedType c) = rebuiltGoal typeRead.expected)
    (hidden : typeRead.expected.form.rootIsPull = true)
    (chosen : chooseGlue typeRead.expected = some ⟨_, rebuiltSite same, .formed formed⟩)
    (whole : SurfaceAt scope formed.base) (localPart : SurfaceAt (scope.face formed.input.face) formed.part)
    (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, formed.base⟩, none⟩) whole)
    (partAt : Derives host recognizer (_decls := decls.faceExtension formed.input.face)
      part (.check ⟨⟨_, formed.part⟩, none⟩) localPart)
    {test : DependentGlue.BoundaryCheck formed.input} (boundary : host.lexical.glueBoundary formed.input = some test)
    (fits : DependentGlue.Compatible formed.input whole.member localPart.member) :
    ∃ packet, read host recognizer decls type base part = some packet := by
  unfold read
  rw [Option.attach_eq_some _ ⟨typeRead, (run_iff _ _ _ _ _).mpr typeAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨⟨_, rebuiltSite same, .formed formed⟩, chosen⟩]
  simp only [Option.bind_some, readSelected, dite_eq_left hidden, rebuiltChoice_exact]
  rw [Option.attach_eq_some _ ⟨whole, (run_iff _ _ _ _ _).mpr baseAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨localPart, (run_iff _ _ _ _ _).mpr partAt⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨test, boundary⟩]
  simp only [dite_eq_left ((test.exact _ _).mpr fits)]
  exact ⟨_, rfl⟩

theorem Packet.compiles (packet : Packet host recognizer decls type base part) :
    NativeTerms.compile host recognizer (.raw (.unglue (.ascribe type (.glue base part))) : Written scope decls .synth) =
      some packet.head.native := by
  simpa only [packet.originalReading, Head.native] using packet.original.compiled

end Checker

section Parser

/-- An indexed parse of the actual original `Written` judgement.
Its cut nodes are the source's precise checked substitutions. -/
inductive Parsed (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1
  | raw {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Source (.russell .formation) n scope.dimensionCount} {base part : Source .check n scope.dimensionCount}
      (packet : Packet host recognizer decls type base part) :
      Parsed host recognizer (Written.raw (.unglue (.ascribe type (.glue base part))) : Written scope decls .synth)
  | cut (ctx : SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
      {body : Written ctx.source ctx.sourceDecls goal} (inner : Parsed host recognizer body) :
      Parsed host recognizer (.cut ctx body)

private noncomputable def parseRaw (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} :
    {mode : Judgement} → (goal : Goal c mode) → (term : Source mode n scope.dimensionCount) →
      Option (Parsed host recognizer (Written.raw term : Written scope decls goal))
  | _, .synth, .unglue (.ascribe type (.glue base part)) => (read host recognizer decls type base part).map Parsed.raw
  | _, _, _ => none

noncomputable def parse (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) →
      Option (Parsed host recognizer written)
  | _, _, _, _, _, goal, .raw term => parseRaw host recognizer goal term
  | _, _, _, _, _, _, .original _ => none
  | _, _, _, _, _, _, @Written.cut _ ctx _ body => (parse host recognizer body).map (Parsed.cut ctx)
termination_by structural _ _ _ _ _ _ written => written

def Parsed.spine : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → {written : Written scope decls goal} → Parsed host recognizer written → Spine scope
  | _, _, _, _, _, _, _, .raw packet => .raw packet.head
  | _, _, _, _, _, _, _, .cut checked inner => .cut checked (spine inner)

theorem Parsed.accepted {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
    (parsed : Parsed host recognizer written) : ∃ output, Written.Checks host recognizer written output := by
  induction parsed with
  | raw packet => exact ⟨_, .raw packet.original.accepts⟩
  | cut checked inner ih =>
    obtain ⟨entry, accepted⟩ := ih
    exact ⟨_, .cut accepted⟩

theorem Parsed.compiles {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
    (parsed : Parsed host recognizer written) : NativeTerms.compile host recognizer written = some parsed.spine.proofs.initial := by
  induction parsed with
  | raw packet => exact packet.compiles
  | cut ctx inner ih => exact congrArg (Option.map (fun proof => proof.underSubstitution ctx.target ctx.geometry.code)) ih

theorem parse_of_chain {ctx : SubstitutionContext} (chain : NestedKanFull.Chain ctx)
    {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount} {base part : Source .check ctx.n ctx.source.dimensionCount}
    {packet : Packet host recognizer ctx.sourceDecls type base part}
    (checked : read host recognizer ctx.sourceDecls type base part = some packet) :
    (parse host recognizer (MixedGlueBeta.written chain type base part)).isSome = true := by
  induction chain with
  | single ctx =>
    simp only [MixedGlueBeta.written, NestedKanFull.Chain.applyWritten, parse, parseRaw, checked, Option.map_some]
    rfl
  | @append priorCtx prior new k target targetDecls nextWritten geometry ih =>
    obtain ⟨found, parses⟩ := Option.isSome_iff_exists.mp (ih checked)
    let next := priorCtx.next target targetDecls geometry
    exact Option.isSome_iff_exists.mpr
      ⟨Parsed.cut next found, congrArg (Option.map (Parsed.cut next)) parses⟩

end Parser

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RebuiltGlueBeta
