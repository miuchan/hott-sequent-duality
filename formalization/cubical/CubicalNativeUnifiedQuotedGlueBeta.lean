import CubicalNativeUnifiedQuotedPathEndpoint
import CubicalNativeUnifiedRebuiltGlueBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.QuotedGlueBeta

open ExpectedType (introduceGlue)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate certify)
open Lexical (IntroductionSite SubstitutionContext TypeReading chooseGlue)
open NativeCutProof (Compatible ofReading)
open NestedKanFull (Chain)
open PathGlueRetag (CancelRoundtrip codeIso inverse rebuiltGoal rebuiltSite rebuildIso roundtripPacked)
open QuotedPathEndpoint (checkInverse checkInverse_complete)
open RebuiltGlueBeta (traceRoots trace_rank pushed)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 950000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer}

private def restoreCode {original middle : ExpectedType c} (iso : FibrantIso original.type middle.type)
    (entry : SurfaceAt scope original.form) : SurfaceAt scope original.form :=
  ⟨_, .convert original.form (inverse iso) (.convert middle.form iso entry.term), rfl⟩

private def reexpose {goal selected : ExpectedType c} (same : selected = rebuiltGoal goal)
    (entry : SurfaceAt scope goal.form) : SurfaceAt scope selected.form :=
  ⟨_, .convert selected.form (inverse (rebuildIso same)) entry.term, rfl⟩

private theorem expose_exact {goal selected : ExpectedType c} (same : selected = rebuiltGoal goal)
    (entry : SurfaceAt scope goal.form) :
    (SurfaceReading.ofDecorated entry.term).expose = .ofDecorated (reexpose same entry).term := by
  subst selected
  exact congrArg (fun form : Derivation c goal.type =>
    let rebuilt := form.rebuild (Map.identityMap c)
    SurfaceReading.ofDecorated (.convert rebuilt.tree (inverse rebuilt.comparison.identityIso) entry.term)) entry.formation

private theorem restoredPair {goal selected : ExpectedType c} (same : selected = rebuiltGoal goal)
    (entry : SurfaceAt scope selected.form) :
    (⟨_, (reexpose same ((rebuiltSite same).finish entry)).term⟩ : (member : Section selected.type) × ParameterDecorated scope member) =
      ⟨_, PathGlueRetag.reexposedTerm same entry⟩ := by
  subst selected
  rfl

private theorem allowCuts_form {A : Small c} {value : Section A} (proof : NativeJudgement false scope value) :
    proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

private theorem codeCancellation {original middle : ExpectedType c} (iso : FibrantIso original.type middle.type)
    (entry : SurfaceAt scope original.form) : Compatible roundtripPacked.align
      (pack (restoreCode (middle := middle) iso entry).term.read.allowCuts) (pack entry.term.read.allowCuts) := by
  have restores := ((allowCuts_form entry.term.read).trans entry.formation).symm
  let move := CancelRoundtrip.cancel iso middle.form original.form entry.term.read.allowCuts restores
  exact roundtripPacked.compatible move move.reads

private theorem inConvert {A B : Small c} {a b : Section A}
    (form : Derivation c B) (iso : FibrantIso A B)
    {before : NativeJudgement true scope a} {after : NativeJudgement true scope b}
    (move : Compatible roundtripPacked.align (pack before) (pack after)) :
    Compatible roundtripPacked.align (pack (.convert form iso before)) (pack (.convert form iso after)) := by
  cases move with
  | atProof step => exact .atProof (.convert form iso step)

private theorem inUnglue (formed : DependentGlue.Formation c) {a b : Section formed.type}
    {before : NativeJudgement true scope a} {after : NativeJudgement true scope b}
    (move : Compatible roundtripPacked.align (pack before) (pack after)) :
    Compatible roundtripPacked.align (pack (.unglue formed before)) (pack (.unglue formed after)) := by
  cases move with
  | atProof step => exact .atProof (.unglue formed step)

/-- The checked Glue constructor may be direct, or may already have
been rebuilt before the actual code ascription inserts its pair. -/
inductive Head (scope : Telescope c n) where
  | direct (body : MixedGlueBeta.Head scope) (middle : ExpectedType c) (iso : FibrantIso body.formed.type middle.type)
  | rebuilt (body : RebuiltGlueBeta.Head scope) (middle : ExpectedType c) (iso : FibrantIso body.prior.type middle.type)

namespace Head

def checkedGlue : Head scope → MixedGlueBeta.Head scope
  | .direct body _ _ => body
  | .rebuilt body _ _ => body.direct

def reading : Head scope → SurfaceReading scope
  | .direct body middle iso =>
    let original := introduceGlue body.formed body.whole body.part body.fits
    .ofDecorated (.unglue body.formed (restoreCode (original := ⟨body.formed.type, body.formed.tree⟩) (middle := middle) iso original).term)
  | .rebuilt body middle iso =>
    let original := (rebuiltSite body.rebuilt).finish body.introduction
    .ofDecorated (.unglue body.direct.formed (reexpose body.rebuilt (restoreCode (middle := middle) iso original)).term)

def native (head : Head scope) : NativeCutProof scope := ofReading head.reading

def stripped : Head scope → NativeCutProof scope
  | .direct body _ _ => body.native
  | .rebuilt body _ _ => body.native

theorem stripCode (head : Head scope) : Compatible roundtripPacked.align head.native head.stripped := by
  cases head with
  | direct body middle iso =>
    exact inUnglue body.formed (codeCancellation (original := ⟨body.formed.type, body.formed.tree⟩) (middle := middle) iso
      (introduceGlue body.formed body.whole body.part body.fits))
  | rebuilt body middle iso =>
    have out := inUnglue body.direct.formed
      (inConvert body.direct.formed.tree (inverse (rebuildIso body.rebuilt))
        (codeCancellation (middle := middle) iso ((rebuiltSite body.rebuilt).finish body.introduction)))
    have equal := congrArg (fun (entry : (member : Section body.direct.formed.type) × ParameterDecorated scope member) =>
      ofReading (.ofDecorated (.unglue body.direct.formed entry.2))) (restoredPair body.rebuilt body.introduction)
    exact Eq.mp (congrArg (Compatible roundtripPacked.align (Head.native (.rebuilt body middle iso))) equal) out

theorem stripRebuild (head : Head scope) : ReductionPath (Compatible traceRoots) head.stripped head.checkedGlue.native := by
  cases head with
  | direct => exact .refl _
  | rebuilt body _ _ => exact .single (body.cancels.weakenRoots (larger := traceRoots) Or.inl)

theorem forward (head : Head scope) : ReductionPath (Compatible traceRoots) head.native head.checkedGlue.baseProof :=
  .more (head.stripCode.weakenRoots (larger := traceRoots) Or.inl)
    (head.stripRebuild.trans (.single ((NativeCutProof.gluePackedRoots.compatible head.checkedGlue.beta
      head.checkedGlue.beta.preserves_inferredMember).weakenRoots (larger := traceRoots) Or.inr)))

private theorem cancellation_invariants {first next : NativeCutProof scope} (move : CancelRoundtrip first next) :
    first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts := by
  cases move
  exact ⟨rfl, rfl⟩

private theorem cancellation_tree {first next : NativeCutProof scope} (move : Compatible roundtripPacked.align first next) :
    first.proof.tree = next.proof.tree := by
  cases move with
  | atProof step => exact (step.preserves_tree_and_cuts (fun root => cancellation_invariants root)).1

theorem tree_eq (head : Head scope) : head.native.proof.tree = head.checkedGlue.native.proof.tree := by
  cases head with
  | direct => rfl
  | rebuilt body middle iso => exact (cancellation_tree ((Head.rebuilt body middle iso).stripCode)).trans body.tree_eq

end Head

section Checker

variable {outer : Source (.russell .formation) n scope.dimensionCount} {sourceCode : Source (.russell .code) n scope.dimensionCount}
  {base part : Source .check n scope.dimensionCount}

abbrev rawSource (outer : Source (.russell .formation) n dimensions) (sourceCode : Source (.russell .code) n dimensions)
    (base part : Source .check n dimensions) : Source .synth n dimensions :=
  .unglue (.ascribe outer (.convert (.ascribeCode sourceCode (.glue base part))))

structure Packet (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (outer : Source (.russell .formation) n scope.dimensionCount) (sourceCode : Source (.russell .code) n scope.dimensionCount)
    (base part : Source .check n scope.dimensionCount) where
  head : Head scope
  accepts : Derives host recognizer (_decls := decls) (rawSource outer sourceCode base part) .synth head.reading

private structure ExpectedMatch (first next : ExpectedType c) : Type 1 where
  agrees : first = next

private def compareExpected {names : Names} (resolve : Resolver names) (first next : ExpectedType c) :
    Option (ExpectedMatch first next) := do
  let left ← certify resolve first.form
  let right ← certify resolve next.form
  match left.decideExpected right with
  | .isTrue agrees => some ⟨agrees⟩
  | .isFalse _ => none

private theorem compareExpected_complete {names : Names} (resolve : Resolver names) {first next : ExpectedType c}
    (same : first = next) (known : (certify resolve next.form).isSome = true) :
    (compareExpected resolve first next).isSome = true := by
  subst first
  obtain ⟨certificate, reads⟩ := Option.isSome_iff_exists.mp known
  unfold compareExpected
  simp only [reads, Option.bind_eq_bind, Option.bind_some]
  cases certificate.decideExpected certificate with
  | isTrue _ => rfl
  | isFalse denied => exact (denied rfl).elim

private inductive SiteChoice {original selected : ExpectedType c} (site : IntroductionSite original selected) : Type 1 where
  | direct (same : original = selected) (checked : HEq site (IntroductionSite.direct : IntroductionSite original original))
  | rebuilt (same : selected = rebuiltGoal original) (checked : site = rebuiltSite same)

private def siteChoice {original selected : ExpectedType c} (site : IntroductionSite original selected) : SiteChoice site :=
  match site with
  | .direct => .direct rfl HEq.rfl
  | .rebuilt => .rebuilt rfl rfl

private theorem no_visible {goal selected : ExpectedType c} (shape : ExpectedType.GlueHead selected)
    (same : selected = rebuiltGoal goal) (chosen : chooseGlue goal = some ⟨_, rebuiltSite same, shape⟩) :
    goal.visibleGlue = none := by
  cases visible : goal.visibleGlue with
  | none => rfl
  | some direct =>
    have sameIntro : (⟨_, IntroductionSite.direct, direct⟩ : Lexical.Introduction ExpectedType.GlueHead goal) =
        ⟨_, rebuiltSite same, shape⟩ := Option.some.inj (by simpa only [chooseGlue, visible] using chosen)
    have impossible := congrArg (fun (entry : Lexical.Introduction ExpectedType.GlueHead goal) =>
      PathGlueExposure.directSite entry.site) sameIntro
    cases same
    contradiction

private theorem skipsDirect {expected : ExpectedType c} (entry : SurfaceAt scope expected.form)
    (hidden : expected.visibleGlue = none) :
    SurfaceReading.unglueAtHead entry.term.read.formation entry.term = none := by
  have disappears {type : Small c} (form : Derivation c type) {member : Section type} (term : ParameterDecorated scope member)
      (noneBefore : ExpectedType.visibleGlue ⟨type, form⟩ = none) : SurfaceReading.unglueAtHead form term = none := by
    cases form <;> first | rfl | contradiction
  exact disappears _ _ (Eq.mp (congrArg (fun form => ExpectedType.visibleGlue ⟨expected.type, form⟩ = none) entry.formation.symm) hidden)

private def assemble {outerRead : TypeReading c} {code : Reading c}
    (outerAt : Derives host recognizer (_decls := decls) outer (.russell .formation) outerRead)
    (codeAt : Derives host recognizer (_decls := decls) sourceCode (.russell .code) code)
    (same : outerRead.expected = code.formed.expected)
    (formed : DependentGlue.Formation c) (site : IntroductionSite code.formed.expected ⟨formed.type, formed.tree⟩)
    (chosen : chooseGlue code.formed.expected = some ⟨_, site, .formed formed⟩)
    (whole : SurfaceAt scope formed.base) (localPart : SurfaceAt (scope.face formed.input.face) formed.part)
    (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, formed.base⟩, none⟩) whole)
    (partAt : Derives host recognizer (_decls := decls.faceExtension formed.input.face)
      part (.check ⟨⟨_, formed.part⟩, none⟩) localPart)
    {test : DependentGlue.BoundaryCheck formed.input} (boundary : host.lexical.glueBoundary formed.input = some test)
    (fits : DependentGlue.Compatible formed.input whole.member localPart.member)
    (offer : host.lexical.conversions.query code.asType.form code.formed.expected.form = some (inverse (codeIso code))) :
    Packet host recognizer decls outer sourceCode base part := by
  let original := introduceGlue formed whole localPart fits
  let raw := site.finish original
  let restored := PathGlueRetag.restoreCode code raw
  have accepted := Derives.glue chosen baseAt partAt boundary fits
  have decoded := Derives.ascribeCode codeAt accepted
  have converted := PathGlueRetag.coerceCode_inverse host.lexical.conversions code raw offer
  obtain ⟨requested, metadata⟩ := outerRead
  change requested = _ at same
  subst requested
  have operand := Derives.ascribe outerAt (Derives.convert decoded converted)
  cases siteChoice site with
  | direct equality actual =>
    obtain ⟨value, ⟨expected, annotation⟩, decodes⟩ := code
    change expected = _ at equality
    subst expected
    have exactSite := eq_of_heq actual
    subst site
    let code : Reading c := ⟨value, ⟨⟨formed.type, formed.tree⟩, annotation⟩, decodes⟩
    let head : Head scope := .direct ⟨formed, whole, localPart, fits⟩ code.asType (codeIso code)
    exact ⟨head, .unglue operand (SurfaceReading.unglue_visible formed restored.term rfl)⟩
  | rebuilt equality actual =>
    subst site
    let head : Head scope := .rebuilt ⟨⟨formed, whole, localPart, fits⟩, code.formed.expected, equality⟩ code.asType (codeIso code)
    have skip : SurfaceReading.unglueAtHead (SurfaceReading.ofDecorated restored.term).formation
        (SurfaceReading.ofDecorated restored.term).term = none := skipsDirect restored (no_visible (.formed formed) equality chosen)
    have selected : (SurfaceReading.ofDecorated restored.term).unglue = some head.reading := by
      unfold SurfaceReading.unglue
      rw [skip, expose_exact equality restored]
      rfl
    exact ⟨head, .unglue operand selected⟩

private noncomputable def readSelected {names : Names} (resolve : Resolver names) {outerRead : TypeReading c} {code : Reading c}
    (outerAt : Derives host recognizer (_decls := decls) outer (.russell .formation) outerRead)
    (codeAt : Derives host recognizer (_decls := decls) sourceCode (.russell .code) code)
    (same : outerRead.expected = code.formed.expected) (base part : Source .check n scope.dimensionCount)
    {selected : ExpectedType c} (shape : ExpectedType.GlueHead selected) (site : IntroductionSite code.formed.expected selected)
    (chosen : chooseGlue code.formed.expected = some ⟨_, site, shape⟩) : Option (Packet host recognizer decls outer sourceCode base part) :=
  match shape, site, chosen with
  | .formed formed, site, chosen => do
    let whole ← (run host recognizer scope decls base (.check ⟨⟨_, formed.base⟩, none⟩)).attach
    let localPart ← (run host recognizer (scope.face formed.input.face) (decls.faceExtension formed.input.face)
      part (.check ⟨⟨_, formed.part⟩, none⟩)).attach
    match (host.lexical.glueBoundary formed.input).attach, checkInverse resolve host.lexical.conversions code with
    | some boundary, some offered =>
      if fits : boundary.val.test whole.val.member localPart.val.member = true then
        some (assemble outerAt codeAt same formed site chosen whole.val localPart.val
          ((run_iff host recognizer _ _ _).mp whole.property) ((run_iff host recognizer _ _ _).mp localPart.property)
          boundary.property ((boundary.val.exact _ _).mp fits) offered.down)
      else none
    | _, _ => none

/-- The actual outer formation and actual code are checked separately.
Compare their complete formations and the offered inverse, then
check both Glue operands in the contexts selected by the chooser. -/
noncomputable def read {names : Names} (resolve : Resolver names) (host : Host) (recognizer : Recognizer)
    (decls : VariableDeclarations scope) (outer : Source (.russell .formation) n scope.dimensionCount)
    (sourceCode : Source (.russell .code) n scope.dimensionCount) (base part : Source .check n scope.dimensionCount) :
    Option (Packet host recognizer decls outer sourceCode base part) := do
  let outerRead ← (run host recognizer scope decls outer (.russell .formation)).attach
  let code ← (run host recognizer scope decls sourceCode (.russell .code)).attach
  let same ← compareExpected resolve outerRead.val.expected code.val.formed.expected
  let selected ← (chooseGlue code.val.formed.expected).attach
  readSelected resolve ((run_iff host recognizer _ _ _).mp outerRead.property)
    ((run_iff host recognizer _ _ _).mp code.property) same.agrees base part selected.val.head selected.val.site selected.property

theorem read_complete {names : Names} (resolve : Resolver names) {outerRead : TypeReading c} {code : Reading c}
    (outerAt : Derives host recognizer (_decls := decls) outer (.russell .formation) outerRead)
    (codeAt : Derives host recognizer (_decls := decls) sourceCode (.russell .code) code)
    (same : outerRead.expected = code.formed.expected) (known : (certify resolve code.formed.expected.form).isSome = true)
    (formed : DependentGlue.Formation c) (site : IntroductionSite code.formed.expected ⟨formed.type, formed.tree⟩)
    (chosen : chooseGlue code.formed.expected = some ⟨_, site, .formed formed⟩)
    (whole : SurfaceAt scope formed.base) (localPart : SurfaceAt (scope.face formed.input.face) formed.part)
    (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, formed.base⟩, none⟩) whole)
    (partAt : Derives host recognizer (_decls := decls.faceExtension formed.input.face)
      part (.check ⟨⟨_, formed.part⟩, none⟩) localPart)
    {test : DependentGlue.BoundaryCheck formed.input} (boundary : host.lexical.glueBoundary formed.input = some test)
    (fits : DependentGlue.Compatible formed.input whole.member localPart.member)
    (offer : host.lexical.conversions.query code.asType.form code.formed.expected.form = some (inverse (codeIso code)))
    (named : (resolve (.pull (inverse (codeIso code)).forward.value)).isSome = true) :
    ∃ packet, read resolve host recognizer decls outer sourceCode base part = some packet := by
  unfold read
  rw [Option.attach_eq_some _ ⟨outerRead, (run_iff _ _ _ _ _).mpr outerAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨code, (run_iff _ _ _ _ _).mpr codeAt⟩]
  simp only [Option.bind_some]
  obtain ⟨aligned, alignment⟩ := Option.isSome_iff_exists.mp (compareExpected_complete resolve same known)
  rw [alignment, Option.bind_some, Option.attach_eq_some _ ⟨⟨_, site, .formed formed⟩, chosen⟩]
  simp only [Option.bind_some, readSelected]
  rw [Option.attach_eq_some _ ⟨whole, (run_iff _ _ _ _ _).mpr baseAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨localPart, (run_iff _ _ _ _ _).mpr partAt⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨test, boundary⟩]
  obtain ⟨inverseOffer, matched⟩ := Option.isSome_iff_exists.mp (checkInverse_complete resolve host.lexical.conversions code offer named)
  rw [matched]
  dsimp only
  rw [dite_eq_left ((test.exact _ _).mpr fits)]
  exact ⟨_, rfl⟩

theorem Packet.compiles_raw (packet : Packet host recognizer decls outer sourceCode base part) :
    NativeTerms.compile host recognizer (.raw (rawSource outer sourceCode base part) : Written scope decls .synth) =
      some packet.head.native := by
  rw [NativeTerms.compile, (run_iff _ _ _ _ _).mpr packet.accepts]
  rfl

end Checker

section Nested

variable {ctx : SubstitutionContext}

def Head.compiled (head : Head ctx.source) (chain : Chain ctx) : NativeCutProof ctx.target := chain.applyNative head.native

def Head.reduct (head : Head ctx.source) (chain : Chain ctx) : NativeCutProof ctx.target := chain.applyNative head.checkedGlue.baseProof

private theorem compatible_along {roots : NativeJudgement.RootRelation} (chain : Chain ctx)
    {first next : NativeCutProof ctx.source} (move : Compatible roots first next) :
    Compatible roots (chain.applyNative first) (chain.applyNative next) := by
  induction chain with
  | single ctx => exact move.underSubstitution ctx.target ctx.geometry.code
  | append prior target targetDecls geometry ih => exact (ih move).underSubstitution target geometry.code

/-- Actual old inverse-pair steps and the old Glue β step through
all literal surrounding mixed cuts. `trace_rank` orients every step. -/
theorem Head.compiled_forward (head : Head ctx.source) (chain : Chain ctx) :
    ReductionPath (Compatible traceRoots) (head.compiled chain) (head.reduct chain) :=
  head.forward.lift chain.applyNative (fun step => .single (compatible_along chain step))

private theorem trace_reads {first next : NativeCutProof scope} (trace : ReductionPath (Compatible traceRoots) first next) :
    first.inferredMember = next.inferredMember := by
  induction trace with
  | refl => rfl
  | more move tail rest => exact (move.preserves_inferredMember RebuiltGlueBeta.trace_sound).trans rest

theorem Head.compiled_reads (head : Head ctx.source) (chain : Chain ctx) :
    (head.compiled chain).inferredMember = (head.reduct chain).inferredMember := trace_reads (head.compiled_forward chain)

theorem Head.decreases (head : Head ctx.source) (chain : Chain ctx) :
    sizeOf (head.reduct chain).proof.tree < sizeOf (head.compiled chain).proof.tree := by
  unfold reduct compiled
  rw [chain.tree, chain.tree, head.tree_eq]
  exact head.checkedGlue.beta.treeSize_lt

private theorem pushed_reads (proof : NativeCutProof scope) : proof.inferredMember = (pushed proof).inferredMember := by
  have reads {first next : NativeCutProof scope} (trace : ReductionPath NativeCutProof.Step first next) :
      first.inferredMember = next.inferredMember := by
    induction trace with
    | refl => rfl
    | more move tail rest => exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl move)).trans rest
  exact reads proof.reaches_normalReading

private theorem pushed_tree (proof : NativeCutProof scope) : (pushed proof).proof.tree = proof.proof.tree := by
  unfold pushed
  rw [NativeCutProof.ofReading_normalReading proof]
  change proof.proof.normalizeCuts.allowCuts.tree = proof.proof.tree
  rw [← proof.proof.normalizeCuts.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate,
    NativeJudgement.normalizeCuts_tree]

inductive Root : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → NativeCutProof scope → NativeCutProof scope → Prop where
  | compiled {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) : Root (head.compiled chain) (head.reduct chain)
  | pushed {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) :
      Root (RebuiltGlueBeta.pushed (head.compiled chain)) (RebuiltGlueBeta.pushed (head.reduct chain))

theorem Root.reads {first next : NativeCutProof scope} (move : Root first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | compiled head chain => exact head.compiled_reads chain
  | pushed head chain => exact (pushed_reads _).symm.trans ((head.compiled_reads chain).trans (pushed_reads _))

def roots : NativeCutProof.PackedRoots := ⟨Root⟩

theorem decreasesTree : roots.align.DecreasesTree := by
  apply roots.align_decreasesTree
  intro context count scope first next step
  change Root first next at step
  cases step with
  | compiled head chain => exact head.decreases chain
  | pushed head chain => rw [pushed_tree, pushed_tree]; exact head.decreases chain

private theorem compiled_head (head : Head ctx.source) (chain : Chain ctx) : MixedGlueBeta.mixedGlueHead (head.compiled chain) = true := by
  unfold MixedGlueBeta.mixedGlueHead Head.compiled
  rw [chain.tree, head.tree_eq]
  rfl

theorem Root.mixedGlueHead {first next : NativeCutProof scope} (move : Root first next) : MixedGlueBeta.mixedGlueHead first = true := by
  cases move with
  | compiled head chain => exact compiled_head head chain
  | pushed head chain => unfold MixedGlueBeta.mixedGlueHead; rw [pushed_tree]; exact compiled_head head chain

theorem Root.replays {first next : NativeCutProof scope} (move : Root first next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital move.reads)

/-- The atomic pushed form expands to the original cancellations,
Glue β and actual native structural preparation. -/
theorem Root.expands {first next : NativeCutProof scope} (move : Root first next) :
    NativeCutProof.SymmetricConversion (NativeCutProof.ContextualComputation traceRoots) first next := by
  have forward {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) :
      NativeCutProof.SymmetricConversion (NativeCutProof.ContextualComputation traceRoots) (head.compiled chain) (head.reduct chain) :=
    (head.compiled_forward chain).lift id (fun step => .single (.inl (.inr step)))
  have structural (proof : NativeCutProof scope) :
      NativeCutProof.SymmetricConversion (NativeCutProof.ContextualComputation traceRoots) proof (RebuiltGlueBeta.pushed proof) :=
    proof.reaches_normalReading.lift id (fun step => .single (.inl (.inl step)))
  cases move with
  | compiled head chain => exact forward head chain
  | pushed head chain =>
    exact (structural (head.compiled chain)).reverse.trans ((forward head chain).trans (structural (head.reduct chain)))

variable {outer : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {sourceCode : Source (.russell .code) ctx.n ctx.source.dimensionCount} {base part : Source .check ctx.n ctx.source.dimensionCount}

abbrev written (chain : Chain ctx) (outer : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (sourceCode : Source (.russell .code) ctx.n ctx.source.dimensionCount) (base part : Source .check ctx.n ctx.source.dimensionCount) :=
  chain.applyWritten (.raw (rawSource outer sourceCode base part))

theorem Packet.compiles (packet : Packet host recognizer ctx.sourceDecls outer sourceCode base part) (chain : Chain ctx) :
    NativeTerms.compile host recognizer (written chain outer sourceCode base part) = some (packet.head.compiled chain) :=
  (chain.compiles host recognizer _).trans (congrArg (Option.map chain.applyNative) packet.compiles_raw)

end Nested

section Source

structure Candidate (host : Host) (recognizer : Recognizer) {mode : Judgement} {goal : Goal c mode}
    (source : Written scope decls goal) where
  initial : NativeCutProof scope
  target : NativeCutProof scope
  compiles : NativeTerms.compile host recognizer source = some initial
  reduction : Root initial target
  legacy : ReductionPath (Compatible traceRoots) initial target

def Candidate.ofPacket {ctx : SubstitutionContext}
    {outer : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {sourceCode : Source (.russell .code) ctx.n ctx.source.dimensionCount}
    {base part : Source .check ctx.n ctx.source.dimensionCount}
    (packet : Packet host recognizer ctx.sourceDecls outer sourceCode base part) (chain : Chain ctx) :
    Candidate host recognizer (written chain outer sourceCode base part) :=
  ⟨packet.head.compiled chain, packet.head.reduct chain, packet.compiles chain, .compiled packet.head chain,
    packet.head.compiled_forward chain⟩

private noncomputable def cutCandidate {names : Names} (resolve : Resolver names) (host : Host) (recognizer : Recognizer)
    {ctx : SubstitutionContext} (chain : Chain ctx) (term : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (Candidate host recognizer (chain.applyWritten (.raw term))) :=
  match term with
  | .unglue (.ascribe outer (.convert (.ascribeCode sourceCode (.glue base part)))) =>
    (read resolve host recognizer ctx.sourceDecls outer sourceCode base part).map (Candidate.ofPacket · chain)
  | _ => none

/-- Recover the actual native Glue computation inside every literal
written mixed cut, with no guard fullness test. -/
noncomputable def readWritten {names : Names} (resolve : Resolver names) (host : Host) (recognizer : Recognizer)
    {mode : Judgement} {goal : Goal c mode} (source : Written scope decls goal) : Option (Candidate host recognizer source) :=
  (WrittenCutSpine.read source).bind fun found =>
    match found with
    | .raw _ => none
    | .cuts chain term => cutCandidate resolve host recognizer chain term

theorem readWritten_complete {names : Names} (resolve : Resolver names) {ctx : SubstitutionContext} (chain : Chain ctx)
    {outer : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {sourceCode : Source (.russell .code) ctx.n ctx.source.dimensionCount}
    {base part : Source .check ctx.n ctx.source.dimensionCount}
    {packet : Packet host recognizer ctx.sourceDecls outer sourceCode base part}
    (checked : read resolve host recognizer ctx.sourceDecls outer sourceCode base part = some packet) :
    readWritten resolve host recognizer (written chain outer sourceCode base part) = some (Candidate.ofPacket packet chain) := by
  unfold readWritten
  rw [WrittenCutSpine.read_chain, Option.bind_some]
  simp only [cutCandidate, checked, Option.map_some]

end Source

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.QuotedGlueBeta
