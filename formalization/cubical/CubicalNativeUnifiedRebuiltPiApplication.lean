import CubicalNativeUnifiedRebuiltSigmaProjection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RebuiltPiApplication

open ExpectedType (lambdaResult)
open FormationCompiler (Derivation)
open Lexical (IntroductionSite SubstitutionContext TypeReading choosePi)
open NativeCutProof (Compatible OrdinaryBeta ofReading ordinaryPackedRoots)
open PathGlueRetag (CancelRoundtrip rebuiltGoal rebuiltSite rebuildIso reexposedTerm roundtripPacked)
open RebuiltSigmaProjection (traceRoots trace_rank pushed)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 850000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer}

/-- The actual rebuilt Π formation, with its independently checked
argument and its body under the rebuilt domain declaration. -/
structure Head (scope : Telescope c n) where
  domain : Small c
  family : Small domain.family.total
  domainForm : Derivation c domain
  familyForm : Derivation domain.family.total family
  prior : ExpectedType c
  rebuilt : (⟨domain.pi family, .pi domainForm familyForm⟩ : ExpectedType c) = rebuiltGoal prior
  inside : SurfaceAt (.term scope domain) familyForm
  argument : SurfaceAt scope domainForm

namespace Head

def introduction (head : Head scope) : SurfaceAt scope (.pi head.domainForm head.familyForm) :=
  lambdaResult head.domainForm head.inside

def product (head : Head scope) : SurfaceReading.ProductHead scope :=
  ⟨head.domain, head.family, head.domainForm, head.familyForm, _, reexposedTerm head.rebuilt head.introduction, rfl⟩

def reading (head : Head scope) : SurfaceReading scope := head.product.applyExact head.argument.term

def native (head : Head scope) : NativeCutProof scope := ofReading head.reading

def exposed (head : Head scope) : NativeCutProof scope :=
  pack (.apply head.familyForm head.introduction.term.read.allowCuts head.argument.term.read.allowCuts)

/-- An actual typed cut into the declaration read by the λ body. The
map is the native section of the actual checked argument. -/
def argumentCode (head : Head scope) : MixedSubstitution.Code c (.term scope head.domain) head.argument.member.member :=
  MixedSubstitution.Code.factor (.term scope head.domain) head.argument.member.member

private theorem allowCuts_formation {type : Small c} {value : Section type} (term : NativeJudgement false scope value) :
    term.allowCuts.formation = term.formation := by
  rw [← term.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

def reduct (head : Head scope) : NativeCutProof scope := NativeCutProof.lambdaCut head.inside.term.read head.argumentCode

theorem reduct_formation (head : Head scope) :
    head.reduct.proof.formation = .pull head.familyForm head.argument.member.member :=
  congrArg (fun form => Derivation.pull form head.argument.member.member)
    ((allowCuts_formation head.inside.term.read).trans head.inside.formation)

private theorem applyFn {domain : Small c} {family : Small domain.family.total}
    (tail : Derivation _ family) {arg : Section domain} (argument : NativeJudgement true scope arg)
    {a b : Section (domain.pi family)} {first : NativeJudgement true scope a} {next : NativeJudgement true scope b}
    (step : Compatible roundtripPacked.align (pack first) (pack next)) :
    Compatible roundtripPacked.align (pack (.apply tail first argument)) (pack (.apply tail next argument)) := by
  cases step with
  | atProof move => exact .atProof (.applyFn tail argument move)

/-- Cancel the inverse pair in the function position, retaining the
same checked argument and the same dependent result fibre. -/
theorem cancels (head : Head scope) : Compatible roundtripPacked.align head.native head.exposed := by
  let body := head.introduction.term.read.allowCuts
  have restores : Derivation.pi head.domainForm head.familyForm = body.formation :=
    ((allowCuts_formation head.introduction.term.read).trans head.introduction.formation).symm
  let cancellation := CancelRoundtrip.cancel (rebuildIso head.rebuilt) head.prior.form (.pi head.domainForm head.familyForm) body restores
  exact applyFn head.familyForm head.argument.term.read.allowCuts (roundtripPacked.compatible cancellation cancellation.reads)

theorem beta (head : Head scope) : OrdinaryBeta head.exposed head.reduct := by
  have same := congrArg (fun selected : Derivation _ head.family =>
    pack (.apply selected head.introduction.term.read.allowCuts head.argument.term.read.allowCuts)) head.inside.formation
  exact Eq.mp (congrArg (fun before => OrdinaryBeta before head.reduct) same)
    (OrdinaryBeta.lambda head.domainForm head.inside.term.read head.argument.term.read head.argumentCode)

private theorem productAt_hidden {type : Small c} (form : Derivation c type) {member : Section type}
    (term : ParameterDecorated scope member) (formation : term.read.formation = form)
    (hidden : form.rootIsPull = true) : SurfaceReading.productAt form term formation = none := by
  cases form <;> first | rfl | contradiction

theorem selects (head : Head scope) (hidden : head.prior.form.rootIsPull = true) :
    (SurfaceReading.ofDecorated ((rebuiltSite head.rebuilt).finish head.introduction).term).productHead = some head.product := by
  let original := (rebuiltSite head.rebuilt).finish head.introduction
  have hiddenRead : original.term.read.formation.rootIsPull = true := by
    rw [original.formation]
    exact hidden
  have skip : (SurfaceReading.ofDecorated original.term).visibleProduct = none := productAt_hidden _ _ rfl hiddenRead
  unfold SurfaceReading.productHead
  rw [skip, PathGlueRetag.expose_restored]
  rfl

end Head

section Checker

variable {type : Source (.russell .formation) n scope.dimensionCount}
  {body : Source .check (n + 1) scope.dimensionCount} {arg : Source .check n scope.dimensionCount}

abbrev rawSource (type : Source (.russell .formation) n dimensions)
    (body : Source .check (n + 1) dimensions) (arg : Source .check n dimensions) : Source .synth n dimensions :=
  .apply (.ascribe type (.lambda body)) arg

structure Packet (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (type : Source (.russell .formation) n scope.dimensionCount)
    (body : Source .check (n + 1) scope.dimensionCount) (arg : Source .check n scope.dimensionCount) where
  head : Head scope
  accepts : Derives host recognizer (_decls := decls) (rawSource type body arg) .synth head.reading

private def assemble {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    {domain : Small c} {family : Small domain.family.total} (domainForm : Derivation c domain) (familyForm : Derivation _ family)
    (same : (⟨domain.pi family, .pi domainForm familyForm⟩ : ExpectedType c) = rebuiltGoal typeRead.expected)
    (hidden : typeRead.expected.form.rootIsPull = true)
    (chosen : choosePi typeRead.expected = some ⟨_, rebuiltSite same, .formed domainForm familyForm⟩)
    (inside : SurfaceAt (.term scope domain) familyForm) (argument : SurfaceAt scope domainForm)
    (bodyAt : Derives host recognizer (_decls := decls.termExtension domainForm) body (.check ⟨⟨_, familyForm⟩, none⟩) inside)
    (argAt : Derives host recognizer (_decls := decls) arg (.check ⟨⟨_, domainForm⟩, none⟩) argument) :
    Packet host recognizer decls type body arg := by
  let head : Head scope := ⟨domain, family, domainForm, familyForm, typeRead.expected, same, inside, argument⟩
  exact ⟨head, .apply (.ascribe typeAt (.lambda chosen bodyAt)) (head.selects hidden) argAt⟩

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
    (body : Source .check (n + 1) scope.dimensionCount) (arg : Source .check n scope.dimensionCount)
    {selected : ExpectedType c} (shape : Lexical.PiHead selected) (site : IntroductionSite typeRead.expected selected)
    (chosen : choosePi typeRead.expected = some ⟨_, site, shape⟩) : Option (Packet host recognizer decls type body arg) :=
  match selected, shape, site, chosen with
  | ⟨_, _⟩, .formed domainForm familyForm, site, chosen =>
    if hidden : typeRead.expected.form.rootIsPull = true then do
      let actual ← rebuiltChoice site
      let inside ← (run host recognizer (.term scope _) (decls.termExtension domainForm) body
        (.check ⟨⟨_, familyForm⟩, none⟩)).attach
      let argument ← (run host recognizer scope decls arg (.check ⟨⟨_, domainForm⟩, none⟩)).attach
      have canonical : choosePi typeRead.expected = some ⟨_, rebuiltSite actual.goal, .formed domainForm familyForm⟩ :=
        chosen.trans (congrArg (fun (entry : IntroductionSite typeRead.expected ⟨_, .pi domainForm familyForm⟩) =>
          some (⟨_, entry, .formed domainForm familyForm⟩ : Lexical.Introduction Lexical.PiHead typeRead.expected)) actual.checked)
      some (assemble typeAt domainForm familyForm actual.goal hidden canonical inside.val argument.val
        ((run_iff host recognizer _ _ _).mp inside.property) ((run_iff host recognizer _ _ _).mp argument.property))
    else none

/-- Run the actual checker on the pulled Π ascription and retain
the rebuilt chooser's literal body and argument derivations. -/
noncomputable def read (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (type : Source (.russell .formation) n scope.dimensionCount)
    (body : Source .check (n + 1) scope.dimensionCount) (arg : Source .check n scope.dimensionCount) :
    Option (Packet host recognizer decls type body arg) := do
  let found ← (run host recognizer scope decls type (.russell .formation)).attach
  let selected ← (choosePi found.val.expected).attach
  readSelected ((run_iff host recognizer _ _ _).mp found.property) body arg
    selected.val.head selected.val.site selected.property

theorem read_complete {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    {domain : Small c} {family : Small domain.family.total} (domainForm : Derivation c domain) (familyForm : Derivation _ family)
    (same : (⟨domain.pi family, .pi domainForm familyForm⟩ : ExpectedType c) = rebuiltGoal typeRead.expected)
    (hidden : typeRead.expected.form.rootIsPull = true)
    (chosen : choosePi typeRead.expected = some ⟨_, rebuiltSite same, .formed domainForm familyForm⟩)
    (inside : SurfaceAt (.term scope domain) familyForm) (argument : SurfaceAt scope domainForm)
    (bodyAt : Derives host recognizer (_decls := decls.termExtension domainForm) body (.check ⟨⟨_, familyForm⟩, none⟩) inside)
    (argAt : Derives host recognizer (_decls := decls) arg (.check ⟨⟨_, domainForm⟩, none⟩) argument) :
    ∃ packet, read host recognizer decls type body arg = some packet := by
  unfold read
  rw [Option.attach_eq_some _ ⟨typeRead, (run_iff _ _ _ _ _).mpr typeAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨⟨_, rebuiltSite same, .formed domainForm familyForm⟩, chosen⟩]
  simp only [Option.bind_some, readSelected, dite_eq_left hidden, rebuiltChoice_exact]
  rw [Option.attach_eq_some _ ⟨inside, (run_iff _ _ _ _ _).mpr bodyAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨argument, (run_iff _ _ _ _ _).mpr argAt⟩]
  exact ⟨_, rfl⟩

theorem Packet.compiles (packet : Packet host recognizer decls type body arg) :
    NativeTerms.compile host recognizer (.raw (rawSource type body arg) : Written scope decls .synth) = some packet.head.native := by
  rw [NativeTerms.compile, (run_iff _ _ _ _ _).mpr packet.accepts]
  rfl

end Checker

section Replay

def applicationHead (proof : NativeCutProof scope) : Bool :=
  match proof.proof.tree with
  | .node .apply [.node .lambda _, _] => true
  | _ => false

structure Replay (scope : Telescope c n) where
  initial : NativeCutProof scope
  exposed : NativeCutProof scope
  reduct : NativeCutProof scope
  cancels : Compatible roundtripPacked.align initial exposed
  beta : Compatible ordinaryPackedRoots.align exposed reduct
  selected : applicationHead initial = true

def Head.replay (head : Head scope) : Replay scope :=
  ⟨head.native, head.exposed, head.reduct, head.cancels,
    ordinaryPackedRoots.compatible head.beta head.beta.preserves_inferredMember, rfl⟩

def Replay.underCut (ctx : SubstitutionContext) (prior : Replay ctx.source) : Replay ctx.target :=
  ⟨prior.initial.underSubstitution ctx.target ctx.geometry.code,
    prior.exposed.underSubstitution ctx.target ctx.geometry.code,
    prior.reduct.underSubstitution ctx.target ctx.geometry.code,
    prior.cancels.underSubstitution ctx.target ctx.geometry.code,
    prior.beta.underSubstitution ctx.target ctx.geometry.code, prior.selected⟩

/-- These are the two actual original contextual steps. The shared
`trace_rank` theorem orients both steps by the native rank. -/
theorem Replay.forward (replay : Replay scope) : ReductionPath (Compatible traceRoots) replay.initial replay.reduct :=
  .more (replay.cancels.weakenRoots (larger := traceRoots) Or.inl) (.single (replay.beta.weakenRoots (larger := traceRoots) Or.inr))

theorem Replay.reads (replay : Replay scope) : replay.initial.inferredMember = replay.reduct.inferredMember :=
  (replay.cancels.preserves_inferredMember (roundtripPacked.align_preservesFormation CancelRoundtrip.reads)).trans
    (replay.beta.preserves_inferredMember (ordinaryPackedRoots.align_preservesFormation OrdinaryBeta.preserves_inferredMember))

private theorem oldCancellationTree {first next : NativeCutProof scope} (step : CancelRoundtrip first next) :
    first.proof.tree = next.proof.tree ∧ first.proof.explicitCuts = next.proof.explicitCuts := by
  cases step
  exact ⟨rfl, rfl⟩

theorem Replay.decreases (replay : Replay scope) : sizeOf replay.reduct.proof.tree < sizeOf replay.initial.proof.tree := by
  have same : replay.initial.proof.tree = replay.exposed.proof.tree := by
    rcases replay with ⟨first, exposed, reduct, cancel, beta, selected⟩
    cases cancel with
    | atProof move => exact (move.preserves_tree_and_cuts (fun root => oldCancellationTree root)).1
  exact same.symm ▸ replay.beta.decreases_tree (ordinaryPackedRoots.align_decreasesTree OrdinaryBeta.treeSize_lt)

private theorem pushed_reads (proof : NativeCutProof scope) : proof.inferredMember = (pushed proof).inferredMember := by
  have sound {first next : NativeCutProof scope} (trace : ReductionPath NativeCutProof.Step first next) :
      first.inferredMember = next.inferredMember := by
    induction trace with
    | refl => rfl
    | more step tail previous => exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl step)).trans previous
  exact sound proof.reaches_normalReading

private theorem pushed_tree (proof : NativeCutProof scope) : (pushed proof).proof.tree = proof.proof.tree := by
  unfold pushed
  rw [NativeCutProof.ofReading_normalReading proof]
  change proof.proof.normalizeCuts.allowCuts.tree = proof.proof.tree
  rw [← proof.proof.normalizeCuts.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate,
    NativeJudgement.normalizeCuts_tree]

/-- A compiled or structurally pushed application takes the same
checked body and argument to the same literal result formation. -/
inductive Root : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    NativeCutProof scope → NativeCutProof scope → Prop where
  | compiled {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} (replay : Replay scope) : Root replay.initial replay.reduct
  | pushed {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} (replay : Replay scope) :
      Root (RebuiltSigmaProjection.pushed replay.initial) (RebuiltSigmaProjection.pushed replay.reduct)

def roots : NativeCutProof.PackedRoots := ⟨Root⟩

theorem Root.reads {first next : NativeCutProof scope} (step : Root first next) : first.inferredMember = next.inferredMember := by
  cases step with
  | compiled replay => exact replay.reads
  | pushed replay => exact (pushed_reads _).symm.trans (replay.reads.trans (pushed_reads _))

theorem decreasesTree : roots.align.DecreasesTree := by
  apply roots.align_decreasesTree
  intro context count scope first next step
  change Root first next at step
  cases step with
  | compiled replay => exact replay.decreases
  | pushed replay => rw [pushed_tree, pushed_tree]; exact replay.decreases

theorem Root.applicationHead {first next : NativeCutProof scope} (step : Root first next) :
    RebuiltPiApplication.applicationHead first = true := by
  cases step with
  | compiled replay => exact replay.selected
  | pushed replay =>
    unfold RebuiltPiApplication.applicationHead
    rw [pushed_tree]
    exact replay.selected

theorem Root.replays {first next : NativeCutProof scope} (step : Root first next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital step.reads)

theorem Root.expands {first next : NativeCutProof scope} (step : Root first next) :
    NativeCutProof.SymmetricConversion (NativeCutProof.ContextualComputation traceRoots) first next := by
  have forward (replay : Replay scope) :
      NativeCutProof.SymmetricConversion (NativeCutProof.ContextualComputation traceRoots) replay.initial replay.reduct :=
    replay.forward.lift id (fun step => .single (.inl (.inr step)))
  have structural (proof : NativeCutProof scope) :
      NativeCutProof.SymmetricConversion (NativeCutProof.ContextualComputation traceRoots) proof (RebuiltSigmaProjection.pushed proof) :=
    proof.reaches_normalReading.lift id (fun step => .single (.inl (.inl step)))
  cases step with
  | compiled replay => exact forward replay
  | pushed replay => exact (structural replay.initial).reverse.trans ((forward replay).trans (structural replay.reduct))

end Replay

section Parser

inductive Parsed (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1
  | raw {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Source (.russell .formation) n scope.dimensionCount} {body : Source .check (n + 1) scope.dimensionCount}
      {arg : Source .check n scope.dimensionCount} (packet : Packet host recognizer decls type body arg) :
      Parsed host recognizer (Written.raw (rawSource type body arg) : Written scope decls .synth)
  | cut (ctx : SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
      {body : Written ctx.source ctx.sourceDecls goal} (inner : Parsed host recognizer body) :
      Parsed host recognizer (.cut ctx body)

private noncomputable def parseRaw (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} :
    {mode : Judgement} → (goal : Goal c mode) → (term : Source mode n scope.dimensionCount) →
      Option (Parsed host recognizer (Written.raw term : Written scope decls goal))
  | _, .synth, .apply (.ascribe type (.lambda body)) arg => (read host recognizer decls type body arg).map Parsed.raw
  | _, _, _ => none

/-- Follow the original written syntax through every checked mixed
cut to the selected rebuilt application. -/
noncomputable def parse (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) →
      Option (Parsed host recognizer written)
  | _, _, _, _, _, goal, .raw term => parseRaw host recognizer goal term
  | _, _, _, _, _, _, .original _ => none
  | _, _, _, _, _, _, @Written.cut _ ctx _ inside => (parse host recognizer inside).map (Parsed.cut ctx)
termination_by structural _ _ _ _ _ _ written => written

def Parsed.replay : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → {written : Written scope decls goal} → Parsed host recognizer written → Replay scope
  | _, _, _, _, _, _, _, .raw packet => packet.head.replay
  | _, _, _, _, _, _, _, .cut ctx inner => (replay inner).underCut ctx

theorem Parsed.accepted {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
    (parsed : Parsed host recognizer written) : ∃ output, Written.Checks host recognizer written output := by
  induction parsed with
  | raw packet => exact ⟨_, .raw packet.accepts⟩
  | cut ctx inner ih =>
    obtain ⟨entry, accepted⟩ := ih
    exact ⟨_, .cut accepted⟩

theorem Parsed.compiles {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
    (parsed : Parsed host recognizer written) : NativeTerms.compile host recognizer written = some parsed.replay.initial := by
  induction parsed with
  | raw packet => exact packet.compiles
  | cut ctx inner ih => exact congrArg (Option.map (fun proof => proof.underSubstitution ctx.target ctx.geometry.code)) ih

theorem parse_exact {type : Source (.russell .formation) n scope.dimensionCount}
    {body : Source .check (n + 1) scope.dimensionCount} {arg : Source .check n scope.dimensionCount}
    {packet : Packet host recognizer decls type body arg}
    (checked : read host recognizer decls type body arg = some packet) :
    parse host recognizer (.raw (rawSource type body arg) : Written scope decls .synth) = some (.raw packet) := by
  simp only [parse, parseRaw, checked, Option.map_some]

end Parser

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RebuiltPiApplication
