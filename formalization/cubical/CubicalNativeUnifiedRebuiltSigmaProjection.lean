import CubicalNativeUnifiedRebuiltGlueBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RebuiltSigmaProjection

open ExpectedType (pairResult)
open FormationCompiler (Derivation)
open Lexical (IntroductionSite SubstitutionContext TypeReading chooseSigma)
open NativeCutProof (Compatible OrdinaryBeta EndpointSkeletonOrder endpointSkeletonRank ofReading ordinaryPackedRoots)
open PathGlueRetag (CancelRoundtrip rebuiltGoal rebuiltSite rebuildIso reexposedTerm roundtripPacked)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 850000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer}

inductive Projection where
  | first
  | second

namespace Projection

def written (projection : Projection) (operand : Source .synth n dimensions) : Source .synth n dimensions :=
  match projection with
  | .first => .first operand
  | .second => .second operand

def read (projection : Projection) (sum : SurfaceReading.SumHead scope) : SurfaceReading scope :=
  match projection with
  | .first => sum.firstExact
  | .second => sum.secondExact

def native (projection : Projection) {domain : Small c} {family : Small domain.family.total}
    (head : Derivation c domain) (tail : Derivation _ family) {pair : Section (domain.sigma family)}
    (operand : NativeJudgement true scope pair) : NativeCutProof scope :=
  match projection with
  | .first => pack (.first head operand)
  | .second => pack (.second tail operand)

theorem compatible (projection : Projection) {domain : Small c} {family : Small domain.family.total}
    (head : Derivation c domain) (tail : Derivation _ family) {a b : Section (domain.sigma family)}
    {first : NativeJudgement true scope a} {next : NativeJudgement true scope b}
    (move : Compatible roundtripPacked.align (pack first) (pack next)) :
    Compatible roundtripPacked.align (projection.native head tail first) (projection.native head tail next) := by
  cases move with
  | atProof step =>
    cases projection
    · exact .atProof (.first head step)
    · exact .atProof (.second tail step)

end Projection

/-- The independently checked right member is formed over the
actual checked first member of the pair. -/
structure Head (scope : Telescope c n) where
  domain : Small c
  family : Small domain.family.total
  domainForm : Derivation c domain
  familyForm : Derivation domain.family.total family
  prior : ExpectedType c
  rebuilt : (⟨domain.sigma family, .sigma domainForm familyForm⟩ : ExpectedType c) = rebuiltGoal prior
  left : SurfaceAt scope domainForm
  right : SurfaceAt scope (.pull familyForm left.member.member)

namespace Head

def pair (head : Head scope) : SurfaceAt scope (.sigma head.domainForm head.familyForm) :=
  pairResult head.familyForm head.left head.right

def sum (head : Head scope) : SurfaceReading.SumHead scope :=
  ⟨head.domain, head.family, head.domainForm, head.familyForm, _, reexposedTerm head.rebuilt head.pair, rfl⟩

def reading (head : Head scope) (projection : Projection) : SurfaceReading scope := projection.read head.sum

def native (head : Head scope) (projection : Projection) : NativeCutProof scope := ofReading (head.reading projection)

def exposed (head : Head scope) (projection : Projection) : NativeCutProof scope :=
  projection.native head.domainForm head.familyForm head.pair.term.read.allowCuts

def reduct (head : Head scope) (projection : Projection) : NativeCutProof scope :=
  match projection with
  | .first => pack head.left.term.read.allowCuts
  | .second => pack head.right.term.read.allowCuts

private theorem allowCuts_formation {type : Small c} {value : Section type} (term : NativeJudgement false scope value) :
    term.allowCuts.formation = term.formation := by
  rw [← term.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

private theorem cancelPair (head : Head scope) :
    Compatible roundtripPacked.align (ofReading (.ofDecorated head.sum.term)) (pack head.pair.term.read.allowCuts) := by
  let operand := head.pair.term.read.allowCuts
  have restores : Derivation.sigma head.domainForm head.familyForm = operand.formation :=
    ((allowCuts_formation head.pair.term.read).trans head.pair.formation).symm
  let step := CancelRoundtrip.cancel (rebuildIso head.rebuilt) head.prior.form (.sigma head.domainForm head.familyForm) operand restores
  exact roundtripPacked.compatible step step.reads

theorem cancels (head : Head scope) (projection : Projection) :
    Compatible roundtripPacked.align (head.native projection) (head.exposed projection) := by
  cases projection
  · exact Projection.compatible .first head.domainForm head.familyForm head.cancelPair
  · exact Projection.compatible .second head.domainForm head.familyForm head.cancelPair

theorem beta (head : Head scope) (projection : Projection) : OrdinaryBeta (head.exposed projection) (head.reduct projection) := by
  cases projection with
  | first =>
    have same := congrArg (fun form : Derivation c head.domain =>
      pack (.first form (.pair head.familyForm head.left.term.read.allowCuts head.right.term.read.allowCuts))) head.left.formation
    exact Eq.mp (congrArg (fun before => OrdinaryBeta before (head.reduct .first)) same)
      (OrdinaryBeta.first head.familyForm head.left.term.read head.right.term.read)
  | second => exact .second head.familyForm head.left.term.read head.right.term.read head.right.formation

theorem betaCompatible (head : Head scope) (projection : Projection) :
    Compatible ordinaryPackedRoots.align (head.exposed projection) (head.reduct projection) :=
  ordinaryPackedRoots.compatible (head.beta projection) (head.beta projection).preserves_inferredMember

theorem sameTree (head : Head scope) (projection : Projection) : (head.native projection).proof.tree = (head.exposed projection).proof.tree := by
  cases projection <;> rfl

private theorem sumAt_hidden {type : Small c} (form : Derivation c type) {member : Section type}
    (term : ParameterDecorated scope member) (formation : term.read.formation = form)
    (hidden : form.rootIsPull = true) : SurfaceReading.sumAt form term formation = none := by
  cases form <;> first | rfl | contradiction

theorem selects (head : Head scope) (hidden : head.prior.form.rootIsPull = true) :
    (SurfaceReading.ofDecorated ((rebuiltSite head.rebuilt).finish head.pair).term).sumHead = some head.sum := by
  let original := (rebuiltSite head.rebuilt).finish head.pair
  have hiddenRead : original.term.read.formation.rootIsPull = true := by
    rw [original.formation]
    exact hidden
  have skip : (SurfaceReading.ofDecorated original.term).visibleSum = none := sumAt_hidden _ _ rfl hiddenRead
  unfold SurfaceReading.sumHead
  rw [skip, PathGlueRetag.expose_restored]
  rfl

end Head

section Checker

variable {type : Source (.russell .formation) n scope.dimensionCount} {lhs rhs : Source .check n scope.dimensionCount}

structure Packet (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope) (projection : Projection)
    (type : Source (.russell .formation) n scope.dimensionCount) (lhs rhs : Source .check n scope.dimensionCount) where
  head : Head scope
  accepts : Derives host recognizer (_decls := decls) (projection.written (.ascribe type (.pair lhs rhs))) .synth (head.reading projection)

private def assemble {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    {domain : Small c} {family : Small domain.family.total} (domainForm : Derivation c domain) (familyForm : Derivation _ family)
    (same : (⟨domain.sigma family, .sigma domainForm familyForm⟩ : ExpectedType c) = rebuiltGoal typeRead.expected)
    (hidden : typeRead.expected.form.rootIsPull = true)
    (chosen : chooseSigma typeRead.expected = some ⟨_, rebuiltSite same, .formed domainForm familyForm⟩)
    (left : SurfaceAt scope domainForm) (right : SurfaceAt scope (.pull familyForm left.member.member))
    (leftAt : Derives host recognizer (_decls := decls) lhs (.check ⟨⟨_, domainForm⟩, none⟩) left)
    (rightAt : Derives host recognizer (_decls := decls) rhs (.check ⟨⟨_, .pull familyForm left.member.member⟩, none⟩) right)
    (projection : Projection) : Packet host recognizer decls projection type lhs rhs := by
  let head : Head scope := ⟨domain, family, domainForm, familyForm, typeRead.expected, same, left, right⟩
  have operand := Derives.ascribe typeAt (.pair chosen leftAt rightAt)
  have selected := head.selects hidden
  cases projection
  · exact ⟨head, .first operand (congrArg (Option.map SurfaceReading.SumHead.firstExact) selected)⟩
  · exact ⟨head, .second operand (congrArg (Option.map SurfaceReading.SumHead.secondExact) selected)⟩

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
    (lhs rhs : Source .check n scope.dimensionCount) {selected : ExpectedType c} (shape : Lexical.SigmaHead selected)
    (site : IntroductionSite typeRead.expected selected) (chosen : chooseSigma typeRead.expected = some ⟨_, site, shape⟩)
    (projection : Projection) : Option (Packet host recognizer decls projection type lhs rhs) :=
  match selected, shape, site, chosen with
  | ⟨_, _⟩, .formed domainForm familyForm, site, chosen =>
    if hidden : typeRead.expected.form.rootIsPull = true then do
      let actual ← rebuiltChoice site
      let left ← (run host recognizer scope decls lhs (.check ⟨⟨_, domainForm⟩, none⟩)).attach
      let right ← (run host recognizer scope decls rhs (.check ⟨⟨_, .pull familyForm left.val.member.member⟩, none⟩)).attach
      have canonical : chooseSigma typeRead.expected = some ⟨_, rebuiltSite actual.goal, .formed domainForm familyForm⟩ :=
        chosen.trans (congrArg (fun (entry : IntroductionSite typeRead.expected ⟨_, .sigma domainForm familyForm⟩) =>
          some (⟨_, entry, .formed domainForm familyForm⟩ : Lexical.Introduction Lexical.SigmaHead typeRead.expected)) actual.checked)
      some (assemble typeAt domainForm familyForm actual.goal hidden canonical left.val right.val
        ((run_iff host recognizer _ _ _).mp left.property) ((run_iff host recognizer _ _ _).mp right.property) projection)
    else none

/-- Check the written pulled Σ formation and re-use the actual
chooser. The second premise is checked only after the first member
has selected its literal dependent formation. -/
noncomputable def read (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope) (projection : Projection)
    (type : Source (.russell .formation) n scope.dimensionCount) (lhs rhs : Source .check n scope.dimensionCount) :
    Option (Packet host recognizer decls projection type lhs rhs) := do
  let found ← (run host recognizer scope decls type (.russell .formation)).attach
  let selected ← (chooseSigma found.val.expected).attach
  readSelected ((run_iff host recognizer _ _ _).mp found.property) lhs rhs
    selected.val.head selected.val.site selected.property projection

theorem read_complete {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    {domain : Small c} {family : Small domain.family.total} (domainForm : Derivation c domain) (familyForm : Derivation _ family)
    (same : (⟨domain.sigma family, .sigma domainForm familyForm⟩ : ExpectedType c) = rebuiltGoal typeRead.expected)
    (hidden : typeRead.expected.form.rootIsPull = true)
    (chosen : chooseSigma typeRead.expected = some ⟨_, rebuiltSite same, .formed domainForm familyForm⟩)
    (left : SurfaceAt scope domainForm) (right : SurfaceAt scope (.pull familyForm left.member.member))
    (leftAt : Derives host recognizer (_decls := decls) lhs (.check ⟨⟨_, domainForm⟩, none⟩) left)
    (rightAt : Derives host recognizer (_decls := decls) rhs (.check ⟨⟨_, .pull familyForm left.member.member⟩, none⟩) right)
    (projection : Projection) : ∃ packet, read host recognizer decls projection type lhs rhs = some packet := by
  unfold read
  rw [Option.attach_eq_some _ ⟨typeRead, (run_iff _ _ _ _ _).mpr typeAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨⟨_, rebuiltSite same, .formed domainForm familyForm⟩, chosen⟩]
  simp only [Option.bind_some, readSelected, dite_eq_left hidden, rebuiltChoice_exact]
  rw [Option.attach_eq_some _ ⟨left, (run_iff _ _ _ _ _).mpr leftAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨right, (run_iff _ _ _ _ _).mpr rightAt⟩]
  exact ⟨_, rfl⟩

theorem Packet.compiles {projection : Projection} (packet : Packet host recognizer decls projection type lhs rhs) :
    NativeTerms.compile host recognizer (.raw (projection.written (.ascribe type (.pair lhs rhs))) : Written scope decls .synth) =
      some (packet.head.native projection) := by
  rw [NativeTerms.compile, (run_iff _ _ _ _ _).mpr packet.accepts]
  rfl

end Checker

section Replay

def projectionHead (proof : NativeCutProof scope) : Bool :=
  match proof.proof.tree with
  | .node .first [.node .pair _] | .node .second [.node .pair _] => true
  | _ => false

structure Replay (scope : Telescope c n) where
  initial : NativeCutProof scope
  exposed : NativeCutProof scope
  reduct : NativeCutProof scope
  cancels : Compatible roundtripPacked.align initial exposed
  beta : Compatible ordinaryPackedRoots.align exposed reduct
  selected : projectionHead initial = true

def Head.replay (head : Head scope) (projection : Projection) : Replay scope :=
  ⟨head.native projection, head.exposed projection, head.reduct projection,
    head.cancels projection, head.betaCompatible projection, by cases projection <;> rfl⟩

/-- Preserve both original typed steps under the written cut, even
if placing the cut outside changes the dependent projection fibre. -/
def Replay.underCut (ctx : SubstitutionContext) (prior : Replay ctx.source) : Replay ctx.target :=
  ⟨prior.initial.underSubstitution ctx.target ctx.geometry.code,
    prior.exposed.underSubstitution ctx.target ctx.geometry.code,
    prior.reduct.underSubstitution ctx.target ctx.geometry.code,
    prior.cancels.underSubstitution ctx.target ctx.geometry.code,
    prior.beta.underSubstitution ctx.target ctx.geometry.code, prior.selected⟩

def traceRoots : NativeJudgement.RootRelation := roundtripPacked.align.union ordinaryPackedRoots.align

theorem trace_sound : traceRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation
    (roundtripPacked.align_preservesFormation CancelRoundtrip.reads)
    (ordinaryPackedRoots.align_preservesFormation OrdinaryBeta.preserves_inferredMember)

private theorem beta_decreases : ordinaryPackedRoots.align.DecreasesTree :=
  ordinaryPackedRoots.align_decreasesTree OrdinaryBeta.treeSize_lt

theorem trace_rank {first next : NativeCutProof scope} (step : Compatible traceRoots first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank := by
  rcases NativeCutProof.compatible_union_iff.mp step with cancel | projection
  · exact RebuiltGlueBeta.cancellation_rank cancel
  · exact .left _ _ (.left _ _ (.left _ _ (projection.decreases_tree beta_decreases)))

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
    | atProof move =>
      exact (move.preserves_tree_and_cuts (fun root => oldCancellationTree root)).1
  exact same.symm ▸ replay.beta.decreases_tree beta_decreases

def pushed (proof : NativeCutProof scope) : NativeCutProof scope := ofReading proof.normalReading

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

theorem Root.projectionHead {first next : NativeCutProof scope} (step : Root first next) :
    RebuiltSigmaProjection.projectionHead first = true := by
  cases step with
  | compiled replay => exact replay.selected
  | pushed replay =>
    unfold RebuiltSigmaProjection.projectionHead
    rw [pushed_tree]
    exact replay.selected

theorem Root.replays {first next : NativeCutProof scope} (step : Root first next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital step.reads)

/-- The optimized step expands using only the old structural and
contextual rules, including the actual compiled cancellation. -/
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
      {projection : Projection} {type : Source (.russell .formation) n scope.dimensionCount}
      {lhs rhs : Source .check n scope.dimensionCount} (packet : Packet host recognizer decls projection type lhs rhs) :
      Parsed host recognizer (Written.raw (projection.written (.ascribe type (.pair lhs rhs))) : Written scope decls .synth)
  | cut (ctx : SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
      {body : Written ctx.source ctx.sourceDecls goal} (inner : Parsed host recognizer body) :
      Parsed host recognizer (.cut ctx body)

private noncomputable def parseRaw (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} :
    {mode : Judgement} → (goal : Goal c mode) → (term : Source mode n scope.dimensionCount) →
      Option (Parsed host recognizer (Written.raw term : Written scope decls goal))
  | _, .synth, .first (.ascribe type (.pair lhs rhs)) => (read host recognizer decls .first type lhs rhs).map Parsed.raw
  | _, .synth, .second (.ascribe type (.pair lhs rhs)) => (read host recognizer decls .second type lhs rhs).map Parsed.raw
  | _, _, _ => none

/-- Locate a rebuilt projection in actual literal mixed-cut syntax.
No composition or inferred equality between written cuts is needed. -/
noncomputable def parse (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) →
      Option (Parsed host recognizer written)
  | _, _, _, _, _, goal, .raw term => parseRaw host recognizer goal term
  | _, _, _, _, _, _, .original _ => none
  | _, _, _, _, _, _, @Written.cut _ ctx _ body => (parse host recognizer body).map (Parsed.cut ctx)
termination_by structural _ _ _ _ _ _ written => written

def Parsed.replay : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → {written : Written scope decls goal} → Parsed host recognizer written → Replay scope
  | _, _, _, _, _, _, _, .raw (projection := projection) packet => packet.head.replay projection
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

theorem parse_exact {projection : Projection} {type : Source (.russell .formation) n scope.dimensionCount}
    {lhs rhs : Source .check n scope.dimensionCount} {packet : Packet host recognizer decls projection type lhs rhs}
    (checked : read host recognizer decls projection type lhs rhs = some packet) :
    parse host recognizer (.raw (projection.written (.ascribe type (.pair lhs rhs))) : Written scope decls .synth) =
      some (.raw packet) := by
  cases projection <;> simp [parse, parseRaw, Projection.written, checked] <;> rfl

end Parser

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RebuiltSigmaProjection
