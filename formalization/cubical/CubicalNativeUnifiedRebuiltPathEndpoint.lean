import CubicalNativeUnifiedMixedPathEndpoint
import CubicalNativeUnifiedPathGlueRetag

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RebuiltPathEndpoint

open BoundSides (Dimension)
open DependentPaths (Ambient BoundaryMatches Endpoints Interval endpointPosition endpointSite formPath line pathType)
open ExpectedType (introducePath)
open ExtendedHeadDecision (GuardBasis)
open FormationCompiler (Derivation)
open Lexical (IntroductionSite SubstitutionContext TypeReading choosePath)
open NativeCutProof (Compatible ofReading)
open NestedKanFull (Chain)
open PathGlueRetag (PrincipalRetagComputation rebuiltGoal rebuiltSite rebuildIso reexposedTerm)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 850000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer} {ctx : SubstitutionContext}

/-- The rebuilt site and the actual checked body are retained before
the original source is cut. The declared endpoints belong to the
same rebuilt ambient family used by the checker. -/
structure Head (scope : Telescope c n) where
  ambient : Ambient c
  form : Derivation _ ambient
  ends : Endpoints ambient
  prior : ExpectedType c
  rebuilt : (⟨pathType ends, formPath form ends⟩ : ExpectedType c) = rebuiltGoal prior
  inside : SurfaceAt scope.dimension form
  fits : BoundaryMatches inside.member ends
  position : Dimension scope.dimensionCount

namespace Head

def endpointProof (head : Head scope) (side : Bool) : NativeJudgement false scope (head.ends side) :=
  .supplied (.pull head.form (endpointSite c side)) (head.ends side)

def direct (head : Head scope) : MixedPathEndpoint.Head scope :=
  ⟨head.ambient, head.inside.member, head.ends, head.endpointProof, head.inside.term.read,
    head.fits, (WrittenPosition.ofScoped scope head.position).interpret⟩

def reading (head : Head scope) : SurfaceReading scope :=
  let written := WrittenPosition.ofScoped scope head.position
  SurfaceReading.ofDecorated (.pathApply head.inside.term.read.formation (line head.ends)
    (reexposedTerm head.rebuilt (introducePath head.form head.ends head.inside head.fits)) written written.interpret rfl)

def native (head : Head scope) : NativeCutProof scope := ofReading head.reading

private theorem allowCuts_form {A : ScheduledRussellProducts.Small c} {a : Section A}
    (body : NativeJudgement false scope a) : body.allowCuts.formation = body.formation := by
  rw [← body.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

/-- The source's actual double conversion is canceled in the Path
application, without changing the chosen endpoint declarations. -/
theorem cancels (head : Head scope) : PrincipalRetagComputation head.native head.direct.native :=
  PathGlueRetag.pathApply_cancel_principal head.inside.term.read.formation (line head.ends) head.direct.position
    (rebuildIso head.rebuilt) head.prior.form (formPath head.form head.ends)
    (introducePath head.form head.ends head.inside head.fits).term.read.allowCuts
    (congrArg (fun chosen => formPath chosen head.ends) ((allowCuts_form head.inside.term.read).trans head.inside.formation).symm)

theorem cancels_reads (head : Head scope) : head.native.inferredMember = head.direct.native.inferredMember :=
  PathGlueRetag.retag_trace_reads (.single (PathGlueRetag.principal_retag_is_retag head.cancels))

theorem direct_tree (head : Head scope) : head.native.proof.tree = head.direct.native.proof.tree := rfl

def compiled (head : Head ctx.source) (chain : Chain ctx) : NativeCutProof ctx.target := chain.applyNative head.native

def pushed (head : Head ctx.source) (chain : Chain ctx) : NativeCutProof ctx.target :=
  ofReading (head.compiled chain).normalReading

theorem reaches_pushed (head : Head ctx.source) (chain : Chain ctx) :
    ReductionPath NativeCutProof.Step (head.compiled chain) (head.pushed chain) :=
  (head.compiled chain).reaches_normalReading

theorem signed_along (head : Head ctx.source) (chain : Chain ctx) :
    ctx.geometry.map.thenMap head.direct.position = DependentPaths.scopedPosition ctx.target (chain.signed head.position) := by
  have old := WrittenPosition.interpret_scoped ctx.source head.position
  change (WrittenPosition.ofScoped ctx.source head.position).interpret = _ at old
  exact (congrArg (ctx.geometry.map.thenMap ·) old).trans ((ctx.geometry.position head.position).trans
    (congrArg (DependentPaths.scopedPosition ctx.target) (chain.signed_composite head.position).symm))

def reduct (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) : NativeCutProof ctx.target :=
  head.direct.reduct chain side selected

private theorem pull_reads (chain : Chain ctx) {first next : NativeCutProof ctx.source}
    (same : first.inferredMember = next.inferredMember) :
    (chain.applyNative first).inferredMember = (chain.applyNative next).inferredMember := by
  induction chain with
  | single ctx => exact congrArg (·.onPullback ctx.geometry.map) same
  | append prior target targetDecls geometry ih => exact congrArg (·.onPullback geometry.map) (ih same)

theorem compiled_reads (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) :
    (head.compiled chain).inferredMember = (head.reduct chain side selected).inferredMember :=
  (pull_reads chain head.cancels_reads).trans (head.direct.reduct_reads chain side selected)

private theorem structural_reads {first next : NativeCutProof scope}
    (trace : ReductionPath NativeCutProof.Step first next) : first.inferredMember = next.inferredMember := by
  induction trace with
  | refl => rfl
  | more move tail exactTail => exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl move)).trans exactTail

theorem pushed_reads (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) :
    (head.pushed chain).inferredMember = (head.reduct chain side selected).inferredMember :=
  (structural_reads (head.reaches_pushed chain)).symm.trans (head.compiled_reads chain side selected)

theorem pushed_tree (head : Head ctx.source) (chain : Chain ctx) :
    (head.pushed chain).proof.tree = (head.compiled chain).proof.tree := by
  let original := head.compiled chain
  change (ofReading original.normalReading).proof.tree = original.proof.tree
  rw [NativeCutProof.ofReading_normalReading original]
  change original.proof.normalizeCuts.allowCuts.tree = original.proof.tree
  rw [← original.proof.normalizeCuts.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate,
    NativeJudgement.normalizeCuts_tree]

theorem reduct_decreases (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) :
    sizeOf (head.reduct chain side selected).proof.tree < sizeOf (head.compiled chain).proof.tree := by
  unfold compiled
  rw [chain.tree, head.direct_tree]
  change sizeOf (head.endpointProof side).allowCuts.tree <
    sizeOf (NativeJudgement.RuleTree.node .pathApply [.node .pathAt
      [(head.endpointProof false).allowCuts.tree, (head.endpointProof true).allowCuts.tree, head.inside.term.read.allowCuts.tree]])
  cases side <;> simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;> omega

end Head

inductive Root : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    NativeCutProof scope → NativeCutProof scope → Prop where
  | compiled {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
      (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) :
      Root (head.compiled chain) (head.reduct chain side selected)
  | pushed {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
      (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) :
      Root (head.pushed chain) (head.reduct chain side selected)

theorem Root.reads {first next : NativeCutProof scope} (move : Root first next) :
    first.inferredMember = next.inferredMember := by
  cases move with
  | compiled head chain side selected => exact head.compiled_reads chain side selected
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

private theorem compiled_head (head : Head ctx.source) (chain : Chain ctx) :
    MixedPathEndpoint.mixedPathHead (head.compiled chain) = true := by
  unfold MixedPathEndpoint.mixedPathHead Head.compiled
  rw [chain.tree, head.direct_tree]
  rfl

theorem Root.mixedPathHead {first next : NativeCutProof scope} (move : Root first next) :
    MixedPathEndpoint.mixedPathHead first = true := by
  cases move with
  | compiled head chain side selected => exact compiled_head head chain
  | pushed head chain side selected =>
    unfold MixedPathEndpoint.mixedPathHead
    rw [head.pushed_tree]
    exact compiled_head head chain

private theorem compatible_along {roots : NativeJudgement.RootRelation} (chain : Chain ctx)
    {first next : NativeCutProof ctx.source} (move : Compatible roots first next) :
    Compatible roots (chain.applyNative first) (chain.applyNative next) := by
  induction chain with
  | single ctx => exact move.underSubstitution ctx.target ctx.geometry.code
  | append prior target targetDecls geometry ih => exact (ih move).underSubstitution target geometry.code

theorem Head.compiled_cancels (head : Head ctx.source) (chain : Chain ctx) :
    PathGlueRetag.PrincipalRetagComputation (head.compiled chain) (head.direct.compiled chain) :=
  NativeCutProof.contextualComputation_iff_compatible.mpr
    (compatible_along chain (NativeCutProof.contextualComputation_iff_compatible.mp head.cancels))

section Input

variable {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {body : Source .check ctx.n (ctx.source.dimensionCount + 1)} {position : Dimension ctx.source.dimensionCount}

structure Packet (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (body : Source .check ctx.n (ctx.source.dimensionCount + 1)) (position : Dimension ctx.source.dimensionCount) where
  head : Head ctx.source
  spelling : head.position = position
  original : PathGlueRetag.Packet host recognizer ctx.sourceDecls (MixedPathEndpoint.rawSource type body position)
  originalReading : original.reading = head.reading

private def assemble {typeRead : TypeReading ctx.old}
    (typeAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) typeRead)
    {ambient : Ambient ctx.old} (form : Derivation _ ambient) (ends : Endpoints ambient)
    (same : (⟨pathType ends, formPath form ends⟩ : ExpectedType ctx.old) = rebuiltGoal typeRead.expected)
    (hidden : typeRead.expected.form.rootIsPull = true)
    (chosen : choosePath host.lexical typeRead = some ⟨_, rebuiltSite same, .formed form ends⟩)
    (inside : SurfaceAt ctx.source.dimension form)
    (bodyAt : Derives host recognizer (_decls := ctx.sourceDecls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) inside)
    {test : DependentPaths.BoundaryCheck ambient} (boundary : host.lexical.pathBoundary ambient = some test)
    (fits : BoundaryMatches inside.member ends) (position : Dimension ctx.source.dimensionCount) :
    Packet host recognizer ctx type body position :=
  ⟨⟨ambient, form, ends, typeRead.expected, same, inside, fits, position⟩, rfl,
    PathGlueRetag.rebuiltPathPacket typeAt form ends same hidden chosen inside bodyAt boundary fits position, rfl⟩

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

private noncomputable def readSelected {typeRead : TypeReading ctx.old}
    (typeAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) typeRead)
    (body : Source .check ctx.n (ctx.source.dimensionCount + 1)) (position : Dimension ctx.source.dimensionCount)
    {selected : ExpectedType ctx.old} (head : ExpectedType.StandardPathHead selected)
    (site : IntroductionSite typeRead.expected selected) (chosen : choosePath host.lexical typeRead = some ⟨_, site, head⟩) :
    Option (Packet host recognizer ctx type body position) :=
  match head, site, chosen with
  | .formed (ambient := ambient) form ends, site, chosen =>
    if hidden : typeRead.expected.form.rootIsPull = true then do
      let actual ← rebuiltChoice site
      let inside ← (run host recognizer ctx.source.dimension ctx.sourceDecls.dimensionExtension body (.check ⟨⟨_, form⟩, none⟩)).attach
      match (host.lexical.pathBoundary ambient).attach with
      | none => none
      | some boundary =>
        if fits : boundary.val.test inside.val.member ends = true then
          have canonical : choosePath host.lexical typeRead = some ⟨_, rebuiltSite actual.goal, .formed form ends⟩ :=
            chosen.trans (congrArg (fun entry => some (Lexical.Introduction.mk _ entry (ExpectedType.StandardPathHead.formed form ends))) actual.checked)
          some (assemble typeAt form ends actual.goal hidden canonical inside.val
            ((run_iff host recognizer _ _ _).mp inside.property) boundary.property ((boundary.val.exact _ _).mp fits) position)
        else none
    else none

/-- Check the actual pulled source type, recover its chosen rebuilt
site, and retain the signed argument and the checked Path boundary
alongside the original finite compiler replay. -/
noncomputable def read (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (body : Source .check ctx.n (ctx.source.dimensionCount + 1)) (position : Dimension ctx.source.dimensionCount) :
    Option (Packet host recognizer ctx type body position) := do
  let found ← (run host recognizer ctx.source ctx.sourceDecls type (.russell .formation)).attach
  let selected ← (choosePath host.lexical found.val).attach
  readSelected ((run_iff host recognizer _ _ _).mp found.property) body position
    selected.val.head selected.val.site selected.property

theorem read_complete {typeRead : TypeReading ctx.old}
    (typeAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) typeRead)
    {ambient : Ambient ctx.old} (form : Derivation _ ambient) (ends : Endpoints ambient)
    (same : (⟨pathType ends, formPath form ends⟩ : ExpectedType ctx.old) = rebuiltGoal typeRead.expected)
    (hidden : typeRead.expected.form.rootIsPull = true)
    (chosen : choosePath host.lexical typeRead = some ⟨_, rebuiltSite same, .formed form ends⟩)
    (inside : SurfaceAt ctx.source.dimension form)
    (bodyAt : Derives host recognizer (_decls := ctx.sourceDecls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) inside)
    {test : DependentPaths.BoundaryCheck ambient} (boundary : host.lexical.pathBoundary ambient = some test)
    (fits : BoundaryMatches inside.member ends) :
    ∃ packet, read host recognizer ctx type body position = some packet := by
  unfold read
  rw [Option.attach_eq_some _ ⟨typeRead, (run_iff _ _ _ _ _).mpr typeAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨⟨_, rebuiltSite same, .formed form ends⟩, chosen⟩]
  simp only [Option.bind_some, readSelected, dite_eq_left hidden, rebuiltChoice_exact]
  rw [Option.attach_eq_some _ ⟨inside, (run_iff _ _ _ _ _).mpr bodyAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨test, boundary⟩]
  simp only [dite_eq_left ((test.exact _ _).mpr fits)]
  exact ⟨_, rfl⟩

theorem Packet.compiles (packet : Packet host recognizer ctx type body position) (chain : Chain ctx) :
    NativeTerms.compile host recognizer (MixedPathEndpoint.written chain type body position) = some (packet.head.compiled chain) := by
  have compiler := chain.compiles host recognizer (Written.raw (MixedPathEndpoint.rawSource type body position))
  unfold MixedPathEndpoint.written
  rw [compiler, packet.original.compiled, Option.map_some, packet.originalReading]
  rfl

/-- The original rebuilt body computation is still a forward
contextual trace inside every literal cut. -/
theorem Packet.body_trace (packet : Packet host recognizer ctx type body position) (chain : Chain ctx) :
    ReductionPath PathGlueRetag.PrincipalRetagComputation (packet.head.compiled chain) (chain.applyNative packet.original.reduct) := by
  have trace := packet.original.principalTrace.lift chain.applyNative (fun step => .single
    (NativeCutProof.contextualComputation_iff_compatible.mpr
      (compatible_along chain (NativeCutProof.contextualComputation_iff_compatible.mp step))))
  rw [packet.originalReading] at trace
  exact trace

theorem Packet.signed_test (packet : Packet host recognizer ctx type body position) (chain : Chain ctx)
    (basis : GuardBasis ctx.target) (side : Bool) :
    MixedPathEndpoint.endpointTest basis (chain.signed position) side = true ↔
      ctx.geometry.map.thenMap packet.head.direct.position = endpointPosition ctx.new side := by
  rw [packet.head.signed_along chain, packet.spelling]
  exact MixedPathEndpoint.endpointTest_exact basis (chain.signed position) side

inductive Selection (head : Head ctx.source) where
  | endpoint (side : Bool) (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side)
  | openPosition (absent : ∀ side, ctx.geometry.map.thenMap head.direct.position ≠ endpointPosition ctx.new side)

def Packet.select (packet : Packet host recognizer ctx type body position) (chain : Chain ctx)
    (basis : GuardBasis ctx.target) : Selection (ctx := ctx) packet.head :=
  if lower : MixedPathEndpoint.endpointTest basis (chain.signed position) false = true then
    .endpoint false ((packet.signed_test chain basis false).mp lower)
  else if upper : MixedPathEndpoint.endpointTest basis (chain.signed position) true = true then
    .endpoint true ((packet.signed_test chain basis true).mp upper)
  else .openPosition fun side found => by
    cases side
    · exact lower ((packet.signed_test chain basis false).mpr found)
    · exact upper ((packet.signed_test chain basis true).mpr found)

def Packet.reduct (packet : Packet host recognizer ctx type body position) (chain : Chain ctx)
    (basis : GuardBasis ctx.target) : Option {next // Root (packet.head.compiled chain) next} :=
  match packet.select chain basis with
  | .endpoint side checked => some ⟨_, .compiled packet.head chain side checked⟩
  | .openPosition _ => none

def Packet.pushedReduct (packet : Packet host recognizer ctx type body position) (chain : Chain ctx)
    (basis : GuardBasis ctx.target) : Option {next // Root (packet.head.pushed chain) next} :=
  match packet.select chain basis with
  | .endpoint side checked => some ⟨_, .pushed packet.head chain side checked⟩
  | .openPosition _ => none

theorem Packet.reduct_iff (packet : Packet host recognizer ctx type body position) (chain : Chain ctx)
    (basis : GuardBasis ctx.target) :
    (packet.reduct chain basis).isSome = true ↔
      ∃ side, ctx.geometry.map.thenMap packet.head.direct.position = endpointPosition ctx.new side := by
  unfold Packet.reduct
  split
  · rename_i side checked branch
    exact ⟨fun _ => ⟨side, checked⟩, fun _ => rfl⟩
  · rename_i absent branch
    exact ⟨fun impossible => by contradiction, fun ⟨side, found⟩ => (absent side found).elim⟩

theorem Packet.endpoint_agrees_body (packet : Packet host recognizer ctx type body position) (chain : Chain ctx)
    (side : Bool) (checked : ctx.geometry.map.thenMap packet.head.direct.position = endpointPosition ctx.new side) :
    (packet.head.reduct chain side checked).inferredMember = (chain.applyNative packet.original.reduct).inferredMember :=
  (packet.head.compiled_reads chain side checked).symm.trans
    (PathGlueRetag.retag_trace_reads ((packet.body_trace chain).lift id
      (fun step => .single (PathGlueRetag.principal_retag_is_retag step))))

end Input

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RebuiltPathEndpoint
