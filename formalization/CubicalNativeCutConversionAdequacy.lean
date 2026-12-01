import CubicalNativeDirectedCutElimination
import CubicalLexicalDirectCutScripts

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open NativeJudgement (InnermostCut RuleTree)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}

private theorem congr₂ {X : Type u} {Y : Type v} {Z : Type w} (f : X → Y → Z)
    {x x' : X} {y y' : Y} (hx : x = x') (hy : y = y') : f x y = f x' y' := by
  cases hx
  cases hy
  rfl

/-- A native execution certificate for the complete decorated result of
the source compiler. Its normal proof retains all conversion witnesses
and dependent premises, rather than just their rule tree. -/
structure ExactNativeTrace (reading : SurfaceReading scope) (cuts : Nat) where
  proof : NativeJudgement true scope reading.member
  normal : proof.normalizeCuts = reading.term.read
  count : proof.explicitCuts = cuts

namespace ExactNativeTrace

variable {reading : SurfaceReading scope} {cuts : Nat}

def checked (trace : ExactNativeTrace reading cuts) : NativeTrace.OfReading reading cuts :=
  ⟨trace.proof,
    (trace.proof.normalizeCuts_formation).symm.trans (congrArg NativeJudgement.formation trace.normal),
    (trace.proof.normalizeCuts_tree).symm.trans
      ((congrArg NativeJudgement.tree trace.normal).trans reading.term.read_tree),
    trace.count⟩

def fromDecorated (reading : SurfaceReading scope) : ExactNativeTrace reading 0 :=
  ⟨reading.term.read.allowCuts, reading.term.read.normalizeCuts_allowCuts, reading.term.read.allowCuts_count⟩

def expose (trace : ExactNativeTrace reading cuts) : ExactNativeTrace reading.expose cuts :=
  let rebuilt := reading.formation.rebuild (Map.identityMap context)
  let iso := rebuilt.comparison.identityIso
  let inverse : FibrantIso reading.type rebuilt.value :=
    ⟨iso.backward, iso.forward, iso.forward_backward, iso.backward_forward,
      iso.backward_preserves, iso.forward_preserves⟩
  ⟨.convert rebuilt.tree inverse trace.proof, by
    change NativeJudgement.convert rebuilt.tree inverse trace.proof.normalizeCuts =
      NativeJudgement.convert rebuilt.tree inverse reading.term.read
    exact congrArg (NativeJudgement.convert rebuilt.tree inverse) trace.normal, trace.count⟩

theorem coerce (trace : ExactNativeTrace reading cuts)
    {registry : Conversions} {type : Small context} {form : Derivation context type} {out : SurfaceAt scope form}
    (selected : reading.coerce registry form = some out) :
    Nonempty (ExactNativeTrace (.ofDecorated out.term) cuts) := by
  obtain ⟨iso, _, rfl⟩ := (reading.coerce_exact registry form out).mp selected
  exact ⟨⟨.convert form iso trace.proof, by
    simp only [NativeJudgement.normalizeCuts, trace.normal, SurfaceReading.ofDecorated, ParameterDecorated.read],
    trace.count⟩⟩

def decode {read : Reading context} {out : SurfaceAt scope read.formed.expected.form}
    (trace : ExactNativeTrace (.ofDecorated out.term) cuts) :
    ExactNativeTrace (.ofDecorated (read.atDecodedFormation out).term) cuts :=
  let iso := cast (congrArg (FibrantIso read.formed.expected.type) read.decodes.symm)
    (FibrantIso.identity read.formed.expected.type)
  ⟨.convert read.asType.form iso trace.proof, by
    change NativeJudgement.convert read.asType.form iso trace.proof.normalizeCuts =
      NativeJudgement.convert read.asType.form iso out.term.read
    exact congrArg (NativeJudgement.convert read.asType.form iso) trace.normal, trace.count⟩

theorem product (trace : ExactNativeTrace reading cuts)
    {head : SurfaceReading.ProductHead scope} (selected : reading.productHead = some head) :
    Nonempty (ExactNativeTrace (.ofDecorated head.term) cuts) := by
  rcases (reading.productHead_source head).mp selected with ⟨_, direct, rfl⟩ | ⟨_, _, exposed, rfl⟩
  · exact ⟨(SurfaceReading.visibleProduct_operand direct).symm ▸ trace⟩
  · exact ⟨(SurfaceReading.visibleProduct_operand exposed).symm ▸ trace.expose⟩

theorem sum (trace : ExactNativeTrace reading cuts)
    {head : SurfaceReading.SumHead scope} (selected : reading.sumHead = some head) :
    Nonempty (ExactNativeTrace (.ofDecorated head.term) cuts) := by
  rcases (reading.sumHead_source head).mp selected with ⟨_, direct, rfl⟩ | ⟨_, _, exposed, rfl⟩
  · exact ⟨(SurfaceReading.visibleSum_operand direct).symm ▸ trace⟩
  · exact ⟨(SurfaceReading.visibleSum_operand exposed).symm ▸ trace.expose⟩

theorem pathApply (trace : ExactNativeTrace reading cuts) {result : SurfaceReading scope}
    (position : BoundSides.Dimension scope.dimensionCount) (selected : reading.pathApplyScoped position = some result) :
    Nonempty (ExactNativeTrace result cuts) := by
  let written := WrittenPosition.ofScoped scope position
  obtain ⟨_, _, form, line, _, body, fromOperand, rfl⟩ := SurfaceReading.pathApply_operand written selected
  have operandExists : Nonempty (ExactNativeTrace (.ofDecorated body) cuts) := fromOperand.elim
    (fun same => ⟨same.symm ▸ trace⟩) (fun same => ⟨same.symm ▸ trace.expose⟩)
  obtain ⟨operand⟩ := operandExists
  exact ⟨⟨.pathApply form line operand.proof written.interpret,
    congrArg (fun prior => NativeJudgement.pathApply form line prior written.interpret) operand.normal,
    operand.count⟩⟩

theorem unglue (trace : ExactNativeTrace reading cuts) {result : SurfaceReading scope}
    (selected : reading.unglue = some result) : Nonempty (ExactNativeTrace result cuts) := by
  obtain ⟨formed, _, body, fromOperand, rfl⟩ := SurfaceReading.unglue_operand selected
  have operandExists : Nonempty (ExactNativeTrace (.ofDecorated body) cuts) := fromOperand.elim
    (fun same => ⟨same.symm ▸ trace⟩) (fun same => ⟨same.symm ▸ trace.expose⟩)
  obtain ⟨operand⟩ := operandExists
  exact ⟨⟨.unglue formed operand.proof, congrArg (NativeJudgement.unglue formed) operand.normal, operand.count⟩⟩

end ExactNativeTrace

open CutBoundary in
set_option backward.isDefEq.respectTransparency false in
/-- Replaying every rule of an accepted source keeps one native cut
per written cut. Contracting them in any schedule returns the exact
decorated proof produced by compilation. -/
theorem Derives.exactNativeTrace {host : Host} {decls : VariableDeclarations scope}
    {input : CutSource scope decls} {reading : SurfaceReading scope} (accepted : Derives host input reading) :
    Nonempty (ExactNativeTrace reading input.explicitCuts) := by
  induction accepted with
  | ascribe _ _ => exact ⟨ExactNativeTrace.fromDecorated _⟩
  | ascribeCode _ _ => exact ⟨ExactNativeTrace.fromDecorated _⟩
  | name _ => exact ⟨ExactNativeTrace.fromDecorated _⟩
  | «variable» _ _ => exact ⟨ExactNativeTrace.fromDecorated _⟩
  | ascribeBuilt _ _ chosen ih =>
    obtain ⟨prior⟩ := ih
    exact prior.coerce chosen
  | ascribeBuiltCode _ _ chosen ih =>
    obtain ⟨prior⟩ := ih
    obtain ⟨converted⟩ := prior.coerce chosen
    exact ⟨converted.decode⟩
  | @cut ctx term reading _ ih =>
    obtain ⟨prior⟩ := ih
    refine ⟨⟨.substitute rfl ctx.geometry.code prior.proof, ?_, congrArg (· + 1) prior.count⟩⟩
    change prior.proof.normalizeCuts.eliminateAlong ctx.target ctx.geometry.map =
      (reading.term.pull ctx.target ctx.geometry.map).read
    rw [prior.normal, ParameterDecorated.pull, NativeJudgement.eliminateDecoratedAlong_read]
  | @lambda _ _ _ _ _ head _ _ _ ih =>
    obtain ⟨body⟩ := ih
    exact ⟨⟨.lambda head body.proof, congrArg (NativeJudgement.lambda head) body.normal, body.count⟩⟩
  | @apply _ _ _ _ _ _ _ _ head _ _ selected _ chosen fnIH argIH =>
    obtain ⟨fn⟩ := fnIH
    obtain ⟨arg⟩ := argIH
    obtain ⟨actualFn⟩ := fn.product selected
    obtain ⟨actualArg⟩ := arg.coerce chosen
    refine ⟨⟨.apply head.tail actualFn.proof actualArg.proof, ?_, ?_⟩⟩
    · exact congr₂ (NativeJudgement.apply head.tail) actualFn.normal actualArg.normal
    · exact congr₂ (· + ·) actualFn.count actualArg.count
  | @pair _ _ _ _ _ _ _ tail _ _ _ _ _ _ _ leftAt _ rightAt leftIH rightIH =>
    obtain ⟨left⟩ := leftIH
    obtain ⟨right⟩ := rightIH
    obtain ⟨actualLeft⟩ := left.coerce leftAt
    obtain ⟨actualRight⟩ := right.coerce rightAt
    exact ⟨⟨.pair tail actualLeft.proof actualRight.proof,
      congr₂ (NativeJudgement.pair tail) actualLeft.normal actualRight.normal,
      congr₂ (· + ·) actualLeft.count actualRight.count⟩⟩
  | first _ selected ih =>
    obtain ⟨operand⟩ := ih
    obtain ⟨head, found, rfl⟩ := Option.map_eq_some_iff.mp selected
    obtain ⟨actual⟩ := operand.sum found
    exact ⟨⟨.first head.head actual.proof, congrArg (NativeJudgement.first head.head) actual.normal, actual.count⟩⟩
  | second _ selected ih =>
    obtain ⟨operand⟩ := ih
    obtain ⟨head, found, rfl⟩ := Option.map_eq_some_iff.mp selected
    obtain ⟨actual⟩ := operand.sum found
    exact ⟨⟨.second head.tail actual.proof, congrArg (NativeJudgement.second head.tail) actual.normal, actual.count⟩⟩
  | pathAbstract _ ih =>
    obtain ⟨body⟩ := ih
    exact ⟨⟨.path body.proof, congrArg NativeJudgement.path body.normal, body.count⟩⟩
  | @pathAt _ _ site _ _ _ _ _ formed _ _ _ _ _ _ _ boundary lowIH highIH bodyIH =>
    obtain ⟨low⟩ := lowIH
    obtain ⟨high⟩ := highIH
    obtain ⟨line⟩ := bodyIH
    obtain ⟨actualLow⟩ := low.coerce boundary.lowChecked
    obtain ⟨actualHigh⟩ := high.coerce boundary.highChecked
    obtain ⟨actualLine⟩ := line.coerce boundary.lineChecked
    let ends := Lexical.checkedEndpoints formed.expected.form boundary.low boundary.high
    let proofFor (side : Bool) : NativeJudgement true site (ends side) :=
      match side with | false => actualLow.proof | true => actualHigh.proof
    refine ⟨⟨.pathAt proofFor actualLine.proof boundary.fits, ?_, ?_⟩⟩
    · simp only [NativeJudgement.normalizeCuts, actualLine.normal, PathPremises.result, pathResult,
        SurfaceReading.ofDecorated, ParameterDecorated.read]
      congr
      funext side
      cases side
      · exact actualLow.normal
      · exact actualHigh.normal
    · simp only [NativeJudgement.explicitCuts, explicitCuts, proofFor, actualLow.count, actualHigh.count, actualLine.count]
  | pathApply _ selected ih =>
    obtain ⟨operand⟩ := ih
    exact operand.pathApply _ selected
  | @glue _ _ _ _ formed _ _ _ _ _ _ boundary baseIH faceIH =>
    obtain ⟨base⟩ := baseIH
    obtain ⟨face⟩ := faceIH
    obtain ⟨actualBase⟩ := base.coerce boundary.baseChecked
    obtain ⟨actualFace⟩ := face.coerce boundary.partChecked
    exact ⟨⟨.glue formed actualBase.proof actualFace.proof boundary.fits,
      congr₂ (fun base part => NativeJudgement.glue formed base part boundary.fits) actualBase.normal actualFace.normal,
      congr₂ (· + ·) actualBase.count actualFace.count⟩⟩
  | unglue _ selected ih =>
    obtain ⟨operand⟩ := ih
    exact operand.unglue selected
  | @compose _ _ arity _ _ _ _ guards walls ambient _ _ _ _ _ boundary capIH wallIH =>
    obtain ⟨cap⟩ := capIH
    obtain ⟨actualCap⟩ := cap.coerce boundary.capChecked
    have available (i : Fin arity) : Nonempty (ExactNativeTrace (.ofDecorated (boundary.walls i).term)
        (walls i).explicitCuts) := by
      obtain ⟨wall⟩ := wallIH i
      exact wall.coerce (boundary.wallsChecked i)
    let actual i := Classical.choice (available i)
    refine ⟨⟨.kan (fun i => (guards i).interpret) ambient.expected.form actualCap.proof
      (fun i => (actual i).proof) boundary.fits, ?_, ?_⟩⟩
    · simp only [NativeJudgement.normalizeCuts, actualCap.normal, KanPremises.result,
        SurfaceReading.ofDecorated, ParameterDecorated.read]
      congr
      funext i
      exact (actual i).normal
    · simp only [NativeJudgement.explicitCuts, explicitCuts, actualCap.count, funext fun i => (actual i).count]

/-- Native proofs at one telescope, with the actual result type and
section available as indices. A cut step fixes both indices. -/
structure NativeCutProof (scope : Telescope context count) where
  type : Small context
  member : Section type
  proof : NativeJudgement true scope member

namespace NativeCutProof

inductive Step : NativeCutProof scope → NativeCutProof scope → Prop where
  | atProof {type : Small context} {member : Section type}
      {first next : NativeJudgement true scope member} :
      InnermostCut first next → Step ⟨type, member, first⟩ ⟨type, member, next⟩

def ofReading (reading : SurfaceReading scope) : NativeCutProof scope :=
  ⟨reading.type, reading.member, reading.term.read.allowCuts⟩

def normalReading (input : NativeCutProof scope) : SurfaceReading scope :=
  .ofDecorated input.proof.normalizeCuts.quoteDecorated

theorem ofReading_normalReading (input : NativeCutProof scope) :
    ofReading input.normalReading = ⟨input.type, input.member, input.proof.normalizeCuts.allowCuts⟩ := by
  change NativeCutProof.mk input.type input.member
    input.proof.normalizeCuts.quoteDecorated.read.allowCuts = _
  rw [NativeJudgement.quoteDecorated_read]

theorem normalReading_ofReading (reading : SurfaceReading scope) : (ofReading reading).normalReading = reading := by
  cases reading with
  | mk type member term =>
    change SurfaceReading.ofDecorated term.read.allowCuts.normalizeCuts.quoteDecorated = _
    rw [NativeJudgement.normalizeCuts_allowCuts, ParameterDecorated.read_quoteDecorated]
    rfl

theorem Step.preserves_normalReading {first next : NativeCutProof scope} (step : Step first next) :
    first.normalReading = next.normalReading := by
  cases step with
  | atProof move => exact congrArg (fun term => SurfaceReading.ofDecorated term.quoteDecorated) move.normalize_eq

private theorem liftPath {type : Small context} {member : Section type}
    {first next : NativeJudgement true scope member} (path : ReductionPath InnermostCut first next) :
    ReductionPath Step ⟨type, member, first⟩ ⟨type, member, next⟩ := by
  induction path with
  | refl => exact .refl _
  | more step _ rest => exact .more (.atProof step) rest

theorem reaches_normalReading (proof : NativeCutProof scope) :
    ReductionPath Step proof (ofReading proof.normalReading) := by
  cases proof with
  | mk type member input =>
    rw [ofReading_normalReading]
    exact liftPath (InnermostCut.reaches_normal input)

theorem ofReading_terminal (reading : SurfaceReading scope) : ∀ next, ¬ Step (ofReading reading) next := by
  intro next step
  cases step with
  | atProof move =>
    exact ((InnermostCut.terminal_iff _).mpr (NativeJudgement.allowCuts_count _) _ move)

theorem path_preserves_normalReading {first next : NativeCutProof scope} (path : ReductionPath Step first next) :
    first.normalReading = next.normalReading := by
  induction path with
  | refl => rfl
  | more step _ rest => exact step.preserves_normalReading.trans rest

theorem join_iff_normalReading_eq {first next : NativeCutProof scope} :
    ReductionJoin Step first next ↔ first.normalReading = next.normalReading := by
  constructor
  · rintro ⟨_, left, right⟩
    exact (path_preserves_normalReading left).trans (path_preserves_normalReading right).symm
  · intro same
    exact ⟨ofReading first.normalReading, first.reaches_normalReading, same.symm ▸ next.reaches_normalReading⟩

end NativeCutProof

namespace ExactNativeTrace

def atProof {reading : SurfaceReading scope} {cuts : Nat} (trace : ExactNativeTrace reading cuts) :
    NativeCutProof scope :=
  ⟨reading.type, reading.member, trace.proof⟩

theorem normalReading_eq {reading : SurfaceReading scope} {cuts : Nat} (trace : ExactNativeTrace reading cuts) :
    trace.atProof.normalReading = reading := by
  have agrees := congrArg (fun term => SurfaceReading.ofDecorated term.quoteDecorated) trace.normal
  exact agrees.trans (by cases reading; simp only [ParameterDecorated.read_quoteDecorated]; rfl)

theorem reaches_compiled {reading : SurfaceReading scope} {cuts : Nat} (trace : ExactNativeTrace reading cuts) :
    ReductionPath NativeCutProof.Step trace.atProof (NativeCutProof.ofReading reading) := by
  simpa only [trace.normalReading_eq] using trace.atProof.reaches_normalReading

end ExactNativeTrace

private def decoratedOperand : ParameterSurface scope → Option (SurfaceReading scope)
  | .original _ => none
  | .decorated term => some (.ofDecorated term)

private theorem decoratedReading_injective {first next : SurfaceReading scope}
    (same : ParameterSurface.decorated first.term = ParameterSurface.decorated next.term) : first = next := by
  cases first
  cases next
  exact Option.some.inj (congrArg decoratedOperand same)

/-- For any two accepted source spellings, equality of the complete
compiler output is equivalent to a common reduct of their exact
native traces. The equivalence compares proof-relevant payloads as
well as the result formation and section. -/
theorem compile_eq_iff_native_join {host : Host} {decls : VariableDeclarations scope}
    {first next : CutSource scope decls} {left right : SurfaceReading scope}
    (leftAccepted : Derives host first left) (rightAccepted : Derives host next right)
    (firstTrace : ExactNativeTrace left first.explicitCuts) (nextTrace : ExactNativeTrace right next.explicitCuts) :
    compile host first = compile host next ↔ ReductionJoin NativeCutProof.Step firstTrace.atProof nextTrace.atProof := by
  rw [NativeCutProof.join_iff_normalReading_eq, firstTrace.normalReading_eq, nextTrace.normalReading_eq,
    compile, compile, leftAccepted.accepts, rightAccepted.accepts, Option.map_some, Option.map_some]
  exact ⟨fun same => decoratedReading_injective (Option.some.inj same),
    fun same => congrArg (fun read : SurfaceReading scope => some (ParameterSurface.decorated read.term)) same⟩

/-- Recoding a source substitution at any compatible position gives
two native executions which join at the compiler's precise output. -/
theorem ScriptEquivalent.native_join {host : Host} {decls : VariableDeclarations scope}
    {first next : CutSource scope decls} {reading : SurfaceReading scope}
    (equivalent : ScriptEquivalent first next) (accepted : Derives host first reading) :
    ∃ (firstTrace : ExactNativeTrace reading first.explicitCuts)
      (nextTrace : ExactNativeTrace reading next.explicitCuts),
      Derives host next reading ∧ ReductionJoin NativeCutProof.Step firstTrace.atProof nextTrace.atProof := by
  have nextAccepted := eliminate_reflects host next reading ((equivalent.eliminate_eq host).symm.trans accepted.accepts)
  obtain ⟨firstTrace⟩ := accepted.exactNativeTrace
  obtain ⟨nextTrace⟩ := nextAccepted.exactNativeTrace
  exact ⟨firstTrace, nextTrace, nextAccepted,
    (compile_eq_iff_native_join accepted nextAccepted firstTrace nextTrace).mp (equivalent.compile_eq host)⟩

/-- The two actual endpoint selectors of a declared Path can produce
different local type names while normalizing to one and the same native
proof, including the registry-selected conversion certificate. -/
theorem checked_endpoint_aliases_native_join :
    ∃ (host : Host) (decls : VariableDeclarations (Telescope.empty PresheafNat.terminal))
      (source first next : CutSource (Telescope.empty PresheafNat.terminal) decls)
      (reading : SurfaceReading (Telescope.empty PresheafNat.terminal))
      (firstTrace : ExactNativeTrace reading first.explicitCuts)
      (nextTrace : ExactNativeTrace reading next.explicitCuts),
      first ≠ next ∧ PrincipalRoot host source first ∧ PrincipalRoot host source next ∧
      Derives host first reading ∧ Derives host next reading ∧
      ReductionJoin NativeCutProof.Step firstTrace.atProof nextTrace.atProof := by
  obtain ⟨host, decls, source, _, firstStep, nextStep, _, expected, operand, selected,
    firstAt, nextAt, bodyAt, chosen⟩ := PrincipalPathPeakExample.exists_declared_endpoint_alias_peak
  have firstAccepted := Derives.ascribeBuilt firstAt bodyAt chosen
  have nextAccepted := Derives.ascribeBuilt nextAt bodyAt chosen
  obtain ⟨firstTrace⟩ := firstAccepted.exactNativeTrace
  obtain ⟨nextTrace⟩ := nextAccepted.exactNativeTrace
  refine ⟨host, decls, source, _, _, _, firstTrace, nextTrace, ?_,
    firstStep, nextStep, firstAccepted, nextAccepted, ?_⟩
  · intro same
    cases same
  · exact NativeCutProof.join_iff_normalReading_eq.mpr
      (firstTrace.normalReading_eq.trans nextTrace.normalReading_eq.symm)

/-- A genuine checked Path contraction preserves the inferred judgement
while changing the logical rule tree. Consequently an exact simulation
of that contraction must use a native computation step as well as
structural cut elimination. -/
theorem principalPath_not_native_join {host : Host} {decls : VariableDeclarations scope}
    {body : CutSource scope.dimension decls.dimensionExtension} {bodyRead : SurfaceReading scope.dimension}
    (bodyAt : Derives host body bodyRead) (position : BoundSides.Dimension scope.dimensionCount) :
    let move := principalPath bodyAt position
    ∀ (before : ExactNativeTrace move.before (.pathApply (.pathAbstract body) position : CutSource scope decls).explicitCuts)
      (after : ExactNativeTrace move.after (.cut (Lexical.SubstitutionContext.singleDimension decls position) body : CutSource scope decls).explicitCuts),
      ¬ ReductionJoin NativeCutProof.Step before.atProof after.atProof := by
  intro move before after joined
  have same := (before.normalReading_eq.symm.trans
    (NativeCutProof.join_iff_normalReading_eq.mp joined)).trans after.normalReading_eq
  have trees := congrArg (fun reading : SurfaceReading scope => reading.term.ruleTree) same
  change RuleTree.node .pathApply [RuleTree.node .path [bodyRead.term.ruleTree]] =
    (bodyRead.pull scope (DependentPaths.siteMap (DependentPaths.scopedPosition scope position))).term.ruleTree at trees
  rw [SurfaceReading.pull_tree] at trees
  have sizes := congrArg sizeOf trees
  simp only [RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at sizes
  omega

namespace NativeCutProof

open DependentPaths (Ambient Interval line computedEndpoints siteMap)

def inferredMember (input : NativeCutProof scope) : InferredMember context :=
  ⟨input.type, input.member, input.proof.formation⟩

/-- The native Path redex uses the computed endpoints of its own
proof body and applies that line at its actual interval coordinate. -/
def computedPathRedex {ambient : Ambient context} {value : Section ambient}
    (body : NativeJudgement false scope.dimension value) (position : Map context Interval) :
    NativeCutProof scope :=
  ⟨_, _, .pathApply body.formation (line (computedEndpoints value)) (.path body.allowCuts) position⟩

def computedPathCut {ambient : Ambient context} {value : Section ambient}
    (body : NativeJudgement false scope.dimension value) {position : Map context Interval}
    (code : MixedSubstitution.Code context scope.dimension (siteMap position)) : NativeCutProof scope :=
  ⟨_, _, NativeJudgement.substitute rfl code body.allowCuts⟩

/-- This principal step introduces the actual dimension substitution.
The existing innermost cut step then performs that substitution. -/
inductive ComputedPathBeta : NativeCutProof scope → NativeCutProof scope → Prop where
  | contract {ambient : Ambient context} {value : Section ambient}
      (body : NativeJudgement false scope.dimension value) (position : Map context Interval)
      (code : MixedSubstitution.Code context scope.dimension (siteMap position)) :
      ComputedPathBeta (computedPathRedex body position) (computedPathCut body code)

theorem ComputedPathBeta.preserves_inferredMember {first next : NativeCutProof scope}
    (step : ComputedPathBeta first next) : first.inferredMember = next.inferredMember := by
  cases step with
  | contract body position code =>
    let written := WrittenPosition.reflect scope position
    have same := (body.quoteDecorated.inferredPathBeta_exact written).symm
    have atPosition : written.interpret = position := WrittenPosition.interpret_reflect scope position
    have sameFormation : body.allowCuts.formation = body.formation := by
      rw [← body.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]
    simp only [ParameterDecorated.inferredMember, ParameterDecorated.inferredPathRedex, ParameterDecorated.read,
      NativeJudgement.formation, NativeJudgement.quoteDecorated_read,
      ParameterDecorated.pathBeta, ParameterDecorated.pull_formation] at same
    rw [atPosition] at same
    simpa only [computedPathRedex, computedPathCut, inferredMember, NativeJudgement.formation,
      sameFormation] using same

def PathComputation (first next : NativeCutProof scope) : Prop :=
  Step first next ∨ ComputedPathBeta first next

theorem PathComputation.preserves_inferredMember {first next : NativeCutProof scope}
    (step : PathComputation first next) : first.inferredMember = next.inferredMember := by
  rcases step with structural | computed
  · cases structural with
    | atProof move => exact congrArg (InferredMember.mk _ _) move.formation_eq
  · exact computed.preserves_inferredMember

/-- Structural steps spend cuts at a fixed logical tree size. A
computed Path contraction can add a cut because it removes the Path
introduction and application from the logical proof tree. -/
theorem pathComputation_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof scope => PathComputation first next) := by
  let rank := fun (proof : NativeCutProof scope) => (sizeOf proof.proof.tree, proof.proof.explicitCuts)
  refine Subrelation.wf ?_ (InvImage.wf rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  intro next first move
  rcases move with structural | computed
  · cases structural with
    | atProof edge =>
      change Prod.Lex (· < ·) (· < ·)
        (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
        (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
      rw [edge.tree_eq]
      exact Prod.Lex.right _ edge.decreases
  · cases computed with
    | contract body position code =>
      apply Prod.Lex.left
      change sizeOf body.allowCuts.tree <
        sizeOf (RuleTree.node .pathApply [RuleTree.node .path [body.allowCuts.tree]])
      simp only [RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
      omega

end NativeCutProof

/-- A source Path β step is simulated by its native head contraction
and the exact signed cut it creates. Either written endpoint also
admits its own independent schedule of structural cut contractions. -/
theorem principalPath_replays_native {host : Host} {decls : VariableDeclarations scope}
    {body : CutSource scope.dimension decls.dimensionExtension} {bodyRead : SurfaceReading scope.dimension}
    (bodyAt : Derives host body bodyRead) (position : BoundSides.Dimension scope.dimensionCount) :
    let move := principalPath bodyAt position
    ∀ (before : ExactNativeTrace move.before (.pathApply (.pathAbstract body) position : CutSource scope decls).explicitCuts),
      ReductionPath NativeCutProof.PathComputation before.atProof (NativeCutProof.ofReading move.after) := by
  intro move before
  let ctx := Lexical.SubstitutionContext.singleDimension decls position
  let actual := DependentPaths.scopedPosition scope position
  let written := WrittenPosition.ofScoped scope position
  let checked := bodyRead.term.read
  let cut := NativeCutProof.computedPathCut checked ctx.geometry.code
  have root : NativeCutProof.ComputedPathBeta (NativeCutProof.ofReading move.before) cut := by
    have literal : NativeCutProof.ofReading move.before = NativeCutProof.computedPathRedex checked actual := by
      change NativeCutProof.computedPathRedex checked written.interpret = NativeCutProof.computedPathRedex checked actual
      rw [WrittenPosition.interpret_scoped]
    rw [literal]
    exact .contract checked actual ctx.geometry.code
  have discharge : NativeCutProof.Step cut (NativeCutProof.ofReading move.after) := by
    have target : NativeCutProof.ofReading move.after =
        ⟨_, _, (checked.eliminateAlong scope ctx.geometry.map).allowCuts⟩ := by
      exact congrArg (fun proof => NativeCutProof.mk _ _ proof.allowCuts)
        (NativeJudgement.eliminateDecoratedAlong_read checked scope ctx.geometry.map)
    rw [target]
    exact .atProof (.contract ctx.geometry.code checked)
  exact (before.reaches_compiled.lift id (fun step => ReductionPath.single (.inl step))).trans
    (.more (.inr root) (.single (.inl discharge)))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
