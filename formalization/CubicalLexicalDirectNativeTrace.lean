import CubicalLexicalDirectContextualEquality
import CubicalLexicalDirectReductionContexts

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)

/-- Count actual substitution-rule occurrences before cut elimination.
Native local conversions are separate constructors and add no cut. -/
def explicitCuts : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {value : Section type} → NativeJudgement mode scope value → Nat
  | _, _, _, _, _, .supplied .. | _, _, _, _, _, .variable .. => 0
  | _, _, _, _, _, .substitute _ _ child => child.explicitCuts + 1
  | _, _, _, _, _, .lambda _ child | _, _, _, _, _, .first _ child | _, _, _, _, _, .second _ child
  | _, _, _, _, _, .convert _ _ child | _, _, _, _, _, .path child
  | _, _, _, _, _, .pathApply _ _ child _ | _, _, _, _, _, .unglue _ child => child.explicitCuts
  | _, _, _, _, _, .apply _ left right | _, _, _, _, _, .pair _ left right
  | _, _, _, _, _, .glue _ left right _ | _, _, _, _, _, .russell _ left right => left.explicitCuts + right.explicitCuts
  | _, _, _, _, _, .pathAt ends body _ => (ends false).explicitCuts + (ends true).explicitCuts + body.explicitCuts
  | _, _, _, _, _, .kan _ _ cap walls _ => cap.explicitCuts + LexicalRussell.Direct.CutSource.wallWeight (fun i => (walls i).explicitCuts)

/-- Regard a cut-free term as a native input. Every rule is kept and
no explicit substitution is introduced. -/
def allowCuts : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {value : Section type} → NativeJudgement false scope value → NativeJudgement true scope value
  | _, _, _, _, _, .supplied form member => .supplied form member
  | _, _, _, _, _, .variable scope index => .variable scope index
  | _, _, _, _, _, .substitute forbidden _ _ => nomatch forbidden
  | _, _, _, _, _, .lambda form child => .lambda form child.allowCuts
  | _, _, _, _, _, .apply form fn arg => .apply form fn.allowCuts arg.allowCuts
  | _, _, _, _, _, .pair form lhs rhs => .pair form lhs.allowCuts rhs.allowCuts
  | _, _, _, _, _, .first form child => .first form child.allowCuts
  | _, _, _, _, _, .second form child => .second form child.allowCuts
  | _, _, _, _, _, .convert form iso child => .convert form iso child.allowCuts
  | _, _, _, _, _, .path child => .path child.allowCuts
  | _, _, _, _, _, .pathAt ends body same => .pathAt (fun side => (ends side).allowCuts) body.allowCuts same
  | _, _, _, _, _, .pathApply family line child position => .pathApply family line child.allowCuts position
  | _, _, _, _, _, .kan guards form cap walls fits =>
    .kan guards form cap.allowCuts (fun i => (walls i).allowCuts) fits
  | _, _, _, _, _, .glue form base part fits => .glue form base.allowCuts part.allowCuts fits
  | _, _, _, _, _, .unglue form child => .unglue form child.allowCuts
  | _, _, _, _, _, .russell meaning code child => .russell meaning code.allowCuts child.allowCuts

private theorem allowCuts_eliminate_aux {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {value : Section type} (proof : NativeJudgement mode scope value) :
    ∀ disabled : mode = false, ((disabled ▸ proof : NativeJudgement false scope value).allowCuts).eliminate = disabled ▸ proof := by
  induction proof <;> intro disabled <;> try subst mode
  all_goals simp_all [allowCuts, eliminate]
  case substitute => contradiction
  case pathAt ends body fits endpoint bodyIH =>
    funext side
    cases side
    · exact endpoint.1
    · exact endpoint.2

theorem allowCuts_eliminate {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {value : Section type} (proof : NativeJudgement false scope value) :
    proof.allowCuts.eliminate = proof := allowCuts_eliminate_aux proof rfl

private theorem wallWeight_zero {arity : Nat} :
    LexicalRussell.Direct.CutSource.wallWeight (arity := arity) (fun _ => 0) = 0 := by
  induction arity with
  | zero => rfl
  | succ n ih => simp only [LexicalRussell.Direct.CutSource.wallWeight, ih, Nat.add_zero]

private theorem allowCuts_count_aux {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {value : Section type} (proof : NativeJudgement mode scope value) :
    ∀ disabled : mode = false, (disabled ▸ proof : NativeJudgement false scope value).allowCuts.explicitCuts = 0 := by
  induction proof <;> intro disabled <;> try subst mode
  all_goals try contradiction
  all_goals simp_all [allowCuts, explicitCuts, wallWeight_zero]

theorem allowCuts_count {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {value : Section type} (proof : NativeJudgement false scope value) :
    proof.allowCuts.explicitCuts = 0 := allowCuts_count_aux proof rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated

open ScheduledRussellProducts (Small)

/-- A decorated proof is recovered literally, including conversions,
written positions, and the dependent table of written walls. -/
theorem read_quoteDecorated {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {value : Section type} (term : ParameterDecorated scope value) :
    term.read.quoteDecorated = term := by
  induction term
  case pathApply form line child written position denotes childIH =>
    subst position
    simp [read, NativeJudgement.quoteDecorated, childIH, WrittenPosition.reflect_interpret]
  case compose faces written denotes _ form _ _ cap walls fit capIH wallIH =>
    subst faces
    have guards : (fun i => WrittenFace.reflect _ (written i).interpret) = written :=
      funext fun i => WrittenFace.reflect_interpret (written i)
    simp_all [read, NativeJudgement.quoteDecorated]
  all_goals simp_all [read, NativeJudgement.quoteDecorated]
  case pathAbstractAt ends body fits endpoint bodyIH =>
    funext side
    cases side
    · exact endpoint.1
    · exact endpoint.2

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open NativeJudgement (RuleTree)
open ScheduledRussellProducts (Small)

def explicitCuts : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Nat
  | _, _, _, _, .ascribe .. | _, _, _, _, .ascribeCode ..
  | _, _, _, _, .name .. | _, _, _, _, .variable .. => 0
  | _, _, _, _, .cut _ child => child.explicitCuts + 1
  | _, _, _, _, .ascribeBuilt _ child | _, _, _, _, .ascribeBuiltCode _ child
  | _, _, _, _, .lambda _ child | _, _, _, _, .first child | _, _, _, _, .second child
  | _, _, _, _, .pathAbstract child | _, _, _, _, .pathApply child _ | _, _, _, _, .unglue child => child.explicitCuts
  | _, _, _, _, .apply left right | _, _, _, _, .pair _ _ left right
  | _, _, _, _, .glue _ left right => left.explicitCuts + right.explicitCuts
  | _, _, _, _, .pathAt _ lower upper body => lower.explicitCuts + upper.explicitCuts + body.explicitCuts
  | _, _, _, _, .compose _ cap _ walls => cap.explicitCuts + wallWeight (fun i => (walls i).explicitCuts)

/-- A native proof of the actual inferred member retaining the logical
rule tree and all explicitly written substitution occurrences. -/
structure NativeTrace {context : Presheaf.{0}} (scope : Telescope context count)
    (inferred : InferredMember context) (shape : RuleTree) (cuts : Nat) where
  proof : NativeJudgement true scope inferred.member
  formation : proof.formation = inferred.formation
  tree : proof.tree = shape
  cutCount : proof.explicitCuts = cuts

namespace NativeTrace

variable {context : Presheaf.{0}} {scope : Telescope context count} {cuts : Nat}

abbrev OfReading (reading : SurfaceReading scope) (cuts : Nat) :=
  NativeTrace scope reading.inferredMember reading.term.ruleTree cuts

def fromDecorated (reading : SurfaceReading scope) : OfReading reading 0 :=
  let proof := reading.term.read
  ⟨proof.allowCuts, proof.allowCuts.eliminate_formation.symm.trans
      (congrArg NativeJudgement.formation proof.allowCuts_eliminate),
    proof.allowCuts.eliminate_tree.symm.trans
      ((congrArg NativeJudgement.tree proof.allowCuts_eliminate).trans reading.term.read_tree),
    proof.allowCuts_count⟩

def transport {first next : InferredMember context} {before after : RuleTree}
    (prior : NativeTrace scope first before cuts) (same : first = next) (tree : before = after) :
    NativeTrace scope next after cuts := by
  subst next
  subst after
  exact prior

def expose {reading : SurfaceReading scope} (prior : OfReading reading cuts) : OfReading reading.expose cuts :=
  let rebuilt := reading.formation.rebuild (Map.identityMap context)
  let iso := rebuilt.comparison.identityIso
  let inverse : FibrantIso reading.type rebuilt.value :=
    ⟨iso.backward, iso.forward, iso.forward_backward, iso.backward_forward,
      iso.backward_preserves, iso.forward_preserves⟩
  ⟨.convert rebuilt.tree inverse prior.proof, rfl, prior.tree, prior.cutCount⟩

theorem coerce {first : SurfaceReading scope} (prior : OfReading first cuts)
    {registry : Conversions} {type : Small context} {form : Derivation context type} {out : SurfaceAt scope form}
    (checked : first.coerce registry form = some out) :
    Nonempty (OfReading (.ofDecorated out.term) cuts) := by
  obtain ⟨iso, _, rfl⟩ := (first.coerce_exact registry form out).mp checked
  exact ⟨⟨.convert form iso prior.proof, rfl, prior.tree, prior.cutCount⟩⟩

def decode {read : Reading context} {out : SurfaceAt scope read.formed.expected.form}
    (prior : OfReading (.ofDecorated out.term) cuts) :
    OfReading (.ofDecorated (read.atDecodedFormation out).term) cuts :=
  let iso := cast (congrArg (FibrantIso read.formed.expected.type) read.decodes.symm)
    (FibrantIso.identity read.formed.expected.type)
  ⟨.convert read.asType.form iso prior.proof, rfl, prior.tree, prior.cutCount⟩

theorem product {reading : SurfaceReading scope} (prior : OfReading reading cuts)
    {actual : SurfaceReading.ProductHead scope} (selected : reading.productHead = some actual) :
    Nonempty (OfReading (.ofDecorated actual.term) cuts) := by
  have spelt : actual.term.inferredMember = actual.inferredMember :=
    congrArg (InferredMember.mk _ actual.member) actual.formation
  have tree := reading.productHead_tree selected
  rcases reading.productHead_exact selected with direct | rebuilt
  · exact ⟨prior.transport ((spelt.trans direct).symm) tree.symm⟩
  · exact ⟨prior.expose.transport ((spelt.trans rebuilt).symm) (tree.trans reading.expose_tree.symm).symm⟩

theorem sum {reading : SurfaceReading scope} (prior : OfReading reading cuts)
    {actual : SurfaceReading.SumHead scope} (selected : reading.sumHead = some actual) :
    Nonempty (OfReading (.ofDecorated actual.term) cuts) := by
  have spelt : actual.term.inferredMember = actual.inferredMember :=
    congrArg (InferredMember.mk _ actual.member) actual.formation
  have tree := reading.sumHead_tree selected
  rcases reading.sumHead_exact selected with direct | rebuilt
  · exact ⟨prior.transport ((spelt.trans direct).symm) tree.symm⟩
  · exact ⟨prior.expose.transport ((spelt.trans rebuilt).symm) (tree.trans reading.expose_tree.symm).symm⟩

private theorem pathHead {type : Small context} (form : Derivation context type) (member : Section type)
    {shape : RuleTree} (prior : NativeTrace scope ⟨type, member, form⟩ shape cuts)
    (position : Map context DependentPaths.Interval) {result : Typed scope}
    (check : Typed.readPathAt scope position form member = some result) :
    Nonempty (NativeTrace scope result.inferredMember (.node .pathApply [shape]) cuts) := by
  cases form <;> try contradiction
  case path family line =>
    cases Option.some.inj check
    exact ⟨⟨.pathApply family line prior.proof position, rfl, by simp only [NativeJudgement.tree, prior.tree],
      prior.cutCount⟩⟩

theorem pathApply {reading result : SurfaceReading scope} (prior : OfReading reading cuts)
    (position : BoundSides.Dimension scope.dimensionCount) (checked : reading.pathApplyScoped position = some result) :
    Nonempty (OfReading result cuts) := by
  let written := WrittenPosition.ofScoped scope position
  have same := reading.pathApply_recheck written (prior := reading.inferredMember.restore scope) rfl
  change reading.pathApply written = some result at checked
  rw [checked, Option.map_some] at same
  have tree := reading.pathApply_tree written checked
  unfold Typed.pathApplyWritten at same
  change some result.inferredMember = (match Typed.readPathAt scope written.interpret reading.formation reading.member with
    | some hit => some hit
    | none => Typed.readPathAt scope written.interpret reading.expose.formation
        (reading.member.rebuilt reading.formation (Map.identityMap context))).map Typed.inferredMember at same
  rw [← reading.expose_member] at same
  cases visible : Typed.readPathAt scope written.interpret reading.formation reading.member with
  | some hit =>
    rw [visible, Option.map_some] at same
    obtain ⟨trace⟩ := pathHead reading.formation reading.member prior written.interpret visible
    exact ⟨trace.transport (Option.some.inj same.symm) tree.symm⟩
  | none =>
    rw [visible] at same
    obtain ⟨hit, atHead, equal⟩ := Option.map_eq_some_iff.mp same.symm
    obtain ⟨trace⟩ := pathHead reading.expose.formation reading.expose.member prior.expose written.interpret atHead
    exact ⟨trace.transport equal ((congrArg (fun t => RuleTree.node .pathApply [t]) reading.expose_tree).trans tree.symm)⟩

private theorem glueHead {type : Small context} (form : Derivation context type) (member : Section type)
    {shape : RuleTree} (prior : NativeTrace scope ⟨type, member, form⟩ shape cuts) {result : Typed scope}
    (check : Typed.readGlueHead scope form member = some result) :
    Nonempty (NativeTrace scope result.inferredMember (.node .unglue [shape]) cuts) := by
  cases form <;> try contradiction
  case glue base part extension =>
    cases Option.some.inj check
    exact ⟨⟨.unglue ⟨_, base, part, extension⟩ prior.proof, rfl, by simp only [NativeJudgement.tree, prior.tree],
      prior.cutCount⟩⟩

theorem unglue {reading result : SurfaceReading scope} (prior : OfReading reading cuts)
    (checked : reading.unglue = some result) :
    Nonempty (OfReading result cuts) := by
  have same := reading.unglue_recheck (prior := reading.inferredMember.restore scope) rfl
  rw [checked, Option.map_some] at same
  have tree := reading.unglue_tree checked
  unfold Typed.unglueValue at same
  change some result.inferredMember = (match Typed.readGlueHead scope reading.formation reading.member with
    | some hit => some hit
    | none => Typed.readGlueHead scope reading.expose.formation
        (reading.member.rebuilt reading.formation (Map.identityMap context))).map Typed.inferredMember at same
  rw [← reading.expose_member] at same
  cases visible : Typed.readGlueHead scope reading.formation reading.member with
  | some hit =>
    rw [visible, Option.map_some] at same
    obtain ⟨trace⟩ := glueHead reading.formation reading.member prior visible
    exact ⟨trace.transport (Option.some.inj same.symm) tree.symm⟩
  | none =>
    rw [visible] at same
    obtain ⟨hit, atHead, equal⟩ := Option.map_eq_some_iff.mp same.symm
    obtain ⟨trace⟩ := glueHead reading.expose.formation reading.expose.member prior.expose atHead
    exact ⟨trace.transport equal ((congrArg (fun t => RuleTree.node .unglue [t]) reading.expose_tree).trans tree.symm)⟩

end NativeTrace

set_option backward.isDefEq.respectTransparency false in
/-- Replay the structure of an accepted source derivation in the
native calculus with cuts enabled. In particular every source cut
becomes a native substitution using its stored context code. -/
theorem Derives.nativeTrace {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {input : CutSource scope decls} {reading : SurfaceReading scope}
    (accepted : Derives host input reading) : Nonempty (NativeTrace.OfReading reading input.explicitCuts) := by
  induction accepted with
  | ascribe _ _ => exact ⟨NativeTrace.fromDecorated _⟩
  | ascribeCode _ _ => exact ⟨NativeTrace.fromDecorated _⟩
  | name _ => exact ⟨NativeTrace.fromDecorated _⟩
  | «variable» _ _ => exact ⟨NativeTrace.fromDecorated _⟩
  | ascribeBuilt _ _ chosen ih =>
    obtain ⟨prior⟩ := ih
    exact prior.coerce chosen
  | ascribeBuiltCode _ _ chosen ih =>
    obtain ⟨prior⟩ := ih
    obtain ⟨converted⟩ := prior.coerce chosen
    exact ⟨converted.decode⟩
  | @cut ctx term original _ ih =>
    obtain ⟨prior⟩ := ih
    let pulled := NativeJudgement.substitute (newScope := ctx.target) rfl ctx.geometry.code prior.proof
    have native : NativeTrace ctx.target
        ⟨_, original.member.pull ctx.geometry.map, .pull original.formation ctx.geometry.map⟩
        original.term.ruleTree (term.explicitCuts + 1) :=
      ⟨pulled, congrArg (fun form => Derivation.pull form ctx.geometry.map) prior.formation,
        prior.tree, congrArg (· + 1) prior.cutCount⟩
    exact ⟨native.transport (original.pull_reading ctx.target ctx.geometry.map).symm
      (original.pull_tree ctx.target ctx.geometry.map).symm⟩
  | @lambda _ _ _ _ _ head _ _ _ ih =>
    obtain ⟨body⟩ := ih
    exact ⟨⟨.lambda head body.proof, congrArg (Derivation.pi head) body.formation,
      by simpa [NativeJudgement.tree, SurfaceReading.ofDecorated, ParameterDecorated.ruleTree] using
        congrArg (fun t => RuleTree.node .lambda [t]) body.tree, body.cutCount⟩⟩
  | @apply _ _ _ _ _ _ _ _ head _ _ selected _ chosen fnIH argIH =>
    obtain ⟨fn⟩ := fnIH
    obtain ⟨arg⟩ := argIH
    obtain ⟨actualFn⟩ := fn.product selected
    obtain ⟨actualArg⟩ := arg.coerce chosen
    exact ⟨⟨.apply head.tail actualFn.proof actualArg.proof, rfl,
      by simp [NativeJudgement.tree, SurfaceReading.ProductHead.applyExact, SurfaceReading.ofDecorated,
        ParameterDecorated.ruleTree, actualFn.tree, actualArg.tree],
      by simp only [NativeJudgement.explicitCuts, explicitCuts, actualFn.cutCount, actualArg.cutCount]⟩⟩
  | @pair _ _ _ _ _ _ _ tail _ _ _ _ _ _ _ leftAt _ rightAt leftIH rightIH =>
    obtain ⟨left⟩ := leftIH
    obtain ⟨right⟩ := rightIH
    obtain ⟨actualLeft⟩ := left.coerce leftAt
    obtain ⟨actualRight⟩ := right.coerce rightAt
    exact ⟨⟨.pair tail actualLeft.proof actualRight.proof, congrArg (fun d => Derivation.sigma d tail) actualLeft.formation,
      by simp [NativeJudgement.tree, SurfaceReading.ofDecorated, ParameterDecorated.ruleTree, actualLeft.tree, actualRight.tree],
      by simp only [NativeJudgement.explicitCuts, explicitCuts, actualLeft.cutCount, actualRight.cutCount]⟩⟩
  | first _ selected ih =>
    obtain ⟨operand⟩ := ih
    obtain ⟨head, found, rfl⟩ := Option.map_eq_some_iff.mp selected
    obtain ⟨actual⟩ := operand.sum found
    exact ⟨⟨.first head.head actual.proof, rfl,
      by simp [NativeJudgement.tree, SurfaceReading.SumHead.firstExact, SurfaceReading.ofDecorated,
        ParameterDecorated.ruleTree, actual.tree],
      actual.cutCount⟩⟩
  | second _ selected ih =>
    obtain ⟨operand⟩ := ih
    obtain ⟨head, found, rfl⟩ := Option.map_eq_some_iff.mp selected
    obtain ⟨actual⟩ := operand.sum found
    exact ⟨⟨.second head.tail actual.proof, rfl,
      by simp [NativeJudgement.tree, SurfaceReading.SumHead.secondExact, SurfaceReading.ofDecorated,
        ParameterDecorated.ruleTree, actual.tree],
      actual.cutCount⟩⟩
  | pathAbstract _ ih =>
    obtain ⟨body⟩ := ih
    exact ⟨⟨.path body.proof, congrArg (fun form => DependentPaths.formPath form _) body.formation,
      by simp [NativeJudgement.tree, SurfaceReading.ofDecorated, ParameterDecorated.ruleTree, body.tree], body.cutCount⟩⟩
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
    exact ⟨⟨.pathAt proofFor actualLine.proof boundary.fits,
      congrArg (fun form => DependentPaths.formPath form ends) actualLine.formation,
      by simp [NativeJudgement.tree, CutBoundary.PathPremises.result, CutBoundary.pathResult, proofFor,
        SurfaceReading.ofDecorated, ParameterDecorated.ruleTree, actualLow.tree, actualHigh.tree, actualLine.tree],
      by simp [NativeJudgement.explicitCuts, explicitCuts, proofFor,
        actualLow.cutCount, actualHigh.cutCount, actualLine.cutCount]⟩⟩
  | pathApply _ selected ih =>
    obtain ⟨operand⟩ := ih
    exact operand.pathApply _ selected
  | @glue _ _ _ _ formed _ _ _ _ _ _ boundary baseIH faceIH =>
    obtain ⟨base⟩ := baseIH
    obtain ⟨face⟩ := faceIH
    obtain ⟨actualBase⟩ := base.coerce boundary.baseChecked
    obtain ⟨actualFace⟩ := face.coerce boundary.partChecked
    exact ⟨⟨.glue formed actualBase.proof actualFace.proof boundary.fits, rfl,
      by rw [boundary.result_tree]; simp only [NativeJudgement.tree, actualBase.tree, actualFace.tree, SurfaceReading.ofDecorated],
      by simp only [NativeJudgement.explicitCuts, explicitCuts, actualBase.cutCount, actualFace.cutCount]⟩⟩
  | unglue _ selected ih =>
    obtain ⟨operand⟩ := ih
    exact operand.unglue selected
  | @compose _ _ arity _ _ _ _ guards walls ambient _ _ _ _ _ boundary capIH wallIH =>
    obtain ⟨cap⟩ := capIH
    obtain ⟨actualCap⟩ := cap.coerce boundary.capChecked
    have available (i : Fin arity) : Nonempty (NativeTrace.OfReading (.ofDecorated (boundary.walls i).term)
        (walls i).explicitCuts) := by
      obtain ⟨wall⟩ := wallIH i
      exact wall.coerce (boundary.wallsChecked i)
    let actual i := Classical.choice (available i)
    exact ⟨⟨.kan (fun i => (guards i).interpret) ambient.expected.form actualCap.proof (fun i => (actual i).proof)
      boundary.fits, rfl,
      by rw [boundary.result_tree]; simp only [NativeJudgement.tree, actualCap.tree, (funext fun i => (actual i).tree),
        SurfaceReading.ofDecorated],
      by simp only [NativeJudgement.explicitCuts, explicitCuts, actualCap.cutCount,
        (funext fun i => (actual i).cutCount)]⟩⟩

/-- Erase cuts only after rebuilding the original accepted syntax as
a native proof with explicit cuts. Reification returns an actual
cut-free proof at the same section and literal formation. -/
theorem Derives.cutFreeNativeReadback {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {input : CutSource scope decls} {reading : SurfaceReading scope}
    (accepted : Derives host input reading) :
    ∃ (source : NativeTrace.OfReading reading input.explicitCuts) (normal : ParameterDecorated scope reading.member),
      normal.read = source.proof.eliminate ∧ normal.read.quoteDecorated = normal ∧
      normal.inferredMember = reading.inferredMember ∧ normal.ruleTree = reading.term.ruleTree := by
  obtain ⟨source⟩ := accepted.nativeTrace
  let normal := source.proof.eliminateDecorated
  exact ⟨source, normal, source.proof.eliminateDecorated_read, normal.read_quoteDecorated,
    congrArg (InferredMember.mk reading.type reading.member)
      ((congrArg NativeJudgement.formation source.proof.eliminateDecorated_read).trans
        (source.proof.eliminate_formation.trans source.formation)),
    (normal.read_tree.symm.trans
      (congrArg NativeJudgement.tree source.proof.eliminateDecorated_read)).trans
        (source.proof.eliminate_tree.trans source.tree)⟩

/-- The proof-produced normal syntax has the same interpretation as
the original successful compiler output in every receiving registry. -/
theorem compile_via_native_cut_elimination {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {input : CutSource scope decls} {ordinary : ParameterSurface scope}
    (accepted : compile host input = some ordinary) :
    ∃ (reading : SurfaceReading scope) (source : NativeTrace.OfReading reading input.explicitCuts)
      (normal : ParameterDecorated scope reading.member),
      eliminate host input = some reading ∧ normal.read = source.proof.eliminate ∧
      normal.ruleTree = ordinary.ruleTree ∧
      ∀ receiver, (ParameterSurface.decorated normal).infer receiver = ordinary.infer receiver := by
  obtain ⟨inputReading, checked, rfl⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨source, normal, read, _, exactRead, tree⟩ :=
    (eliminate_reflects host input inputReading checked).cutFreeNativeReadback
  exact ⟨inputReading, source, normal, checked, read, tree, fun _ => congrArg some exactRead⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
