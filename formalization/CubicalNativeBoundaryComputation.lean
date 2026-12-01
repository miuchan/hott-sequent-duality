import CubicalNativeDeclaredPathComputation
import CubicalNativePathReplayConservativity

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open SimpleFunctions (ReductionPath)
open CutBoundary (GluePremises KanPremises KanOperands FullWall upperWallCut upperWallFrame)
open DependentPaths (endpointSite)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

namespace NativeCutProof

def glueRedex (formed : DependentGlue.Formation context)
    {whole : Section formed.input.base} {side : Section formed.input.part}
    (base : NativeJudgement false scope whole)
    (part : NativeJudgement false (.face scope formed.input.face) side)
    (valid : DependentGlue.Compatible formed.input whole side) : NativeCutProof scope :=
  ⟨_, _, .unglue formed (.glue formed base.allowCuts part.allowCuts valid)⟩

/-- Head steps inspect the actual Glue introduction. In the identity
case the checked base conversion was the identity at its own formation. -/
inductive GlueBeta : NativeCutProof scope → NativeCutProof scope → Prop where
  | checked (formed : DependentGlue.Formation context)
      {whole : Section formed.input.base} {side : Section formed.input.part}
      (base : NativeJudgement false scope whole)
      (part : NativeJudgement false (.face scope formed.input.face) side)
      (valid : DependentGlue.Compatible formed.input whole side)
      (selected : base.formation = formed.base) :
      GlueBeta (glueRedex formed base part valid) ⟨_, whole, base.allowCuts⟩
  | identity (formed : DependentGlue.Formation context)
      {whole : Section formed.input.base} {side : Section formed.input.part}
      (base : NativeJudgement false scope whole)
      (part : NativeJudgement false (.face scope formed.input.face) side)
      (valid : DependentGlue.Compatible formed.input (convert (FibrantIso.identity _) whole) side)
      (selected : base.formation = formed.base) :
      GlueBeta (glueRedex formed (.convert formed.base (FibrantIso.identity _) base) part valid)
        ⟨_, whole, base.allowCuts⟩

theorem GlueBeta.preserves_inferredMember {first next : NativeCutProof scope} (step : GlueBeta first next) :
    first.inferredMember = next.inferredMember := by
  cases step with
  | checked formed base part valid selected | identity formed base part valid selected =>
    have sameFormation : base.allowCuts.formation = base.formation := by
      rw [← base.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]
    simp only [inferredMember, glueRedex, NativeJudgement.formation, sameFormation, selected]
    exact congrArg (fun member => InferredMember.mk _ member formed.base)
      (section_eq_of_member (DependentGlue.unglue_beta formed.input formed.extension _ _ valid))

theorem GlueBeta.treeSize_lt {first next : NativeCutProof scope} (step : GlueBeta first next) :
    sizeOf next.proof.tree < sizeOf first.proof.tree := by
  cases step <;>
    simp only [glueRedex, NativeJudgement.allowCuts, NativeJudgement.tree,
      NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;> omega

end NativeCutProof

section GlueReplay

variable {host : Host} {formed : DependentGlue.Formation context}
  {base : CutSource scope decls}
  {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
  {whole : SurfaceReading scope} {localPart : SurfaceReading (.face scope formed.input.face)}

theorem unglueGlue_replays_native (boundary : GluePremises host.lexical formed whole localPart)
    {baseCode : Expr .formation count scope.dimensionCount} {metadata}
    (baseType : Forms host scope decls baseCode ⟨⟨formed.input.base, formed.base⟩, metadata⟩)
    (baseAt : Derives host base whole) (partAt : Derives host part localPart) :
    let move := CutBoundary.unglueGlue boundary baseType baseAt partAt
    ∀ (trace : ExactNativeTrace move.before (.unglue (.glue formed base part) : CutSource scope decls).explicitCuts),
      ReductionPath (fun left right => NativeCutProof.Step left right ∨ NativeCutProof.GlueBeta left right)
        trace.atProof (NativeCutProof.ofReading move.after) := by
  intro move trace
  have native : NativeCutProof.GlueBeta (NativeCutProof.ofReading move.before) (NativeCutProof.ofReading move.after) :=
    .checked formed boundary.whole.term.read boundary.localPart.term.read boundary.fits boundary.whole.formation
  exact (trace.reaches_compiled.lift id (fun step => .single (.inl step))).trans (.single (.inr native))

theorem unglueGlueIdentity_replays_native {exactBase : SurfaceAt scope formed.base}
    (boundary : GluePremises host.lexical formed (.ofDecorated exactBase.term) localPart)
    (baseAt : Derives host base (.ofDecorated exactBase.term)) (partAt : Derives host part localPart)
    (identity : host.lexical.conversions.query exactBase.term.read.formation formed.base =
      some (FibrantIso.identity formed.input.base)) :
    let move := CutBoundary.unglueGlueIdentity boundary baseAt partAt identity
    ∀ (trace : ExactNativeTrace move.before (.unglue (.glue formed base part) : CutSource scope decls).explicitCuts),
      ReductionPath (fun left right => NativeCutProof.Step left right ∨ NativeCutProof.GlueBeta left right)
        trace.atProof (NativeCutProof.ofReading move.after) := by
  intro move trace
  let idBase : SurfaceAt scope formed.base :=
    ⟨_, .convert formed.base (FibrantIso.identity _) exactBase.term, rfl⟩
  have picked := ((SurfaceReading.ofDecorated exactBase.term).coerce_exact _ _ idBase).mpr ⟨_, identity, rfl⟩
  have exactSelection : boundary.whole = idBase := Option.some.inj (boundary.baseChecked.symm.trans picked)
  have native : NativeCutProof.GlueBeta (NativeCutProof.ofReading move.before) (NativeCutProof.ofReading move.after) := by
    change NativeCutProof.GlueBeta (NativeCutProof.glueRedex formed boundary.whole.term.read
      boundary.localPart.term.read boundary.fits) (NativeCutProof.ofReading (.ofDecorated exactBase.term))
    have lift (checked : SurfaceAt scope formed.base)
        (fit : DependentGlue.Compatible formed.input checked.member boundary.localPart.member)
        (equal : checked = idBase) :
        NativeCutProof.GlueBeta (NativeCutProof.glueRedex formed checked.term.read boundary.localPart.term.read fit)
          (NativeCutProof.ofReading (.ofDecorated exactBase.term)) := by
      subst checked
      exact .identity formed exactBase.term.read boundary.localPart.term.read fit exactBase.formation
    exact lift boundary.whole boundary.fits exactSelection
  exact (trace.reaches_compiled.lift id (fun step => .single (.inl step))).trans (.single (.inr native))

end GlueReplay

namespace NativeCutProof

def fullKanCut (decls : VariableDeclarations scope) {host : Host}
    {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
    {cap : SurfaceReading scope} {box : KanOperands scope}
    (checked : KanPremises host.lexical ambient cap box)
    (index : Fin box.arity) (full : FullWall (box.guards index)) : NativeCutProof scope :=
  let cut := upperWallCut decls (box.guards index) full
  let comparison := upperWallFrame decls (box.guards index) full ambient.expected.type
  ⟨_, _, .convert (.pull ambient.expected.form (endpointSite context true)) comparison.identityIso
    (.substitute rfl cut.geometry.code (checked.walls index).term.read.allowCuts)⟩

/-- Contract the actual checked whole wall through its upper cut.
The native target retains the canonical pullback comparison. -/
inductive KanFullBeta : NativeCutProof scope → NativeCutProof scope → Prop where
  | contract (decls : VariableDeclarations scope) {host : Host}
      {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
      {cap : SurfaceReading scope} {box : KanOperands scope}
      (checked : KanPremises host.lexical ambient cap box)
      (index : Fin box.arity) (full : FullWall (box.guards index)) :
      KanFullBeta (ofReading checked.result) (fullKanCut decls checked index full)

theorem KanFullBeta.preserves_inferredMember {first next : NativeCutProof scope} (step : KanFullBeta first next) :
    first.inferredMember = next.inferredMember := by
  cases step with
  | contract decls checked index full =>
    exact congrArg (fun member => InferredMember.mk _ member (.pull _ (endpointSite context true)))
      (checked.upperWall_member (decls := decls) index full).symm

theorem KanFullBeta.treeSize_lt {first next : NativeCutProof scope} (step : KanFullBeta first next) :
    sizeOf next.proof.tree < sizeOf first.proof.tree := by
  cases step with
  | contract decls checked index full =>
    change sizeOf ((checked.walls index).term.read.allowCuts.tree) <
      sizeOf (NativeJudgement.RuleTree.node .kan
        (checked.lower.term.read.allowCuts.tree :: List.ofFn (fun i => (checked.walls i).term.read.allowCuts.tree)))
    have inTable : (checked.walls index).term.read.allowCuts.tree ∈
        List.ofFn (fun i => (checked.walls i).term.read.allowCuts.tree) :=
      List.mem_ofFn.mpr ⟨index, rfl⟩
    have smaller := List.sizeOf_lt_of_mem inTable
    simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec]
    omega

def gluePackedRoots : PackedRoots := ⟨GlueBeta⟩

def kanFullPackedRoots : PackedRoots := ⟨KanFullBeta⟩

def boundaryPrincipalRoots : NativeJudgement.RootRelation :=
  principalRoots.union (gluePackedRoots.align.union kanFullPackedRoots.align)

abbrev ContextualBoundaryComputation := ContextualComputation (scope := scope) boundaryPrincipalRoots

theorem GlueBeta.contextual {first next : NativeCutProof scope} (step : GlueBeta first next) :
    ContextualBoundaryComputation first next :=
  .inr ((gluePackedRoots.compatible step step.preserves_inferredMember).weakenRoots
    (larger := boundaryPrincipalRoots) (fun move => .inr (.inl move)))

theorem KanFullBeta.contextual {first next : NativeCutProof scope} (step : KanFullBeta first next) :
    ContextualBoundaryComputation first next :=
  .inr ((kanFullPackedRoots.compatible step step.preserves_inferredMember).weakenRoots
    (larger := boundaryPrincipalRoots) (fun move => .inr (.inr move)))

theorem boundaryComputation_of_principal {first next : NativeCutProof scope}
    (move : ContextualPrincipalComputation first next) : ContextualBoundaryComputation first next :=
  move.elim Or.inl (fun head => .inr (head.weakenRoots (larger := boundaryPrincipalRoots) fun step => .inl step))

theorem boundaryPrincipalRoots_preservesFormation : boundaryPrincipalRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation principalRoots_preservesFormation
    (NativeJudgement.RootRelation.union_preservesFormation
      (gluePackedRoots.align_preservesFormation GlueBeta.preserves_inferredMember)
      (kanFullPackedRoots.align_preservesFormation KanFullBeta.preserves_inferredMember))

theorem boundaryPrincipalRoots_decreasesTree : boundaryPrincipalRoots.DecreasesTree :=
  NativeJudgement.RootRelation.union_decreasesTree principalRoots_decreasesTree
    (NativeJudgement.RootRelation.union_decreasesTree
      (gluePackedRoots.align_decreasesTree GlueBeta.treeSize_lt)
      (kanFullPackedRoots.align_decreasesTree KanFullBeta.treeSize_lt))

theorem contextualBoundaryComputation_preserves_inferredMember {first next : NativeCutProof scope}
    (step : ContextualBoundaryComputation first next) : first.inferredMember = next.inferredMember :=
  contextualComputation_preserves_inferredMember boundaryPrincipalRoots_preservesFormation step

theorem contextualBoundaryComputation_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof scope => ContextualBoundaryComputation first next) :=
  contextualComputation_stronglyNormalizing boundaryPrincipalRoots_decreasesTree

end NativeCutProof

section KanReplay

variable {host : Host}
  {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
  {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
  {capCode : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
  {walls : (i : Fin arity) → CutSource (.dimension (.face scope (guards i).interpret.face))
    (decls.faceExtension (guards i).interpret.face).dimensionExtension}
  {cap : SurfaceReading scope}
  {sides : (i : Fin arity) → SurfaceReading (.dimension (.face scope (guards i).interpret.face))}

theorem kanFullFace_replays_native
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (capAt : Derives host capCode cap) (wallsAt : ∀ i, Derives host (walls i) (sides i))
    (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, sides⟩)
    (index : Fin arity) (full : FullWall (guards index))
    {wallType : Expr .formation count (scope.dimensionCount + 1)}
    {upperType : Expr .formation count scope.dimensionCount} {wallMetadata upperMetadata}
    (wallTypeAt : Forms host (.dimension (.face scope (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension wallType
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallMetadata⟩)
    (upperTypeAt : Forms host scope decls upperType
      ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, upperMetadata⟩)
    (offered : host.lexical.conversions.query
      (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval)
        (upperWallCut decls (guards index) full).geometry.map)
      (.pull ambient.expected.form (endpointSite context true)) =
      some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso) :
    let move := CutBoundary.kanFullFace familyAt capAt wallsAt boundary index full wallTypeAt upperTypeAt offered
    ∀ trace : ExactNativeTrace move.before (.compose family capCode guards walls : CutSource scope decls).explicitCuts,
      ReductionPath NativeCutProof.ContextualBoundaryComputation trace.atProof (NativeCutProof.ofReading move.after) := by
  intro move trace
  let cut := upperWallCut decls (guards index) full
  let wall := (boundary.walls index).term.read
  let compare := upperWallFrame decls (guards index) full ambient.expected.type
  let upperForm := Derivation.pull ambient.expected.form (endpointSite context true)
  let next := NativeCutProof.fullKanCut decls boundary index full
  have beta : NativeCutProof.KanFullBeta (NativeCutProof.ofReading move.before) next :=
    .contract decls boundary index full
  have discharge : NativeCutProof.Step next (NativeCutProof.ofReading move.after) := by
    have target : NativeCutProof.ofReading move.after =
        ⟨_, _, .convert upperForm compare.identityIso (wall.eliminateAlong scope cut.geometry.map).allowCuts⟩ :=
      congrArg (fun proof => NativeCutProof.mk _ _ (.convert upperForm compare.identityIso proof.allowCuts))
        (NativeJudgement.eliminateDecoratedAlong_read wall scope cut.geometry.map)
    rw [target]
    exact .atProof (.convert upperForm compare.identityIso (.contract cut.geometry.code wall))
  exact (trace.reaches_compiled.lift id (fun step => .single (.inl step))).trans
    (.more beta.contextual (.single (.inl discharge)))

end KanReplay

/-- Every admitted written principal root replays through its exact
native proof trace to the literal compiled target. The result keeps
both independently checked written derivations. -/
theorem principalRoot_replays_native {host : Host} {first next : CutSource scope decls}
    (root : PrincipalRoot host first next) :
    ∃ before after, Derives host first before ∧ Derives host next after ∧
      ∀ trace : ExactNativeTrace before first.explicitCuts,
        ReductionPath NativeCutProof.ContextualBoundaryComputation
          trace.atProof (NativeCutProof.ofReading after) := by
  have includeOrdinary {a b : NativeCutProof scope}
      (path : ReductionPath NativeCutProof.OrdinaryPathComputation a b) :
      ReductionPath NativeCutProof.ContextualBoundaryComputation a b :=
    path.lift id (fun edge => .single (NativeCutProof.boundaryComputation_of_principal
      (NativeCutProof.ContextualOrdinaryPathComputation.principal edge.contextual)))
  have includePrincipal {a b : NativeCutProof scope}
      (path : ReductionPath NativeCutProof.ContextualPrincipalComputation a b) :
      ReductionPath NativeCutProof.ContextualBoundaryComputation a b :=
    path.lift id (fun edge => .single (NativeCutProof.boundaryComputation_of_principal edge))
  have includeGlue {a b : NativeCutProof scope}
      (path : ReductionPath (fun a b => NativeCutProof.Step a b ∨ NativeCutProof.GlueBeta a b) a b) :
      ReductionPath NativeCutProof.ContextualBoundaryComputation a b :=
    path.lift id (fun edge => .single (edge.elim Or.inl NativeCutProof.GlueBeta.contextual))
  cases root with
  | lambda body arg checked code =>
    let move := principalLambda body arg checked code
    exact ⟨_, _, move.sourceAt, move.targetAt, fun trace =>
      includeOrdinary (principalLambda_replays_native body arg checked code trace)⟩
  | path body position =>
    let move := principalPath body position
    exact ⟨_, _, move.sourceAt, move.targetAt, fun trace =>
      includeOrdinary ((principalPath_replays_native body position trace).lift id (fun edge => .single (.inl edge)))⟩
  | declaredPath family low high body checked position =>
    let move := principalDeclaredPath checked family low high body position
    exact ⟨_, _, move.sourceAt, move.targetAt, fun trace =>
      includePrincipal (principalDeclaredPath_replays_native checked family low high body position trace)⟩
  | endpoint family low high body checked position side atEnd target =>
    let move := principalDeclaredEndpoint checked family low high body position side atEnd target
    exact ⟨_, _, move.sourceAt, move.targetAt, fun trace =>
      includePrincipal (principalDeclaredEndpoint_replays_native checked family low high body position side atEnd target trace)⟩
  | first chosen formed =>
    exact ⟨_, _, chosen.derivesFirst, .ascribeBuilt formed chosen.firstAccepted chosen.leftSelected, fun trace =>
      includeOrdinary (chosen.first_replays_native formed trace).2⟩
  | second chosen formed =>
    exact ⟨_, _, chosen.derivesSecond, .ascribeBuilt formed chosen.secondAccepted chosen.rightSelected, fun trace =>
      includeOrdinary (chosen.second_replays_native formed trace).2⟩
  | unglue boundary formed base part =>
    let move := CutBoundary.unglueGlue boundary formed base part
    exact ⟨_, _, move.sourceAt, move.targetAt, fun trace =>
      includeGlue (unglueGlue_replays_native boundary formed base part trace)⟩
  | unglueIdentity boundary base part identity =>
    let move := CutBoundary.unglueGlueIdentity boundary base part identity
    exact ⟨_, _, move.sourceAt, move.targetAt, fun trace =>
      includeGlue (unglueGlueIdentity_replays_native boundary base part identity trace)⟩
  | kanFull family cap walls boundary index full wallType upperType offered =>
    let move := CutBoundary.kanFullFace family cap walls boundary index full wallType upperType offered
    exact ⟨_, _, move.sourceAt, move.targetAt,
      kanFullFace_replays_native family cap walls boundary index full wallType upperType offered⟩

namespace NativeCutProof

def repairedBoundaryRoots : NativeJudgement.RootRelation :=
  boundaryPrincipalRoots.union pathSpecializationReplayPackedRoots.align

abbrev RepairedBoundaryComputation := ContextualComputation (scope := scope) repairedBoundaryRoots
abbrev RepairedBoundaryWithHeadIdentity := ContextualWithHeadIdentity (scope := scope) repairedBoundaryRoots

theorem repairedBoundaryRoots_preservesFormation : repairedBoundaryRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation boundaryPrincipalRoots_preservesFormation
    (pathSpecializationReplayPackedRoots.align_preservesFormation PathSpecializationReplay.preserves_inferredMember)

theorem repairedBoundaryRoots_decreasesTree : repairedBoundaryRoots.DecreasesTree :=
  NativeJudgement.RootRelation.union_decreasesTree boundaryPrincipalRoots_decreasesTree
    (pathSpecializationReplayPackedRoots.align_decreasesTree PathSpecializationReplay.decreases_tree)

theorem repairedBoundaryComputation_preserves_inferredMember {first next : NativeCutProof scope}
    (step : RepairedBoundaryComputation first next) : first.inferredMember = next.inferredMember :=
  contextualComputation_preserves_inferredMember repairedBoundaryRoots_preservesFormation step

theorem repairedBoundaryComputation_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof scope => RepairedBoundaryComputation first next) :=
  contextualComputation_stronglyNormalizing repairedBoundaryRoots_decreasesTree

theorem repairedBoundaryWithHeadIdentity_preserves_inferredMember {first next : NativeCutProof scope}
    (step : RepairedBoundaryWithHeadIdentity first next) : first.inferredMember = next.inferredMember :=
  contextualWithHeadIdentity_preserves_inferredMember repairedBoundaryRoots_preservesFormation step

theorem repairedBoundaryWithHeadIdentity_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof scope => RepairedBoundaryWithHeadIdentity first next) :=
  contextualWithHeadIdentity_stronglyNormalizing repairedBoundaryRoots_decreasesTree

theorem boundaryComputation_in_repaired {first next : NativeCutProof scope}
    (step : ContextualBoundaryComputation first next) : RepairedBoundaryComputation first next :=
  step.imp id (fun root => root.weakenRoots (larger := repairedBoundaryRoots) (fun move => .inl move))

theorem boundaryRetainsComputedPath : computedPathRoots.Subset boundaryPrincipalRoots :=
  fun move => .inl (.inl (.inl move))

theorem repairedBoundaryConversion_iff {first next : NativeCutProof scope} :
    SymmetricConversion RepairedBoundaryComputation first next ↔
      SymmetricConversion ContextualBoundaryComputation first next :=
  pathSpecializationReplay_conservative boundaryRetainsComputedPath

theorem repairedPathComputation_in_boundary {first next : NativeCutProof scope}
    (step : RepairedPathComputation first next) : RepairedBoundaryComputation first next :=
  step.imp id (fun root => root.weakenRoots (roots := pathSpecializationRepairRoots) (larger := repairedBoundaryRoots) (fun move =>
    move.elim (fun computed => .inl (boundaryRetainsComputedPath computed)) Or.inr))

theorem principalWithHeadIdentity_in_boundary {first next : NativeCutProof scope}
    (step : PrincipalWithHeadIdentity first next) : RepairedBoundaryWithHeadIdentity first next :=
  step.imp (fun principal => boundaryComputation_in_repaired (boundaryComputation_of_principal principal)) id

end NativeCutProof

theorem principalRoot_replays_repaired {host : Host} {first next : CutSource scope decls}
    (root : PrincipalRoot host first next) :
    ∃ before after, Derives host first before ∧ Derives host next after ∧
      ∀ trace : ExactNativeTrace before first.explicitCuts,
        ReductionPath NativeCutProof.RepairedBoundaryComputation trace.atProof (NativeCutProof.ofReading after) := by
  obtain ⟨before, after, firstAt, nextAt, replay⟩ := principalRoot_replays_native root
  exact ⟨before, after, firstAt, nextAt, fun trace => (replay trace).lift id
    (fun move => .single (NativeCutProof.boundaryComputation_in_repaired move))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
