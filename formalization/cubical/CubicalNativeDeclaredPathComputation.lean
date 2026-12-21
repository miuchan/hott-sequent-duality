import CubicalNativeOrdinaryComputation

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open DependentPaths (Ambient BoundaryMatches Endpoints Interval endpointPosition endpointSite line siteMap)
open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count}

namespace NativeCutProof

variable {ambient : Ambient context} {value : Section ambient} {ends : Endpoints ambient}

def declaredPathRedex (boundary : ∀ side, NativeJudgement false scope (ends side))
    (body : NativeJudgement false scope.dimension value) (fit : BoundaryMatches value ends)
    (position : Map context Interval) : NativeCutProof scope :=
  ⟨_, _, .pathApply body.formation (line ends) (.pathAt (fun side => (boundary side).allowCuts) body.allowCuts fit) position⟩

/-- The beta branch performs the dimension cut. The endpoint branch
retains the endpoint proof at the literal formation of that fibre. -/
inductive DeclaredPathRoot : NativeCutProof scope → NativeCutProof scope → Prop where
  | beta {ambient : Ambient context} {value : Section ambient} {ends : Endpoints ambient}
      (boundary : ∀ side, NativeJudgement false scope (ends side))
      (body : NativeJudgement false scope.dimension value) (fit : BoundaryMatches value ends)
      (position : Map context Interval)
      (code : MixedSubstitution.Code context scope.dimension (siteMap position)) :
      DeclaredPathRoot (declaredPathRedex boundary body fit position) (computedPathCut body code)
  | endpoint {ambient : Ambient context} {value : Section ambient} {ends : Endpoints ambient}
      (boundary : ∀ side, NativeJudgement false scope (ends side))
      (body : NativeJudgement false scope.dimension value) (fit : BoundaryMatches value ends)
      (side : Bool) (expected : (boundary side).formation = .pull body.formation (endpointSite context side)) :
      DeclaredPathRoot (declaredPathRedex boundary body fit (endpointPosition context side))
        ⟨_, ends side, (boundary side).allowCuts⟩

private theorem allowCuts_formation {type : ScheduledRussellProducts.Small context} {member : Section type}
    (proof : NativeJudgement false scope member) : proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

theorem DeclaredPathRoot.preserves_inferredMember {first next : NativeCutProof scope}
    (step : DeclaredPathRoot first next) : first.inferredMember = next.inferredMember := by
  cases step with
  | beta boundary body fit position code =>
    let written := WrittenPosition.reflect scope position
    have same := (ParameterDecorated.declaredPathBeta_exact (fun side => (boundary side).quoteDecorated)
      body.quoteDecorated fit written).symm
    have atPosition : written.interpret = position := WrittenPosition.interpret_reflect scope position
    simp only [ParameterDecorated.inferredMember, ParameterDecorated.declaredPathRedex, ParameterDecorated.read,
      NativeJudgement.formation, NativeJudgement.quoteDecorated_read,
      ParameterDecorated.pathBeta, ParameterDecorated.pull_formation] at same
    rw [atPosition] at same
    simpa only [declaredPathRedex, computedPathCut, inferredMember, NativeJudgement.formation,
      allowCuts_formation] using same
  | endpoint boundary body fit side expected =>
    let position := endpointPosition context side
    let written := WrittenPosition.reflect scope position
    have atPosition : written.interpret = position := WrittenPosition.interpret_reflect scope position
    have selected := (Geometry.atEndpoint_iff written side).mpr atPosition
    have same := (ParameterDecorated.declaredPathEndpoint_exact (fun which => (boundary which).quoteDecorated)
      body.quoteDecorated fit written side selected).symm
    simp only [ParameterDecorated.inferredMember, ParameterDecorated.declaredPathRedex,
      ParameterDecorated.selectPathEndpoint, ParameterDecorated.read, NativeJudgement.formation,
      NativeJudgement.quoteDecorated_read] at same
    rw [atPosition] at same
    simpa only [declaredPathRedex, inferredMember, NativeJudgement.formation, allowCuts_formation, expected] using same

theorem DeclaredPathRoot.treeSize_lt {first next : NativeCutProof scope} (step : DeclaredPathRoot first next) :
    sizeOf next.proof.tree < sizeOf first.proof.tree := by
  cases step with
  | beta boundary body fit position code =>
    simp only [declaredPathRedex, computedPathCut, NativeJudgement.tree,
      NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
    omega
  | endpoint boundary body fit side expected =>
    cases side <;> (simp only [declaredPathRedex, NativeJudgement.tree, NativeJudgement.RuleTree.node.sizeOf_spec,
      List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega)

def declaredPathPackedRoots : PackedRoots := ⟨DeclaredPathRoot⟩

def principalRoots : NativeJudgement.RootRelation :=
  ordinaryPathRoots.union declaredPathPackedRoots.align

abbrev ContextualPrincipalComputation := ContextualComputation (scope := scope) principalRoots

theorem DeclaredPathRoot.contextual {first next : NativeCutProof scope} (move : DeclaredPathRoot first next) :
    ContextualPrincipalComputation first next :=
  .inr ((declaredPathPackedRoots.compatible move move.preserves_inferredMember).weakenRoots
    (larger := principalRoots) (fun step => .inr step))

theorem ContextualOrdinaryPathComputation.principal {first next : NativeCutProof scope}
    (move : ContextualOrdinaryPathComputation first next) : ContextualPrincipalComputation first next :=
  move.elim Or.inl (fun compute => .inr (compute.weakenRoots (larger := principalRoots) (fun step => .inl step)))

theorem principalRoots_preservesFormation : principalRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation ordinaryPathRoots_preservesFormation
    (declaredPathPackedRoots.align_preservesFormation DeclaredPathRoot.preserves_inferredMember)

theorem principalRoots_decreasesTree : principalRoots.DecreasesTree :=
  NativeJudgement.RootRelation.union_decreasesTree ordinaryPathRoots_decreasesTree
    (declaredPathPackedRoots.align_decreasesTree DeclaredPathRoot.treeSize_lt)

theorem contextualPrincipalComputation_preserves_inferredMember {first next : NativeCutProof scope}
    (step : ContextualPrincipalComputation first next) : first.inferredMember = next.inferredMember :=
  contextualComputation_preserves_inferredMember principalRoots_preservesFormation step

theorem contextualPrincipalComputation_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof scope => ContextualPrincipalComputation first next) :=
  contextualComputation_stronglyNormalizing principalRoots_decreasesTree

end NativeCutProof

section Replay

open BoundSides (Dimension)

variable {decls : VariableDeclarations scope} {host : Host}
  {family : Expr .formation count (scope.dimensionCount + 1)}
  {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
  {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
  {low high : SurfaceReading scope} {lineRead : SurfaceReading scope.dimension}
  (boundary : CutBoundary.PathPremises host.lexical ambient.expected.form low high lineRead)
  (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
  (lowerAt : Derives host lower low) (upperAt : Derives host upper high) (bodyAt : Derives host body lineRead)

private def checkedEndTerms : ∀ side, ParameterDecorated scope
    (Lexical.checkedEndpoints ambient.expected.form boundary.low boundary.high side)
  | false => boundary.low.term
  | true => boundary.high.term

private def checkedEnds (side : Bool) : NativeJudgement false scope
    (Lexical.checkedEndpoints ambient.expected.form boundary.low boundary.high side) :=
  (checkedEndTerms boundary side).read

private theorem checkedRedex {position : Dimension scope.dimensionCount} :
    let move := principalDeclaredPath boundary familyAt lowerAt upperAt bodyAt position
    NativeCutProof.ofReading move.before = NativeCutProof.declaredPathRedex (checkedEnds boundary)
      boundary.line.term.read boundary.fits (DependentPaths.scopedPosition scope position) := by
  intro move
  change NativeCutProof.declaredPathRedex (checkedEnds boundary) boundary.line.term.read boundary.fits
      (WrittenPosition.ofScoped scope position).interpret = _
  rw [WrittenPosition.interpret_scoped]

theorem principalDeclaredPath_replays_native (position : Dimension scope.dimensionCount) :
    let move := principalDeclaredPath boundary familyAt lowerAt upperAt bodyAt position
    ∀ (trace : ExactNativeTrace move.before (.pathApply (.pathAt family lower upper body) position :
        CutSource scope decls).explicitCuts),
      ReductionPath NativeCutProof.ContextualPrincipalComputation
        trace.atProof (NativeCutProof.ofReading move.after) := by
  intro move trace
  let ctx := Lexical.SubstitutionContext.singleDimension decls position
  let cut := NativeCutProof.computedPathCut boundary.line.term.read ctx.geometry.code
  have head : NativeCutProof.DeclaredPathRoot (NativeCutProof.ofReading move.before) cut := by
    change NativeCutProof.DeclaredPathRoot (NativeCutProof.ofReading
      (principalDeclaredPath boundary familyAt lowerAt upperAt bodyAt position).before) cut
    rw [checkedRedex boundary familyAt lowerAt upperAt bodyAt]
    exact .beta (checkedEnds boundary) boundary.line.term.read boundary.fits _ ctx.geometry.code
  have discharge : NativeCutProof.Step cut (NativeCutProof.ofReading move.after) := by
    have target : NativeCutProof.ofReading move.after =
        ⟨_, _, (boundary.line.term.read.eliminateAlong scope ctx.geometry.map).allowCuts⟩ :=
      congrArg (fun proof => NativeCutProof.mk _ _ proof.allowCuts)
        (NativeJudgement.eliminateDecoratedAlong_read boundary.line.term.read scope ctx.geometry.map)
    rw [target]
    exact .atProof (.contract ctx.geometry.code boundary.line.term.read)
  exact (trace.reaches_compiled.lift id (fun step => .single (.inl step))).trans
    (.more head.contextual (.single (.inl discharge)))

theorem principalDeclaredEndpoint_replays_native (position : Dimension scope.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {endpointCode : Expr .formation count scope.dimensionCount}
    (endpointAt : Forms host scope decls endpointCode
      ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩) :
    let move := principalDeclaredEndpoint boundary familyAt lowerAt upperAt bodyAt position side atEnd endpointAt
    ∀ (trace : ExactNativeTrace move.before (.pathApply (.pathAt family lower upper body) position :
        CutSource scope decls).explicitCuts),
      ReductionPath NativeCutProof.ContextualPrincipalComputation
        trace.atProof (NativeCutProof.ofReading move.after) := by
  intro move trace
  let written := WrittenPosition.ofScoped scope position
  have start : NativeCutProof.ofReading move.before =
      NativeCutProof.declaredPathRedex (checkedEnds boundary) boundary.line.term.read boundary.fits
        (endpointPosition context side) := by
    change NativeCutProof.declaredPathRedex (checkedEnds boundary) boundary.line.term.read boundary.fits
      written.interpret = _
    rw [(Geometry.atEndpoint_iff written side).mp atEnd]
  have expected : (checkedEnds boundary side).formation = .pull boundary.line.term.read.formation (endpointSite context side) := by
    rw [boundary.line.formation]
    cases side
    · exact boundary.low.formation
    · exact boundary.high.formation
  have head : NativeCutProof.DeclaredPathRoot (NativeCutProof.ofReading move.before) (NativeCutProof.ofReading move.after) := by
    rw [start]
    cases side
    · exact .endpoint (checkedEnds boundary) boundary.line.term.read boundary.fits false expected
    · exact .endpoint (checkedEnds boundary) boundary.line.term.read boundary.fits true expected
  exact (trace.reaches_compiled.lift id (fun step => .single (.inl step))).trans (.single head.contextual)

end Replay

namespace NativeCutProof

open ScheduledRussellProducts (Small)

/-- Administrative deletion requires the actual identity and the
same formation at its premise. -/
inductive IdentityErasure : NativeCutProof scope → NativeCutProof scope → Prop where
  | erase {type : Small context} {member : Section type} (premise : NativeJudgement true scope member) :
      IdentityErasure ⟨_, _, .convert premise.formation (FibrantIso.identity type) premise⟩
        ⟨_, _, premise⟩

theorem IdentityErasure.preserves_inferredMember {first next : NativeCutProof scope}
    (move : IdentityErasure first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | erase premise => rfl

private def leadingConversions {type : Small context} {member : Section type} :
    NativeJudgement true scope member → Nat
  | .convert _ _ core => leadingConversions core + 1
  | _ => 0

/-- The computation relation includes all compatible positions.
The additional identity erasure is applied at the root. -/
def ContextualWithHeadIdentity (roots : NativeJudgement.RootRelation) (first next : NativeCutProof scope) : Prop :=
  ContextualComputation roots first next ∨ IdentityErasure first next

theorem contextualWithHeadIdentity_preserves_inferredMember {roots : NativeJudgement.RootRelation}
    (sound : roots.PreservesFormation) {first next : NativeCutProof scope}
    (step : ContextualWithHeadIdentity roots first next) : first.inferredMember = next.inferredMember :=
  step.elim (contextualComputation_preserves_inferredMember sound) IdentityErasure.preserves_inferredMember

theorem contextualWithHeadIdentity_stronglyNormalizing {roots : NativeJudgement.RootRelation}
    (decreases : roots.DecreasesTree) :
    WellFounded (fun next first : NativeCutProof scope => ContextualWithHeadIdentity roots first next) := by
  let rank := fun (p : NativeCutProof scope) => ((sizeOf p.proof.tree, p.proof.explicitCuts), leadingConversions p.proof)
  refine Subrelation.wf ?_ (InvImage.wf rank (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel).wf)
  intro next first move
  rcases move with (cut | computation) | erase
  · cases cut with
    | atProof edge =>
      apply Prod.Lex.left
      change Prod.Lex (· < ·) (· < ·) (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
        (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
      rw [edge.tree_eq]
      exact Prod.Lex.right _ edge.decreases
  · exact Prod.Lex.left _ _ (Prod.Lex.left _ _ (computation.decreases_tree decreases))
  · cases erase with
    | erase premise => exact Prod.Lex.right _ (Nat.lt_succ_self (leadingConversions premise))

abbrev PrincipalWithHeadIdentity := ContextualWithHeadIdentity (scope := scope) principalRoots

theorem principalWithHeadIdentity_preserves_inferredMember {first next : NativeCutProof scope}
    (step : PrincipalWithHeadIdentity first next) : first.inferredMember = next.inferredMember :=
  contextualWithHeadIdentity_preserves_inferredMember principalRoots_preservesFormation step

theorem principalWithHeadIdentity_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof scope => PrincipalWithHeadIdentity first next) :=
  contextualWithHeadIdentity_stronglyNormalizing principalRoots_decreasesTree

end NativeCutProof

namespace DeclaredPathPeak

open PresheafNat (terminal fibrantNat)
open SimpleFunctions (ReductionJoin)

private abbrev site := Telescope.empty terminal
private abbrev ambient : Ambient terminal := fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩
private def value : Section ambient := ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def body : NativeJudgement false site.dimension value := .supplied (.given ambient) value
private abbrev ends := DependentPaths.computedEndpoints value
private def boundary (side : Bool) : NativeJudgement false site (ends side) :=
  .convert (.pull body.formation (endpointSite terminal side)) (FibrantIso.identity _)
    (.supplied (.pull body.formation (endpointSite terminal side)) (ends side))

private theorem fit : BoundaryMatches value ends := fun _ => rfl
private def position := endpointPosition terminal false
private def code : MixedSubstitution.Code terminal site.dimension (siteMap position) :=
  .dimension (.parameters (Map.identityMap terminal)) position
private def source := NativeCutProof.declaredPathRedex boundary body fit position
private def betaTarget := NativeCutProof.computedPathCut body code
private def betaNormal : NativeCutProof site := ⟨_, _, (body.eliminateAlong site (siteMap position)).allowCuts⟩
private def declaredNormal : NativeCutProof site := ⟨_, _, (boundary false).allowCuts⟩

private def conversionAtHead {c : Presheaf.{0}} {s : Telescope c n} {type : ScheduledRussellProducts.Small c}
    {member : Section type} : NativeJudgement true s member → Bool
  | .convert _ _ _ => true
  | _ => false

private theorem normals_different : betaNormal ≠ declaredNormal := by
  intro same
  have recognized := congrArg (fun p : NativeCutProof site => conversionAtHead p.proof) same
  exact Bool.noConfusion recognized

private theorem treeSize_leaf_le (tree : NativeJudgement.RuleTree) :
    sizeOf (NativeJudgement.RuleTree.node .leaf []) ≤ sizeOf tree := by
  cases tree with
  | node rule premises =>
    have listSize : 1 ≤ sizeOf premises := by
      cases premises <;> simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;> omega
    have ruleSize : sizeOf rule = sizeOf NativeJudgement.Rule.leaf := by cases rule <;> rfl
    simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.nil.sizeOf_spec, ruleSize]
    omega

private theorem terminal_of_leaf {proof : NativeCutProof site} (noCuts : proof.proof.explicitCuts = 0)
    (leaf : proof.proof.tree = .node .leaf []) (next : NativeCutProof site) :
    ¬ NativeCutProof.ContextualPrincipalComputation proof next := by
  rintro (cut | compute)
  · cases cut with
    | atProof step => exact (NativeJudgement.InnermostCut.terminal_iff _).mpr noCuts _ step
  · have smaller := compute.decreases_tree NativeCutProof.principalRoots_decreasesTree
    rw [leaf] at smaller
    exact (Nat.not_lt_of_ge (treeSize_leaf_le next.proof.tree)) smaller

/-- The two original head orientations need a genuine joining rule.
An identity conversion retained by the declared endpoint is absent
from the specialized body, even though the full inferred data agree. -/
theorem declared_beta_endpoint_nonconfluence :
    ∃ (initial left right : NativeCutProof site),
      ReductionPath NativeCutProof.ContextualPrincipalComputation initial left ∧
      ReductionPath NativeCutProof.ContextualPrincipalComputation initial right ∧
      left.inferredMember = right.inferredMember ∧
      ¬ ReductionJoin NativeCutProof.ContextualPrincipalComputation left right := by
  have beta : NativeCutProof.DeclaredPathRoot source betaTarget := .beta boundary body fit position code
  have endpoint : NativeCutProof.DeclaredPathRoot source declaredNormal := .endpoint boundary body fit false rfl
  have cut : NativeCutProof.ContextualPrincipalComputation betaTarget betaNormal :=
    .inl (.atProof (.contract code body))
  refine ⟨source, betaNormal, declaredNormal, .more beta.contextual (.single cut), .single endpoint.contextual,
    (NativeCutProof.contextualPrincipalComputation_preserves_inferredMember cut).symm.trans
      (beta.preserves_inferredMember.symm.trans endpoint.preserves_inferredMember), ?_⟩
  rintro ⟨joined, left, right⟩
  exact normals_different ((ReductionPath.eq_of_normal (terminal_of_leaf rfl rfl) left).trans
    (ReductionPath.eq_of_normal (terminal_of_leaf rfl rfl) right).symm)

theorem declared_beta_endpoint_joins_with_identity :
    ReductionJoin NativeCutProof.PrincipalWithHeadIdentity betaNormal declaredNormal := by
  have same : NativeCutProof.IdentityErasure declaredNormal betaNormal := by
    exact .erase ((body.eliminateAlong site (siteMap position)).allowCuts)
  exact ⟨betaNormal, .refl _, .single (.inr same)⟩

end DeclaredPathPeak

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
