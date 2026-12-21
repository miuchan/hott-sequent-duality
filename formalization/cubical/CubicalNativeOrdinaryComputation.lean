import CubicalNativeContextualPathComputation

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count}

namespace NativeCutProof

private theorem allowCuts_formation {type : Small context} {member : Section type}
    (proof : NativeJudgement false scope member) : proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

variable {domain : Small context} {family : Small domain.family.total}

def lambdaRedex {body : Section family} {argument : Section domain}
    (head : Derivation context domain) (premise : NativeJudgement false (.term scope domain) body)
    (operand : NativeJudgement false scope argument) : NativeCutProof scope :=
  ⟨_, _, .apply premise.formation (.lambda head premise.allowCuts) operand.allowCuts⟩

def lambdaCut {body : Section family} {argument : Section domain}
    (premise : NativeJudgement false (.term scope domain) body)
    (code : MixedSubstitution.Code context (.term scope domain) argument.member) : NativeCutProof scope :=
  ⟨_, _, .substitute rfl code premise.allowCuts⟩

def firstRedex {left : Section domain} {right : Section (family.reindex left.member)}
    (tail : Derivation _ family) (first : NativeJudgement false scope left)
    (second : NativeJudgement false scope right) : NativeCutProof scope :=
  ⟨_, _, .first first.formation (.pair tail first.allowCuts second.allowCuts)⟩

def secondRedex {left : Section domain} {right : Section (family.reindex left.member)}
    (tail : Derivation _ family) (first : NativeJudgement false scope left)
    (second : NativeJudgement false scope right) : NativeCutProof scope :=
  ⟨_, _, .second tail (.pair tail first.allowCuts second.allowCuts)⟩

/-- Principal ordinary steps on native derivations. A dependent
second projection uses the selected right operand only at its exact
formation over the checked left section. -/
inductive OrdinaryBeta : NativeCutProof scope → NativeCutProof scope → Prop where
  | lambda {domain : Small context} {family : Small domain.family.total}
      {body : Section family} {argument : Section domain} (head : Derivation context domain)
      (premise : NativeJudgement false (.term scope domain) body) (operand : NativeJudgement false scope argument)
      (code : MixedSubstitution.Code context (.term scope domain) argument.member) :
      OrdinaryBeta (lambdaRedex head premise operand) (lambdaCut premise code)
  | first {domain : Small context} {family : Small domain.family.total}
      {left : Section domain} {right : Section (family.reindex left.member)} (tail : Derivation _ family)
      (first : NativeJudgement false scope left) (second : NativeJudgement false scope right) :
      OrdinaryBeta (firstRedex tail first second) ⟨domain, left, first.allowCuts⟩
  | second {domain : Small context} {family : Small domain.family.total}
      {left : Section domain} {right : Section (family.reindex left.member)} (tail : Derivation _ family)
      (first : NativeJudgement false scope left) (second : NativeJudgement false scope right)
      (dependentFormation : second.formation = .pull tail left.member) :
      OrdinaryBeta (secondRedex tail first second) ⟨_, right, second.allowCuts⟩

theorem OrdinaryBeta.preserves_inferredMember {first next : NativeCutProof scope} (step : OrdinaryBeta first next) :
    first.inferredMember = next.inferredMember := by
  cases step with
  | lambda head premise operand code =>
    simp only [lambdaRedex, lambdaCut, inferredMember, NativeJudgement.formation, allowCuts_formation]
    exact congrArg (fun member => InferredMember.mk _ member (.pull premise.formation _))
      (section_eq_of_member (pi_beta _ _))
  | first tail first second =>
    simp only [firstRedex, inferredMember, NativeJudgement.formation, allowCuts_formation]
    exact congrArg (fun member => InferredMember.mk _ member first.formation)
      (section_eq_of_member (sigma_beta_first _ _))
  | second tail first second selected =>
    simp only [secondRedex, inferredMember, NativeJudgement.formation, allowCuts_formation, selected]
    exact Typed.sigma_beta_second_observation (scope := scope) tail _ _

def OrdinaryPathComputation (first next : NativeCutProof scope) : Prop :=
  PathComputation first next ∨ OrdinaryBeta first next

theorem OrdinaryPathComputation.preserves_inferredMember {first next : NativeCutProof scope}
    (step : OrdinaryPathComputation first next) : first.inferredMember = next.inferredMember :=
  step.elim PathComputation.preserves_inferredMember OrdinaryBeta.preserves_inferredMember

theorem OrdinaryBeta.treeSize_lt {first next : NativeCutProof scope} (step : OrdinaryBeta first next) :
    sizeOf next.proof.tree < sizeOf first.proof.tree := by
  cases step <;>
    simp only [lambdaRedex, lambdaCut, firstRedex, secondRedex, NativeJudgement.tree,
      NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;> omega

def ordinaryPackedRoots : PackedRoots := ⟨OrdinaryBeta⟩

def ordinaryPathRoots : NativeJudgement.RootRelation :=
  computedPathRoots.union ordinaryPackedRoots.align

abbrev ContextualOrdinaryPathComputation := ContextualComputation (scope := scope) ordinaryPathRoots

theorem OrdinaryPathComputation.contextual {first next : NativeCutProof scope} (step : OrdinaryPathComputation first next) :
    ContextualOrdinaryPathComputation first next := by
  rcases step with (cut | path) | ordinary
  · exact .inl cut
  · exact .inr (path.compatible.weakenRoots (larger := ordinaryPathRoots) (fun edge => .inl edge))
  · exact .inr ((ordinaryPackedRoots.compatible ordinary ordinary.preserves_inferredMember).weakenRoots
      (larger := ordinaryPathRoots) (fun edge => .inr edge))

theorem ordinaryPathRoots_preservesFormation : ordinaryPathRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation computedPathRoots_preservesFormation
    (ordinaryPackedRoots.align_preservesFormation OrdinaryBeta.preserves_inferredMember)

theorem ordinaryPathRoots_decreasesTree : ordinaryPathRoots.DecreasesTree :=
  NativeJudgement.RootRelation.union_decreasesTree computedPathRoots_decreasesTree
    (ordinaryPackedRoots.align_decreasesTree OrdinaryBeta.treeSize_lt)

theorem contextualOrdinaryPathComputation_preserves_inferredMember {first next : NativeCutProof scope}
    (step : ContextualOrdinaryPathComputation first next) : first.inferredMember = next.inferredMember :=
  contextualComputation_preserves_inferredMember ordinaryPathRoots_preservesFormation step

theorem contextualOrdinaryPathComputation_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof scope => ContextualOrdinaryPathComputation first next) :=
  contextualComputation_stronglyNormalizing ordinaryPathRoots_decreasesTree

end NativeCutProof

variable {decls : VariableDeclarations scope} {host : Host}

/-- Replays the actual checked principal lambda rule. The written
argument's selected conversion is retained in the redex, and its
checked section supplies the native substitution. -/
theorem principalLambda_replays_native {domain : Small context} {head : Derivation context domain}
    {body : CutSource (.term scope domain) (decls.termExtension head)} {arg : CutSource scope decls}
    {bodyRead : SurfaceReading (.term scope domain)} {argRead : SurfaceReading scope} {used : SurfaceAt scope head}
    (bodyAt : Derives host body bodyRead) (argAt : Derives host arg argRead)
    (chosen : argRead.coerce host.lexical.conversions head = some used)
    (argumentCode : LexicalTerm count scope.dimensionCount) :
    let move := principalLambda bodyAt argAt chosen argumentCode
    ∀ (trace : ExactNativeTrace move.before (.apply (.lambda head body) arg : CutSource scope decls).explicitCuts),
      ReductionPath NativeCutProof.OrdinaryPathComputation trace.atProof (NativeCutProof.ofReading move.after) := by
  intro move trace
  let ctx := Lexical.SubstitutionContext.singleTerm decls head argumentCode used.member
  let checked := bodyRead.term.read
  let cut := NativeCutProof.lambdaCut checked ctx.geometry.code
  have beta : NativeCutProof.OrdinaryBeta (NativeCutProof.ofReading move.before) cut :=
    .lambda head checked used.term.read ctx.geometry.code
  have discharge : NativeCutProof.Step cut (NativeCutProof.ofReading move.after) := by
    have target : NativeCutProof.ofReading move.after =
        ⟨_, _, (checked.eliminateAlong scope ctx.geometry.map).allowCuts⟩ :=
      congrArg (fun proof => NativeCutProof.mk _ _ proof.allowCuts)
        (NativeJudgement.eliminateDecoratedAlong_read checked scope ctx.geometry.map)
    rw [target]
    exact .atProof (.contract ctx.geometry.code checked)
  exact (trace.reaches_compiled.lift id (fun step => .single (.inl (.inl step)))).trans
    (.more (.inr beta) (.single (.inl (.inl discharge))))

section Projections

variable {domain : Small context} {family : Small domain.family.total}
  {head : Derivation context domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}

theorem PairPremises.first_replays_native (chosen : PairPremises host head tail lhs rhs)
    {written : Expr .formation count scope.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain, head⟩)}
    (formed : Forms host scope decls written ⟨⟨domain, head⟩, metadata⟩)
    (trace : ExactNativeTrace chosen.firstReadingOfPair (.first (.pair head tail lhs rhs) : CutSource scope decls).explicitCuts) :
    Derives host (.ascribeBuilt written lhs) (.ofDecorated chosen.left.term) ∧
      ReductionPath NativeCutProof.OrdinaryPathComputation trace.atProof
        (NativeCutProof.ofReading (.ofDecorated chosen.left.term)) := by
  refine ⟨.ascribeBuilt formed chosen.firstAccepted chosen.leftSelected, ?_⟩
  have beta : NativeCutProof.OrdinaryBeta (NativeCutProof.ofReading chosen.firstReadingOfPair)
      (NativeCutProof.ofReading (.ofDecorated chosen.left.term)) :=
    .first tail chosen.left.term.read chosen.right.term.read
  exact (trace.reaches_compiled.lift id (fun step => .single (.inl (.inl step)))).trans (.single (.inr beta))

theorem PairPremises.second_replays_native (chosen : PairPremises host head tail lhs rhs)
    {written : Expr .formation count scope.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨_, .pull tail chosen.left.member.member⟩)}
    (formed : Forms host scope decls written ⟨⟨_, .pull tail chosen.left.member.member⟩, metadata⟩)
    (trace : ExactNativeTrace chosen.secondReadingOfPair (.second (.pair head tail lhs rhs) : CutSource scope decls).explicitCuts) :
    Derives host (.ascribeBuilt written rhs) (.ofDecorated chosen.right.term) ∧
      ReductionPath NativeCutProof.OrdinaryPathComputation trace.atProof
        (NativeCutProof.ofReading (.ofDecorated chosen.right.term)) := by
  refine ⟨.ascribeBuilt formed chosen.secondAccepted chosen.rightSelected, ?_⟩
  have beta : NativeCutProof.OrdinaryBeta (NativeCutProof.ofReading chosen.secondReadingOfPair)
      (NativeCutProof.ofReading (.ofDecorated chosen.right.term)) :=
    .second tail chosen.left.term.read chosen.right.term.read chosen.right.formation
  exact (trace.reaches_compiled.lift id (fun step => .single (.inl (.inl step)))).trans (.single (.inr beta))

end Projections

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
