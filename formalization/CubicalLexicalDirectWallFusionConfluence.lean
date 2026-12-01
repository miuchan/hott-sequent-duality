import CubicalLexicalDirectTaggedWallMerges
import CubicalLexicalDirectKanConvertedFusion
import CubicalLexicalDirectFiniteComponentSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

def literalCutFusionRules (host : Host) : RootRelation := ⟨CutFusionRoot host⟩

open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)

inductive StagedCutView : {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} →
    {ds : VariableDeclarations s} → CutSource s ds → Type 1
  | checked (inner : SubstitutionContext) {c : Presheaf.{0}} {k : Nat}
      (s : Telescope c k) (ds : VariableDeclarations s)
      {written : LexicalSubstitution inner.m inner.target.dimensionCount k s.dimensionCount}
      (geometry : Geometry inner.target s written) (body : CutSource inner.source inner.sourceDecls) :
      StagedCutView (stagedCuts s ds geometry body)

private structure OutgoingCut {c : Presheaf.{0}} {k : Nat} (s : Telescope c k)
    (ds : VariableDeclarations s) where
  {targetContext : Presheaf.{0}}
  {targetCount : Nat}
  target : Telescope targetContext targetCount
  declarations : VariableDeclarations target
  written : LexicalSubstitution k s.dimensionCount targetCount target.dimensionCount
  geometry : Geometry s target written

private def OutgoingCut.apply {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
    (outgoing : OutgoingCut s ds) (body : CutSource s ds) : CutSource outgoing.target outgoing.declarations :=
  .cut ⟨s, outgoing.target, outgoing.written, outgoing.geometry, ds, outgoing.declarations⟩ body

private def SubstitutionContext.outgoing (ctx : SubstitutionContext) : OutgoingCut ctx.source ctx.sourceDecls :=
  ⟨ctx.target, ctx.targetDecls, ctx.written, ctx.geometry⟩

private def readInnerCuts : {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} →
    {ds : VariableDeclarations s} → (body : CutSource s ds) → (outer : OutgoingCut s ds) →
    Option (StagedCutView (outer.apply body))
  | _, _, _, _, .cut inner payload, ⟨target, decls, _, geometry⟩ =>
    some (.checked inner target decls geometry payload)
  | _, _, _, _, _, _ => none

def readStagedCuts : {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} →
    {ds : VariableDeclarations s} → (source : CutSource s ds) → Option (StagedCutView source)
  | _, _, _, _, .cut outer containing => readInnerCuts containing (SubstitutionContext.outgoing outer)
  | _, _, _, _, _ => none

theorem readStagedCuts_exact {c : Presheaf.{0}} {k : Nat} (target : Telescope c k) (ds : VariableDeclarations target)
    {inner : SubstitutionContext} {written : LexicalSubstitution inner.m inner.target.dimensionCount k target.dimensionCount}
    (geometry : Geometry inner.target target written) (body : CutSource inner.source inner.sourceDecls) :
    readStagedCuts (stagedCuts target ds geometry body) = some (.checked inner target ds geometry body) := by
  rfl

section FusionCheck

variable {inner : SubstitutionContext}
variable {written : LexicalSubstitution inner.m inner.target.dimensionCount n scope.dimensionCount}
variable (geometry : Geometry inner.target scope written) (body : CutSource inner.source inner.sourceDecls)

/-- Test the desired fused registry offer directly, with the same
exact host interface used by the guarded Kan checker. -/
def checkCutFusionOffer (tests : KanRootTests host) (goal : ExpectedType context) :
    Option (CutFusionPremises scope geometry host body goal) :=
  match accepted : eliminate host body with
  | none => none
  | some initial =>
    let stagedForm := FormationCompiler.Derivation.pull (.pull initial.formation inner.geometry.map) geometry.map
    let fusedForm := FormationCompiler.Derivation.pull initial.formation (geometry.map.thenMap inner.geometry.map)
    match offered : host.lexical.conversions.query stagedForm goal.form with
    | none => none
    | some staged =>
      let wanted := fusedCutConversion inner.geometry.map geometry.map staged
      @dite _ _ (tests.matchOffer fusedForm goal.form wanted)
        (fun found => some ⟨initial, eliminate_reflects host body initial accepted, staged, offered, found⟩)
        (fun _ => none)

theorem checkCutFusionOffer_complete (tests : KanRootTests host) {goal : ExpectedType context}
    (ready : CutFusionPremises scope geometry host body goal) : checkCutFusionOffer geometry body tests goal = some ready := by
  rcases ready with ⟨initial, checked, staged, stagedOffered, fusedOffered⟩
  unfold checkCutFusionOffer
  split
  · rename_i noneRead
    cases noneRead.symm.trans checked.accepts
  · rename_i actual accepted
    have same := Option.some.inj (accepted.symm.trans checked.accepts)
    subst actual
    dsimp only
    split
    · rename_i noneOffer
      cases noneOffer.symm.trans stagedOffered
    · rename_i current chosen
      have same := Option.some.inj (chosen.symm.trans stagedOffered)
      subst current
      split
      · rfl
      · rename_i refused
        exact (refused fusedOffered).elim

end FusionCheck

private def checkTypeFusion (tests : KanRootTests host) (written : Expr .formation n scope.dimensionCount)
    {body : CutSource scope decls} (view : StagedCutView body) :
    Option {target // CutFusionRoot host (.ascribeBuilt written body) target} := by
  cases view with
  | checked inner site variables geometry payload =>
    exact do
      let accepted ← (infer host scope decls written).attach
      let conditions ← checkCutFusionOffer geometry payload tests accepted.val.expected
      return ⟨.ascribeBuilt written (fusedCut scope decls geometry payload),
        .type conditions ((infer_iff _ _ _ _ _).mp accepted.property)⟩

private def checkCodeFusion (tests : KanRootTests host) (written : Expr .code n scope.dimensionCount)
    {body : CutSource scope decls} (view : StagedCutView body) :
    Option {target // CutFusionRoot host (.ascribeBuiltCode written body) target} := by
  cases view with
  | checked inner site variables geometry payload =>
    exact do
      let accepted ← (infer host scope decls written).attach
      let conditions ← checkCutFusionOffer geometry payload tests accepted.val.formed.expected
      return ⟨.ascribeBuiltCode written (fusedCut scope decls geometry payload),
        .code conditions ((infer_iff _ _ _ _ _).mp accepted.property)⟩

def checkFusionRoot (tests : KanRootTests host) : (source : CutSource scope decls) →
    Option {target // CutFusionRoot host source target}
  | .ascribeBuilt written body => (readStagedCuts body).bind (checkTypeFusion tests written)
  | .ascribeBuiltCode written body => (readStagedCuts body).bind (checkCodeFusion tests written)
  | _ => none

theorem checkFusionRoot_exact (tests : KanRootTests host) {source target : CutSource scope decls} :
    ((checkFusionRoot tests source).map Subtype.val = some target) ↔ CutFusionRoot host source target := by
  constructor
  · rintro found
    obtain ⟨result, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact result.property
  · intro step
    cases step with
    | type ready formed =>
      simp only [checkFusionRoot, readStagedCuts_exact, Option.bind_eq_bind, Option.bind_some, Option.pure_def, checkTypeFusion,
        Option.attach_eq_some _ ⟨_, (infer_iff _ _ _ _ _).mpr formed⟩,
        checkCutFusionOffer_complete _ _ tests ready, Option.map_some]
    | code ready formed =>
      simp only [checkFusionRoot, readStagedCuts_exact, Option.bind_eq_bind, Option.bind_some, Option.pure_def, checkCodeFusion,
        Option.attach_eq_some _ ⟨_, (infer_iff _ _ _ _ _).mpr formed⟩,
        checkCutFusionOffer_complete _ _ tests ready, Option.map_some]

def cutFusionSelector (tests : KanRootTests host) : RootSelector (literalCutFusionRules host) where
  next := checkFusionRoot tests
  exhausted source missing target step := by
    have checked := (checkFusionRoot_exact tests).mpr step
    rw [missing] at checked
    cases checked

def cutFusionEnumerator (tests : KanRootTests host) : FiniteRootEnumerator (literalCutFusionRules host) :=
  FiniteRootEnumerator.ofUnique (cutFusionSelector tests) (fun left right =>
    Option.some.inj (((checkFusionRoot_exact tests).mpr left).symm.trans ((checkFusionRoot_exact tests).mpr right)))

/-- A rule may contract an ascribed cut while leaving bare cuts
unchanged at their root. Compatible steps may still enter the body. -/
abbrev NoBareCutRoot (rule : RootRelation) :=
  ∀ {ctx : SubstitutionContext} {body : CutSource ctx.source ctx.sourceDecls}
    {target : CutSource ctx.target ctx.targetDecls}, ¬ rule.moves (.cut ctx body) target

private theorem ascribedFusionView {rule : RootRelation} {written : Expr .formation n scope.dimensionCount}
    {body target : CutSource scope decls} (step : ContextStep rule (.ascribeBuilt written body) target) :
    rule.moves (.ascribeBuilt written body) target ∨
      ∃ after, ContextStep rule body after ∧ target = .ascribeBuilt written after := by
  cases step with
  | root edge => exact .inl edge
  | ascribeBuilt _ inside => exact .inr ⟨_, inside, rfl⟩

private theorem codedFusionView {rule : RootRelation} {written : Expr .code n scope.dimensionCount}
    {body target : CutSource scope decls} (step : ContextStep rule (.ascribeBuiltCode written body) target) :
    rule.moves (.ascribeBuiltCode written body) target ∨
      ∃ after, ContextStep rule body after ∧ target = .ascribeBuiltCode written after := by
  cases step with
  | root edge => exact .inl edge
  | ascribeBuiltCode _ inside => exact .inr ⟨_, inside, rfl⟩

private theorem stagedCut_step {rule : RootRelation} (noBare : NoBareCutRoot rule)
    {inner : SubstitutionContext}
    {written : LexicalSubstitution inner.m inner.target.dimensionCount n scope.dimensionCount}
    {geometry : Geometry inner.target scope written}
    {body : CutSource inner.source inner.sourceDecls} {after : CutSource scope decls}
    (step : ContextStep rule (stagedCuts scope decls geometry body) after) :
    ∃ changed, ContextStep rule body changed ∧ after = stagedCuts scope decls geometry changed := by
  rcases step.cut_view with outside | ⟨_, inside, rfl⟩
  · exact (noBare outside).elim
  · rcases inside.cut_view with atInner | ⟨changed, path, rfl⟩
    · exact (noBare atInner).elim
    · exact ⟨changed, path, rfl⟩

/-- Under an ascribed double cut, a proper rival is a change of its
checked payload. Transport both literal registry offers to join it
with fusion. Same-position rivals are returned with their root proof. -/
theorem CutFusionRoot.properPeak_with {rule : RootRelation} (sound : RootSound rule host)
    (includes : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} {a b : CutSource site variables},
      CutFusionRoot host a b → rule.moves a b) (noBare : NoBareCutRoot rule)
    {source first next : CutSource scope decls} (fusion : CutFusionRoot host source first)
    (competing : ContextStep rule source next) : ReductionJoin (ContextStep rule) first next ∨ rule.moves source next := by
  cases fusion with
  | type proof written =>
    rcases ascribedFusionView competing with root | ⟨_, payload, rfl⟩
    · exact .inr root
    · obtain ⟨changed, moved, rfl⟩ := stagedCut_step noBare payload
      obtain ⟨rechecked⟩ := proof.replayBody sound (.single moved)
      exact .inl ⟨_, .single (.ascribeBuilt _ (.cut _ moved)), .single (.root (includes (.type rechecked written)))⟩
  | code proof written =>
    rcases codedFusionView competing with root | ⟨_, payload, rfl⟩
    · exact .inr root
    · obtain ⟨changed, moved, rfl⟩ := stagedCut_step noBare payload
      obtain ⟨rechecked⟩ := proof.replayBody sound (.single moved)
      exact .inl ⟨_, .single (.ascribeBuiltCode _ (.cut _ moved)), .single (.root (includes (.code rechecked written)))⟩

theorem literalCutFusionRules_sound (host : Host) : RootSound (literalCutFusionRules host) host := by
  intro _ _ _ _ _ _ edge
  obtain ⟨calculation⟩ := edge.exact
  exact .principal calculation

theorem literalCutFusionRules_noBare (host : Host) : NoBareCutRoot (literalCutFusionRules host) := by
  intro _ _ _ move
  cases move

theorem cutFusion_rootPeaks (tests : KanRootTests host) : RootContextPeaks (literalCutFusionRules host) := by
  intro _ _ _ _ _ _ _ own other
  rcases CutFusionRoot.properPeak_with (literalCutFusionRules_sound host) id (literalCutFusionRules_noBare host)
    own other with joined | competing
  · exact joined
  · have same := Option.some.inj (((checkFusionRoot_exact tests).mpr own).symm.trans ((checkFusionRoot_exact tests).mpr competing))
    cases same
    exact ReductionJoin.refl _ _

theorem literalCutFusionRules_stronglyNormalizing (host : Host) :
    WellFounded (fun target source : CutSource scope decls => ContextStep (literalCutFusionRules host) source target) :=
  ContextStep.stronglyNormalizing (fun root => root.decreases)

theorem cutFusion_confluent (tests : KanRootTests host) {source first next : CutSource scope decls}
    (left : ContextSteps (literalCutFusionRules host) source first)
    (right : ContextSteps (literalCutFusionRules host) source next) : ReductionJoin (ContextStep (literalCutFusionRules host)) first next :=
  ContextSteps.confluent_of_rootPeaks (cutFusion_rootPeaks tests) (literalCutFusionRules_stronglyNormalizing host) left right


/-- A real wall merge and a real compatible fusion from their common
source. The witness permits fusion anywhere in the residual. -/
structure WallFusionFork {width : Nat} (tags : WallTags width) (walls : RootRelation) (host : Host)
    (first next : CutSource scope decls) : Prop where
  witness : ∃ source,
    ((rankedOrTaggedWallRules tags walls).moves source first ∧ ContextStep (literalCutFusionRules host) source next) ∨
      (ContextStep (literalCutFusionRules host) source first ∧ (rankedOrTaggedWallRules tags walls).moves source next)

theorem WallFusionFork.reverse {width : Nat} {tags : WallTags width} {walls : RootRelation}
    {first next : CutSource scope decls} (fork : WallFusionFork tags walls host first next) :
    WallFusionFork tags walls host next first := by
  obtain ⟨source, ⟨merge, fuse⟩ | ⟨fuse, merge⟩⟩ := fork.witness
  · exact ⟨⟨source, .inr ⟨fuse, merge⟩⟩⟩
  · exact ⟨⟨source, .inl ⟨merge, fuse⟩⟩⟩

structure WallFusionMerge {width : Nat} (tags : WallTags width) (walls : RootRelation) (host : Host)
    (first next : CutSource scope decls) : Prop where
  fork : WallFusionFork tags walls host first next
  smaller : Prod.Lex WallRankLt Nat.lt (taggedWallRank tags next) (taggedWallRank tags first)

def wallFusionMergeRules {width : Nat} (tags : WallTags width) (walls : RootRelation) (host : Host) : RootRelation :=
  ⟨WallFusionMerge tags walls host⟩

private theorem taggedRank_trichotomy {width : Nat} (tags : WallTags width) (first next : CutSource scope decls) :
    Prod.Lex WallRankLt Nat.lt (taggedWallRank tags first) (taggedWallRank tags next) ∨
    taggedWallRank tags first = taggedWallRank tags next ∨
    Prod.Lex WallRankLt Nat.lt (taggedWallRank tags next) (taggedWallRank tags first) := by
  rcases wallRank_trichotomy (fullWallResidualRank first) (fullWallResidualRank next) with earlier | same | later
  · exact .inl (.left _ _ earlier)
  · rcases Nat.lt_trichotomy (taggedWallRank tags first).2 (taggedWallRank tags next).2 with lower | last | upper
    · exact .inl (Prod.lex_def.mpr (.inr ⟨same, lower⟩))
    · exact .inr (.inl (Prod.ext same last))
    · exact .inr (.inr (Prod.lex_def.mpr (.inr ⟨same.symm, upper⟩)))
  · exact .inr (.inr (.left _ _ later))

theorem WallFusionFork.join {width : Nat} {tags : WallTags width} {walls : RootRelation}
    {first next : CutSource scope decls} (fork : WallFusionFork tags walls host first next)
    (ties : taggedWallRank tags first = taggedWallRank tags next → first = next) :
    ReductionJoin (ContextStep (wallFusionMergeRules tags walls host)) first next := by
  rcases taggedRank_trichotomy tags first next with earlier | same | later
  · exact ⟨first, .refl _, .single (.root ⟨fork.reverse, earlier⟩)⟩
  · cases ties same
    exact ReductionJoin.refl _ _
  · exact ⟨next, .single (.root ⟨fork, later⟩), .refl _⟩

theorem WallFusionFork.join_registered {width : Nat} (table : LiteralWallTable width) (tests : LiteralWallTests table)
    {walls : RootRelation} {first next : CutSource scope decls}
    (fork : WallFusionFork (table.tags tests) walls host first next)
    (left : ∃ digit, table digit = some first) (right : ∃ digit, table digit = some next) :
    ReductionJoin (ContextStep (wallFusionMergeRules (table.tags tests) walls host)) first next :=
  fork.join (table.taggedRank_separates tests left right)

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (graphs : NamedWallGraphs (profile.canonicalRoot least)) (records : ErasureSlideCatalogue (profile.canonicalRoot least))
variable {width : Nat} (tags : WallTags width)

def withTaggedWallCutFusion : RootRelation :=
  ⟨fun source target => (profile.selectedWithTaggedWallMerges least graphs records tags).moves source target ∨
    CutFusionRoot host source target⟩

local notation "Earlier" => profile.withTaggedWallCutFusion least graphs records tags

theorem withTaggedWallCutFusion_sound : RootSound Earlier host := by
  intro _ _ _ _ first next move
  rcases move with other | fusion
  · have before : SourceConversion (profile.selectedWithTaggedWallMerges least graphs records tags) first next :=
      .single (.inl (.root other))
    have actual := (profile.taggedWallMerges_conversion_iff least graphs records tags first next).mp before
    exact (actual.map id (fun step => step.weakenRoots (nextRule := profile.withRankedWallCutFusion least graphs records) Or.inl)).toEquality
      (profile.withRankedWallCutFusion_sound least graphs records)
  · obtain ⟨calculation⟩ := fusion.exact
    exact .principal calculation

theorem withTaggedWallCutFusion_rank {first next : CutSource scope decls} (step : ContextStep Earlier first next) :
    Prod.Lex WallRankLt Nat.lt (taggedWallRank tags next) (taggedWallRank tags first) := by
  rcases ContextStep.splitRootUnion (left := profile.selectedWithTaggedWallMerges least graphs records tags)
    (right := literalCutFusionRules host) step with before | fusion
  · rcases ContextStep.splitRootUnion (left := profile.selectedWithRankedWallMerges least graphs records)
      (right := taggedWallMergeRules tags (profile.canonicalRoot least)) before with old | tagged
    · exact .left _ _ (profile.rankedWallMerges_rank least graphs records old)
    · exact TaggedWallMerge.contextual_rank tagged
  · exact .left _ _ (.left _ _ (fusion.decreases (fun root => root.decreases)))

def withWallFusionJoins : RootRelation :=
  ⟨fun source target => (Earlier).moves source target ∨ (wallFusionMergeRules tags (profile.canonicalRoot least) host).moves source target⟩

local notation "Completed" => profile.withWallFusionJoins least graphs records tags

theorem mixedWallStep_in_cutFusion {source target : CutSource scope decls}
    (wall : (rankedOrTaggedWallRules tags (profile.canonicalRoot least)).moves source target) :
    (Earlier).moves source target :=
  wall.elim (fun ranked => .inl (.inl (.inr ranked))) (fun tagged => .inl (.inr tagged))

private theorem wallFusionFork_conversion {first next : CutSource scope decls}
    (fork : WallFusionFork tags (profile.canonicalRoot least) host first next) : SourceConversion Earlier first next := by
  obtain ⟨_, ⟨merge, fuse⟩ | ⟨fuse, merge⟩⟩ := fork.witness
  · exact .more (.inr (.root (profile.mixedWallStep_in_cutFusion least graphs records tags merge)))
      (.single (.inl (fuse.weakenRoots (nextRule := Earlier) Or.inr)))
  · exact .more (.inr (fuse.weakenRoots (nextRule := Earlier) Or.inr))
      (.single (.inl (.root (profile.mixedWallStep_in_cutFusion least graphs records tags merge))))

theorem wallFusionJoins_conversion_iff (first next : CutSource scope decls) :
    SourceConversion Completed first next ↔ SourceConversion Earlier first next := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ edge
    exact edge.elim (fun prior => .single (.inl (.root prior)))
      (fun merge => profile.wallFusionFork_conversion least graphs records tags merge.fork)
  · intro path
    exact path.map id (fun step => step.weakenRoots Or.inl)

theorem wallFusionJoins_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep Completed first next) := by
  let wall := Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)
  refine Subrelation.wf ?_ (InvImage.wf (taggedWallRank tags) (Prod.lex wall Nat.lt_wfRel).wf)
  intro _ _ step
  rcases ContextStep.splitRootUnion (left := Earlier)
    (right := wallFusionMergeRules tags (profile.canonicalRoot least) host) step with old | joined
  · exact profile.withTaggedWallCutFusion_rank least graphs records tags old
  · exact joined.liftTaggedWallRank tags (rule := wallFusionMergeRules tags (profile.canonicalRoot least) host)
      (fun edge => edge.smaller)

/-- Equal-primary-rank tagged merges commute with any actual
compatible fusion. In this case the joined branch is strictly smaller
in the old constructor counter, so no tie hypothesis is needed. -/
theorem taggedWall_fusion_peak {source merged fused : CutSource scope decls}
    (merge : TaggedWallMerge tags (profile.canonicalRoot least) source merged)
    (fusion : ContextStep (literalCutFusionRules host) source fused) :
    ReductionJoin (ContextStep Completed) merged fused := by
  have smaller := fusion.decreases (fun edge => edge.decreases)
  have tied : merged.reductionWeight = source.reductionWeight := congrArg Prod.fst merge.tied
  have weight : fused.reductionWeight < merged.reductionWeight := Nat.lt_of_lt_of_le smaller (Nat.le_of_eq tied.symm)
  have fork : WallFusionFork tags (profile.canonicalRoot least) host merged fused :=
    ⟨⟨source, .inl ⟨.inr merge, fusion⟩⟩⟩
  exact ⟨fused, .single (.root (.inr ⟨fork, .left _ _ (.left _ _ weight)⟩)), .refl _⟩

theorem wallFusion_contextPeak {source merged fused : CutSource scope decls}
    (merge : (rankedOrTaggedWallRules tags (profile.canonicalRoot least)).moves source merged)
    (fusion : ContextStep (literalCutFusionRules host) source fused)
    (ties : taggedWallRank tags merged = taggedWallRank tags fused → merged = fused) :
    ReductionJoin (ContextStep Completed) merged fused :=
  (WallFusionFork.join (tags := tags) (walls := profile.canonicalRoot least) (host := host)
    ⟨⟨source, .inl ⟨merge, fusion⟩⟩⟩ ties).map id
      (fun step => step.weakenRoots (nextRule := Completed) Or.inr)

theorem wallFusionJoins_sound : RootSound Completed host := by
  intro _ _ _ _ first next move
  have retained := (profile.wallFusionJoins_conversion_iff least graphs records tags first next).mp
    (.single (.inl (.root move)))
  exact retained.toEquality (profile.withTaggedWallCutFusion_sound least graphs records tags)

def finiteComponentsWithFusion : RootRelation :=
  ⟨fun source target => (profile.finiteComponentRules least graphs).moves source target ∨ CutFusionRoot host source target⟩

local notation "Finite" => profile.finiteComponentsWithFusion least graphs

def guardedWithAliasesIdentityAndFusion : RootRelation :=
  ⟨fun source target => profile.guardedWithAliasesAndIdentity.moves source target ∨ CutFusionRoot host source target⟩

local notation "Original" => profile.guardedWithAliasesIdentityAndFusion

theorem finiteComponentsWithFusion_conversion_iff (source target : CutSource scope decls) :
    SourceConversion Finite source target ↔ SourceConversion Original source target := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ first next root
    rcases root with finite | fusion
    · have checked : SourceConversion (profile.finiteComponentRules least graphs) first next := .single (.inl (.root finite))
      exact ((profile.finiteComponentConversion_iff least graphs first next).mp checked).map id
        (fun step => step.weakenRoots (nextRule := Original) Or.inl)
    · exact .single (.inl (.root (.inr fusion)))
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ first next root
    rcases root with original | fusion
    · have checked : SourceConversion profile.guardedWithAliasesAndIdentity first next := .single (.inl (.root original))
      exact ((profile.finiteComponentConversion_iff least graphs first next).mpr checked).map id
        (fun step => step.weakenRoots (nextRule := Finite) Or.inl)
    · exact .single (.inl (.root (.inr fusion)))

theorem finiteComponentsWithFusion_sound : RootSound Finite host := by
  intro _ _ _ _ _ _ step
  rcases step with finite | fusion
  · exact profile.finiteComponent_sound least graphs finite
  · obtain ⟨calculation⟩ := fusion.exact
    exact .principal calculation

private theorem bare_cut_not_named_frame {ctx : SubstitutionContext} {term : CutSource ctx.source ctx.sourceDecls}
    {frame : NamedWallFrame ctx.target ctx.targetDecls} {label : Nat}
    (impossible : CutSource.cut ctx term = frame.fill label) : False := by
  have read := congrArg (fun term => (NamedWallFrame.read term).isSome) impossible
  rw [NamedWallFrame.read_fill] at read
  cases read

theorem finiteComponentsWithFusion_noBare : NoBareCutRoot Finite := by
  intro ctx body target edge
  rcases edge with ((((wall | alias) | identity) | graph) | erase) | fusion
  · exact (profile.compressedWallMoves_canonical least graphs wall).elim
  · cases alias
  · rcases identity with typed | code
    · cases typed
    · cases code
  · obtain ⟨_, _, literal, _, _⟩ := graph
    exact bare_cut_not_named_frame literal
  · obtain ⟨_, ⟨_, _, _, _, literal⟩, _⟩ := erase
    exact bare_cut_not_named_frame literal
  · cases fusion

theorem finiteCutFusion_properPeak {source first next : CutSource scope decls}
    (fusion : CutFusionRoot host source first) (other : ContextStep Finite source next) :
    ReductionJoin (ContextStep Finite) first next ∨ (Finite).moves source next :=
  fusion.properPeak_with (profile.finiteComponentsWithFusion_sound least graphs) Or.inr
    (profile.finiteComponentsWithFusion_noBare least graphs) other

/-- The least-type alias at a fusion root still checks after the cut
is fused. Both annotations check against the exact original goal. -/
theorem finiteCutFusion_canonicalAliasPeak {source fused rewritten : CutSource scope decls}
    (fusion : CutFusionRoot host source fused) (alias : CanonicalTypeAliasRoot host source rewritten) :
    ReductionJoin (ContextStep Finite) fused rewritten := by
  cases alias with
  | rename old leastType _ _ smaller =>
    cases fusion with
    | type premises formed =>
      have same := Option.some.inj (old.accepts.accepts.symm.trans formed.accepts)
      have goals := congrArg Lexical.TypeReading.expected same
      cases goals
      obtain ⟨checked⟩ := (CutFusionRoot.type premises formed).exact
      obtain ⟨_, _, targetOperand, targetOffered⟩ := Derives.ascribed_operand old.accepts checked.targetAt
      exact ⟨_, .single (.root (.inl (.inl (.inl (.inl (.inr (.rename old leastType targetOperand targetOffered smaller))))))),
        .single (.root (.inr (.type premises leastType.selected.2.accepts)))⟩

theorem finiteComponentsWithFusion_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep Finite first next) := by
  refine Subrelation.wf ?_ (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)
  intro _ _ step
  rcases ContextStep.splitRootUnion (left := profile.finiteComponentRules least graphs)
    (right := literalCutFusionRules host) step with earlier | fusion
  · exact profile.finiteComponent_rank least graphs earlier
  · exact .left _ _ (fusion.decreases (fun root => root.decreases))

theorem finiteFusionWall_properPeak {source first next : CutSource scope decls}
    (wall : profile.compressedWallMoves least graphs source first) (other : ContextStep Finite source next) :
    ReductionJoin (ContextStep Finite) first next ∨ (Finite).moves source next :=
  profile.finiteComponentWall_properPeak_with least graphs (profile.finiteComponentsWithFusion_sound least graphs) Or.inl wall other

/-- Both native fusion roots are found and rechecked by the same
finite pass, including when the residual sits inside a dependent wall. -/
def normalizeFiniteComponentsWithFusion (source : CutSource scope decls) : FinishedReduction Finite source :=
  let checker := (profile.finiteComponentEnumerator least graphs).union (cutFusionEnumerator profile.tests)
  (profile.finiteComponentsWithFusion_stronglyNormalizing least graphs).fix (C := fun term => FinishedReduction Finite term)
    (fun term descend => match found : checker.children term with
      | [] => ⟨term, .refl term, (checker.empty_children_iff term).mp (List.isEmpty_iff.mpr found)⟩
      | child :: _ =>
        let result := descend child.val child.property
        ⟨result.normal, .more child.property result.path, result.terminal⟩) source

theorem normalizeFiniteComponentsWithFusion_recheck {source : CutSource scope decls}
    {reading : SurfaceReading scope} (accepted : Derives host source reading) :
    ∃ result, Derives host (profile.normalizeFiniteComponentsWithFusion least graphs source).normal result ∧
      reading.inferredMember = result.inferredMember :=
  ((profile.normalizeFiniteComponentsWithFusion least graphs source).path.toEquality
    (profile.finiteComponentsWithFusion_sound least graphs)).transport accepted

end GuardedKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
