import CubicalNativeEndpointSkeletonReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open CutBoundary (KanOperands KanPremises FullWall upperWallCut upperWallFrame)
open DependentPaths (endpointSite)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {c : Presheaf.{0}} {s : Telescope c n}

/-- Two fully available rows of one actual checked ordered Kan box.
Both contractions keep their own upper substitution and comparison. -/
structure FullKanWallFork (s : Telescope c n) where
  decls : VariableDeclarations s
  host : Host
  ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)
  cap : SurfaceReading s
  box : KanOperands s
  checked : KanPremises host.lexical ambient cap box
  index : Bool → Fin box.arity
  full : ∀ side, FullWall (box.guards (index side))

namespace FullKanWallFork

variable (fork : FullKanWallFork s)

def source : NativeCutProof s := ofReading fork.checked.result

def cut (side : Bool) : NativeCutProof s :=
  fullKanCut fork.decls fork.checked (fork.index side) (fork.full side)

def result (side : Bool) : NativeCutProof s :=
  let index := fork.index side
  let upper := upperWallCut fork.decls (fork.box.guards index) (fork.full side)
  let compare := upperWallFrame fork.decls (fork.box.guards index) (fork.full side) fork.ambient.expected.type
  ⟨_, _, .convert (.pull fork.ambient.expected.form (endpointSite c true)) compare.identityIso
    (((fork.checked.walls index).term.read.eliminateAlong s upper.geometry.map).allowCuts)⟩

theorem selects (side : Bool) : KanFullBeta fork.source (fork.cut side) :=
  .contract fork.decls fork.checked (fork.index side) (fork.full side)

theorem discharge (side : Bool) : Step (fork.cut side) (fork.result side) := by
  let index := fork.index side
  let upper := upperWallCut fork.decls (fork.box.guards index) (fork.full side)
  let compare := upperWallFrame fork.decls (fork.box.guards index) (fork.full side) fork.ambient.expected.type
  exact .atProof (.convert (.pull fork.ambient.expected.form (endpointSite c true)) compare.identityIso
    (.contract upper.geometry.code (fork.checked.walls index).term.read))

theorem branch (side : Bool) :
    ReductionPath (ContextualComputation endpointSkeletonRoots) fork.source (fork.result side) := by
  have principal := (fork.selects side).contextual
  have includes : RepairedBoundaryComputation fork.source (fork.cut side) := boundaryComputation_in_repaired principal
  exact .more (withEndpointSkeletonReplay_iff_contextual.mp (.inl (include_old_endpoint_computation
    (.inl (repairedBoundary_in_specialized includes))))) (.single (.inl (fork.discharge side)))

theorem exact_reading (side : Bool) : fork.source.inferredMember = (fork.result side).inferredMember :=
  (fork.selects side).preserves_inferredMember.trans
    (contextualComputation_preserves_inferredMember endpointSkeletonRoots_preservesFormation (.inl (fork.discharge side)))

theorem cutFree (side : Bool) : (fork.result side).proof.explicitCuts = 0 := by
  unfold result
  exact NativeJudgement.allowCuts_count _

end FullKanWallFork

inductive WallReplayPriority where
  | tree
  | conversions
  | skeleton

/-- The normalized walls already have zero cuts. The three remaining
comparisons refine logical size by conversion count and exact shape. -/
def WallReplayPriority.Reduces (priority : WallReplayPriority) (first next : NativeCutProof s) : Prop :=
  match priority with
  | .tree => sizeOf next.proof.tree < sizeOf first.proof.tree
  | .conversions => (sizeOf first.proof.tree = sizeOf next.proof.tree) ∧
      next.proof.conversionCount < first.proof.conversionCount
  | .skeleton => first.endpointReplayRank = next.endpointReplayRank ∧
      next.proof.skeleton.number < first.proof.skeleton.number

inductive FullKanWallReplay (priority : WallReplayPriority) : NativeCutProof s → NativeCutProof s → Prop where
  | witnessed (fork : FullKanWallFork s) (fromFirst : Bool)
      (decrease : priority.Reduces (fork.result fromFirst) (fork.result (!fromFirst))) :
      FullKanWallReplay priority (fork.result fromFirst) (fork.result (!fromFirst))

theorem FullKanWallReplay.preserves_inferredMember {priority : WallReplayPriority}
    {first next : NativeCutProof s} (step : FullKanWallReplay priority first next) :
    first.inferredMember = next.inferredMember := by
  cases step with
  | witnessed fork direction _ =>
    exact (fork.exact_reading direction).symm.trans (fork.exact_reading (!direction))

theorem FullKanWallReplay.witnessed_span {priority : WallReplayPriority}
    {first next : NativeCutProof s} (step : FullKanWallReplay priority first next) :
    ∃ source, ReductionPath (ContextualComputation endpointSkeletonRoots) source first ∧
      ReductionPath (ContextualComputation endpointSkeletonRoots) source next := by
  cases step with
  | witnessed fork direction _ => exact ⟨fork.source, fork.branch direction, fork.branch (!direction)⟩

private theorem FullKanWallReplay.decreases {priority : WallReplayPriority}
    {first next : NativeCutProof s} (step : FullKanWallReplay priority first next) :
    priority.Reduces first next := by
  cases step with
  | witnessed _ _ smaller => exact smaller

private theorem FullKanWallReplay.cuts_eq {priority : WallReplayPriority}
    {first next : NativeCutProof s} (step : FullKanWallReplay priority first next) :
    first.proof.explicitCuts = next.proof.explicitCuts := by
  cases step with
  | witnessed fork side _ => exact (fork.cutFree side).trans (fork.cutFree (!side)).symm

def wallPackedRoots (priority : WallReplayPriority) : PackedRoots := ⟨FullKanWallReplay priority⟩

def wallReplayRoots : NativeJudgement.RootRelation :=
  (wallPackedRoots .tree).align.union
    ((wallPackedRoots .conversions).align.union (wallPackedRoots .skeleton).align)

abbrev WithRankedKanWalls (first next : NativeCutProof s) : Prop :=
  WithEndpointSkeletonReplay first next ∨ Compatible wallReplayRoots first next

theorem FullKanWallReplay.contextual {priority : WallReplayPriority}
    {first next : NativeCutProof s} (move : FullKanWallReplay priority first next) :
    WithRankedKanWalls first next := by
  have aligned := (wallPackedRoots priority).compatible move move.preserves_inferredMember
  cases priority
  · exact .inr (aligned.weakenRoots (larger := wallReplayRoots) Or.inl)
  · exact .inr (aligned.weakenRoots (larger := wallReplayRoots) (fun step => .inr (.inl step)))
  · exact .inr (aligned.weakenRoots (larger := wallReplayRoots) (fun step => .inr (.inr step)))

theorem wallReplayRoots_preservesFormation : wallReplayRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation
    ((wallPackedRoots .tree).align_preservesFormation FullKanWallReplay.preserves_inferredMember)
    (NativeJudgement.RootRelation.union_preservesFormation
      ((wallPackedRoots .conversions).align_preservesFormation FullKanWallReplay.preserves_inferredMember)
      ((wallPackedRoots .skeleton).align_preservesFormation FullKanWallReplay.preserves_inferredMember))

theorem withRankedKanWalls_preserves_inferredMember {first next : NativeCutProof s}
    (step : WithRankedKanWalls first next) : first.inferredMember = next.inferredMember :=
  step.elim withEndpointSkeletonReplay_preserves_inferredMember
    (Compatible.preserves_inferredMember wallReplayRoots_preservesFormation)

private theorem wall_contextual_rank_lt {first next : NativeCutProof s}
    (step : Compatible wallReplayRoots first next) : EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank := by
  cases step with
  | atProof move =>
    rcases move.splitUnion with logical | remaining
    · have smaller := logical.decreases_tree (fun edge => by
        change FullKanWallReplay .tree _ _ at edge
        exact edge.decreases)
      exact .left _ _ (.left _ _ (.left _ _ smaller))
    · rcases remaining.splitUnion with conversion | skeleton
      · have equal := compatible_preserves_treeSize_and_cuts (fun edge => by
          have replay : FullKanWallReplay .conversions _ _ := edge
          exact ⟨replay.decreases.1, replay.cuts_eq⟩) conversion
        have smaller := conversion.decreases_conversions (fun edge =>
          (show FullKanWallReplay .conversions _ _ from edge).decreases.2)
        apply Prod.Lex.left
        change Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt
          ((sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _), NativeJudgement.conversionCount _)
          ((sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _), NativeJudgement.conversionCount _)
        rw [equal.1, equal.2]
        exact .right _ smaller
      · have equal := compatible_preserves_treeSize_and_cuts (fun edge => by
          have replay : FullKanWallReplay .skeleton _ _ := edge
          exact ⟨congrArg (fun key : (Nat × Nat) × Nat => key.1.1) replay.decreases.1, replay.cuts_eq⟩) skeleton
        have sameCount := compatible_preserves_conversionCount (fun edge => by
          have replay : FullKanWallReplay .skeleton _ _ := edge
          exact congrArg Prod.snd replay.decreases.1) skeleton
        have smaller := skeleton.decreases_skeleton (fun edge =>
          (show FullKanWallReplay .skeleton _ _ from edge).decreases.2)
        change Prod.Lex (Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt) Nat.lt
          (((sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _), NativeJudgement.conversionCount _),
            (NativeJudgement.skeleton _).number)
          (((sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _), NativeJudgement.conversionCount _),
            (NativeJudgement.skeleton _).number)
        rw [equal.1, equal.2, sameCount]
        exact .right _ smaller

theorem withRankedKanWalls_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof s => WithRankedKanWalls first next) :=
  Subrelation.wf (fun step => step.elim withEndpointSkeletonReplay_rank_lt wall_contextual_rank_lt)
    (InvImage.wf endpointSkeletonRank (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

theorem withRankedKanWalls_rank_lt {first next : NativeCutProof s} (step : WithRankedKanWalls first next) :
    EndpointSkeletonOrder next.endpointSkeletonRank first.endpointSkeletonRank :=
  step.elim withEndpointSkeletonReplay_rank_lt wall_contextual_rank_lt

private theorem wall_contextual_span {first next : NativeCutProof s} (replay : Compatible wallReplayRoots first next) :
    ∃ source, ReductionPath (ContextualComputation endpointSkeletonRoots) source first ∧
      ReductionPath (ContextualComputation endpointSkeletonRoots) source next := by
  have liftSpan (priority : WallReplayPriority) (edge : Compatible (wallPackedRoots priority).align first next) :
      ∃ source, ReductionPath (ContextualComputation endpointSkeletonRoots) source first ∧
        ReductionPath (ContextualComputation endpointSkeletonRoots) source next :=
    (wallPackedRoots priority).lift_root_span endpointSkeletonRoots_preservesFormation FullKanWallReplay.witnessed_span edge
  cases replay with
  | atProof step =>
    rcases step.splitUnion with tree | rest
    · exact liftSpan .tree (.atProof tree)
    · rcases rest.splitUnion with conversions | skeleton
      · exact liftSpan .conversions (.atProof conversions)
      · exact liftSpan .skeleton (.atProof skeleton)

private theorem withRankedKanWalls_expands {first next : NativeCutProof s} (step : WithRankedKanWalls first next) :
    SymmetricConversion WithEndpointSkeletonReplay first next := by
  rcases step with old | replay
  · exact .single (.inl old)
  · obtain ⟨_, before, after⟩ := wall_contextual_span replay
    have liftOld {left right : NativeCutProof s} (step : ContextualComputation endpointSkeletonRoots left right) :
        ReductionPath WithEndpointSkeletonReplay left right :=
      .single (withEndpointSkeletonReplay_iff_contextual.mpr step)
    exact (SymmetricConversion.of_path (before.lift id liftOld)).reverse.trans (SymmetricConversion.of_path (after.lift id liftOld))

/-- Every compatible wall replay is a finite old conversion through
the actual common checked box. Existing conversions are all retained. -/
theorem withRankedKanWalls_conversion_iff {first next : NativeCutProof s} :
    SymmetricConversion WithRankedKanWalls first next ↔ SymmetricConversion WithEndpointSkeletonReplay first next := by
  constructor
  · intro path
    exact path.lift id (fun edge => edge.elim withRankedKanWalls_expands
      (fun reverse => (withRankedKanWalls_expands reverse).reverse))
  · intro path
    exact path.lift id (fun edge => .single (edge.imp Or.inl Or.inl))

/-- For unequal refined ranks, the two checked full-wall schedules
join by a literal, conversion-preserving replay. -/
theorem FullKanWallFork.joins_of_distinctRank (fork : FullKanWallFork s)
    (different : (fork.result false).endpointSkeletonRank ≠ (fork.result true).endpointSkeletonRank) :
    ReductionJoin WithRankedKanWalls (fork.result false) (fork.result true) := by
  by_cases size : sizeOf (fork.result false).proof.tree = sizeOf (fork.result true).proof.tree
  · by_cases conversions : (fork.result false).proof.conversionCount = (fork.result true).proof.conversionCount
    · have rank : (fork.result false).endpointReplayRank = (fork.result true).endpointReplayRank :=
        Prod.ext (Prod.ext size ((fork.cutFree false).trans (fork.cutFree true).symm)) conversions
      have unequal : (fork.result false).proof.skeleton.number ≠ (fork.result true).proof.skeleton.number :=
        fun same => different (Prod.ext rank same)
      rcases Nat.lt_or_gt_of_ne unequal with smaller | smaller
      · exact ⟨fork.result false, .refl _, .single
          (FullKanWallReplay.witnessed (priority := .skeleton) fork true ⟨rank.symm, smaller⟩).contextual⟩
      · exact ⟨fork.result true, .single
          (FullKanWallReplay.witnessed (priority := .skeleton) fork false ⟨rank, smaller⟩).contextual, .refl _⟩
    · rcases Nat.lt_or_gt_of_ne conversions with smaller | smaller
      · exact ⟨fork.result false, .refl _, .single
          (FullKanWallReplay.witnessed (priority := .conversions) fork true ⟨size.symm, smaller⟩).contextual⟩
      · exact ⟨fork.result true, .single
          (FullKanWallReplay.witnessed (priority := .conversions) fork false ⟨size, smaller⟩).contextual, .refl _⟩
  · rcases Nat.lt_or_gt_of_ne size with smaller | smaller
    · exact ⟨fork.result false, .refl _, .single (FullKanWallReplay.witnessed (priority := .tree) fork true smaller).contextual⟩
    · exact ⟨fork.result true, .single (FullKanWallReplay.witnessed (priority := .tree) fork false smaller).contextual, .refl _⟩

namespace CheckedTwoWalls

open FormationCompiler (Derivation)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)
open LexicalRussell.Direct.SyntaxKey (Tree)
open PathConfluenceObstruction (eqIso registry)

private abbrev site := Telescope.empty terminal
private def face : WrittenFace site := .ofScoped site .top
private abbrev wallScope := Telescope.dimension (.face site face.interpret.face)
private def guards (_ : Fin 2) : WrittenFace site := face

private theorem full : FullWall face := by
  intro d point
  change ((WrittenFace.ofScoped site .top).interpret).face.holds point
  rw [WrittenFace.interpret_scoped]
  change (site.quoteExpression point .top).val.erase.holds [] = true
  change (NeutralSpines.DimensionCode.ofExpression BoundSides.Dimension.top).val.erase.eval
    ([].contains : CCHMGeometry.Literal → Bool) = true
  rw [NeutralSpines.DimensionCode.ofExpression_eval]
  rfl

private def family : DependentPaths.Ambient terminal :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩
private def ambient : Lexical.TypeReading (intervalProduct terminal) := ⟨⟨family, .given family⟩, none⟩
private def capForm : Derivation terminal (family.reindex (endpointSite terminal false)) :=
  .pull ambient.expected.form (endpointSite terminal false)
private def wallForm : Derivation _ (family.reindex face.interpret.includeInterval) :=
  .pull ambient.expected.form face.interpret.includeInterval

private def capValue : Section (family.reindex (endpointSite terminal false)) :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def wallValue : Section (family.reindex face.interpret.includeInterval) :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def cap : SurfaceReading site := .ofDecorated (.given capForm capValue)
private def inputForm (i : Fin 2) : Derivation _ (family.reindex face.interpret.includeInterval) :=
  if i.val = 0 then wallForm else .given _
private def wall (i : Fin 2) : SurfaceReading wallScope := .ofDecorated (.given (inputForm i) wallValue)
private def box : KanOperands site := ⟨2, guards, wall⟩

private noncomputable def checkBoundary {ctx : Presheaf.{0}} {arity : Nat}
    (faces : Fin arity → DependentKan.Exterior ctx) (line : DependentPaths.Ambient ctx) :
    DependentKan.BoundaryCheck faces line := by
  classical
  exact ⟨fun cap walls => decide (DependentKan.Valid faces cap walls), fun _ _ => Iff.of_eq decide_eq_true_eq⟩

private noncomputable def host : Host where
  lexical := {
    conversions := registry
    typeName _ _ := none
    termName _ _ := none
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary faces line := some (checkBoundary faces line) }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private theorem exactId {ctx : Presheaf.{0}} {type : ScheduledRussellProducts.Small ctx}
    (old new : Derivation ctx type) :
    registry.query old new = some (FibrantIso.identity type) := by
  classical
  change (if isSame : type = type then some (eqIso isSame) else none) = _
  exact dite_eq_left rfl

private def capChecked : SurfaceAt site capForm := ⟨_, .convert capForm (FibrantIso.identity _) cap.term, rfl⟩
private def wallChecked (i : Fin 2) : box.Checked ambient.expected.form i :=
  ⟨_, .convert wallForm (FibrantIso.identity _) (wall i).term, rfl⟩

private noncomputable def checked : KanPremises host.lexical ambient cap box where
  lower := capChecked
  walls := wallChecked
  capChecked := (cap.coerce_exact registry capForm capChecked).mpr ⟨_, exactId _ _, rfl⟩
  wallsChecked i := ((wall i).coerce_exact registry wallForm (wallChecked i)).mpr ⟨_, exactId _ _, rfl⟩
  boundary := checkBoundary box.faces ambient.expected.type
  offered := rfl
  fits := by
    constructor
    · intro d index point
      rfl
    · intro d first next point onFirst onNext
      rfl

private noncomputable def fork : FullKanWallFork site where
  decls := VariableDeclarations.default site
  host := host
  ambient := ambient
  cap := cap
  box := box
  checked := checked
  index side := if side then (1 : Fin 2) else (0 : Fin 2)
  full _ := full

/-- The literal full rows have the same old rank and different
supplied formation shapes. Both accepted schedules reach a common
typed proof in the new relation. -/
theorem checked_equalRank_wall_fork_joins :
    KanFullBeta fork.source (fork.cut false) ∧ KanFullBeta fork.source (fork.cut true) ∧
    (fork.result false).endpointReplayRank = (fork.result true).endpointReplayRank ∧
    (fork.result false).inferredMember = (fork.result true).inferredMember ∧
    ReductionJoin WithRankedKanWalls (fork.result false) (fork.result true) := by
  have oldRank : (fork.result false).endpointReplayRank = (fork.result true).endpointReplayRank := rfl
  have unequal : (fork.result false).endpointSkeletonRank ≠ (fork.result true).endpointSkeletonRank := by
    intro same
    have keySame := congrArg Prod.snd same
    have shapeSame : (fork.result false).proof.skeleton = (fork.result true).proof.skeleton :=
      Tree.number_inj keySame
    have belowUpper := (Tree.fork.inj (Tree.fork.inj shapeSame).2).2
    have supplied := (Tree.fork.inj (Tree.fork.inj belowUpper).2).2
    have originalForm := (Tree.fork.inj (Tree.fork.inj supplied).2).2
    cases originalForm
  exact ⟨fork.selects false, fork.selects true, oldRank,
    (fork.exact_reading false).symm.trans (fork.exact_reading true), fork.joins_of_distinctRank unequal⟩

end CheckedTwoWalls

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
