import CubicalLexicalDirectRankedWallMerges
import CubicalLexicalDirectCutFusion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (fullWallTarget upperWallCut)
open DependentPaths (endpointSite)

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n}
variable {decls : VariableDeclarations scope}
variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}

/-- Substitute one independently rechecked whole wall whose converted
section is fixed. The actual cap, written guard order, and host's
boundary test are preserved. -/
def CheckedKanHead.replaceConvertedWall
    (head : CheckedKanHead host family cap guards walls) (index : Fin arity)
    (replacement : WallSource (decls := decls) guards index)
    (read : SurfaceReading (.dimension (.face scope (guards index).interpret.face)))
    (accepted : Derives host replacement read)
    (selected : SurfaceAt (.dimension (.face scope (guards index).interpret.face))
      (.pull head.ambient.expected.form (guards index).interpret.includeInterval))
    (chosen : read.coerce host.lexical.conversions
      (.pull head.ambient.expected.form (guards index).interpret.includeInterval) = some selected)
    (agrees : selected.member = (head.boundary.walls index).member) :
    CheckedKanHead host family cap guards (replaceWall guards walls index replacement) := by
  let sides (row : Fin arity) : SurfaceReading (.dimension (.face scope (guards row).interpret.face)) :=
    if same : row = index then same.symm ▸ read else head.sides row
  let converted (row : Fin arity) : SurfaceAt (.dimension (.face scope (guards row).interpret.face))
      (.pull head.ambient.expected.form (guards row).interpret.includeInterval) :=
    if same : row = index then same.symm ▸ selected else head.boundary.walls row
  have wallAt (row : Fin arity) : Derives host (replaceWall guards walls index replacement row) (sides row) := by
    by_cases same : row = index
    · subst row
      simpa [replaceWall, sides] using accepted
    · simpa [replaceWall, sides, same] using head.wallsAt row
  have wallSelected (row : Fin arity) : (sides row).coerce host.lexical.conversions
      (.pull head.ambient.expected.form (guards row).interpret.includeInterval) = some (converted row) := by
    by_cases same : row = index
    · subst row
      simpa [sides, converted] using chosen
    · simpa [sides, converted, same, CutBoundary.KanOperands.checkAt] using head.boundary.wallsChecked row
  have members : (fun row => (converted row).member) = fun row => (head.boundary.walls row).member := by
    funext row
    by_cases same : row = index
    · subst row
      simpa [converted] using agrees
    · simp [converted, same]
  exact ⟨head.ambient, head.lower, sides, head.familyAt, head.capAt, wallAt,
    ⟨head.boundary.lower, converted, head.boundary.capChecked, wallSelected,
      head.boundary.boundary, head.boundary.offered, members.symm ▸ head.boundary.fits⟩⟩

/-- Fusion is checked at the generated wall ascription. Inverting
its new derivation independently finds the new raw wall and the
actual coercion at that box formation. -/
theorem KanRootCertificate.fusion_convertedWall
    {head : CheckedKanHead host family cap guards walls} {index : Fin arity}
    {codes : KanAnnotations scope} (cert : KanRootCertificate head index codes)
    (least : AscriptionGoalTests host) {replacement : WallSource (decls := decls) guards index}
    (move : CutFusionRoot host (.ascribeBuilt (cert.canonicalCodes least).wall (walls index))
      (.ascribeBuilt (cert.canonicalCodes least).wall replacement)) :
    ∃ (read : SurfaceReading (.dimension (.face scope (guards index).interpret.face)))
      (selected : SurfaceAt (.dimension (.face scope (guards index).interpret.face))
        (.pull head.ambient.expected.form (guards index).interpret.includeInterval)),
      Derives host replacement read ∧
      read.coerce host.lexical.conversions
        (.pull head.ambient.expected.form (guards index).interpret.includeInterval) = some selected ∧
      selected.member = (head.boundary.walls index).member := by
  obtain ⟨calculation⟩ := move.exact
  let lineAt := (cert.canonicalize least).wallAt.accepts
  obtain ⟨read, selected, accepted, chosen⟩ := Derives.ascribed_operand lineAt calculation.targetAt
  let first : Derives host (.ascribeBuilt (cert.canonicalCodes least).wall (walls index))
      (.ofDecorated (head.boundary.walls index).term) :=
    .ascribeBuilt lineAt (head.wallsAt index) (head.boundary.wallsChecked index)
  let next : Derives host (.ascribeBuilt (cert.canonicalCodes least).wall replacement)
      (.ofDecorated selected.term) := .ascribeBuilt lineAt accepted chosen
  have exactRead := (congrArg SurfaceReading.inferredMember (CutSource.sameReading next calculation.targetAt)).trans
    (calculation.reads.symm.trans
      (congrArg SurfaceReading.inferredMember (CutSource.sameReading calculation.sourceAt first)))
  have literal := selected.literalReading.symm.trans (exactRead.trans (head.boundary.walls index).literalReading)
  exact ⟨read, selected, accepted, chosen, eq_of_heq ((InferredMember.mk.injEq ..).mp literal).2.1⟩

section Requalify

variable (head : CheckedKanHead host family cap guards walls) (index : Fin arity)
variable (replacement : WallSource (decls := decls) guards index)
variable (read : SurfaceReading (.dimension (.face scope (guards index).interpret.face)))
variable (accepted : Derives host replacement read)
variable (selected : SurfaceAt (.dimension (.face scope (guards index).interpret.face))
  (.pull head.ambient.expected.form (guards index).interpret.includeInterval))
variable (chosen : read.coerce host.lexical.conversions
  (.pull head.ambient.expected.form (guards index).interpret.includeInterval) = some selected)
variable (agrees : selected.member = (head.boundary.walls index).member)

local notation "Moved" => head.replaceConvertedWall index replacement read accepted selected chosen agrees

/-- The same full-wall annotation certificate remains valid for every
row once the replaced box has been independently rechecked. -/
def KanRootCertificate.afterConvertedReplacement {row : Fin arity} {codes : KanAnnotations scope}
    (cert : KanRootCertificate head row codes) : KanRootCertificate Moved row codes :=
  ⟨cert.full, cert.wallAt, cert.upperAt, cert.offered⟩

theorem KanRootCertificate.afterConvertedReplacement_codes
    {row : Fin arity} {codes : KanAnnotations scope}
    (cert : KanRootCertificate head row codes) (least : AscriptionGoalTests host) :
    (cert.afterConvertedReplacement head index replacement read accepted selected chosen agrees).canonicalCodes least =
      cert.canonicalCodes least := rfl

theorem CheckedKanHead.replaceConvertedWall_reading :
    (Moved).boundary.result.inferredMember = head.boundary.result.inferredMember := by
  rw [CutBoundary.KanPremises.result_reading, CutBoundary.KanPremises.result_reading]
  have members : (fun row => ((Moved).boundary.walls row).member) = fun row => (head.boundary.walls row).member := by
    funext row
    by_cases same : row = index
    · subst row
      simpa [CheckedKanHead.replaceConvertedWall] using agrees
    · simp [CheckedKanHead.replaceConvertedWall, same]
  have composition {first next : DependentKan.Sides (fun row => (guards row).interpret) head.ambient.expected.type}
      (same : first = next)
      (firstFits : DependentKan.Valid (fun row => (guards row).interpret) head.boundary.lower.member first)
      (nextFits : DependentKan.Valid (fun row => (guards row).interpret) head.boundary.lower.member next) :
      DependentKan.compose firstFits = DependentKan.compose nextFits := by
    subst next
    rfl
  exact congrArg (fun member => InferredMember.mk _ member
    (.pull head.ambient.expected.form (endpointSite context true)))
    (composition members (Moved).boundary.fits head.boundary.fits)

end Requalify

/-- The given reductions really happen inside the old upper cut.
The endpoint and both literal annotation spellings stay fixed. -/
theorem KanRootCertificate.fusion_step_in_residual
    {head : CheckedKanHead host family cap guards walls} {index : Fin arity}
    {codes : KanAnnotations scope} (cert : KanRootCertificate head index codes)
    (least : AscriptionGoalTests host) {replacement : WallSource (decls := decls) guards index}
    (move : CutFusionRoot host (.ascribeBuilt (cert.canonicalCodes least).wall (walls index))
      (.ascribeBuilt (cert.canonicalCodes least).wall replacement)) :
    ContextStep (principalWithCutFusion host) (cert.canonicalize least).target
      (fullWallTarget (guards index) cert.full replacement (cert.canonicalCodes least).wall
        (cert.canonicalCodes least).upper) := by
  exact .ascribeBuilt _ (.cut _ (.root (.inr move)))

namespace GuardedKanProfile

/-- A real residual/same-ascription fusion peak joins by changing just
the left whole wall of the common original composition. Both converted
sections are checked in their actual restricted scope. Since fusion
strictly shortens this branch, no residual tie assumption is needed. -/
theorem equalWeightWallMerge_fusion_join (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    (graphs : NamedWallGraphs (profile.canonicalRoot least))
    (records : ErasureSlideCatalogue (profile.canonicalRoot least))
    {head : CheckedKanHead host family cap guards walls} {left right : Fin arity}
    {leftCodes rightCodes : KanAnnotations scope}
    (first : KanRootCertificate head left leftCodes) (next : KanRootCertificate head right rightCodes)
    (leftAvailable : (profile.decideWall (guards left)).isSome = true)
    (rightAvailable : (profile.decideWall (guards right)).isSome = true)
    (leftListed : leftCodes ∈ profile.candidates scope family guards left)
    (rightListed : rightCodes ∈ profile.candidates scope family guards right)
    (different : left ≠ right)
    (sameWeight : (next.canonicalize least).target.reductionWeight =
      (first.canonicalize least).target.reductionWeight)
    {replacement : WallSource (decls := decls) guards left}
    (fusion : CutFusionRoot host (.ascribeBuilt (first.canonicalCodes least).wall (walls left))
      (.ascribeBuilt (first.canonicalCodes least).wall replacement)) :
    ContextStep (profile.selectedWithRankedWallMerges least graphs records) (next.canonicalize least).target
      (fullWallTarget (guards left) first.full replacement (first.canonicalCodes least).wall
        (first.canonicalCodes least).upper) := by
  obtain ⟨read, selected, accepted, chosen, agrees⟩ := first.fusion_convertedWall least fusion
  let movedHead := head.replaceConvertedWall left replacement read accepted selected chosen agrees
  let movedFirst := first.afterConvertedReplacement head left replacement read accepted selected chosen agrees
  let movedNext := next.afterConvertedReplacement head left replacement read accepted selected chosen agrees
  have firstTarget : (movedFirst.canonicalize least).target =
      fullWallTarget (guards left) first.full replacement (first.canonicalCodes least).wall
        (first.canonicalCodes least).upper := by
    change fullWallTarget (guards left) first.full (replaceWall guards walls left replacement left)
      (first.canonicalCodes least).wall (first.canonicalCodes least).upper = _
    simp [replaceWall]
  have nextTarget : (movedNext.canonicalize least).target = (next.canonicalize least).target := by
    change fullWallTarget (guards right) next.full (replaceWall guards walls left replacement right)
      (next.canonicalCodes least).wall (next.canonicalCodes least).upper = _
    rw [show replaceWall guards walls left replacement right = walls right by simp [replaceWall, Ne.symm different]]
    rfl
  have witness : FullWallResidualFork (profile.canonicalRoot least) (next.canonicalize least).target
      (fullWallTarget (guards left) first.full replacement (first.canonicalCodes least).wall
        (first.canonicalCodes least).upper) :=
    ⟨⟨arity, family, cap, guards, replaceWall guards walls left replacement,
      ⟨movedHead, right, rightCodes, rightAvailable, rightListed, movedNext, nextTarget.symm⟩,
      ⟨movedHead, left, leftCodes, leftAvailable, leftListed, movedFirst, firstTarget.symm⟩⟩⟩
  have smaller : replacement.reductionWeight < (walls left).reductionWeight :=
    Nat.lt_of_add_lt_add_right (show replacement.reductionWeight + 1 < (walls left).reductionWeight + 1
      from fusion.decreases)
  have outer :
      (fullWallTarget (guards left) first.full replacement (first.canonicalCodes least).wall
        (first.canonicalCodes least).upper).reductionWeight < (first.canonicalize least).target.reductionWeight :=
    Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.add_lt_add_right smaller 1) 1) 1
  exact .root (.inr ⟨witness, .left _ _ (Nat.lt_of_lt_of_le outer (Nat.le_of_eq sameWeight.symm))⟩)

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (graphs : NamedWallGraphs (profile.canonicalRoot least))
variable (records : ErasureSlideCatalogue (profile.canonicalRoot least))

/-- Retain the whole ranked wall phase and add the two checked cut
fusion rules. -/
def withRankedWallCutFusion : RootRelation :=
  ⟨fun first next => (profile.selectedWithRankedWallMerges least graphs records).moves first next ∨
    CutFusionRoot host first next⟩

theorem withRankedWallCutFusion_sound : RootSound (profile.withRankedWallCutFusion least graphs records) host := by
  intro _ _ _ _ first next edge
  rcases edge with keep | fusion
  · have path : SourceConversion (profile.selectedWithRankedWallMerges least graphs records) first next :=
      .single (.inl (.root keep))
    have erasures := (profile.rankedWallMerges_conversion_iff least graphs records first next).mp path
    have components := (profile.postComponentErasure_conversion_iff least graphs records first next).mp erasures
    have identity := (profile.selectedWithComponentErasures_conversion_iff least records graphs first next).mp components
    exact identity.toEquality (profile.selectedIdentityReplayRules least).sound
  · obtain ⟨calculation⟩ := fusion.exact
    exact .principal calculation

theorem withRankedWallCutFusion_observe {first next : CutSource scope decls}
    (step : ContextStep (profile.withRankedWallCutFusion least graphs records) first next) :
    observe host first = observe host next :=
  (step.toEquality (profile.withRankedWallCutFusion_sound least graphs records)).observe_eq

theorem withRankedWallCutFusion_rank {first next : CutSource scope decls}
    (step : ContextStep (profile.withRankedWallCutFusion least graphs records) first next) :
    WallRankLt (fullWallResidualRank next) (fullWallResidualRank first) := by
  rcases ContextStep.splitRootUnion
    (left := profile.selectedWithRankedWallMerges least graphs records)
    (right := (⟨CutFusionRoot host⟩ : RootRelation)) step with walls | fusion
  · rcases ContextStep.splitRootUnion
      (left := profile.selectedWithComponentErasureJoins least graphs records)
      (right := rankedWallMergeRules (profile.canonicalRoot least)) walls with earlier | merged
    · rcases ContextStep.splitRootUnion (left := profile.selectedWithComponentErasures least records graphs)
        (right := profile.postComponentErasureRules least graphs records) earlier with components | erased
      · exact profile.selectedWithComponentErasures_rank least records graphs components
      · exact profile.postErasure_rank least graphs records erased
    · exact RankedWallMerge.contextual_rank merged
  · exact .left _ _ (fusion.decreases (fun move => move.decreases))

theorem withRankedWallCutFusion_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (profile.withRankedWallCutFusion least graphs records) first next) :=
  Subrelation.wf (fun step => profile.withRankedWallCutFusion_rank least graphs records step)
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)

/-- An old label merge and fusion under its generated least wall
ascription have literally the same descendant in the combined phase. -/
theorem fullWallResidualMerge_fusion_peak
    {head : CheckedKanHead host family cap guards walls} {left right : Fin arity}
    {leftCodes rightCodes : KanAnnotations scope}
    (first : KanRootCertificate head left leftCodes) (next : KanRootCertificate head right rightCodes)
    (leftAvailable : (profile.decideWall (guards left)).isSome = true)
    (rightAvailable : (profile.decideWall (guards right)).isSome = true)
    (leftListed : leftCodes ∈ profile.candidates scope family guards left)
    (rightListed : rightCodes ∈ profile.candidates scope family guards right)
    (merge : FullWallResidualMerge (profile.canonicalRoot least)
      (first.canonicalize least).target (next.canonicalize least).target)
    {replacement : WallSource (decls := decls) guards left}
    (fusion : CutFusionRoot host (.ascribeBuilt (first.canonicalCodes least).wall (walls left))
      (.ascribeBuilt (first.canonicalCodes least).wall replacement)) :
    let target := fullWallTarget (guards left) first.full replacement (first.canonicalCodes least).wall
      (first.canonicalCodes least).upper
    ContextStep (profile.withRankedWallCutFusion least graphs records)
      (first.canonicalize least).target (next.canonicalize least).target ∧
    ContextStep (profile.withRankedWallCutFusion least graphs records) (first.canonicalize least).target target ∧
    ContextStep (profile.withRankedWallCutFusion least graphs records) (next.canonicalize least).target target := by
  have sameWeight := (preorderWord_length (next.canonicalize least).target).symm.trans
    ((congrArg List.length merge.word).trans (preorderWord_length (first.canonicalize least).target))
  have distinct := merge.canonical_rows_distinct profile least first next
  have descent : WallRankLt (fullWallResidualRank (next.canonicalize least).target)
      (fullWallResidualRank (first.canonicalize least).target) :=
    Prod.lex_def.mpr (.inr ⟨sameWeight, Prod.lex_def.mpr (.inr ⟨merge.annotations, merge.labels⟩)⟩)
  have joined := profile.equalWeightWallMerge_fusion_join least graphs records first next
    leftAvailable rightAvailable leftListed rightListed distinct sameWeight fusion
  exact ⟨.root (.inl (.inr ⟨merge.fork, descent⟩)),
    .ascribeBuilt _ (.cut _ (.root (.inr fusion))),
    joined.weakenRoots (nextRule := profile.withRankedWallCutFusion least graphs records) Or.inl⟩

end GuardedKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
