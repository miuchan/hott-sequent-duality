import CubicalLexicalDirectPostComponentPeaks
import CubicalLexicalDirectFiniteComponentSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open Lexical (SubstitutionContext)

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

/-- The literal upper annotation and typed cut retained by an
erased wall. The deleted wall annotation is recovered separately. -/
inductive ErasedWallFrame : {c : Presheaf.{0}} → {k : Nat} → (s : Telescope c k) → VariableDeclarations s → Type 1
  | mk (substitution : SubstitutionContext)
      (upper : Expr .formation substitution.m substitution.target.dimensionCount) :
      ErasedWallFrame substitution.target substitution.targetDecls

namespace ErasedWallFrame

def fill : ErasedWallFrame scope decls → Nat → CutSource scope decls
  | .mk substitution upper, label => .ascribeBuilt upper (.cut substitution (.name label))

def WallCode : ErasedWallFrame scope decls → Type
  | .mk ctx _ => Expr .formation ctx.n ctx.source.dimensionCount

def restore (frame : ErasedWallFrame scope decls) : frame.WallCode → NamedWallFrame scope decls :=
  match frame with
  | .mk ctx upper => fun wall => .mk ctx upper wall

theorem restore_transport {first next : ErasedWallFrame scope decls} (same : first = next) (wall : next.WallCode) :
    first.restore (cast (congrArg WallCode same.symm) wall) = next.restore wall := by
  cases same
  rfl

abbrev Read (term : CutSource scope decls) :=
  {named : ErasedWallFrame scope decls × Nat // named.1.fill named.2 = term}

private def readCut : {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} → {ds : VariableDeclarations s} →
    (body : CutSource s ds) → (upper : Expr .formation k s.dimensionCount) → Option (Read (.ascribeBuilt upper body))
  | _, _, _, _, .cut ctx (.name label), upper => some ⟨⟨.mk ctx upper, label⟩, rfl⟩
  | _, _, _, _, _, _ => none

def read : (term : CutSource scope decls) → Option (Read term)
  | .ascribeBuilt upper body => readCut body upper
  | _ => none

theorem read_fill (frame : ErasedWallFrame scope decls) (label : Nat) :
    read (frame.fill label) = some ⟨⟨frame, label⟩, rfl⟩ := by
  cases frame
  rfl

theorem fill_inj {first next : ErasedWallFrame scope decls} {a b : Nat}
    (same : first.fill a = next.fill b) : first = next ∧ a = b := by
  have readback := congrArg (fun term => (read term).map Subtype.val) same
  simpa only [read_fill, Option.map_some, Option.some.injEq, Prod.mk.injEq] using readback

end ErasedWallFrame

def NamedWallFrame.erasedFrame : NamedWallFrame scope decls → ErasedWallFrame scope decls
  | .mk ctx upper _ => .mk ctx upper

theorem NamedWallFrame.erasedFrame_fill (frame : NamedWallFrame scope decls) (label : Nat) :
    frame.erasedFrame.fill label = frame.erasedFill label := by
  cases frame
  rfl

def NamedWallFrame.deletedCode (frame : NamedWallFrame scope decls) : frame.erasedFrame.WallCode :=
  match frame with
  | .mk _ _ wall => wall

theorem NamedWallFrame.restore_erasedFrame (frame : NamedWallFrame scope decls) :
    frame.erasedFrame.restore frame.deletedCode = frame := by
  cases frame
  rfl

private theorem deleted_code_at_fixed_frame (frame : ErasedWallFrame scope decls) {left right : frame.WallCode}
    {a b : Nat} {source : CutSource scope decls}
    (first : ErasedNamedFacts host (frame.restore left) a source)
    (next : ErasedNamedFacts host (frame.restore right) b source) : left = right := by
  cases frame with
  | mk ctx upper => exact (first.deletedWall_unique ctx upper next).2

/-- The actual erased judgment determines the entire original
canonical frame, including the erased least wall spelling. -/
theorem ErasedNamedFacts.frame_unique {first next : NamedWallFrame scope decls} {a b : Nat}
    {source : CutSource scope decls} (left : ErasedNamedFacts host first a source)
    (right : ErasedNamedFacts host next b source) : first = next ∧ a = b := by
  have retained : first.erasedFrame.fill a = next.erasedFrame.fill b :=
    (first.erasedFrame_fill a).trans (left.literal.symm.trans (right.literal.trans (next.erasedFrame_fill b).symm))
  obtain ⟨head, labels⟩ := ErasedWallFrame.fill_inj retained
  let rightCode := cast (congrArg ErasedWallFrame.WallCode head.symm) next.deletedCode
  have restored : first.erasedFrame.restore rightCode = next :=
    (ErasedWallFrame.restore_transport head next.deletedCode).trans next.restore_erasedFrame
  have oldLeft : ErasedNamedFacts host (first.erasedFrame.restore first.deletedCode) a source :=
    (congrArg (fun frame => ErasedNamedFacts host frame a source) first.restore_erasedFrame).mpr left
  have oldRight : ErasedNamedFacts host (first.erasedFrame.restore rightCode) b source :=
    (congrArg (fun frame => ErasedNamedFacts host frame b source) restored).mpr right
  have sameCode := deleted_code_at_fixed_frame first.erasedFrame oldLeft oldRight
  exact ⟨first.restore_erasedFrame.symm.trans ((congrArg first.erasedFrame.restore sameCode).trans restored), labels⟩

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (graphs : NamedWallGraphs (profile.canonicalRoot least))
variable (records : ErasureSlideCatalogue (profile.canonicalRoot least))

/-- Recorded slides may be retained when the finite component search
already recovers their actual erasure targets. -/
def ErasureSlidesCovered : Prop :=
  ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} {source target : CutSource site variables},
    (records.rules host).moves source target → (graphs.erasureRules host).moves source target

private theorem covered_arm {source target : CutSource scope decls}
    (covered : profile.ErasureSlidesCovered least graphs records)
    (arm : profile.componentErasureArm least graphs records source target) :
    (graphs.erasureRules host).moves source target ∨ ContextStep (identityAscriptionRules host) source target :=
  arm.imp (fun step => step.elim id covered) id

private theorem postComponent_recovered {source target : CutSource scope decls}
    (covered : profile.ErasureSlidesCovered least graphs records)
    (step : (profile.postComponentErasureRules least graphs records).moves source target) :
    ∃ (frame : NamedWallFrame scope decls) (label : Nat), ErasedNamedFacts host frame label source ∧
      let origin := profile.inspectedErasureOrigin least graphs frame source
      profile.InspectedErasureArm least graphs origin source ∧ profile.InspectedErasureArm least graphs origin target ∧
        ((graphs.erasureRules host).moves origin source ∨ (graphs.erasureRules host).moves origin target) ∧
        primitiveLabelSum target < primitiveLabelSum source := by
  obtain ⟨frame, earlierLabel, leftLabel, rightLabel, leftShape, rightShape, smaller, first, next, hasGraph⟩ := step
  have incoming : ∃ witness, (graphs.relation).moves witness (frame.fill earlierLabel) := by
    have origin {erased : CutSource scope decls}
        (graph : (graphs.erasureRules host).moves (frame.fill earlierLabel) erased) :
        ∃ witness, (graphs.relation).moves witness (frame.fill earlierLabel) := by
      obtain ⟨witness, arrives, _⟩ := graph
      exact ⟨witness, arrives⟩
    exact hasGraph.elim origin origin
  obtain ⟨_, arrives⟩ := incoming
  obtain ⟨label, firstFacts⟩ := profile.component_erasureArm_facts least graphs records frame earlierLabel arrives first
  have previous := profile.covered_arm least graphs records covered first
  have before := (profile.inspect_erased_component_source least graphs frame earlierLabel arrives
    previous).2
  change frame.fill earlierLabel = profile.inspectedErasureOrigin least graphs frame source at before
  have after := profile.covered_arm least graphs records covered next
  have measure : primitiveLabelSum target < primitiveLabelSum source := by
    rw [leftShape, rightShape, frame.erasedFill_labels, frame.erasedFill_labels]
    exact smaller
  exact ⟨frame, label, firstFacts,
    (congrArg (fun start => profile.InspectedErasureArm least graphs start source) before).mp previous,
    (congrArg (fun start => profile.InspectedErasureArm least graphs start target) before).mp after,
    (congrArg (fun start => (graphs.erasureRules host).moves start source ∨ (graphs.erasureRules host).moves start target)
      before).mp hasGraph, measure⟩

local notation "Combined" => profile.selectedWithComponentErasureJoins least graphs records

/-- Two post-component roots from the same erased judgment recover
the same whole frame and the same original minimum. Their graph or
identity arms then join within the existing relation. -/
theorem postComponent_rootPairs_join {source first next : CutSource scope decls}
    (covered : profile.ErasureSlidesCovered least graphs records)
    (left : (profile.postComponentErasureRules least graphs records).moves source first)
    (right : (profile.postComponentErasureRules least graphs records).moves source next) :
    ReductionJoin (ContextStep Combined) first next := by
  obtain ⟨frame, _, leftFacts, _, fromLeft, _, _⟩ := profile.postComponent_recovered least graphs records covered left
  obtain ⟨nextFrame, _, rightFacts, _, fromRight, _, _⟩ := profile.postComponent_recovered least graphs records covered right
  have same := (leftFacts.frame_unique rightFacts).1
  subst nextFrame
  rcases fromLeft with leftGraph | leftIdentity
  · have rightArm : profile.componentErasureArm least graphs records
        (frame.fill (graphs.minimum frame (primitiveLabelSum source))) next := by
      rcases fromRight with graph | identity
      · exact .inl (.inl graph)
      · exact .inr identity
    exact profile.componentErasureArms_join least graphs records (.inl (.inl leftGraph)) rightArm (.inl leftGraph)
  · rcases fromRight with rightGraph | rightIdentity
    · exact profile.componentErasureArms_join least graphs records (.inr leftIdentity) (.inl (.inl rightGraph)) (.inr rightGraph)
    · exact (identityAscriptionRules_confluent host (.single leftIdentity) (.single rightIdentity)).map id
        (fun step => step.weakenRoots (nextRule := Combined) (fun edge => .inl (.inl (.inl (.inl (.inr edge))))))

/-- At every actual post-component source, all contextual peaks
join under the same checked coverage condition. -/
theorem postComponent_contextPeak {source first next : CutSource scope decls}
    (covered : profile.ErasureSlidesCovered least graphs records)
    (root : (profile.postComponentErasureRules least graphs records).moves source first)
    (competing : ContextStep Combined source next) : ReductionJoin (ContextStep Combined) first next :=
  profile.postComponent_rootPairs_join least graphs records covered root
    (profile.postComponent_competing_is_root least graphs records root competing)

theorem postComponent_confluent (covered : profile.ErasureSlidesCovered least graphs records)
    {source first next : CutSource scope decls}
    (left : ContextSteps (profile.postComponentErasureRules least graphs records) source first)
    (right : ContextSteps (profile.postComponentErasureRules least graphs records) source next) :
    ReductionJoin (ContextStep (profile.postComponentErasureRules least graphs records)) first next := by
  let post := profile.postComponentErasureRules least graphs records
  have embed {c k} {site : Telescope c k} {variables : VariableDeclarations site}
      {a b : CutSource site variables} (step : ContextStep post a b) : ContextStep Combined a b :=
    step.weakenRoots Or.inr
  have peaks : RootContextPeaks post := by
    intro _ _ _ _ _ _ _ move rival
    have other := profile.postComponent_competing_is_root least graphs records move (embed rival)
    obtain ⟨common, fromFirst, fromNext⟩ := profile.postComponent_rootPairs_join least graphs records covered move other
    obtain ⟨shapeA, _, labelA, _, factsA⟩ := profile.postComponent_facts least graphs records move
    obtain ⟨shapeB, _, labelB, _, factsB⟩ := profile.postComponent_facts least graphs records other
    exact ⟨common, profile.postComponent_path_of_erasedFrame least graphs records fromFirst ⟨shapeA, labelA, factsA⟩,
      profile.postComponent_path_of_erasedFrame least graphs records fromNext ⟨shapeB, labelB, factsB⟩⟩
  exact ContextSteps.confluent_of_rootPeaks peaks
    (Subrelation.wf (fun step => embed step) (profile.postComponentErasure_stronglyNormalizing least graphs records)) left right

def noRecordedErasureSlides (walls : RootRelation) : ErasureSlideCatalogue walls := fun _ => []

theorem noRecordedErasureSlides_covered :
    profile.ErasureSlidesCovered least graphs (noRecordedErasureSlides (profile.canonicalRoot least)) := by
  intro _ _ _ _ _ _ recorded
  obtain ⟨_, listed, _⟩ := recorded
  exact (List.not_mem_nil listed).elim

private theorem postCandidate_checked (frame : NamedWallFrame scope decls) (label : Nat)
    {witness first next : CutSource scope decls}
    (arrives : (graphs.relation).moves witness (profile.inspectedErasureOrigin least graphs frame (frame.erasedFill label)))
    (left : profile.InspectedErasureArm least graphs (profile.inspectedErasureOrigin least graphs frame (frame.erasedFill label)) first)
    (right : profile.InspectedErasureArm least graphs (profile.inspectedErasureOrigin least graphs frame (frame.erasedFill label)) next)
    (matching : primitiveLabelSum first = label) (lower : primitiveLabelSum next < label) :
    (profile.postComponentErasureRules least graphs records).moves (frame.erasedFill label) next := by
  let earlier := graphs.minimum frame (primitiveLabelSum (frame.erasedFill label))
  have leftShape := (profile.inspect_erased_component_source least graphs frame earlier arrives left).1
  have rightShape := (profile.inspect_erased_component_source least graphs frame earlier arrives right).1
  have hasGraph : (graphs.erasureRules host).moves (frame.fill earlier) first ∨
      (graphs.erasureRules host).moves (frame.fill earlier) next := by
    rcases left with graph | firstIdentity
    · exact .inl graph
    · rcases right with graph | nextIdentity
      · exact .inr graph
      · have blocked {target : CutSource scope decls} (erase : IdentityAscriptionRoot host (frame.fill earlier) target) : False :=
          profile.component_target_no_upper_identity least graphs arrives erase
        have firstLiteral := identity_named_frame frame earlier blocked firstIdentity
        have nextLiteral := identity_named_frame frame earlier blocked nextIdentity
        exact (Nat.lt_irrefl _ (by simpa only [← matching, firstLiteral, nextLiteral] using lower)).elim
  have atSource := leftShape.trans (congrArg frame.erasedFill matching)
  subst first
  refine ⟨frame, earlier, label, primitiveLabelSum next, rfl, rightShape, lower, ?_, ?_, hasGraph⟩
  · exact left.imp (fun graph => Or.inl graph) id
  · exact right.imp (fun graph => Or.inl graph) id

/-- For a known erased frame, the candidates come from the two
actual finite checkers at its recovered component minimum. -/
def checkedPostAt (frame : NamedWallFrame scope decls) (label : Nat) :
    List {target // (profile.postComponentErasureRules least graphs records).moves (frame.erasedFill label) target} :=
  let erased := frame.erasedFill label
  let origin := profile.inspectedErasureOrigin least graphs frame erased
  let arms := profile.inspectedErasureArms least graphs frame erased
  match ((graphs.erasureEnumerator profile.tests).roots origin).head? with
  | none => []
  | some witness => arms.flatMap fun left => arms.filterMap fun right =>
    if check : primitiveLabelSum left.val = label ∧ primitiveLabelSum right.val < label then
      some ⟨right.val, by
        obtain ⟨_, arrival, _⟩ := witness.property
        exact profile.postCandidate_checked least graphs records frame label arrival left.property right.property check.1 check.2⟩
    else none

theorem checkedPostAt_exact (frame : NamedWallFrame scope decls) (label : Nat)
    (covered : profile.ErasureSlidesCovered least graphs records)
    (facts : ErasedNamedFacts host frame label (frame.erasedFill label)) (target : CutSource scope decls) :
    (∃ row ∈ profile.checkedPostAt least graphs records frame label, row.val = target) ↔
      (profile.postComponentErasureRules least graphs records).moves (frame.erasedFill label) target := by
  constructor
  · rintro ⟨row, _, rfl⟩
    exact row.property
  · intro step
    obtain ⟨actual, _, inherited, left, right, arrived, lower⟩ := profile.postComponent_recovered least graphs records covered step
    have sameFrame := (facts.frame_unique inherited).1
    subst actual
    obtain ⟨leftRow, leftSeen, leftAt⟩ := (profile.inspectedErasureArms_exact least graphs frame _ _).mpr left
    obtain ⟨rightRow, rightSeen, rightAt⟩ := (profile.inspectedErasureArms_exact least graphs frame _ _).mpr right
    have check : primitiveLabelSum leftRow.val = label ∧ primitiveLabelSum rightRow.val < label := by
      rw [leftAt, rightAt, frame.erasedFill_labels]
      exact ⟨rfl, by simpa only [frame.erasedFill_labels] using lower⟩
    unfold checkedPostAt
    dsimp only
    split
    · rename_i absent
      have existsRow : ∃ row, row ∈ (graphs.erasureEnumerator profile.tests).roots
          (profile.inspectedErasureOrigin least graphs frame (frame.erasedFill label)) := by
        have listed {term : CutSource scope decls} (graph : (graphs.erasureRules host).moves
            (profile.inspectedErasureOrigin least graphs frame (frame.erasedFill label)) term) :
            ∃ row, row ∈ (graphs.erasureEnumerator profile.tests).roots
              (profile.inspectedErasureOrigin least graphs frame (frame.erasedFill label)) := by
          obtain ⟨row, found, _⟩ := (graphs.erasureEnumerator profile.tests).complete graph
          exact ⟨row, found⟩
        exact arrived.elim listed listed
      obtain ⟨row, member⟩ := existsRow
      rw [List.head?_eq_none_iff.mp absent] at member
      exact (List.not_mem_nil member).elim
    · rename_i witness _
      obtain ⟨_, arrival, _⟩ := witness.property
      have output := profile.postCandidate_checked least graphs records frame label arrival leftRow.property rightRow.property check.1 check.2
      refine ⟨⟨rightRow.val, output⟩,
        List.mem_flatMap.mpr ⟨leftRow, leftSeen, List.mem_filterMap.mpr ⟨rightRow, rightSeen, ?_⟩⟩, rightAt⟩
      exact dite_eq_left check

/-- A supplied frame is checked at the erased input. Uniqueness of
checked frames permits a single optional hint at each occurrence. -/
abbrev ErasedFrameHints (host : Host) :=
  ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} (source : CutSource site variables),
    Option {frame : NamedWallFrame site variables // ErasedNamedFacts host frame (primitiveLabelSum source) source}

def hintedPostRules (hints : ErasedFrameHints host) : RootRelation :=
  ⟨fun source target => (hints source).isSome = true ∧ (profile.postComponentErasureRules least graphs records).moves source target⟩

private def hintedPostRows (hints : ErasedFrameHints host) (source : CutSource scope decls) :
    List {target // (profile.hintedPostRules least graphs records hints).moves source target} :=
  (hints source).attach.toList.flatMap fun hint =>
    (profile.checkedPostAt least graphs records hint.val.val (primitiveLabelSum source)).map fun row =>
      ⟨row.val, Option.isSome_iff_exists.mpr ⟨hint.val, hint.property⟩,
        (congrArg (fun before => (profile.postComponentErasureRules least graphs records).moves before row.val)
          hint.val.property.literal).mpr row.property⟩

def hintedPostEnumerator (covered : profile.ErasureSlidesCovered least graphs records)
    (hints : ErasedFrameHints host) : FiniteRootEnumerator (profile.hintedPostRules least graphs records hints) where
  roots := profile.hintedPostRows least graphs records hints
  complete := by
    intro _ _ _ _ source target move
    obtain ⟨hasHint, post⟩ := move
    obtain ⟨hint, found⟩ := Option.isSome_iff_exists.mp hasHint
    let label := primitiveLabelSum source
    have actual : ErasedNamedFacts host hint.val label (hint.val.erasedFill label) :=
      (congrArg (fun term => ErasedNamedFacts host hint.val label term) hint.property.literal).mp hint.property
    have edge : (profile.postComponentErasureRules least graphs records).moves (hint.val.erasedFill label) target :=
      (congrArg (fun term => (profile.postComponentErasureRules least graphs records).moves term target)
        hint.property.literal).mp post
    obtain ⟨row, listed, same⟩ := (profile.checkedPostAt_exact least graphs records hint.val label covered actual target).mpr edge
    exact ⟨_, List.mem_flatMap.mpr ⟨⟨hint, found⟩, Option.mem_toList.mpr (Option.attach_eq_some _ ⟨hint, found⟩),
      List.mem_map.mpr ⟨row, listed, rfl⟩⟩, same⟩

/-- A post-component root replays inside the exact finite core once
its recorded shortcuts have actual graph coverage. -/
theorem postComponent_expands_in_finite (covered : profile.ErasureSlidesCovered least graphs records)
    {source target : CutSource scope decls} (root : (profile.postComponentErasureRules least graphs records).moves source target) :
    SourceConversion (profile.finiteComponentRules least graphs) source target := by
  obtain ⟨frame, _, _, first, next, _, _⟩ := profile.postComponent_recovered least graphs records covered root
  have lift {result : CutSource scope decls}
      (arm : profile.InspectedErasureArm least graphs (profile.inspectedErasureOrigin least graphs frame source) result) :
      ContextStep (profile.finiteComponentRules least graphs) (profile.inspectedErasureOrigin least graphs frame source) result := by
    rcases arm with component | identity
    · exact .root (.inr component)
    · exact identity.weakenRoots (nextRule := profile.finiteComponentRules least graphs)
        (fun edge => .inl (.inl (.inr edge)))
  exact .more (.inr (lift first)) (.single (.inl (lift next)))

def finiteComponentsWithPosts (hints : ErasedFrameHints host) : RootRelation :=
  ⟨fun source target => (profile.finiteComponentRules least graphs).moves source target ∨
    (profile.hintedPostRules least graphs records hints).moves source target⟩

theorem finiteComponentsWithPosts_conversion_iff (covered : profile.ErasureSlidesCovered least graphs records)
    (hints : ErasedFrameHints host) (source target : CutSource scope decls) :
    SourceConversion (profile.finiteComponentsWithPosts least graphs records hints) source target ↔
      SourceConversion profile.guardedWithAliasesAndIdentity source target := by
  rw [← profile.finiteComponentConversion_iff least graphs source target]
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ edge
    rcases edge with prior | post
    · exact .single (.inl (.root prior))
    · exact profile.postComponent_expands_in_finite least graphs records covered post.2
  · intro path
    exact path.map id (fun step => step.weakenRoots Or.inl)

theorem finiteComponentsWithPosts_stronglyNormalizing (hints : ErasedFrameHints host) :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (profile.finiteComponentsWithPosts least graphs records hints) first next) := by
  apply Subrelation.wf _
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)
  intro _ _ step
  rcases ContextStep.splitRootUnion (left := profile.finiteComponentRules least graphs)
    (right := profile.hintedPostRules least graphs records hints) step with earlier | post
  · exact profile.finiteComponent_rank least graphs earlier
  · exact profile.postErasure_rank least graphs records
      (post.weakenRoots (firstRule := profile.hintedPostRules least graphs records hints)
        (nextRule := profile.postComponentErasureRules least graphs records) (fun root => root.2))

def normalizeFiniteComponentsWithPosts (covered : profile.ErasureSlidesCovered least graphs records)
    (hints : ErasedFrameHints host) (source : CutSource scope decls) :
    FinishedReduction (profile.finiteComponentsWithPosts least graphs records hints) source :=
  let enumeration := (profile.finiteComponentEnumerator least graphs).union
    (profile.hintedPostEnumerator least graphs records covered hints)
  (profile.finiteComponentsWithPosts_stronglyNormalizing least graphs records hints).fix
    (C := fun term => FinishedReduction (profile.finiteComponentsWithPosts least graphs records hints) term)
    (fun term descend => match found : enumeration.children term with
      | [] => ⟨term, .refl _, (enumeration.empty_children_iff term).mp (List.isEmpty_iff.mpr found)⟩
      | child :: _ =>
        let result := descend child.val child.property
        ⟨result.normal, .more child.property result.path, result.terminal⟩) source

theorem normalizeFiniteComponentsWithPosts_recheck (covered : profile.ErasureSlidesCovered least graphs records)
    (hints : ErasedFrameHints host) {source : CutSource scope decls} {reading : SurfaceReading scope}
    (checked : Derives host source reading) :
    ∃ result, Derives host (profile.normalizeFiniteComponentsWithPosts least graphs records covered hints source).normal result ∧
      reading.inferredMember = result.inferredMember := by
  let result := profile.normalizeFiniteComponentsWithPosts least graphs records covered hints source
  have path : SourceConversion (profile.finiteComponentsWithPosts least graphs records hints) source result.normal :=
    result.path.lift id (fun step => .single (.inl step))
  exact (((profile.finiteComponentsWithPosts_conversion_iff least graphs records covered hints _ _).mp path).toEquality
    (fun step => step.elim (fun old => old.elim profile.sound (canonicalTypeAlias_sound host)) (identityAscriptionRules_sound host))).transport checked

end GuardedKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
