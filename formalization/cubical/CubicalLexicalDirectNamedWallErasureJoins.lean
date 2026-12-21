import CubicalLexicalDirectNamedWallErasurePeaks
import CubicalLexicalDirectPostErasurePeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open AnchoredNames
open SimpleFunctions (ReductionJoin ReductionPath)

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

private theorem identity_name_absurd {label : Nat} {target : CutSource scope decls}
    (step : ContextStep (identityAscriptionRules host) (.name label) target) : False := by
  cases step with
  | root move =>
    rcases move with typed | code
    · cases typed
    · cases code

theorem identity_named_frame (frame : NamedWallFrame scope decls) (label : Nat)
    (noUpper : ∀ {next}, ¬ IdentityAscriptionRoot host (frame.fill label) next)
    {target : CutSource scope decls} (identity : ContextStep (identityAscriptionRules host) (frame.fill label) target) :
    target = frame.erasedFill label := by
  cases frame with
  | mk substitution upper wall =>
    cases writtenIdentity_view identity with
    | erase erase => exact (noUpper erase).elim
    | inside under =>
      rcases under.cut_view with atCut | ⟨_, atWall, rfl⟩
      · exact (noIdentityCut atCut).elim
      · cases writtenIdentity_view atWall with
        | erase _ => rfl
        | inside atName => exact (identity_name_absurd atName).elim

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (graphs : NamedWallGraphs (profile.canonicalRoot least))

/-- An erasure from a component predecessor retains the predecessor's
label in exactly the erased component frame. -/
theorem component_erasure_shape_atMin (frame : NamedWallFrame scope decls) (label : Nat) {target : CutSource scope decls}
    (move : (graphs.erasureRules host).moves (frame.fill label) target) :
    ∃ older, label < older ∧ target = frame.erasedFill older ∧ graphs.minimum frame older = label := by
  obtain ⟨_, graph, identity⟩ := move
  have noUpper : ∀ {next}, ¬ IdentityAscriptionRoot host _ next :=
    fun erase => profile.component_no_upper_identity least graphs graph erase
  obtain ⟨other, older, rfl, smaller, literal⟩ := graph
  obtain ⟨sameFrame, sameLabel⟩ := NamedWallFrame.fill_inj literal
  subst other
  exact ⟨older, sameLabel.symm ▸ smaller, identity_named_frame frame older noUpper identity, sameLabel.symm⟩

theorem component_erasure_shape (frame : NamedWallFrame scope decls) (label : Nat) {target : CutSource scope decls}
    (move : (graphs.erasureRules host).moves (frame.fill label) target) :
    ∃ older, label < older ∧ target = frame.erasedFill older := by
  obtain ⟨older, larger, shape, _⟩ := profile.component_erasure_shape_atMin least graphs frame label move
  exact ⟨older, larger, shape⟩

private theorem incoming_is_minimum (frame : NamedWallFrame scope decls) (label : Nat) {witness : CutSource scope decls}
    (arrival : (graphs.relation).moves witness (frame.fill label)) : graphs.minimum frame label = label := by
  obtain ⟨prior, older, _, _, came⟩ := arrival
  obtain ⟨sameFrame, sameLabel⟩ := NamedWallFrame.fill_inj came
  subst prior
  have minimizer : LabelGraph.Walk (graphs frame).edges older label := by
    rw [sameLabel]
    exact (LabelGraph.least (graphs frame).edges older).property
  exact (LabelGraph.least_connected (graphs frame).symmetric minimizer).symm.trans sameLabel.symm

/-- At a fixed erased frame the predecessor of either arm is
recoverable from the result label and the actual component minimum. -/
theorem inspect_erased_component_source (frame : NamedWallFrame scope decls) (label : Nat)
    {witness target : CutSource scope decls} (arrival : (graphs.relation).moves witness (frame.fill label))
    (branch : (graphs.erasureRules host).moves (frame.fill label) target ∨
      ContextStep (identityAscriptionRules host) (frame.fill label) target) :
    target = frame.erasedFill (primitiveLabelSum target) ∧
      frame.fill label = frame.fill (graphs.minimum frame (primitiveLabelSum target)) := by
  have shape : ∃ exposed, target = frame.erasedFill exposed ∧ graphs.minimum frame exposed = label := by
    rcases branch with erased | identity
    · obtain ⟨older, _, literal, minimum⟩ := profile.component_erasure_shape_atMin least graphs frame label erased
      exact ⟨older, literal, minimum⟩
    · exact ⟨label, identity_named_frame frame label
        (fun erase => profile.component_target_no_upper_identity least graphs arrival erase) identity,
        profile.incoming_is_minimum least graphs frame label arrival⟩
  obtain ⟨exposed, literal, minimum⟩ := shape
  cases literal
  rw [frame.erasedFill_labels, minimum]
  exact ⟨rfl, rfl⟩

variable (records : ErasureSlideCatalogue (profile.canonicalRoot least))

def componentErasureArm (source target : CutSource scope decls) : Prop :=
  ((graphs.erasureRules host).moves source target ∨ (records.rules host).moves source target) ∨
    ContextStep (identityAscriptionRules host) source target

private theorem componentErasureArm_shape (frame : NamedWallFrame scope decls) (label : Nat)
    {witness target : CutSource scope decls} (arrival : (graphs.relation).moves witness (frame.fill label))
    (arm : profile.componentErasureArm least graphs records (frame.fill label) target) :
    ∃ exposed, target = frame.erasedFill exposed := by
  rcases arm with (slide | recorded) | identity
  · obtain ⟨_, _, exactFrame⟩ := profile.component_erasure_shape least graphs frame label slide
    exact ⟨_, exactFrame⟩
  · obtain ⟨_, _, exactFrame⟩ := profile.recordedSlide_at_namedFrame least records frame label recorded
    exact ⟨_, exactFrame⟩
  · exact ⟨label, identity_named_frame frame label
      (fun erase => profile.component_target_no_upper_identity least graphs arrival erase) identity⟩

/-- Only witnessed arms of the same actual component source can
orient an additional step on erased frames. -/
def postComponentErasureRules : RootRelation :=
  ⟨fun first next => ∃ (frame : NamedWallFrame _ _) (source left right : Nat),
    first = frame.erasedFill left ∧ next = frame.erasedFill right ∧ right < left ∧
    profile.componentErasureArm least graphs records (frame.fill source) first ∧
    profile.componentErasureArm least graphs records (frame.fill source) next ∧
    ((graphs.erasureRules host).moves (frame.fill source) first ∨ (graphs.erasureRules host).moves (frame.fill source) next)⟩

local notation "Before" => profile.selectedWithComponentErasures least records graphs

def selectedWithComponentErasureJoins : RootRelation :=
  ⟨fun first next => (Before).moves first next ∨ (profile.postComponentErasureRules least graphs records).moves first next⟩

local notation "After" => profile.selectedWithComponentErasureJoins least graphs records

private theorem erased_word (frame : NamedWallFrame scope decls) (left right : Nat) :
    (frame.erasedFill left).preorderWord = (frame.erasedFill right).preorderWord := by
  cases frame
  rfl

theorem postErasure_rank {first next : CutSource scope decls}
    (step : ContextStep (profile.postComponentErasureRules least graphs records) first next) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (fullWallResidualRank next) (fullWallResidualRank first) := by
  have cost := step.preserves_ascriptionCost (fun root => by
    obtain ⟨frame, _, left, right, rfl, rfl, _, _, _, _⟩ := root
    exact frame.erasedFill_ascriptionCost right left)
  obtain ⟨word, smaller⟩ := AnchoredNames.context_preservesWord_lowersLabels (fun root => by
    obtain ⟨frame, _, left, right, rfl, rfl, lower, _, _, _⟩ := root
    exact ⟨erased_word frame right left, by simpa only [NamedWallFrame.erasedFill_labels] using lower⟩) step
  have weight := (preorderWord_length next).symm.trans ((congrArg List.length word).trans (preorderWord_length first))
  exact Prod.lex_def.mpr (.inr ⟨weight, Prod.lex_def.mpr (.inr ⟨cost, smaller⟩)⟩)

theorem postComponentErasure_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep After first next) := by
  apply Subrelation.wf _
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)
  intro _ _ step
  rcases ContextStep.splitRootUnion (left := Before) (right := profile.postComponentErasureRules least graphs records) step with kept | post
  · exact profile.selectedWithComponentErasures_rank least records graphs kept
  · exact profile.postErasure_rank least graphs records post

private theorem arm_path {source target : CutSource scope decls} (arm : profile.componentErasureArm least graphs records source target) :
    ContextSteps Before source target := by
  rcases arm with (slide | recorded) | identity
  · exact .single (.root (.inr slide))
  · exact .single (.root (.inl (.inl (.inr recorded))))
  · exact .single (identity.weakenRoots (nextRule := Before) (fun move => .inl (.inl (.inl (.inr move)))))

theorem postComponentErasure_conversion_iff (source target : CutSource scope decls) :
    SourceConversion After source target ↔ SourceConversion Before source target := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ first next move
    rcases move with before | post
    · exact .single (.inl (.root before))
    · obtain ⟨frame, label, _, _, _, _, _, left, right, _⟩ := post
      have firstPath : SourceConversion Before (frame.fill label) first :=
        (profile.arm_path least graphs records left).lift id (fun step => .single (.inl step))
      have nextPath : SourceConversion Before (frame.fill label) next :=
        (profile.arm_path least graphs records right).lift id (fun step => .single (.inl step))
      exact firstPath.reverse.trans nextPath
  · intro path
    exact path.map id (fun step => step.weakenRoots Or.inl)

/-- A graph erasure joins another graph erasure, a recorded slide,
or a direct identity at the lower of their two erased names. -/
theorem componentErasures_join (frame : NamedWallFrame scope decls) (label : Nat) {first next : CutSource scope decls}
    (left : profile.componentErasureArm least graphs records (frame.fill label) first)
    (right : profile.componentErasureArm least graphs records (frame.fill label) next)
    (someSlide : (graphs.erasureRules host).moves (frame.fill label) first ∨
      (graphs.erasureRules host).moves (frame.fill label) next) :
    ReductionJoin (ContextStep After) first next := by
  have arrival : ∃ prev, (graphs.relation).moves prev (frame.fill label) := by
    rcases someSlide with slide | slide
    · obtain ⟨prev, actual, _⟩ := slide
      exact ⟨prev, actual⟩
    · obtain ⟨prev, actual, _⟩ := slide
      exact ⟨prev, actual⟩
  obtain ⟨_, actual⟩ := arrival
  obtain ⟨leftLabel, leftEq⟩ := profile.componentErasureArm_shape least graphs records frame label actual left
  obtain ⟨rightLabel, rightEq⟩ := profile.componentErasureArm_shape least graphs records frame label actual right
  rcases Nat.lt_trichotomy leftLabel rightLabel with smaller | same | larger
  · exact ⟨first, .refl _, .single (.root (.inr ⟨frame, label, rightLabel, leftLabel, rightEq, leftEq,
      smaller, right, left, someSlide.elim Or.inr Or.inl⟩))⟩
  · exact ⟨first, .refl _, ((leftEq.trans (congrArg frame.erasedFill same)).trans rightEq.symm) ▸ .refl first⟩
  · exact ⟨next, .single (.root (.inr ⟨frame, label, leftLabel, rightLabel, leftEq, rightEq,
      larger, left, right, someSlide⟩)), .refl _⟩

theorem componentErasureArms_join {source first next : CutSource scope decls}
    (left : profile.componentErasureArm least graphs records source first)
    (right : profile.componentErasureArm least graphs records source next)
    (slide : (graphs.erasureRules host).moves source first ∨ (graphs.erasureRules host).moves source next) :
    ReductionJoin (ContextStep After) first next := by
  have named : ∃ (frame : NamedWallFrame scope decls) (label : Nat), source = frame.fill label := by
    have targetNamed {erased : CutSource scope decls} (move : (graphs.erasureRules host).moves source erased) :
        ∃ (frame : NamedWallFrame scope decls) (label : Nat), source = frame.fill label := by
      obtain ⟨_, ⟨frame, _, _, _, literal⟩, _⟩ := move
      exact ⟨frame, _, literal⟩
    exact slide.elim targetNamed targetNamed
  obtain ⟨frame, label, rfl⟩ := named
  exact profile.componentErasures_join least graphs records frame label left right slide

end GuardedKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
