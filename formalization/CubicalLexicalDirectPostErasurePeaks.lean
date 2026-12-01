import CubicalLexicalDirectNamedWallComponents

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open CutBoundary (fullWallTarget upperWallCut)

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

private theorem wallWeight_delta {arity : Nat} {before after : Fin arity → Nat} (index : Fin arity) {delta : Nat}
    (chosen : after index + delta = before index) (other : ∀ i, i ≠ index → before i = after i) :
    wallWeight after + delta = wallWeight before := by
  induction arity with
  | zero => exact index.elim0
  | succ arity ih =>
    cases index using Fin.cases with
    | zero =>
      have tail : (fun i : Fin arity => before i.succ) = fun i => after i.succ :=
        funext fun i => other i.succ (Fin.succ_ne_zero i)
      simp only [wallWeight, tail]
      omega
    | succ index =>
      have head := other 0 (Ne.symm (Fin.succ_ne_zero index))
      have tail := ih (before := fun i => before i.succ) (after := fun i => after i.succ) index chosen
        (fun i different => other i.succ (fun same => different (Fin.succ_inj.mp same)))
      simp only [wallWeight]
      omega

/-- Type and code identity steps remove exactly one written node,
also when the occurrence lies in one actual dependent whole wall. -/
theorem ContextStep.identity_weight_one {first next : CutSource scope decls}
    (step : ContextStep (identityAscriptionRules host) first next) :
    next.reductionWeight + 1 = first.reductionWeight := by
  induction step with
  | root erase =>
    rcases erase with type | code
    · cases type; rfl
    · cases code; rfl
  | @composeWall _ _ _ _ _ _ _ _ before after index _ unchanged ih =>
    have count := wallWeight_delta index ih (fun j different => congrArg reductionWeight (unchanged j different))
    simp only [reductionWeight]
    omega
  | _ =>
    simp only [reductionWeight]
    omega

/-- Ordinary identity reductions have their own literal confluence.
This handles two shortcuts whose actual recorded origin is the same. -/
theorem GuardedKanProfile.slides_sameOrigin_join (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    (records : ErasureSlideCatalogue (profile.canonicalRoot least)) (graphs : NamedWallGraphs (profile.canonicalRoot least))
    {origin first next : CutSource scope decls}
    (left : ContextStep (identityAscriptionRules host) origin first)
    (right : ContextStep (identityAscriptionRules host) origin next) :
    ReductionJoin (ContextStep (profile.selectedWithWallComponents least records graphs)) first next :=
  (identityAscriptionRules_confluent host (.single left) (.single right)).map id
    (fun step => step.weakenRoots (nextRule := profile.selectedWithWallComponents least records graphs)
      (fun edge => .inl (.inl (.inr edge))))

variable {walls : RootRelation} (records : ErasureSlideCatalogue walls)

/-- Each branch is either a freshly checked recorded shortcut, or
an actual compatible identity step at the same source. -/
def ErasurePeakArm (host : Host) (source target : CutSource scope decls) : Prop :=
  (records.rules host).moves source target ∨ ContextStep (identityAscriptionRules host) source target

structure PostErasureFork (records : ErasureSlideCatalogue walls) (host : Host)
    (first next : CutSource scope decls) : Prop where
  witnessed : ∃ source, ErasurePeakArm records host source first ∧ ErasurePeakArm records host source next ∧
    ((records.rules host).moves source first ∨ (records.rules host).moves source next)

theorem PostErasureFork.reverse {records : ErasureSlideCatalogue walls} {first next : CutSource scope decls}
    (fork : PostErasureFork records host first next) : PostErasureFork records host next first := by
  obtain ⟨source, left, right, slide⟩ := fork.witnessed
  exact ⟨⟨source, right, left, slide.elim Or.inr Or.inl⟩⟩

theorem ErasurePeakArm.weight_one {records : ErasureSlideCatalogue walls} {source target : CutSource scope decls}
    (arm : ErasurePeakArm records host source target) :
    target.reductionWeight + 1 = source.reductionWeight := by
  rcases arm with recorded | identity
  · obtain ⟨origin, _, erase⟩ := recorded
    have same := congrArg List.length origin.merge.word
    rw [preorderWord_length, preorderWord_length] at same
    exact erase.identity_weight_one.trans same.symm
  · exact identity.identity_weight_one

theorem PostErasureFork.equal_weights {records : ErasureSlideCatalogue walls} {first next : CutSource scope decls}
    (fork : PostErasureFork records host first next) : first.reductionWeight = next.reductionWeight := by
  obtain ⟨_, left, right, _⟩ := fork.witnessed
  exact Nat.add_right_cancel (left.weight_one.trans right.weight_one.symm)

private def postErasureTail (term : CutSource scope decls) : Nat × Nat :=
  (ascriptionCost writtenFormationRank term, primitiveLabelSum term)

/-- Orient only the actual witnessed pair at a strictly decreasing
tail rank. The equal constructor weight is derived from the fork. -/
structure PostErasureMerge (records : ErasureSlideCatalogue walls) (host : Host)
    (first next : CutSource scope decls) : Prop where
  fork : PostErasureFork records host first next
  smaller : Prod.Lex Nat.lt Nat.lt (postErasureTail next) (postErasureTail first)

def postErasureMergeRules (records : ErasureSlideCatalogue walls) (host : Host) : RootRelation :=
  ⟨PostErasureMerge records host⟩

private theorem postErasure_context_measure {records : ErasureSlideCatalogue walls} {first next : CutSource scope decls}
    (edge : ContextStep (postErasureMergeRules records host) first next) :
    next.reductionWeight = first.reductionWeight ∧
      (ascriptionCost writtenFormationRank next < ascriptionCost writtenFormationRank first ∨
        (ascriptionCost writtenFormationRank next = ascriptionCost writtenFormationRank first ∧
          primitiveLabelSum next < primitiveLabelSum first)) := by
  induction edge with
  | root root =>
    exact ⟨root.fork.equal_weights.symm, Prod.lex_def.mp root.smaller⟩
  | @composeWall _ _ _ _ _ _ _ _ before after index _ unchanged ih =>
    have sameCount := wallWeight_delta index (delta := 0) (by simpa only [Nat.add_zero] using ih.1)
      (fun row different => congrArg reductionWeight (unchanged row different))
    simp only [Nat.add_zero] at sameCount
    refine ⟨by simp only [reductionWeight, sameCount], ?_⟩
    rcases ih.2 with costs | ⟨sameCost, labels⟩
    · have smaller := wallWeight_lt_at index costs
        (fun row different => congrArg (ascriptionCost writtenFormationRank) (unchanged row different))
      exact .inl (by simp only [ascriptionCost]; omega)
    · have same := wallWeight_delta index (delta := 0) (by simpa only [Nat.add_zero] using sameCost)
        (fun row different => congrArg (ascriptionCost writtenFormationRank) (unchanged row different))
      simp only [Nat.add_zero] at same
      have smaller := wallWeight_lt_at index labels
        (fun row different => congrArg primitiveLabelSum (unchanged row different))
      exact .inr ⟨by simp only [ascriptionCost, same], by simp only [primitiveLabelSum]; omega⟩
  | _ =>
    rename_i ih
    rcases ih.2 with costs | ⟨sameCost, labels⟩
    · exact ⟨by simp only [reductionWeight]; omega, .inl (by simp only [ascriptionCost]; omega)⟩
    · exact ⟨by simp only [reductionWeight]; omega,
        .inr ⟨by simp only [ascriptionCost]; omega, by simp only [primitiveLabelSum]; omega⟩⟩

theorem PostErasureMerge.contextual_rank {records : ErasureSlideCatalogue walls} {first next : CutSource scope decls}
    (edge : ContextStep (postErasureMergeRules records host) first next) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (fullWallResidualRank next) (fullWallResidualRank first) := by
  obtain ⟨weight, tail⟩ := postErasure_context_measure edge
  exact Prod.lex_def.mpr (.inr ⟨weight, Prod.lex_def.mpr tail⟩)

theorem PostErasureFork.join_ordered {records : ErasureSlideCatalogue walls} {first next : CutSource scope decls}
    (fork : PostErasureFork records host first next)
    (ties : ascriptionCost writtenFormationRank first = ascriptionCost writtenFormationRank next →
      primitiveLabelSum first = primitiveLabelSum next → first = next) :
    ReductionJoin (ContextStep (postErasureMergeRules records host)) first next := by
  rcases Nat.lt_trichotomy (ascriptionCost writtenFormationRank first)
      (ascriptionCost writtenFormationRank next) with lower | same | higher
  · exact ⟨_, .refl _, .single (.root ⟨fork.reverse, Prod.Lex.left _ _ lower⟩)⟩
  · rcases Nat.lt_trichotomy (primitiveLabelSum first) (primitiveLabelSum next) with lower | equal | higher
    · exact ⟨_, .refl _, .single (.root ⟨fork.reverse, Prod.lex_def.mpr (.inr ⟨same, lower⟩)⟩)⟩
    · cases ties same equal
      exact ReductionJoin.refl _ _
    · exact ⟨_, .single (.root ⟨fork, Prod.lex_def.mpr (.inr ⟨same.symm, higher⟩)⟩), .refl _⟩
  · exact ⟨_, .single (.root ⟨fork, Prod.Lex.left _ _ higher⟩), .refl _⟩

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (records : ErasureSlideCatalogue (profile.canonicalRoot least)) (graphs : NamedWallGraphs (profile.canonicalRoot least))

local notation "Original" => profile.selectedWithWallComponents least records graphs

def selectedWithPostErasureMerges : RootRelation :=
  ⟨fun first next => (Original).moves first next ∨ (postErasureMergeRules records host).moves first next⟩

theorem erasurePeakArm_in_components {source target : CutSource scope decls}
    (arm : ErasurePeakArm records host source target) : ContextStep Original source target :=
  arm.elim (fun found => .root (.inl (.inr found)))
    (fun identity => identity.weakenRoots (nextRule := Original) (fun root => .inl (.inl (.inr root))))

theorem postErasure_expands {first next : CutSource scope decls}
    (edge : PostErasureMerge records host first next) : SourceConversion Original first next := by
  obtain ⟨source, left, right, _⟩ := edge.fork.witnessed
  exact .more (.inr (profile.erasurePeakArm_in_components least records graphs left))
    (.single (.inl (profile.erasurePeakArm_in_components least records graphs right)))

theorem postErasure_conversion_iff (first next : CutSource scope decls) :
    SourceConversion (profile.selectedWithPostErasureMerges least records graphs) first next ↔
    SourceConversion Original first next := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ root
    exact root.elim (fun old => .single (.inl (.root old))) (profile.postErasure_expands least records graphs)
  · exact SourceConversion.convert_via_roots (rule := Original)
      (targetRule := profile.selectedWithPostErasureMerges least records graphs)
      (fun root => .single (.inl (.root (.inl root))))

theorem postErasure_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (profile.selectedWithPostErasureMerges least records graphs) first next) := by
  apply Subrelation.wf _
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)
  intro next first path
  rcases ContextStep.splitRootUnion (left := Original) (right := postErasureMergeRules records host) path with kept | after
  · rcases ContextStep.splitRootUnion (left := profile.selectedWithRecordedErasureSlides least records)
      (right := graphs.relation) kept with original | named
    · rcases ContextStep.splitRootUnion (left := profile.selectedWithIdentityAscriptions least)
        (right := records.rules host) original with selected | slide
      · exact profile.selectedWithIdentityAscriptions_rank least selected
      · exact Prod.Lex.left _ _ (slide.decreases (fun root => (records.checked root).decreases))
    · exact graphs.decreases_residualRank named
  · exact PostErasureMerge.contextual_rank after

theorem postErasurePeak_join {first next : CutSource scope decls}
    (fork : PostErasureFork records host first next)
    (ties : ascriptionCost writtenFormationRank first = ascriptionCost writtenFormationRank next →
      primitiveLabelSum first = primitiveLabelSum next → first = next) :
    ReductionJoin (ContextStep (profile.selectedWithPostErasureMerges least records graphs)) first next :=
  (fork.join_ordered ties).map id (fun edge =>
    edge.weakenRoots (nextRule := profile.selectedWithPostErasureMerges least records graphs) Or.inr)

end GuardedKanProfile

namespace NamedWallFrame

/-- Retain the actual upper ascription and typed cut after the
identity erasure of the wall annotation. -/
def erasedFill : NamedWallFrame scope decls → Nat → CutSource scope decls
  | .mk ctx upper _, label => .ascribeBuilt upper (.cut ctx (.name label))

theorem erasedFill_labels (frame : NamedWallFrame scope decls) (label : Nat) :
    primitiveLabelSum (frame.erasedFill label) = label := by
  cases frame
  rfl

theorem erasedFill_ascriptionCost (frame : NamedWallFrame scope decls) (left right : Nat) :
    ascriptionCost writtenFormationRank (frame.erasedFill left) =
      ascriptionCost writtenFormationRank (frame.erasedFill right) := by
  cases frame
  rfl

private theorem fillWeight (frame : NamedWallFrame scope decls) (label : Nat) :
    (frame.fill label).reductionWeight = 4 := by
  cases frame
  rfl

end NamedWallFrame

private def rawName : CutSource scope decls → Option Nat
  | .name label => some label
  | _ => none

private theorem rawName_eq {term : CutSource scope decls} {label : Nat} (known : rawName term = some label) :
    term = .name label := by
  cases term <;> simp_all only [rawName, Option.some.injEq, reduceCtorEq]

private def checkedWallLabel : CutSource scope decls → Option Nat
  | .ascribeBuilt _ (.cut _ (.ascribeBuilt _ term)) => rawName term
  | _ => none

private theorem filledLabel (frame : NamedWallFrame scope decls) (label : Nat) :
    checkedWallLabel (frame.fill label) = some label := by
  cases frame
  rfl

private theorem positive_leafNamed (body : CutSource scope decls) (small : body.reductionWeight = 1)
    (positive : 0 < primitiveLabelSum body) : ∃ label, body = .name label := by
  cases body with
  | name label => exact ⟨label, rfl⟩
  | ascribe _ _ | ascribeCode _ _ | «variable» _ => exact (Nat.lt_irrefl 0 positive).elim
  | ascribeBuilt _ child | ascribeBuiltCode _ child | cut _ child | lambda _ child | first child | second child | pathAbstract child | pathApply child _ | unglue child =>
    have inhabited := reductionWeight_pos child
    simp only [reductionWeight] at small
    omega
  | apply left _ | pair _ _ left _ | pathAt _ left _ _ | glue _ left _ =>
    have inhabited := reductionWeight_pos left
    simp only [reductionWeight] at small
    omega
  | compose _ _ _ _ =>
    simp only [reductionWeight] at small
    omega

private theorem name_has_no_identity {label : Nat} {after : CutSource scope decls}
    (step : ContextStep (identityAscriptionRules host) (.name label) after) : False := by
  cases step with
  | root erase =>
    rcases erase with type | code
    · cases type
    · cases code

section Wall

variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {wallTable : ∀ i, WallSource (decls := decls) guards i}
variable {head : CheckedKanHead host family cap guards wallTable}

private def KanRootCertificate.namedFrame {index : Fin arity} {codes : KanAnnotations scope}
    (cert : KanRootCertificate head index codes) (least : AscriptionGoalTests host) : NamedWallFrame scope decls :=
  .mk (upperWallCut decls (guards index) cert.full) (cert.canonicalCodes least).upper (cert.canonicalCodes least).wall

private theorem KanRootCertificate.namedTarget {index : Fin arity} {codes : KanAnnotations scope}
    (cert : KanRootCertificate head index codes) (least : AscriptionGoalTests host)
    {label : Nat} (named : wallTable index = .name label) :
    (cert.canonicalize least).target = (cert.namedFrame least).fill label :=
  congrArg (fun body => fullWallTarget (guards index) cert.full body
    (cert.canonicalCodes least).wall (cert.canonicalCodes least).upper) named

private theorem KanRootCertificate.namedErasure {index : Fin arity} {codes : KanAnnotations scope}
    (cert : KanRootCertificate head index codes) (least : AscriptionGoalTests host)
    {label : Nat} (named : wallTable index = .name label) {after : CutSource scope decls}
    (step : ContextStep (identityAscriptionRules host) (cert.canonicalize least).target after) :
    after = (cert.namedFrame least).erasedFill label := by
  rcases (cert.canonicalize least).identity_residual_view step with ⟨_, root⟩ | ⟨_, internal, _⟩
  · exact root.trans (congrArg (fun wall => CutSource.ascribeBuilt (cert.canonicalCodes least).upper
      (.cut (upperWallCut decls (guards index) cert.full) wall)) named)
  · rw [named] at internal
    exact (name_has_no_identity internal).elim

private abbrev LocalWall (vars : VariableDeclarations scope) (guard : WrittenFace scope) :=
  CutSource (.dimension (.face scope guard.interpret.face)) (vars.faceExtension guard.interpret.face).dimensionExtension

private theorem castNamedWall {left right : WrittenFace scope} (same : right = left) (label : Nat) :
    (same ▸ (.name label : LocalWall decls right) : LocalWall decls left) = .name label := by
  cases same
  rfl

end Wall

namespace FullWallResidualMerge

/-- A witnessed residual merge into a named frame must come from a
larger name in that same literal frame. Its origin has a one-node
wall operand with positive label sum. Rechecking both certificates
then makes wall erasure the only possible identity move on either
residual. -/
theorem named_frame_erasures (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    (frame : NamedWallFrame scope decls) (label : Nat) {source : CutSource scope decls}
    (merge : FullWallResidualMerge (profile.canonicalRoot least) source (frame.fill label)) :
    ∃ priorLabel, label < priorLabel ∧ source = frame.fill priorLabel ∧
      (∀ {after : CutSource scope decls}, ContextStep (identityAscriptionRules host) source after →
        after = frame.erasedFill priorLabel) ∧
      (∀ {after : CutSource scope decls}, ContextStep (identityAscriptionRules host) (frame.fill label) after →
        after = frame.erasedFill label) := by
  obtain ⟨_, family, cap, guards, table, before, after⟩ := merge.fork.shared
  obtain ⟨earlier, i, _, _, _, original, sourceEq⟩ := before
  obtain ⟨later, j, _, _, _, merged, valueEq⟩ := after
  have headEq := Option.some.inj ((checkKanHead_complete earlier).symm.trans (checkKanHead_complete later))
  subst later
  have rightName : table j = .name label := by
    apply rawName_eq
    exact (congrArg checkedWallLabel valueEq).symm.trans (filledLabel frame label)
  have count := congrArg List.length merge.word
  rw [preorderWord_length, preorderWord_length, frame.fillWeight] at count
  have originalCount := (congrArg reductionWeight sourceEq).symm.trans count.symm
  change (table i).reductionWeight + 1 + 1 + 1 = 4 at originalCount
  have labels := merge.labels
  rw [frame.fill_labels, sourceEq] at labels
  change label < primitiveLabelSum (table i) at labels
  obtain ⟨priorLabel, leftName⟩ := positive_leafNamed (table i) (by omega) (Nat.lt_of_le_of_lt (Nat.zero_le label) labels)
  have smaller : label < priorLabel := by
    rw [leftName] at labels
    exact labels
  let moveWall : LocalWall decls (guards j) → LocalWall decls (guards i) :=
    fun operand => fullWall_guards_eq merged.full original.full ▸ operand
  have movedName : moveWall (table j) = .name label :=
    (congrArg moveWall rightName).trans (castNamedWall (fullWall_guards_eq merged.full original.full) label)
  have rightViaLeft : (merged.canonicalize least).target = (original.namedFrame least).fill label :=
    (original.canonicalTarget_common_frame merged least).trans
      (congrArg (fun operand => fullWallTarget (guards i) original.full operand
        (original.canonicalCodes least).wall (original.canonicalCodes least).upper) movedName)
  have leftFrame := (NamedWallFrame.fill_inj (valueEq.trans rightViaLeft)).1
  have rightFrame := (NamedWallFrame.fill_inj (valueEq.trans (merged.namedTarget least rightName))).1
  refine ⟨priorLabel, smaller, (sourceEq.trans (original.namedTarget least leftName)).trans ?_, ?_, ?_⟩
  · exact congrArg (fun shape => shape.fill priorLabel) leftFrame.symm
  · intro after identity
    have sourceStep := (congrArg (fun sourceTerm => ContextStep (identityAscriptionRules host) sourceTerm after) sourceEq).mp identity
    exact (original.namedErasure least leftName sourceStep).trans (congrArg (fun shape => shape.erasedFill priorLabel) leftFrame.symm)
  · intro after identity
    have sourceStep := (congrArg (fun sourceTerm => ContextStep (identityAscriptionRules host) sourceTerm after) valueEq).mp identity
    exact (merged.namedErasure least rightName sourceStep).trans (congrArg (fun shape => shape.erasedFill label) rightFrame.symm)

end FullWallResidualMerge

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (records : ErasureSlideCatalogue (profile.canonicalRoot least)) (graphs : NamedWallGraphs (profile.canonicalRoot least))

private theorem slide_source_weight {source target : CutSource scope decls}
    (move : (records.rules host).moves source target) : 4 ≤ source.reductionWeight := by
  obtain ⟨origin, _, _⟩ := move
  obtain ⟨_, _, _, _, table, _, chosen⟩ := origin.merge.fork.shared
  obtain ⟨_, row, _, _, _, certificate, rfl⟩ := chosen
  change 4 ≤ (table row).reductionWeight + 1 + 1 + 1
  have positive := reductionWeight_pos (table row)
  omega

private theorem slide_or_heavier {source target : CutSource scope decls}
    (step : ContextStep (records.rules host) source target) :
    (records.rules host).moves source target ∨ 4 < source.reductionWeight := by
  induction step with
  | root edge => exact .inl edge
  | @composeWall _ _ _ _ _ _ _ _ before after index _ _ ih =>
    have selected : 4 ≤ (before index).reductionWeight :=
      ih.elim (profile.slide_source_weight least records) Nat.le_of_lt
    have total := wallWeight_ge (fun row => (before row).reductionWeight) index
    right
    simp only [reductionWeight]
    omega
  | _ =>
    rename_i ih
    have selected := ih.elim (profile.slide_source_weight least records) Nat.le_of_lt
    right
    simp only [reductionWeight]
    omega

/-- A proper recorded slide would contain a full-wall residual of
weight at least four. A named frame itself has weight four, so it has
no proper slide position. -/
theorem namedFrame_slide_is_root (frame : NamedWallFrame scope decls) (label : Nat)
    {target : CutSource scope decls} (step : ContextStep (records.rules host) (frame.fill label) target) :
    (records.rules host).moves (frame.fill label) target := by
  rcases profile.slide_or_heavier least records step with atHead | deeper
  · exact atHead
  · rw [frame.fillWeight] at deeper
    exact (Nat.lt_irrefl _ deeper).elim

/-- Every recorded slide at a genuine named canonical residual
returns the same erased literal frame at the older, larger label. -/
theorem recordedSlide_at_namedFrame (frame : NamedWallFrame scope decls) (label : Nat)
    {target : CutSource scope decls} (slide : (records.rules host).moves (frame.fill label) target) :
    ∃ prior, label < prior ∧ target = frame.erasedFill prior := by
  obtain ⟨origin, _, erase⟩ := slide
  obtain ⟨prior, smaller, _, firstErasure, _⟩ := origin.merge.named_frame_erasures profile least frame label
  exact ⟨prior, smaller, firstErasure erase⟩

/-- The direct identity arm keeps the smaller label of the merged
source. The two actual erased terms therefore admit a directed join
without a second readback or a tie hypothesis. -/
theorem namedSlide_identityPeak (frame : NamedWallFrame scope decls) (label : Nat)
    {first next : CutSource scope decls}
    (slide : (records.rules host).moves (frame.fill label) first)
    (identity : ContextStep (identityAscriptionRules host) (frame.fill label) next) :
    ContextStep (profile.selectedWithPostErasureMerges least records graphs) first next := by
  obtain ⟨origin, present, oldIdentity⟩ := slide
  obtain ⟨prior, smaller, _, eraseFirst, eraseNext⟩ := origin.merge.named_frame_erasures profile least frame label
  have firstEq := eraseFirst oldIdentity
  have nextEq := eraseNext identity
  have costs : ascriptionCost writtenFormationRank next = ascriptionCost writtenFormationRank first := by
    rw [nextEq, firstEq]
    exact frame.erasedFill_ascriptionCost label prior
  have labels : primitiveLabelSum next < primitiveLabelSum first := by
    rw [nextEq, firstEq, frame.erasedFill_labels, frame.erasedFill_labels]
    exact smaller
  have forks : PostErasureFork records host first next :=
    ⟨⟨frame.fill label, .inl ⟨origin, present, oldIdentity⟩, .inr identity, .inl ⟨origin, present, oldIdentity⟩⟩⟩
  exact .root (.inr ⟨forks, Prod.lex_def.mpr (.inr ⟨costs, labels⟩)⟩)

/-- Distinct recorded Kan origins can share the same named source.
Their checked identity results use the very same erased frame, so
ties are literal and a differing label uses the witnessed merge. -/
theorem namedSlides_join (frame : NamedWallFrame scope decls) (label : Nat)
    {first next : CutSource scope decls}
    (left : (records.rules host).moves (frame.fill label) first)
    (right : (records.rules host).moves (frame.fill label) next) :
    ReductionJoin (ContextStep (profile.selectedWithPostErasureMerges least records graphs)) first next := by
  obtain ⟨firstLabel, _, firstEq⟩ := profile.recordedSlide_at_namedFrame least records frame label left
  obtain ⟨nextLabel, _, nextEq⟩ := profile.recordedSlide_at_namedFrame least records frame label right
  refine profile.postErasurePeak_join least records graphs ⟨⟨frame.fill label, .inl left, .inl right, .inl left⟩⟩ ?_
  intro _ labels
  rw [firstEq, nextEq, frame.erasedFill_labels, frame.erasedFill_labels] at labels
  exact firstEq.trans ((congrArg frame.erasedFill labels).trans nextEq.symm)

theorem namedSlide_contextPeak (frame : NamedWallFrame scope decls) (label : Nat)
    {first next : CutSource scope decls} (root : (records.rules host).moves (frame.fill label) first)
    (competing : ContextStep (records.rules host) (frame.fill label) next) :
    ReductionJoin (ContextStep (profile.selectedWithPostErasureMerges least records graphs)) first next :=
  profile.namedSlides_join least records graphs frame label root (profile.namedFrame_slide_is_root least records frame label competing)

end GuardedKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
