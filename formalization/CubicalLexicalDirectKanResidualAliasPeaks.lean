import CubicalLexicalDirectKanResidualMerges
import CubicalLexicalDirectCanonicalGuardedKanPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall fullWallTarget upperWallCut)
open SimpleFunctions (ReductionJoin ReductionPath)
open Russell.UATransport (intervalProduct)

variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}
variable {host : Host}

/-- A generated least annotation cannot itself take another
canonical alias. The competing rule checks the same written code,
so it computes the same literal expected formation. -/
theorem LeastWrittenAnnotation.no_head_alias {goal : ExpectedType context}
    (minimum : LeastWrittenAnnotation host decls goal) {body after : CutSource scope decls}
    (move : CanonicalTypeAliasRoot host (.ascribeBuilt minimum.selected.1 body) after) : False := by
  cases move with
  | rename offered other checked query smaller =>
    have evidence := Option.some.inj (minimum.selected.2.accepts.accepts.symm.trans offered.accepts.accepts)
    have same := congrArg Lexical.TypeReading.expected evidence
    cases same
    exact (Nat.not_lt_of_ge (minimum.least other.selected)) smaller

/-- At the same written type, the second checked operand can take
the same least alias using its own actual conversion. Its reading need
not agree with the raw reading of the first operand. -/
theorem CanonicalTypeAliasRoot.mirror_checked_operand
    {written replacement : Expr .formation n scope.dimensionCount} {first next : CutSource scope decls}
    {reading : SurfaceReading scope}
    (alias : CanonicalTypeAliasRoot host (.ascribeBuilt written first) (.ascribeBuilt replacement first))
    (checked : Derives host (.ascribeBuilt written next) reading) :
    CanonicalTypeAliasRoot host (.ascribeBuilt written next) (.ascribeBuilt replacement next) := by
  cases alias with
  | rename declared chosen _ _ lower =>
    obtain ⟨_, _, operand, offered⟩ := Derives.ascribed_operand declared.accepts checked
    exact .rename declared chosen operand offered lower

private abbrev ScopedWall (decls : VariableDeclarations scope) (guard : WrittenFace scope) :=
  CutSource (.dimension (.face scope guard.interpret.face)) (decls.faceExtension guard.interpret.face).dimensionExtension

private theorem mirror_wall_alias {before after : WrittenFace scope} (same : after = before)
    {written replacement : Expr .formation n (scope.dimensionCount + 1)}
    {first : ScopedWall decls before} {next : ScopedWall decls after}
    {reading : SurfaceReading (.dimension (.face scope after.interpret.face))}
    (alias : CanonicalTypeAliasRoot host (.ascribeBuilt written first) (.ascribeBuilt replacement first))
    (checked : Derives host (.ascribeBuilt written next) reading) :
    CanonicalTypeAliasRoot host (.ascribeBuilt written next) (.ascribeBuilt replacement next) := by
  subst after
  exact alias.mirror_checked_operand checked

private theorem aliasUnderLeast {goal : ExpectedType context}
    (minimum : LeastWrittenAnnotation host decls goal) {body target : CutSource scope decls}
    (step : ContextStep (canonicalTypeAliasRules host) (.ascribeBuilt minimum.selected.1 body) target) :
    ∃ moved, ContextStep (canonicalTypeAliasRules host) body moved ∧ target = .ascribeBuilt minimum.selected.1 moved := by
  cases step with
  | root atHead => exact (minimum.no_head_alias atHead).elim
  | ascribeBuilt _ inside => exact ⟨_, inside, rfl⟩

/-- The two exact least ascriptions and the actual upper cut are
untouched. Every canonical alias of the full residual is a step
inside its selected whole wall. -/
theorem fullWallTarget_canonicalAlias_view
    {guard : WrittenFace scope} (full : FullWall guard) {body : ScopedWall decls guard}
    {wallGoal : ExpectedType (intervalProduct guard.interpret.face.context)} {upperGoal : ExpectedType context}
    (wall : LeastWrittenAnnotation host (decls.faceExtension guard.interpret.face).dimensionExtension wallGoal)
    (upper : LeastWrittenAnnotation host decls upperGoal) {changed : CutSource scope decls}
    (alias : ContextStep (canonicalTypeAliasRules host)
      (fullWallTarget guard full body wall.selected.1 upper.selected.1) changed) :
    ∃ moved, ContextStep (canonicalTypeAliasRules host) body moved ∧
      changed = fullWallTarget guard full moved wall.selected.1 upper.selected.1 := by
  let cut := upperWallCut decls guard full
  change ContextStep (canonicalTypeAliasRules host)
    (.ascribeBuilt upper.selected.1 (.cut cut (.ascribeBuilt wall.selected.1 body))) changed at alias
  obtain ⟨_, operand, rfl⟩ := aliasUnderLeast upper alias
  rcases operand.cut_view with root | ⟨_, step, rfl⟩
  · cases root
  · obtain ⟨_, inside, rfl⟩ := aliasUnderLeast wall step
    exact ⟨_, inside, rfl⟩

private theorem canonicalAlias_labels {first next : CutSource scope decls}
    (step : ContextStep (canonicalTypeAliasRules host) first next) : primitiveLabelSum next = primitiveLabelSum first := by
  induction step with
  | root alias => cases alias; rfl
  | @composeWall _ _ _ _ _ _ _ _ before after index _ other ih =>
    have labels : (fun i => primitiveLabelSum (after i)) = fun i => primitiveLabelSum (before i) := by
      funext i
      by_cases selected : i = index
      · subst i
        exact ih
      · rw [other i selected]
    simp only [primitiveLabelSum, labels]
  | _ => simp_all only [primitiveLabelSum]

private theorem canonicalAlias_path_word_labels {first next : CutSource scope decls}
    (path : ContextSteps (canonicalTypeAliasRules host) first next) :
    next.preorderWord = first.preorderWord ∧ primitiveLabelSum next = primitiveLabelSum first := by
  induction path with
  | refl => exact ⟨rfl, rfl⟩
  | more edge _ later =>
    have word := (edge.weakenRoots (nextRule := ascriptionAliasRules host writtenFormationRank)
      CanonicalTypeAliasRoot.as_alias).ascriptionAlias_descends.1
    exact ⟨later.1.trans word, later.2.trans (canonicalAlias_labels edge)⟩

section Rows

variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}
variable {head : CheckedKanHead host family cap guards walls}

theorem KanRootCertificate.canonical_residual_alias_view
    {index : Fin arity} {codes : KanAnnotations scope} (cert : KanRootCertificate head index codes)
    (least : AscriptionGoalTests host) {changed : CutSource scope decls}
    (alias : ContextStep (canonicalTypeAliasRules host) (cert.canonicalize least).target changed) :
    ∃ moved, ContextStep (canonicalTypeAliasRules host) (walls index) moved ∧
      changed = fullWallTarget (guards index) cert.full moved
        (cert.canonicalCodes least).wall (cert.canonicalCodes least).upper :=
  fullWallTarget_canonicalAlias_view cert.full (cert.leastWall least) (cert.leastUpper least) alias

private theorem canonical_replayCost {index : Fin arity} {codes : KanAnnotations scope}
    {newWalls : ∀ i, WallSource (decls := decls) guards i} (schedule : CheckedKanSchedule head cap newWalls)
    (cert : KanRootCertificate head index codes) (least : AscriptionGoalTests host) :
    ascriptionCost writtenFormationRank ((cert.replayInSchedule schedule).canonicalize least).target +
      ascriptionCost writtenFormationRank (walls index) =
    ascriptionCost writtenFormationRank (cert.canonicalize least).target +
      ascriptionCost writtenFormationRank (newWalls index) := by
  change (ascriptionCost writtenFormationRank (newWalls index) +
      writtenFormationRank ((cert.replayInSchedule schedule).canonicalCodes least).wall +
      writtenFormationRank ((cert.replayInSchedule schedule).canonicalCodes least).upper) +
      ascriptionCost writtenFormationRank (walls index) =
    (ascriptionCost writtenFormationRank (walls index) + writtenFormationRank (cert.canonicalCodes least).wall +
      writtenFormationRank (cert.canonicalCodes least).upper) + ascriptionCost writtenFormationRank (newWalls index)
  rw [cert.canonicalCodes_replayInSchedule schedule least]
  omega

/-- A strict residual merge cannot come from two spellings of one row.
This leaves two independent dependent positions for mirrored aliases. -/
theorem FullWallResidualMerge.canonical_rows_distinct
    (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    {left right : Fin arity} {firstCodes nextCodes : KanAnnotations scope}
    (first : KanRootCertificate head left firstCodes) (next : KanRootCertificate head right nextCodes)
    (merge : FullWallResidualMerge (profile.canonicalRoot least)
      (first.canonicalize least).target (next.canonicalize least).target) : left ≠ right := by
  intro same
  subst right
  have targetEq := first.canonicalTarget_sameRow next least least
  have impossible := merge.labels
  rw [← targetEq] at impossible
  exact Nat.lt_irrefl _ impossible

/-- The old merge is replayed at the actual rechecked composition.
Alias paths leave both constructor words and primitive labels fixed.
Equal alias-cost losses therefore preserve all three merge guards. -/
theorem FullWallResidualMerge.replay_canonical_alias_schedule
    (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    {newWalls : ∀ i, WallSource (decls := decls) guards i} (schedule : CheckedKanSchedule head cap newWalls)
    {left right : Fin arity} {firstCodes nextCodes : KanAnnotations scope}
    (first : KanRootCertificate head left firstCodes) (next : KanRootCertificate head right nextCodes)
    (leftAvailable : (profile.decideWall (guards left)).isSome = true)
    (rightAvailable : (profile.decideWall (guards right)).isSome = true)
    (leftListed : firstCodes ∈ profile.candidates scope family guards left)
    (rightListed : nextCodes ∈ profile.candidates scope family guards right)
    (old : FullWallResidualMerge (profile.canonicalRoot least)
      (first.canonicalize least).target (next.canonicalize least).target)
    (leftAliases : ContextSteps (canonicalTypeAliasRules host) (walls left) (newWalls left))
    (rightAliases : ContextSteps (canonicalTypeAliasRules host) (walls right) (newWalls right))
    (balance : ascriptionCost writtenFormationRank (newWalls left) + ascriptionCost writtenFormationRank (walls right) =
      ascriptionCost writtenFormationRank (newWalls right) + ascriptionCost writtenFormationRank (walls left)) :
    FullWallResidualMerge (profile.canonicalRoot least)
      ((first.replayInSchedule schedule).canonicalize least).target
      ((next.replayInSchedule schedule).canonicalize least).target := by
  have leftPath := first.canonical_reduct_path schedule least leftAliases
  have rightPath := next.canonical_reduct_path schedule least rightAliases
  have leftFixed := canonicalAlias_path_word_labels leftPath
  have rightFixed := canonicalAlias_path_word_labels rightPath
  have leftCost := canonical_replayCost schedule first least
  have rightCost := canonical_replayCost schedule next least
  have oldCost := old.annotations
  refine ⟨⟨⟨arity, family, cap, guards, newWalls, ?_, ?_⟩⟩,
    rightFixed.1.trans (old.word.trans leftFixed.1.symm), ?_, ?_⟩
  · exact ⟨schedule.updated, left, firstCodes, leftAvailable, leftListed, first.replayInSchedule schedule, rfl⟩
  · exact ⟨schedule.updated, right, nextCodes, rightAvailable, rightListed, next.replayInSchedule schedule, rfl⟩
  · omega
  · exact leftFixed.2.symm ▸ rightFixed.2.symm ▸ old.labels

private theorem canonical_replayedFrame {index : Fin arity} {codes : KanAnnotations scope}
    {newWalls : ∀ i, WallSource (decls := decls) guards i}
    (schedule : CheckedKanSchedule head cap newWalls) (cert : KanRootCertificate head index codes)
    (least : AscriptionGoalTests host) :
    ((cert.replayInSchedule schedule).canonicalize least).target =
      fullWallTarget (guards index) cert.full (newWalls index)
        (cert.canonicalCodes least).wall (cert.canonicalCodes least).upper :=
  congrArg (fun pair : KanAnnotations scope => fullWallTarget (guards index) cert.full (newWalls index) pair.wall pair.upper)
    (cert.canonicalCodes_replayInSchedule schedule least)

/-- Install the two mirrored aliases in their actual distinct whole
rows. Checking that composition again supplies a new witnessed merge
and a literal common reduct in the selected phase. -/
theorem FullWallResidualMerge.canonical_alias_mirror_join
    (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    {left right : Fin arity} {firstCodes nextCodes : KanAnnotations scope}
    (first : KanRootCertificate head left firstCodes) (next : KanRootCertificate head right nextCodes)
    (leftAvailable : (profile.decideWall (guards left)).isSome = true)
    (rightAvailable : (profile.decideWall (guards right)).isSome = true)
    (leftListed : firstCodes ∈ profile.candidates scope family guards left)
    (rightListed : nextCodes ∈ profile.candidates scope family guards right)
    (old : FullWallResidualMerge (profile.canonicalRoot least)
      (first.canonicalize least).target (next.canonicalize least).target)
    {movedLeft : WallSource (decls := decls) guards left} {movedRight : WallSource (decls := decls) guards right}
    (leftAliases : ContextSteps (canonicalTypeAliasRules host) (walls left) movedLeft)
    (rightAliases : ContextSteps (canonicalTypeAliasRules host) (walls right) movedRight)
    (balance : ascriptionCost writtenFormationRank movedLeft + ascriptionCost writtenFormationRank (walls right) =
      ascriptionCost writtenFormationRank movedRight + ascriptionCost writtenFormationRank (walls left)) :
    ReductionJoin (ContextStep (profile.selectedWithResidualMerges least))
      (fullWallTarget (guards left) first.full movedLeft (first.canonicalCodes least).wall (first.canonicalCodes least).upper)
      (next.canonicalize least).target := by
  have distinct := FullWallResidualMerge.canonical_rows_distinct profile least first next old
  let updated := replaceWall guards (replaceWall guards walls left movedLeft) right movedRight
  have leftEq : updated left = movedLeft := by simp [updated, replaceWall, distinct]
  have rightEq : updated right = movedRight := by simp [updated, replaceWall]
  have paths : ∀ i, ContextSteps (canonicalTypeAliasRules host) (walls i) (updated i) := by
    intro i
    by_cases atLeft : i = left
    · subst i
      exact (congrArg (ContextSteps (canonicalTypeAliasRules host) (walls left)) leftEq).mpr leftAliases
    · by_cases atRight : i = right
      · subst i
        exact (congrArg (ContextSteps (canonicalTypeAliasRules host) (walls right)) rightEq).mpr rightAliases
      · have unchanged : updated i = walls i := by simp [updated, replaceWall, atLeft, atRight]
        exact (congrArg (ContextSteps (canonicalTypeAliasRules host) (walls i)) unchanged).mpr (.refl _)
  obtain ⟨schedule⟩ := head.replay_contextual_paths (canonicalTypeAlias_sound host) (.refl _) paths
  have balanced : ascriptionCost writtenFormationRank (updated left) + ascriptionCost writtenFormationRank (walls right) =
      ascriptionCost writtenFormationRank (updated right) + ascriptionCost writtenFormationRank (walls left) := by
    rw [leftEq, rightEq]
    exact balance
  have merge := FullWallResidualMerge.replay_canonical_alias_schedule profile least schedule first next
    leftAvailable rightAvailable leftListed rightListed old (paths left) (paths right) balanced
  have leftTarget := (canonical_replayedFrame schedule first least).trans
    (congrArg (fun term => fullWallTarget (guards left) first.full term
      (first.canonicalCodes least).wall (first.canonicalCodes least).upper) leftEq)
  have rightPath := next.canonical_reduct_path schedule least (paths right)
  let total := profile.selectedWithResidualMerges least
  have fromLeft : ContextSteps total ((first.replayInSchedule schedule).canonicalize least).target
      ((next.replayInSchedule schedule).canonicalize least).target :=
    .single (.root (.inr merge))
  have fromRight : ContextSteps total (next.canonicalize least).target ((next.replayInSchedule schedule).canonicalize least).target :=
    rightPath.lift id (fun edge => .single (edge.weakenRoots (nextRule := total) (fun alias => .inl (.inr alias))))
  exact ⟨_, leftTarget ▸ fromLeft, fromRight⟩

/-- The only competing canonical alias is in the selected wall.
When it has an actual mirror with the same cost loss on the other
row, the mixed root/operand peak joins in the original selected phase. -/
theorem FullWallResidualMerge.canonicalAliasPeak
    (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    {left right : Fin arity} {firstCodes nextCodes : KanAnnotations scope}
    (first : KanRootCertificate head left firstCodes) (next : KanRootCertificate head right nextCodes)
    (leftAvailable : (profile.decideWall (guards left)).isSome = true)
    (rightAvailable : (profile.decideWall (guards right)).isSome = true)
    (leftListed : firstCodes ∈ profile.candidates scope family guards left)
    (rightListed : nextCodes ∈ profile.candidates scope family guards right)
    (merge : FullWallResidualMerge (profile.canonicalRoot least)
      (first.canonicalize least).target (next.canonicalize least).target)
    {changed : CutSource scope decls}
    (competes : ContextStep (canonicalTypeAliasRules host) (first.canonicalize least).target changed)
    (mirror : ∀ {movedLeft}, ContextStep (canonicalTypeAliasRules host) (walls left) movedLeft →
      ∃ movedRight, ContextSteps (canonicalTypeAliasRules host) (walls right) movedRight ∧
        ascriptionCost writtenFormationRank movedLeft + ascriptionCost writtenFormationRank (walls right) =
          ascriptionCost writtenFormationRank movedRight + ascriptionCost writtenFormationRank (walls left)) :
    ReductionJoin (ContextStep (profile.selectedWithResidualMerges least)) changed (next.canonicalize least).target := by
  obtain ⟨_, inside, rfl⟩ := first.canonical_residual_alias_view least competes
  obtain ⟨_, rightPath, cost⟩ := mirror inside
  exact FullWallResidualMerge.canonical_alias_mirror_join profile least first next
    leftAvailable rightAvailable leftListed rightListed merge (.single inside) rightPath cost

/-- If both actual wall operands start with the same written
ascription, recheck the mirror with the second operand. The two
annotation losses then coincide because the replacement code is
literally the same, even for different checked wall bodies. -/
theorem FullWallResidualMerge.canonicalAliasAtWallHeadPeak
    (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    {left right : Fin arity} {firstCodes nextCodes : KanAnnotations scope}
    (first : KanRootCertificate head left firstCodes) (next : KanRootCertificate head right nextCodes)
    (leftAvailable : (profile.decideWall (guards left)).isSome = true)
    (rightAvailable : (profile.decideWall (guards right)).isSome = true)
    (leftListed : firstCodes ∈ profile.candidates scope family guards left)
    (rightListed : nextCodes ∈ profile.candidates scope family guards right)
    (merge : FullWallResidualMerge (profile.canonicalRoot least)
      (first.canonicalize least).target (next.canonicalize least).target)
    {written replacement : Expr .formation n (scope.dimensionCount + 1)}
    {leftBody : WallSource (decls := decls) guards left} {rightBody : WallSource (decls := decls) guards right}
    (leftShape : walls left = .ascribeBuilt written leftBody)
    (rightShape : walls right = .ascribeBuilt written rightBody)
    (alias : CanonicalTypeAliasRoot host (.ascribeBuilt written leftBody) (.ascribeBuilt replacement leftBody)) :
    ReductionJoin (ContextStep (profile.selectedWithResidualMerges least))
      (fullWallTarget (guards left) first.full (.ascribeBuilt replacement leftBody)
        (first.canonicalCodes least).wall (first.canonicalCodes least).upper) (next.canonicalize least).target := by
  have checked : Derives host (.ascribeBuilt written rightBody) (head.sides right) :=
    (congrArg (fun term => Derives host term (head.sides right)) rightShape).mp (head.wallsAt right)
  have replayed := mirror_wall_alias (fullWall_guards_eq next.full first.full) alias checked
  have stepAtLeft : ContextStep (canonicalTypeAliasRules host) (.ascribeBuilt written leftBody) (.ascribeBuilt replacement leftBody) :=
    .root alias
  have stepAtRight : ContextStep (canonicalTypeAliasRules host) (.ascribeBuilt written rightBody) (.ascribeBuilt replacement rightBody) :=
    .root replayed
  have leftStep : ContextStep (canonicalTypeAliasRules host) (walls left) (.ascribeBuilt replacement leftBody) :=
    (congrArg (fun term => ContextStep (canonicalTypeAliasRules host) term (.ascribeBuilt replacement leftBody)) leftShape).mpr stepAtLeft
  have rightStep : ContextStep (canonicalTypeAliasRules host) (walls right) (.ascribeBuilt replacement rightBody) :=
    (congrArg (fun term => ContextStep (canonicalTypeAliasRules host) term (.ascribeBuilt replacement rightBody)) rightShape).mpr stepAtRight
  apply FullWallResidualMerge.canonical_alias_mirror_join profile least first next
    leftAvailable rightAvailable leftListed rightListed merge (.single leftStep) (.single rightStep)
  rw [leftShape, rightShape]
  change (ascriptionCost writtenFormationRank leftBody + writtenFormationRank replacement) +
      (ascriptionCost writtenFormationRank rightBody + writtenFormationRank written) =
    (ascriptionCost writtenFormationRank rightBody + writtenFormationRank replacement) +
      (ascriptionCost writtenFormationRank leftBody + writtenFormationRank written)
  omega

end Rows

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
