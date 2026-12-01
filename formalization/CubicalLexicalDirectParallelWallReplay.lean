import CubicalLexicalDirectEmptyCutReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {localContext context : Presheaf.{0}} {localCount count : Nat}
variable {localScope : Telescope localContext localCount} {scope : Telescope context count}
variable {localDecls : VariableDeclarations localScope} {decls : VariableDeclarations scope}
variable {host : Host} {base : RootRelation}

/-- A written one-hole context acts on script classes and retains
every permitted compatible step and its two scheduling bounds. -/
structure ScriptCompatibleContext (localScope : Telescope localContext localCount)
    (localDecls : VariableDeclarations localScope) (scope : Telescope context count)
    (decls : VariableDeclarations scope) where
  fill : CutSource localScope localDecls → CutSource scope decls
  scripts : ∀ {first next}, ScriptEquivalent first next → ScriptEquivalent (fill first) (fill next)
  steps : ∀ {rule : RootRelation} {first next}, ContextStep rule first next → ContextStep rule (fill first) (fill next)
  counters : ∀ {first next}, next.visibleNames ≤ first.visibleNames → next.reductionWeight ≤ first.reductionWeight →
    (fill next).visibleNames ≤ (fill first).visibleNames ∧ (fill next).reductionWeight ≤ (fill first).reductionWeight

def ScriptCompatibleContext.fillClass (frame : ScriptCompatibleContext localScope localDecls scope decls) :
    ScriptClass localScope localDecls → ScriptClass scope decls :=
  Quotient.lift (fun term => scriptClass (frame.fill term)) (fun _ _ same => Quotient.sound (frame.scripts same))

theorem ScriptCompatibleContext.move (frame : ScriptCompatibleContext localScope localDecls scope decls)
    {first next : ScriptClass localScope localDecls} (move : CanonicalMultipleEmptyStepFor base host first next) :
    CanonicalMultipleEmptyStepFor base host (frame.fillClass first) (frame.fillClass next) := by
  rcases move with ⟨⟨before, afterward, step, rfl, rfl⟩, names, weight⟩ | ⟨before, afterward, step, rfl, rfl⟩
  · obtain ⟨names, weight⟩ := frame.counters names weight
    exact .inl ⟨⟨_, _, frame.steps step, rfl, rfl⟩, names, weight⟩
  · exact .inr ⟨_, _, frame.steps step, rfl, rfl⟩

theorem ScriptCompatibleContext.path (frame : ScriptCompatibleContext localScope localDecls scope decls)
    {first next : ScriptClass localScope localDecls}
    (steps : ReductionPath (CanonicalMultipleEmptyStepFor base host) first next) :
    ReductionPath (CanonicalMultipleEmptyStepFor base host) (frame.fillClass first) (frame.fillClass next) :=
  steps.lift frame.fillClass (fun edge => .single (frame.move edge))

def ScriptCompatibleContext.thenDo
    {outerContext : Presheaf.{0}} {outerCount : Nat} {outerScope : Telescope outerContext outerCount}
    {outerDecls : VariableDeclarations outerScope}
    (inner : ScriptCompatibleContext localScope localDecls scope decls)
    (outer : ScriptCompatibleContext scope decls outerScope outerDecls) :
    ScriptCompatibleContext localScope localDecls outerScope outerDecls where
  fill term := outer.fill (inner.fill term)
  scripts same := outer.scripts (inner.scripts same)
  steps move := outer.steps (inner.steps move)
  counters names weight :=
    let checked := inner.counters names weight
    outer.counters checked.1 checked.2

def ScriptCompatibleContext.cut (ctx : SubstitutionContext) :
    ScriptCompatibleContext ctx.source ctx.sourceDecls ctx.target ctx.targetDecls where
  fill := .cut ctx
  scripts same := same.fixedCut ctx
  steps step := .cut ctx step
  counters names weight := ⟨names, Nat.add_le_add_right weight 1⟩

section OrderedKan

variable {arity : Nat} (family : Expr .formation count (scope.dimensionCount + 1))
variable (guards : Fin arity → WrittenFace scope)

private theorem wallWeight_mono {before next : Fin arity → Nat} (wise : ∀ i, next i ≤ before i) :
    wallWeight next ≤ wallWeight before := by
  induction arity with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (wise 0) (ih (fun i => wise i.succ))

private theorem replaceWall_bound (measure : ∀ i, WallSource (decls := decls) guards i → Nat)
    (table : ∀ i, WallSource (decls := decls) guards i) (row : Fin arity)
    {before next : WallSource (decls := decls) guards row} (bound : measure row next ≤ measure row before) :
    wallWeight (fun i => measure i (replaceWall guards table row next i)) ≤
      wallWeight (fun i => measure i (replaceWall guards table row before i)) := by
  apply wallWeight_mono
  intro i
  by_cases same : i = row
  · subst i
    simpa [replaceWall] using bound
  · simp [replaceWall, same]

/-- A hole in exactly one current whole wall at its actual dependent
scope. The guard order, family, cap, and all other operands stay fixed. -/
def kanWallContext (cap : CutSource scope decls)
    (walls : ∀ i, WallSource (decls := decls) guards i) (row : Fin arity) :
    ScriptCompatibleContext (.dimension (.face scope (guards row).interpret.face))
      (decls.faceExtension (guards row).interpret.face).dimensionExtension scope decls where
  fill wall := .compose family cap guards (replaceWall guards walls row wall)
  scripts replacement := by
    apply ScriptEquivalent.compose family guards (.refl cap)
    intro i
    by_cases same : i = row
    · subst i
      simpa [replaceWall] using replacement
    · simp only [replaceWall, dite_eq_right same]
      exact .refl _
  steps move := by
    apply ContextStep.composeWall family cap guards row
    · simpa [replaceWall] using move
    · intro i inactive
      simp only [replaceWall, dite_eq_right inactive]
  counters names weight := by
    have keptNames := replaceWall_bound guards (fun _ wall => wall.visibleNames) walls row names
    have keptWeight := replaceWall_bound guards (fun _ wall => wall.reductionWeight) walls row weight
    refine ⟨?_, ?_⟩
    · exact Nat.add_le_add_left keptNames _
    · exact Nat.add_le_add_right (Nat.add_le_add_left keptWeight _) _

def kanCapContext (walls : ∀ i, WallSource (decls := decls) guards i) :
    ScriptCompatibleContext scope decls scope decls where
  fill cap := .compose family cap guards walls
  scripts replacement := .compose family guards replacement (fun _ => .refl _)
  steps move := .composeCap family guards walls move
  counters names weight := ⟨Nat.add_le_add_right names _, Nat.add_le_add_right (Nat.add_le_add_right weight _) _⟩

/-- All whole-wall paths may be scheduled independently in any fixed
ordered table. During each segment exactly one dependent entry moves. -/
theorem kanWalls_reductionPath (cap : CutSource scope decls)
    {before after : ∀ i, WallSource (decls := decls) guards i}
    (rows : ∀ i, ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (before i)) (scriptClass (after i))) :
    ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (.compose family cap guards before)) (scriptClass (.compose family cap guards after)) := by
  classical
  let table (complete : Nat) (i : Fin arity) : WallSource (decls := decls) guards i :=
    if i.val < complete then after i else before i
  have initial : table 0 = before := by
    funext i
    simp [table]
  have final : table arity = after := by
    funext i
    simp [table, i.isLt]
  have scheduled (complete : Nat) (within : complete ≤ arity) :
      ReductionPath (CanonicalMultipleEmptyStepFor base host)
        (scriptClass (.compose family cap guards before)) (scriptClass (.compose family cap guards (table complete))) := by
    induction complete with
    | zero =>
      rw [initial]
      exact .refl _
    | succ current ih =>
      let row : Fin arity := ⟨current, Nat.lt_of_succ_le within⟩
      have beforeRow : replaceWall guards (table current) row (before row) = table current := by
        funext i
        by_cases active : i = row
        · subst i
          simp [replaceWall, table, row]
        · simp only [replaceWall, dite_eq_right active]
      have afterRow : replaceWall guards (table current) row (after row) = table (current + 1) := by
        funext i
        by_cases active : i = row
        · subst i
          simp [replaceWall, table, row]
        · have different : i.val ≠ current := fun same => active (Fin.ext same)
          have threshold : i.val < current ↔ i.val < current + 1 := by omega
          simp only [replaceWall, dite_eq_right active, table, threshold]
      have rowPath := (kanWallContext family guards cap (table current) row).path (rows row)
      change ReductionPath (CanonicalMultipleEmptyStepFor base host)
        (scriptClass (.compose family cap guards (replaceWall guards (table current) row (before row))))
        (scriptClass (.compose family cap guards (replaceWall guards (table current) row (after row)))) at rowPath
      rw [beforeRow, afterRow] at rowPath
      exact (ih (Nat.le_of_succ_le within)).trans rowPath
  rw [← final]
  exact scheduled arity (Nat.le_refl _)

/-- Independently chosen paths in the cap and in every whole wall
give a directed reduction of the actual written composition. -/
theorem kanOperands_reductionPath {beforeCap afterCap : CutSource scope decls}
    {before after : ∀ i, WallSource (decls := decls) guards i}
    (cap : ReductionPath (CanonicalMultipleEmptyStepFor base host) (scriptClass beforeCap) (scriptClass afterCap))
    (rows : ∀ i, ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (before i)) (scriptClass (after i))) :
    ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (.compose family beforeCap guards before)) (scriptClass (.compose family afterCap guards after)) :=
  ((kanCapContext family guards before).path cap).trans (kanWalls_reductionPath family guards afterCap rows)

/-- Independent local joins assemble a common whole composition,
allowing every selected wall target to use a different script
representative in its own dependent scope. -/
theorem kanOperands_joins {leftCap rightCap : CutSource scope decls}
    {left right : ∀ i, WallSource (decls := decls) guards i}
    (cap : ReductionJoin (CanonicalMultipleEmptyStepFor base host) (scriptClass leftCap) (scriptClass rightCap))
    (rows : ∀ i, ReductionJoin (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (left i)) (scriptClass (right i))) :
    ReductionJoin (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (.compose family leftCap guards left)) (scriptClass (.compose family rightCap guards right)) := by
  obtain ⟨commonCap, leftCapPath, rightCapPath⟩ := cap
  obtain ⟨writtenCap, rfl⟩ := Quotient.exists_rep commonCap
  have jointRows (i : Fin arity) : ∃ chosen : WallSource (decls := decls) guards i,
      ReductionPath (CanonicalMultipleEmptyStepFor base host) (scriptClass (left i)) (scriptClass chosen) ∧
      ReductionPath (CanonicalMultipleEmptyStepFor base host) (scriptClass (right i)) (scriptClass chosen) := by
    obtain ⟨result, leftPath, rightPath⟩ := rows i
    obtain ⟨written, rfl⟩ := Quotient.exists_rep result
    exact ⟨written, leftPath, rightPath⟩
  let walls (i : Fin arity) := Classical.choose (jointRows i)
  have leftPaths (i : Fin arity) : ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (left i)) (scriptClass (walls i)) := (Classical.choose_spec (jointRows i)).1
  have rightPaths (i : Fin arity) : ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (right i)) (scriptClass (walls i)) := (Classical.choose_spec (jointRows i)).2
  exact ⟨scriptClass (.compose family writtenCap guards walls),
    kanOperands_reductionPath family guards leftCapPath leftPaths,
    kanOperands_reductionPath family guards rightCapPath rightPaths⟩

end OrderedKan

/-- A mixed cut around an entire composition keeps all the directed
steps used to assemble the independently chosen cap and wall paths. -/
theorem kanOperands_underCut_path (ctx : SubstitutionContext) {arity : Nat}
    (family : Expr .formation ctx.n (ctx.source.dimensionCount + 1)) (guards : Fin arity → WrittenFace ctx.source)
    {beforeCap afterCap : CutSource ctx.source ctx.sourceDecls}
    {before after : ∀ i, WallSource (decls := ctx.sourceDecls) guards i}
    (cap : ReductionPath (CanonicalMultipleEmptyStepFor base host) (scriptClass beforeCap) (scriptClass afterCap))
    (rows : ∀ i, ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (before i)) (scriptClass (after i))) :
    ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (.cut ctx (.compose family beforeCap guards before)))
      (scriptClass (.cut ctx (.compose family afterCap guards after))) :=
  (kanOperands_reductionPath family guards cap rows).lift (cutScriptClass ctx)
    (fun edge => .single (CanonicalMultipleEmptyStepFor.underCut edge))

theorem canonicalOverlap_path_reading {first next : ScriptClass scope decls}
    (sound : RootSound base host)
    (path : ReductionPath (CanonicalMultipleEmptyStepFor base host) first next)
    (receiver : Conversions) :
    (compileScriptClass host first).bind (ParameterSurface.infer receiver) =
      (compileScriptClass host next).bind (ParameterSurface.infer receiver) := by
  induction path with
  | refl => rfl
  | more edge _ remaining => exact (edge.reading_eq sound receiver).trans remaining

/-- Actual checked cap and wall replacements under an arbitrary
mixed substitution keep the entire pulled observation, including
its literal formation, in every receiving registry. -/
theorem kanOperands_underCut_reading (ctx : SubstitutionContext) {arity : Nat}
    (family : Expr .formation ctx.n (ctx.source.dimensionCount + 1)) (guards : Fin arity → WrittenFace ctx.source)
    {beforeCap afterCap : CutSource ctx.source ctx.sourceDecls}
    {before after : ∀ i, WallSource (decls := ctx.sourceDecls) guards i} {read : SurfaceReading ctx.source}
    (checked : Derives host (.compose family beforeCap guards before) read)
    (sound : RootSound base host)
    (cap : ReductionPath (CanonicalMultipleEmptyStepFor base host) (scriptClass beforeCap) (scriptClass afterCap))
    (rows : ∀ i, ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (before i)) (scriptClass (after i))) (receiver : Conversions) :
    (compile host (.cut ctx (.compose family afterCap guards after))).bind (ParameterSurface.infer receiver) =
      some ⟨read.type.reindex ctx.geometry.map, read.member.pull ctx.geometry.map, .pull read.formation ctx.geometry.map⟩ := by
  obtain ⟨result, compiled, _, exactRead, _⟩ := compile_cut_exact (ctx := ctx) checked
  have same := canonicalOverlap_path_reading sound (kanOperands_underCut_path ctx family guards cap rows) receiver
  change (compile host (.cut ctx (.compose family beforeCap guards before))).bind (ParameterSurface.infer receiver) =
    (compile host (.cut ctx (.compose family afterCap guards after))).bind (ParameterSurface.infer receiver) at same
  rw [compiled, Option.bind_some] at same
  exact same.symm.trans (exactRead receiver)

/-- In the concrete shape-compaction calculus this applies directly
to independently restored false-face wall quotations. -/
theorem kanOperands_underCut_shape_reading (ctx : SubstitutionContext) {arity : Nat}
    (family : Expr .formation ctx.n (ctx.source.dimensionCount + 1)) (guards : Fin arity → WrittenFace ctx.source)
    {beforeCap afterCap : CutSource ctx.source ctx.sourceDecls}
    {before after : ∀ i, WallSource (decls := ctx.sourceDecls) guards i} {read : SurfaceReading ctx.source}
    (checked : Derives host (.compose family beforeCap guards before) read)
    (cap : ReductionPath (shapeCompactCanonicalCheckedEmpty host) (scriptClass beforeCap) (scriptClass afterCap))
    (rows : ∀ i, ReductionPath (shapeCompactCanonicalCheckedEmpty host)
      (scriptClass (before i)) (scriptClass (after i))) (receiver : Conversions) :
    (compile host (.cut ctx (.compose family afterCap guards after))).bind (ParameterSurface.infer receiver) =
      some ⟨read.type.reindex ctx.geometry.map, read.member.pull ctx.geometry.map, .pull read.formation ctx.geometry.map⟩ :=
  kanOperands_underCut_reading (base := withCompaction host (shapeWitnessedEmptyCompactionRules host))
    ctx family guards checked
    (fun step => step.elim (checkedWithNameAliasRules_sound host) (shapeWitnessedEmptyCompactionRules_sound host))
    cap rows receiver

/-- A quotation outside the mixed cut joins the entire independently
scheduled cap-and-wall reduction. The final whole composition is
still eligible for the same target quotation after it rechecks. -/
theorem CanonicalEmptyQuote.underCut_kanOperands_join (ctx : SubstitutionContext) {arity : Nat}
    (family : Expr .formation ctx.n (ctx.source.dimensionCount + 1)) (guards : Fin arity → WrittenFace ctx.source)
    {beforeCap afterCap : CutSource ctx.source ctx.sourceDecls}
    {before after : ∀ i, WallSource (decls := ctx.sourceDecls) guards i} {read : SurfaceReading ctx.source}
    {goal : ExpectedType ctx.new} {empty : EmptyCubeContext ctx.new}
    (quote : CanonicalEmptyQuote host ctx.targetDecls goal empty)
    (checked : Derives host (.compose family beforeCap guards before) read)
    (formed : inferredExpected (read.pull ctx.target ctx.geometry.map).inferredMember = goal)
    (cap : ReductionPath (shapeCompactCanonicalCheckedEmpty host) (scriptClass beforeCap) (scriptClass afterCap))
    (rows : ∀ i, ReductionPath (shapeCompactCanonicalCheckedEmpty host)
      (scriptClass (before i)) (scriptClass (after i))) :
    let first := CutSource.cut ctx (.compose family beforeCap guards before)
    let next := CutSource.cut ctx (.compose family afterCap guards after)
    CanonicalEmptyQuoteRoot host first quote.quote ∧
      ReductionPath (shapeCompactCanonicalCheckedEmpty host) (scriptClass first) (scriptClass next) ∧
      CanonicalEmptyQuoteRoot host next quote.quote := by
  dsimp
  have path : ReductionPath (shapeCompactCanonicalCheckedEmpty host)
      (scriptClass (.cut ctx (.compose family beforeCap guards before)))
      (scriptClass (.cut ctx (.compose family afterCap guards after))) :=
    kanOperands_underCut_path ctx family guards cap rows
  have oldPath := shapeCompactConversion_iff_canonical.mp (path.lift id (fun edge => .single (.inl edge)))
  have firstAt := Derives.cut (ctx := ctx) checked
  have firstLarge : 3 < (CutSource.cut ctx (.compose family beforeCap guards before)).reductionWeight := by
    simp only [reductionWeight]
    omega
  have nextLarge : 3 < (CutSource.cut ctx (.compose family afterCap guards after)).reductionWeight := by
    simp only [reductionWeight]
    omega
  have initial : CanonicalEmptyQuoteRoot host (.cut ctx (.compose family beforeCap guards before)) quote.quote :=
    .quote quote (quote.presentation.emptyFaceRoot firstAt formed) (.inr firstLarge)
  cases oldPath.checked_goal_on_empty empty firstAt with
  | equation _ sourceAt nextAt formation =>
    have actual := sameReading sourceAt firstAt
    have exactGoal := formation.symm.trans
      ((congrArg (fun reading : SurfaceReading ctx.target => inferredExpected reading.inferredMember) actual).trans formed)
    exact ⟨initial, path, .quote quote (quote.presentation.emptyFaceRoot nextAt exactGoal) (.inr nextLarge)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
