import CubicalLexicalDirectReductionContexts

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {rule : RootRelation}

/-- A literal common term reached by one directed step from each branch. -/
structure OneStepJoin (rule : RootRelation) (left right : CutSource scope decls) where
  common : CutSource scope decls
  fromLeft : ContextStep rule left common
  fromRight : ContextStep rule right common

namespace OneStepJoin

/-- A surrounding typed term context carries a one-step square whenever
it carries each compatible step. Composing such contexts lifts a local
square through arbitrarily many surrounding binders. -/
def under {outer : Presheaf.{0}} {outerCount : Nat} {target : Telescope outer outerCount}
    {targetDecls : VariableDeclarations target} {left right : CutSource scope decls}
    (square : OneStepJoin rule left right)
    (plug : CutSource scope decls → CutSource target targetDecls)
    (respects : ∀ {before after}, ContextStep rule before after → ContextStep rule (plug before) (plug after)) :
    OneStepJoin rule (plug left) (plug right) :=
  ⟨plug square.common, respects square.fromLeft, respects square.fromRight⟩

def symm {left right : CutSource scope decls} (square : OneStepJoin rule left right) : OneStepJoin rule right left :=
  ⟨square.common, square.fromRight, square.fromLeft⟩

theorem paths {left right : CutSource scope decls} (square : OneStepJoin rule left right) :
    ∃ common, ContextSteps rule left common ∧ ContextSteps rule right common :=
  ⟨square.common, .single square.fromLeft, .single square.fromRight⟩

end OneStepJoin

namespace ContextStep

/-- Function and argument reduce independently, including reductions
nested in either operand. -/
def apply_disjoint {fn nextFn arg nextArg : CutSource scope decls}
    (function : ContextStep rule fn nextFn) (argument : ContextStep rule arg nextArg) :
    OneStepJoin rule (.apply nextFn arg) (.apply fn nextArg) :=
  ⟨.apply nextFn nextArg, .applyArg nextFn argument, .applyFn nextArg function⟩

/-- The written pair keeps the same dependent family. Replacing its two
recursive operands in opposite orders gives the same literal pair. -/
def pair_disjoint {domain : Small context} {body : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation _ body)
    {lhs nextLeft rhs nextRight : CutSource scope decls}
    (first : ContextStep rule lhs nextLeft) (second : ContextStep rule rhs nextRight) :
    OneStepJoin rule (.pair head tail nextLeft rhs) (.pair head tail lhs nextRight) :=
  ⟨.pair head tail nextLeft nextRight, .pairRight head tail nextLeft second, .pairLeft head tail nextRight first⟩

/-- The two declared endpoints remain in their shared scope. The
body remains in its actual dimension extension. -/
def path_endpoints_disjoint (family : Expr .formation count (scope.dimensionCount + 1))
    (body : CutSource scope.dimension decls.dimensionExtension)
    {lower nextLower upper nextUpper : CutSource scope decls}
    (first : ContextStep rule lower nextLower) (second : ContextStep rule upper nextUpper) :
    OneStepJoin rule (.pathAt family nextLower upper body) (.pathAt family lower nextUpper body) :=
  ⟨.pathAt family nextLower nextUpper body,
    .pathUpper family nextLower body second, .pathLower family nextUpper body first⟩

def path_lower_body_disjoint (family : Expr .formation count (scope.dimensionCount + 1))
    (upper : CutSource scope decls) {lower nextLower : CutSource scope decls}
    {body nextBody : CutSource scope.dimension decls.dimensionExtension}
    (first : ContextStep rule lower nextLower) (line : ContextStep rule body nextBody) :
    OneStepJoin rule (.pathAt family nextLower upper body) (.pathAt family lower upper nextBody) :=
  ⟨.pathAt family nextLower upper nextBody,
    .pathBody family nextLower upper line, .pathLower family upper nextBody first⟩

def path_upper_body_disjoint (family : Expr .formation count (scope.dimensionCount + 1))
    (lower : CutSource scope decls) {upper nextUpper : CutSource scope decls}
    {body nextBody : CutSource scope.dimension decls.dimensionExtension}
    (second : ContextStep rule upper nextUpper) (line : ContextStep rule body nextBody) :
    OneStepJoin rule (.pathAt family lower nextUpper body) (.pathAt family lower upper nextBody) :=
  ⟨.pathAt family lower nextUpper nextBody,
    .pathBody family lower nextUpper line, .pathUpper family lower nextBody second⟩

/-- The partial term reduces in its actual face context, which does
not change when the base operand reduces. -/
def glue_disjoint (formed : DependentGlue.Formation context)
    {base nextBase : CutSource scope decls}
    {part nextPart : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
    (whole : ContextStep rule base nextBase) (localPart : ContextStep rule part nextPart) :
    OneStepJoin rule (.glue formed nextBase part) (.glue formed base nextPart) :=
  ⟨.glue formed nextBase nextPart, .gluePart formed nextBase localPart, .glueBase formed nextPart whole⟩

end ContextStep

section Walls

variable {arity : Nat} (guards : Fin arity → WrittenFace scope)
variable (walls : ∀ i, WallSource (decls := decls) guards i)

/-- At distinct indices the two dependent table updates commute
literally. The witnesses of the actual wall scopes are preserved. -/
theorem replaceWall_commute (i j : Fin arity) (different : i ≠ j)
    (first : WallSource (decls := decls) guards i) (second : WallSource (decls := decls) guards j) :
    replaceWall guards (replaceWall guards walls i first) j second =
      replaceWall guards (replaceWall guards walls j second) i first := by
  funext row
  by_cases left : row = i
  · subst row
    simp [replaceWall, different]
  · by_cases right : row = j
    · subst row
      simp [replaceWall, different.symm]
    · simp [replaceWall, left, right]

/-- Any actual one-row replacement has the canonical dependent update
form, including when its equality of the other rows was supplied as
part of a directed context step. -/
theorem eq_replaceWall_of_others (next : ∀ i, WallSource (decls := decls) guards i) (index : Fin arity)
    (others : ∀ row, row ≠ index → walls row = next row) :
    next = replaceWall guards walls index (next index) := by
  funext row
  by_cases chosen : row = index
  · subst row
    simp [replaceWall]
  · simp [replaceWall, chosen, others row chosen]

variable (family : Expr .formation count (scope.dimensionCount + 1))

/-- Reduce two distinct whole walls. Each branch still admits the
original step in the other wall, and the resulting compositions are
literally identical. -/
def ContextStep.compose_distinct_walls (cap : CutSource scope decls) (i j : Fin arity) (different : i ≠ j)
    {first : WallSource (decls := decls) guards i} {second : WallSource (decls := decls) guards j}
    (left : ContextStep rule (walls i) first) (right : ContextStep rule (walls j) second) :
    OneStepJoin rule (.compose family cap guards (replaceWall guards walls i first))
      (.compose family cap guards (replaceWall guards walls j second)) := by
  refine ⟨.compose family cap guards (replaceWall guards (replaceWall guards walls i first) j second), ?_, ?_⟩
  · apply ContextStep.composeAtWall family cap guards (replaceWall guards walls i first) j
    simpa only [replaceWall, dite_eq_right different.symm] using right
  · rw [replaceWall_commute guards walls i j different first second]
    apply ContextStep.composeAtWall family cap guards (replaceWall guards walls j second) i
    simpa only [replaceWall, dite_eq_right different] using left

/-- The distinct-wall square applies directly to the arbitrary after
arrays allowed by the actual directed Kan context rule. -/
def ContextStep.compose_wall_steps_disjoint (cap : CutSource scope decls)
    (leftWalls rightWalls : ∀ i, WallSource (decls := decls) guards i) (i j : Fin arity) (different : i ≠ j)
    (left : ContextStep rule (walls i) (leftWalls i)) (leftOthers : ∀ row, row ≠ i → walls row = leftWalls row)
    (right : ContextStep rule (walls j) (rightWalls j)) (rightOthers : ∀ row, row ≠ j → walls row = rightWalls row) :
    OneStepJoin rule (.compose family cap guards leftWalls) (.compose family cap guards rightWalls) := by
  have leftTable := eq_replaceWall_of_others guards walls leftWalls i leftOthers
  have rightTable := eq_replaceWall_of_others guards walls rightWalls j rightOthers
  exact leftTable.symm ▸ (rightTable.symm ▸ compose_distinct_walls guards walls family cap i j different left right)

/-- A cap step and a whole-wall step commute in their separate scopes. -/
def ContextStep.compose_cap_wall_disjoint {cap nextCap : CutSource scope decls}
    (index : Fin arity) {nextWall : WallSource (decls := decls) guards index}
    (capStep : ContextStep rule cap nextCap) (wallStep : ContextStep rule (walls index) nextWall) :
    OneStepJoin rule (.compose family nextCap guards walls) (.compose family cap guards (replaceWall guards walls index nextWall)) :=
  ⟨.compose family nextCap guards (replaceWall guards walls index nextWall),
    ContextStep.composeAtWall family nextCap guards walls index wallStep,
    .composeCap family guards (replaceWall guards walls index nextWall) capStep⟩

/-- The same square keeps the exact after table used in a witnessed
wall context step. -/
def ContextStep.compose_cap_wall_steps_disjoint {cap nextCap : CutSource scope decls}
    (nextWalls : ∀ i, WallSource (decls := decls) guards i) (index : Fin arity)
    (capStep : ContextStep rule cap nextCap) (wallStep : ContextStep rule (walls index) (nextWalls index))
    (others : ∀ row, row ≠ index → walls row = nextWalls row) :
    OneStepJoin rule (.compose family nextCap guards walls) (.compose family cap guards nextWalls) :=
  (eq_replaceWall_of_others guards walls nextWalls index others).symm ▸
    compose_cap_wall_disjoint guards walls family index capStep wallStep

private theorem replaceWall_self (index : Fin arity) : replaceWall guards walls index (walls index) = walls := by
  funext row
  by_cases chosen : row = index
  · subst row
    simp [replaceWall]
  · simp [replaceWall, chosen]

private theorem replaceWall_overwrite (index : Fin arity)
    (before after : WallSource (decls := decls) guards index) :
    replaceWall guards (replaceWall guards walls index before) index after = replaceWall guards walls index after := by
  funext row
  by_cases chosen : row = index
  · subst row
    simp [replaceWall]
  · simp [replaceWall, chosen]

/-- A finite computation in one whole wall lifts through the same
ordered table, retaining the native type of that row. -/
theorem ContextSteps.composeWall_path (cap : CutSource scope decls) (index : Fin arity)
    {next : WallSource (decls := decls) guards index} (path : ContextSteps rule (walls index) next) :
    ContextSteps rule (.compose family cap guards walls) (.compose family cap guards (replaceWall guards walls index next)) := by
  let plug (wall : WallSource (decls := decls) guards index) : CutSource scope decls := .compose family cap guards (replaceWall guards walls index wall)
  have lifts {before after : WallSource (decls := decls) guards index} (move : ContextStep rule before after) :
      ContextSteps rule (plug before) (plug after) := by
    have input : ContextStep rule ((replaceWall guards walls index before) index) after := by
      simpa [replaceWall] using move
    have lifted := ContextStep.composeAtWall family cap guards (replaceWall guards walls index before) index input
    exact .single (by simpa only [plug, replaceWall_overwrite guards walls index before after] using lifted)
  have all := path.lift plug lifts
  simpa only [plug, replaceWall_self guards walls index] using all

private def prefixWalls (next : ∀ i, WallSource (decls := decls) guards i) (visited : Nat)
    (i : Fin arity) : WallSource (decls := decls) guards i :=
  if i.val < visited then next i else walls i

private theorem prefixWalls_succ (next : ∀ i, WallSource (decls := decls) guards i) {visited : Nat}
    (available : visited < arity) :
    prefixWalls guards walls next (visited + 1) =
      replaceWall guards (prefixWalls guards walls next visited) ⟨visited, available⟩ (next ⟨visited, available⟩) := by
  let index : Fin arity := ⟨visited, available⟩
  funext row
  by_cases chosen : row = index
  · subst row
    simp [prefixWalls, replaceWall, index]
  · have skipped : row ≠ (⟨visited, available⟩ : Fin arity) := chosen
    have different : row.val ≠ visited := fun equal => chosen (Fin.ext equal)
    by_cases earlier : row.val < visited
    · have included : row.val < visited + 1 := Nat.lt_succ_of_lt earlier
      simp [prefixWalls, replaceWall, earlier, included, skipped]
    · have excluded : ¬ row.val < visited + 1 := by omega
      simp [prefixWalls, replaceWall, earlier, excluded, skipped]

/-- Given a finite path separately at every actual row, visit the rows
in written order and reach the literal resulting whole table. -/
theorem ContextSteps.compose_walls (cap : CutSource scope decls)
    (next : ∀ i, WallSource (decls := decls) guards i)
    (paths : ∀ i, ContextSteps rule (walls i) (next i)) :
    ContextSteps rule (.compose family cap guards walls) (.compose family cap guards next) := by
  have sweep (visited : Nat) (within : visited ≤ arity) :
      ContextSteps rule (.compose family cap guards walls)
        (.compose family cap guards (prefixWalls guards walls next visited)) := by
    induction visited with
    | zero =>
      have start : prefixWalls guards walls next 0 = walls := by
        funext i
        simp [prefixWalls]
      rw [start]
      exact .refl _
    | succ visited previous =>
      have available : visited < arity := within
      let index : Fin arity := ⟨visited, available⟩
      have original : prefixWalls guards walls next visited index = walls index := by
        simp [prefixWalls, index]
      have row : ContextSteps rule (prefixWalls guards walls next visited index) (next index) := original.symm ▸ paths index
      rw [prefixWalls_succ guards walls next available]
      exact (previous (Nat.le_of_succ_le within)).trans
        (ContextSteps.composeWall_path guards (prefixWalls guards walls next visited) family cap index row)
  have done : prefixWalls guards walls next arity = next := by
    funext i
    simp [prefixWalls, i.isLt]
  exact done ▸ sweep arity (Nat.le_refl arity)

/-- Independent finite cap and pointwise wall computations reach the
same composition in either order. -/
theorem ContextSteps.compose_cap_walls_disjoint {cap nextCap : CutSource scope decls}
    (next : ∀ i, WallSource (decls := decls) guards i) (capPath : ContextSteps rule cap nextCap)
    (wallPaths : ∀ i, ContextSteps rule (walls i) (next i)) :
    ContextSteps rule (.compose family nextCap guards walls) (.compose family nextCap guards next) ∧
      ContextSteps rule (.compose family cap guards next) (.compose family nextCap guards next) :=
  ⟨ContextSteps.compose_walls guards walls family nextCap next wallPaths,
    capPath.lift (fun bound => CutSource.compose family bound guards next)
      (fun move => ReductionPath.single (ContextStep.composeCap family guards next move))⟩

end Walls

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
