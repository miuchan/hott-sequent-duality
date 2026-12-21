import CubicalLexicalDirectDisjointPeaks
import CubicalContextualMixedPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {rule : RootRelation}

/-- These are the overlaps left after commuting independent operands.
The second move may be at the same root or at any descendant. -/
def RootContextPeaks (rule : RootRelation) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {source left right : CutSource scope decls}, rule.moves source left → ContextStep rule source right →
      ReductionJoin (ContextStep rule) left right

section Walls

variable {arity : Nat} (guards : Fin arity → WrittenFace scope)

private theorem replaceWall_eq_of_unchanged (walls next : ∀ i, WallSource (decls := decls) guards i)
    (index : Fin arity) (others : ∀ i, i ≠ index → walls i = next i)
    (result : WallSource (decls := decls) guards index) :
    replaceWall guards next index result = replaceWall guards walls index result := by
  funext i
  by_cases selected : i = index
  · subst i
    simp [replaceWall]
  · simp only [replaceWall, dite_eq_right selected, others i selected]

/-- If both changes are in the same actual row, a finite join of that
row lifts to a join of the two entire dependent tables. -/
theorem ContextStep.compose_same_wall (family : Expr .formation count (scope.dimensionCount + 1))
    (cap : CutSource scope decls) (walls left right : ∀ i, WallSource (decls := decls) guards i)
    (index : Fin arity) (leftOthers : ∀ i, i ≠ index → walls i = left i)
    (rightOthers : ∀ i, i ≠ index → walls i = right i)
    (joins : ReductionJoin (ContextStep rule) (left index) (right index)) :
    ReductionJoin (ContextStep rule) (.compose family cap guards left) (.compose family cap guards right) := by
  obtain ⟨row, first, next⟩ := joins
  let common := CutSource.compose family cap guards (replaceWall guards walls index row)
  refine ⟨common, ?_, ?_⟩
  · have steps := ContextSteps.composeWall_path guards left family cap index first
    rw [replaceWall_eq_of_unchanged guards walls left index leftOthers] at steps
    exact steps
  · have steps := ContextSteps.composeWall_path guards right family cap index next
    rw [replaceWall_eq_of_unchanged guards walls right index rightOthers] at steps
    exact steps

end Walls

private def cutMoveView (rule : RootRelation) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | _, _, _, _, .cut ctx body, target =>
    rule.moves (.cut ctx body) target ∨ ∃ next, ContextStep rule body next ∧ target = .cut ctx next
  | _, _, _, _, _, _ => True

private theorem cutMove_view {source target : CutSource scope decls} (move : ContextStep rule source target) :
    cutMoveView rule source target := by
  cases move
  case root principal =>
    cases source <;> first | exact .inl principal | exact True.intro
  case cut ctx inner => exact .inr ⟨_, inner, rfl⟩
  all_goals exact True.intro

/-- Invert a step at a typed cut without losing the exact written
substitution or the child's own declaration indices. -/
theorem ContextStep.cut_view {ctx : Lexical.SubstitutionContext}
    {body : CutSource ctx.source ctx.sourceDecls} {target : CutSource ctx.target ctx.targetDecls}
    (move : ContextStep rule (.cut ctx body) target) :
    rule.moves (.cut ctx body) target ∨ ∃ next, ContextStep rule body next ∧ target = .cut ctx next :=
  cutMove_view move

/-- A local peak either invokes the root-overlap premise, lies in one
child and lifts the child's join, or commutes by the exact independent
operand square. Ordered Kan walls use their actual dependent row types. -/
theorem ContextStep.localPeak_of_rootPeaks (roots : RootContextPeaks rule)
    {source left right : CutSource scope decls} (first : ContextStep rule source left) (next : ContextStep rule source right) :
    ReductionJoin (ContextStep rule) left right := by
  induction first with
  | root move => exact roots move next
  | ascribeBuilt type child ih =>
    cases next with
    | root move => exact (roots move (.ascribeBuilt type child)).symm
    | ascribeBuilt _ other => exact (ih other).map (CutSource.ascribeBuilt type) (ContextStep.ascribeBuilt type)
  | ascribeBuiltCode code child ih =>
    cases next with
    | root move => exact (roots move (.ascribeBuiltCode code child)).symm
    | ascribeBuiltCode _ other => exact (ih other).map (CutSource.ascribeBuiltCode code) (ContextStep.ascribeBuiltCode code)
  | cut ctx child ih =>
    rcases next.cut_view with move | ⟨_, other, rfl⟩
    · exact (roots move (.cut ctx child)).symm
    · exact (ih other).map (CutSource.cut ctx) (ContextStep.cut ctx)
  | lambda head child ih =>
    cases next with
    | root move => exact (roots move (.lambda head child)).symm
    | lambda _ other => exact (ih other).map (CutSource.lambda head) (ContextStep.lambda head)
  | applyFn arg child ih =>
    cases next with
    | root move => exact (roots move (.applyFn arg child)).symm
    | applyFn _ other => exact (ih other).map (fun fn => CutSource.apply fn arg) (ContextStep.applyFn arg)
    | applyArg _ other => exact (ContextStep.apply_disjoint child other).paths
  | applyArg fn child ih =>
    cases next with
    | root move => exact (roots move (.applyArg fn child)).symm
    | applyFn _ other => exact (ContextStep.apply_disjoint other child).symm.paths
    | applyArg _ other => exact (ih other).map (CutSource.apply fn) (ContextStep.applyArg fn)
  | pairLeft head tail rhs child ih =>
    cases next with
    | root move => exact (roots move (.pairLeft head tail rhs child)).symm
    | pairLeft _ _ _ other => exact (ih other).map (fun lhs => CutSource.pair head tail lhs rhs) (ContextStep.pairLeft head tail rhs)
    | pairRight _ _ _ other => exact (ContextStep.pair_disjoint head tail child other).paths
  | pairRight head tail lhs child ih =>
    cases next with
    | root move => exact (roots move (.pairRight head tail lhs child)).symm
    | pairLeft _ _ _ other => exact (ContextStep.pair_disjoint head tail other child).symm.paths
    | pairRight _ _ _ other => exact (ih other).map (CutSource.pair head tail lhs) (ContextStep.pairRight head tail lhs)
  | first child ih =>
    cases next with
    | root move => exact (roots move (.first child)).symm
    | first other => exact (ih other).map CutSource.first ContextStep.first
  | second child ih =>
    cases next with
    | root move => exact (roots move (.second child)).symm
    | second other => exact (ih other).map CutSource.second ContextStep.second
  | pathAbstract child ih =>
    cases next with
    | root move => exact (roots move (.pathAbstract child)).symm
    | pathAbstract other => exact (ih other).map CutSource.pathAbstract ContextStep.pathAbstract
  | pathLower family upper body child ih =>
    cases next with
    | root move => exact (roots move (.pathLower family upper body child)).symm
    | pathLower _ _ _ other =>
      exact (ih other).map (fun lower => CutSource.pathAt family lower upper body) (ContextStep.pathLower family upper body)
    | pathUpper _ _ _ other => exact (ContextStep.path_endpoints_disjoint family body child other).paths
    | pathBody _ _ _ other => exact (ContextStep.path_lower_body_disjoint family upper child other).paths
  | pathUpper family lower body child ih =>
    cases next with
    | root move => exact (roots move (.pathUpper family lower body child)).symm
    | pathLower _ _ _ other => exact (ContextStep.path_endpoints_disjoint family body other child).symm.paths
    | pathUpper _ _ _ other =>
      exact (ih other).map (fun upper => CutSource.pathAt family lower upper body) (ContextStep.pathUpper family lower body)
    | pathBody _ _ _ other => exact (ContextStep.path_upper_body_disjoint family lower child other).paths
  | pathBody family lower upper child ih =>
    cases next with
    | root move => exact (roots move (.pathBody family lower upper child)).symm
    | pathLower _ _ _ other => exact (ContextStep.path_lower_body_disjoint family upper other child).symm.paths
    | pathUpper _ _ _ other => exact (ContextStep.path_upper_body_disjoint family lower other child).symm.paths
    | pathBody _ _ _ other => exact (ih other).map (CutSource.pathAt family lower upper) (ContextStep.pathBody family lower upper)
  | pathApply position child ih =>
    cases next with
    | root move => exact (roots move (.pathApply position child)).symm
    | pathApply _ other => exact (ih other).map (fun term => CutSource.pathApply term position) (ContextStep.pathApply position)
  | glueBase formed part child ih =>
    cases next with
    | root move => exact (roots move (.glueBase formed part child)).symm
    | glueBase _ _ other => exact (ih other).map (fun base => CutSource.glue formed base part) (ContextStep.glueBase formed part)
    | gluePart _ _ other => exact (ContextStep.glue_disjoint formed child other).paths
  | gluePart formed base child ih =>
    cases next with
    | root move => exact (roots move (.gluePart formed base child)).symm
    | glueBase _ _ other => exact (ContextStep.glue_disjoint formed other child).symm.paths
    | gluePart _ _ other => exact (ih other).map (CutSource.glue formed base) (ContextStep.gluePart formed base)
  | unglue child ih =>
    cases next with
    | root move => exact (roots move (.unglue child)).symm
    | unglue other => exact (ih other).map CutSource.unglue ContextStep.unglue
  | composeCap family guards walls child ih =>
    cases next with
    | root move => exact (roots move (.composeCap family guards walls child)).symm
    | composeCap _ _ _ other =>
      exact (ih other).map (fun cap => CutSource.compose family cap guards walls) (ContextStep.composeCap family guards walls)
    | composeWall _ _ _ index other others =>
      exact (ContextStep.compose_cap_wall_steps_disjoint guards walls family _ index child other others).paths
  | composeWall family cap guards index child others ih =>
    rename_i currentContext currentCount arity currentScope declarations before after
    cases next with
    | root move => exact (roots move (.composeWall family cap guards index child others)).symm
    | composeCap _ _ _ other =>
      exact (ContextStep.compose_cap_wall_steps_disjoint guards before family after index other child others).symm.paths
    | composeWall _ _ _ nextIndex other nextOthers =>
      rename_i nextWalls
      by_cases same : index = nextIndex
      · subst nextIndex
        exact ContextStep.compose_same_wall guards family cap before after nextWalls index others nextOthers (ih other)
      · exact (ContextStep.compose_wall_steps_disjoint guards before family cap after nextWalls index nextIndex same
          child others other nextOthers).paths

/-- Checking root overlaps in every actual scope is necessary and
sufficient for checking all local peaks. -/
theorem rootContextPeaks_iff_localPeaks (rule : RootRelation) :
    RootContextPeaks rule ↔
      ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
        {source left right : CutSource scope decls}, ContextStep rule source left → ContextStep rule source right →
          ReductionJoin (ContextStep rule) left right := by
  constructor
  · intro roots localContext localCount localScope localDecls source left right first next
    exact first.localPeak_of_rootPeaks roots next
  · intro joins localContext localCount localScope localDecls source left right principal next
    exact joins (.root principal) next

/-- Any well-founded rank for the declared relation now reduces global
confluence to the actual root overlaps. Both natural and lexicographic
ranks can be used here. -/
theorem ContextSteps.confluent_of_rootPeaks (roots : RootContextPeaks rule)
    (terminates : WellFounded (fun next first : CutSource scope decls => ContextStep rule first next))
    {source left right : CutSource scope decls} (first : ContextSteps rule source left) (next : ContextSteps rule source right) :
    ReductionJoin (ContextStep rule) left right :=
  ReductionPath.newman terminates (fun first next => first.localPeak_of_rootPeaks roots next) first next


theorem ContextSteps.terminal_unique_of_rootPeaks (roots : RootContextPeaks rule)
    (terminates : WellFounded (fun next first : CutSource scope decls => ContextStep rule first next))
    {source left right : CutSource scope decls} (first : ContextSteps rule source left) (next : ContextSteps rule source right)
    (leftTerminal : ∀ term, ¬ ContextStep rule left term) (rightTerminal : ∀ term, ¬ ContextStep rule right term) :
    left = right := by
  obtain ⟨common, fromLeft, fromRight⟩ := ContextSteps.confluent_of_rootPeaks roots terminates first next
  exact (ReductionPath.eq_of_normal leftTerminal fromLeft).trans (ReductionPath.eq_of_normal rightTerminal fromRight).symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
