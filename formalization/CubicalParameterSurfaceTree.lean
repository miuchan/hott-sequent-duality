import CubicalParameterSurfaceInference

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ParameterRaw (RawScope Operator)
open NativeJudgement (RuleTree)

namespace SurfaceHead

def annotatedTree : {scope : RawScope} → (head : Operator scope) → (Fin head.arity → RuleTree) → RuleTree
  | _, .given _ _, _ | _, .variable _ _, _ => .node .leaf []
  | _, .lambda _, trees => .node .lambda [trees 0]
  | _, .apply _ _, trees => .node .apply [trees 0, trees 1]
  | _, .pair _ _, trees => .node .pair [trees 0, trees 1]
  | _, .first _ _, trees => .node .first [trees 0]
  | _, .second _ _, trees => .node .second [trees 0]
  | _, .substitute _ _, trees | _, .ascribe _, trees => trees 0
  | _, .pathAbstract _, trees => .node .path [trees 0]
  | _, .pathAbstractAt _ _, trees => .node .pathAt [trees 0, trees 1, trees 2]
  | _, .pathApply _, trees => .node .pathApply [trees 0]
  | _, .glue _ _, trees => .node .glue [trees 0, trees 1]
  | _, .unglue _, trees => .node .unglue [trees 0]
  | _, .ascribeRussell _ _, trees => .node .russell [trees 0, trees 1]
  | _, .compose _, trees => .node .kan (trees 0 :: List.ofFn (fun i => trees i.succ))

def ruleTree : {scope : RawScope} → (head : SurfaceHead scope) → (Fin head.arity → RuleTree) → RuleTree
  | _, .annotated head, children => annotatedTree head children
  | _, .apply _, children => .node .apply [children 0, children 1]
  | _, .first _, children => .node .first [children 0]
  | _, .second _, children => .node .second [children 0]
  | _, .pathApply _, children => .node .pathApply [children 0]
  | _, .unglue _, children => .node .unglue [children 0]

private theorem annotated_check_tree (registry : Conversions) {scope : RawScope} (head : Operator scope)
    {children : (i : Fin head.arity) → SurfaceReading (head.operandScope i).telescope}
    {result : SurfaceReading scope.telescope}
    (checked : checkAnnotated registry SurfaceReading.pathApply SurfaceReading.unglue head children = some result) :
    result.term.ruleTree = annotatedTree head (fun i => (children i).term.ruleTree) := by
  cases head with
  | given | «variable» | lambda | pathAbstract =>
    cases Option.some.inj checked
    rfl
  | apply head tail =>
    change SurfaceReading.annotatedApply registry head tail (children 0) (children 1) = some result at checked
    obtain ⟨fn, first, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨arg, second, exact⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj exact
    change RuleTree.node .apply [fn.term.ruleTree, arg.term.ruleTree] = _
    rw [SurfaceReading.coerce_tree _ _ _ first, SurfaceReading.coerce_tree _ _ _ second]
    rfl
  | pair head tail =>
    change SurfaceReading.pair registry head tail (children 0) (children 1) = some result at checked
    obtain ⟨left, first, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨right, second, exact⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj exact
    change RuleTree.node .pair [left.term.ruleTree, right.term.ruleTree] = _
    rw [SurfaceReading.coerce_tree _ _ _ first, SurfaceReading.coerce_tree _ _ _ second]
    rfl
  | first head tail =>
    change SurfaceReading.annotatedFirst registry head tail (children 0) = some result at checked
    obtain ⟨operand, read, exact⟩ := Option.bind_eq_some_iff.mp checked
    cases Option.some.inj exact
    change RuleTree.node .first [operand.term.ruleTree] = _
    rw [SurfaceReading.coerce_tree _ _ _ read]
    rfl
  | second head tail =>
    change SurfaceReading.annotatedSecond registry head tail (children 0) = some result at checked
    obtain ⟨operand, read, exact⟩ := Option.bind_eq_some_iff.mp checked
    cases Option.some.inj exact
    change RuleTree.node .second [operand.term.ruleTree] = _
    rw [SurfaceReading.coerce_tree _ _ _ read]
    rfl
  | substitute =>
    cases Option.some.inj checked
    exact SurfaceReading.pull_tree _ _ _
  | ascribe form =>
    obtain ⟨child, read, rfl⟩ := Option.map_eq_some_iff.mp checked
    exact SurfaceReading.coerce_tree _ _ _ read
  | pathAbstractAt scope written =>
    change SurfaceReading.declaredPath registry written (children 0) (children 1) (children 2) = some result at checked
    obtain ⟨lower, lowRead, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨upper, highRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨body, bodyRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    split at rest
    · cases Option.some.inj rest
      change RuleTree.node .pathAt [lower.term.ruleTree, upper.term.ruleTree, body.term.ruleTree] = _
      rw [SurfaceReading.coerce_tree _ _ _ lowRead, SurfaceReading.coerce_tree _ _ _ highRead,
        SurfaceReading.coerce_tree _ _ _ bodyRead]
      rfl
    · cases rest
  | pathApply position =>
    exact SurfaceReading.pathApply_tree (children 0) position checked
  | glue formed agreement =>
    change SurfaceReading.glue registry formed agreement (children 0) (children 1) = some result at checked
    obtain ⟨base, baseRead, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨part, partRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · cases Option.some.inj rest
      change RuleTree.node .glue [base.term.ruleTree, part.term.ruleTree] = _
      rw [SurfaceReading.coerce_tree _ _ _ baseRead, SurfaceReading.coerce_tree _ _ _ partRead]
      rfl
    · cases rest
  | unglue =>
    exact SurfaceReading.unglue_tree (children 0) checked
  | ascribeRussell formed meaning =>
    change SurfaceReading.ascribeRussell registry formed meaning (children 0) (children 1) = some result at checked
    obtain ⟨code, codeRead, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨value, valueRead, exact⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj exact
    change RuleTree.node .russell [code.term.ruleTree, value.term.ruleTree] = _
    rw [SurfaceReading.coerce_tree _ _ _ codeRead, SurfaceReading.coerce_tree _ _ _ valueRead]
    rfl
  | compose written =>
    change SurfaceReading.compose registry written (children 0) (fun i => children i.succ) = some result at checked
    obtain ⟨lower, lowerRead, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨sides, sidesRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · cases Option.some.inj rest
      change RuleTree.node .kan (lower.term.ruleTree :: List.ofFn (fun i => (sides i).term.ruleTree)) = _
      have exactSides : (fun i => (sides i).term.ruleTree) = fun i => (children i.succ).term.ruleTree := by
        funext i
        exact SurfaceReading.coerce_tree _ _ _ (allTable_get sidesRead i)
      rw [SurfaceReading.coerce_tree _ _ _ lowerRead, exactSides]
      rfl
    · cases rest

theorem check_tree (registry : Conversions) {scope : RawScope} (head : SurfaceHead scope)
    {children : head.Readings} {result : SurfaceReading scope.telescope}
    (checked : head.check registry children = some result) :
    result.term.ruleTree = head.ruleTree (fun i => (children i).term.ruleTree) := by
  cases head with
  | annotated head => exact annotated_check_tree registry head checked
  | apply => exact SurfaceReading.apply_tree registry checked
  | first => exact SurfaceReading.first_tree checked
  | second => exact SurfaceReading.second_tree checked
  | pathApply position => exact SurfaceReading.pathApply_tree (children 0) (WrittenPosition.ofScoped _ position) checked
  | unglue => exact SurfaceReading.unglue_tree (children 0) checked

end SurfaceHead

namespace SurfaceTerm

def ruleTree : {scope : RawScope} → SurfaceTerm scope → RuleTree
  | _, .node head children => head.ruleTree (fun index => (children index).ruleTree)

end SurfaceTerm

/-- Every synthesized result retains the whole written logical tree;
the extra comparison certificates are transparent at this level. -/
theorem SurfaceElaborates.ruleTree {scope : RawScope} {registry : Conversions}
    {raw : SurfaceTerm scope} {result : SurfaceReading scope.telescope}
    (read : SurfaceElaborates registry raw result) :
    result.term.ruleTree = raw.ruleTree := by
  induction read with
  | node head premises checked children =>
    exact (head.check_tree registry checked).trans (congrArg head.ruleTree (funext children))

theorem SurfaceTerm.elaborate_tree {scope : RawScope} {registry : Conversions}
    {raw : SurfaceTerm scope} {result : ParameterSurface scope.telescope}
    (accepted : raw.elaborate registry = some result) :
    result.CutFreeSyntax ∧ result.ruleTree = raw.ruleTree := by
  obtain ⟨reading, selected, rfl⟩ := Option.map_eq_some_iff.mp accepted
  exact ⟨True.intro, ((raw.synthesize_iff registry reading).mp selected).ruleTree⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
