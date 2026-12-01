import CubicalLexicalDirectContextualEquality
import CubicalParallelBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open NatCubical.SimpleFunctions (ReductionPath)
open ScheduledRussellProducts (Small)

/-- A principal step may inspect the actual telescope and its
declarations. Its source and target have the same indices. -/
structure RootRelation where
  moves : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → CutSource scope decls → Prop

/-- One directed step in a single term position. A Kan wall is a
whole term in its actual face and interval context. -/
inductive ContextStep (rule : RootRelation) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | root {first next : CutSource scope decls} :
      rule.moves first next → ContextStep rule first next
  | ascribeBuilt {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (type : Expr .formation count scope.dimensionCount)
      {first next : CutSource scope decls} :
      ContextStep rule first next → ContextStep rule (.ascribeBuilt type first) (.ascribeBuilt type next)
  | ascribeBuiltCode {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (code : Expr .code count scope.dimensionCount)
      {first next : CutSource scope decls} :
      ContextStep rule first next → ContextStep rule (.ascribeBuiltCode code first) (.ascribeBuiltCode code next)
  | cut (ctx : SubstitutionContext) {first next : CutSource ctx.source ctx.sourceDecls} :
      ContextStep rule first next → ContextStep rule (.cut ctx first) (.cut ctx next)
  | lambda {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} (head : Derivation context domain)
      {first next : CutSource (.term scope domain) (decls.termExtension head)} :
      ContextStep rule first next → ContextStep rule (decls := decls) (.lambda head first) (.lambda head next)
  | applyFn (arg : CutSource scope decls) {first next : CutSource scope decls} :
      ContextStep rule first next → ContextStep rule (.apply first arg) (.apply next arg)
  | applyArg (fn : CutSource scope decls) {first next : CutSource scope decls} :
      ContextStep rule first next → ContextStep rule (.apply fn first) (.apply fn next)
  | pairLeft {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation _ family) (right : CutSource scope decls)
      {first next : CutSource scope decls} :
      ContextStep rule first next → ContextStep rule (.pair head tail first right) (.pair head tail next right)
  | pairRight {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation _ family) (left : CutSource scope decls)
      {first next : CutSource scope decls} :
      ContextStep rule first next → ContextStep rule (.pair head tail left first) (.pair head tail left next)
  | first {term next : CutSource scope decls} :
      ContextStep rule term next → ContextStep rule (.first term) (.first next)
  | second {term next : CutSource scope decls} :
      ContextStep rule term next → ContextStep rule (.second term) (.second next)
  | pathAbstract {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {first next : CutSource scope.dimension decls.dimensionExtension} :
      ContextStep rule first next → ContextStep rule (decls := decls) (.pathAbstract first) (.pathAbstract next)
  | pathLower {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (family : Expr .formation count (scope.dimensionCount + 1))
      (upper : CutSource scope decls) (body : CutSource scope.dimension decls.dimensionExtension)
      {first next : CutSource scope decls} :
      ContextStep rule first next → ContextStep rule (.pathAt family first upper body) (.pathAt family next upper body)
  | pathUpper {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (family : Expr .formation count (scope.dimensionCount + 1))
      (lower : CutSource scope decls) (body : CutSource scope.dimension decls.dimensionExtension)
      {first next : CutSource scope decls} :
      ContextStep rule first next → ContextStep rule (.pathAt family lower first body) (.pathAt family lower next body)
  | pathBody {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (family : Expr .formation count (scope.dimensionCount + 1))
      (lower upper : CutSource scope decls) {first next : CutSource scope.dimension decls.dimensionExtension} :
      ContextStep rule first next → ContextStep rule (.pathAt family lower upper first) (.pathAt family lower upper next)
  | pathApply {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (position : Dimension scope.dimensionCount)
      {first next : CutSource scope decls} :
      ContextStep rule first next → ContextStep rule (.pathApply first position) (.pathApply next position)
  | glueBase {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (formed : DependentGlue.Formation context)
      (part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face))
      {first next : CutSource scope decls} :
      ContextStep rule first next → ContextStep rule (.glue formed first part) (.glue formed next part)
  | gluePart {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (formed : DependentGlue.Formation context) (base : CutSource scope decls)
      {first next : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)} :
      ContextStep rule first next → ContextStep rule (.glue formed base first) (.glue formed base next)
  | unglue {first next : CutSource scope decls} :
      ContextStep rule first next → ContextStep rule (.unglue first) (.unglue next)
  | composeCap {context : Presheaf.{0}} {count arity : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (family : Expr .formation count (scope.dimensionCount + 1))
      (guards : Fin arity → WrittenFace scope) (walls : ∀ i, WallSource (decls := decls) guards i)
      {first next : CutSource scope decls} :
      ContextStep rule first next → ContextStep rule (.compose family first guards walls) (.compose family next guards walls)
  | composeWall {context : Presheaf.{0}} {count arity : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (family : Expr .formation count (scope.dimensionCount + 1))
      (cap : CutSource scope decls) (guards : Fin arity → WrittenFace scope)
      {before after : ∀ i, WallSource (decls := decls) guards i} (index : Fin arity)
      (step : ContextStep rule (before index) (after index)) (others : ∀ i, i ≠ index → before i = after i) :
      ContextStep rule (.compose family cap guards before) (.compose family cap guards after)

def RootSound (rule : RootRelation) (host : Host) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls},
    rule.moves first next → ContextualEquality host first next

/-- Equality of the complete checked readings is preserved by every
term context. At a Kan wall the other rows are reflexive. -/
theorem ContextStep.toEquality {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    {rule : RootRelation} {host : Host} (step : ContextStep rule first next) (sound : RootSound rule host) :
    ContextualEquality host first next := by
  induction step with
  | root move => exact sound move
  | ascribeBuilt type _ ih => exact .ascribeBuilt type ih
  | ascribeBuiltCode code _ ih => exact .ascribeBuiltCode code ih
  | cut ctx _ ih => exact .cut ctx ih
  | lambda head _ ih => exact .lambda head ih
  | applyFn arg _ ih => exact .apply ih (.refl arg)
  | applyArg fn _ ih => exact .apply (.refl fn) ih
  | pairLeft head tail right _ ih => exact .pair head tail ih (.refl right)
  | pairRight head tail left _ ih => exact .pair head tail (.refl left) ih
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | pathLower family upper body _ ih => exact .pathAt family ih (.refl upper) (.refl body)
  | pathUpper family lower body _ ih => exact .pathAt family (.refl lower) ih (.refl body)
  | pathBody family lower upper _ ih => exact .pathAt family (.refl lower) (.refl upper) ih
  | pathApply position _ ih => exact .pathApply position ih
  | glueBase formed part _ ih => exact .glue formed ih (.refl part)
  | gluePart formed base _ ih => exact .glue formed (.refl base) ih
  | unglue _ ih => exact .unglue ih
  | composeCap family guards walls _ ih => exact .compose family guards ih fun i => .refl (walls i)
  | composeWall family cap guards index _ others ih =>
    refine .compose family guards (.refl cap) ?_
    intro i
    by_cases picked : i = index
    · subst i
      exact ih
    · rw [← others i picked]
      exact .refl _

/-- Replace one actual row, preserving the scopes and terms of all
other rows in the ordered Kan table. -/
theorem ContextStep.composeAtWall {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {arity : Nat} {rule : RootRelation}
    (family : Expr .formation count (scope.dimensionCount + 1)) (cap : CutSource scope decls)
    (guards : Fin arity → WrittenFace scope) (walls : ∀ i, WallSource (decls := decls) guards i)
    (index : Fin arity) {next : WallSource (decls := decls) guards index}
    (step : ContextStep rule (walls index) next) :
    ContextStep rule (.compose family cap guards walls)
      (.compose family cap guards (replaceWall guards walls index next)) := by
  refine .composeWall family cap guards index ?_ ?_
  · simpa [replaceWall] using step
  · intro i different
    simp only [replaceWall, dite_eq_right different]

/-- Sum the weights of the whole walls in their written order. -/
def wallWeight : {arity : Nat} → (Fin arity → Nat) → Nat
  | 0, _ => 0
  | _ + 1, weights => weights 0 + wallWeight (fun i => weights i.succ)

theorem wallWeight_ge {arity : Nat} (weights : Fin arity → Nat) (index : Fin arity) :
    weights index ≤ wallWeight weights := by
  induction arity with
  | zero => exact index.elim0
  | succ arity ih =>
    cases index using Fin.cases with
    | zero => exact Nat.le_add_right _ _
    | succ i =>
      exact Nat.le_trans (ih (fun j => weights j.succ) i) (Nat.le_add_left _ _)

theorem wallWeight_lt_at {arity : Nat} {before after : Fin arity → Nat} (index : Fin arity)
    (smaller : after index < before index) (others : ∀ i, i ≠ index → before i = after i) :
    wallWeight after < wallWeight before := by
  induction arity with
  | zero => exact index.elim0
  | succ arity ih =>
    cases index using Fin.cases with
    | zero =>
      have tail : (fun i : Fin arity => before i.succ) = fun i => after i.succ :=
        funext fun i => others i.succ (Fin.succ_ne_zero i)
      simp only [wallWeight, tail, Nat.add_lt_add_iff_right]
      exact smaller
    | succ index =>
      have head := others 0 (Ne.symm (Fin.succ_ne_zero index))
      have tail := ih (before := fun i => before i.succ) (after := fun i => after i.succ) index smaller
        (fun i different => others i.succ (fun same => different (Fin.succ_inj.mp same)))
      simp only [wallWeight, head, Nat.add_lt_add_iff_left]
      exact tail

/-- Count the reducible syntax in the actual `CutSource` grammar.
Every constructor costs one, except composition, which also accounts
for the three wrappers in the full-face boundary reduct. The ordered
whole walls and cap contribute their full recursive weights. -/
def reductionWeight : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Nat
  | _, _, _, _, .ascribe _ _ | _, _, _, _, .ascribeCode _ _
  | _, _, _, _, .name _ | _, _, _, _, .variable _ => 1
  | _, _, _, _, .ascribeBuilt _ term | _, _, _, _, .ascribeBuiltCode _ term
  | _, _, _, _, .first term | _, _, _, _, .second term
  | _, _, _, _, .pathApply term _ | _, _, _, _, .unglue term => term.reductionWeight + 1
  | _, _, _, _, .cut _ term => term.reductionWeight + 1
  | _, _, _, _, .lambda _ body => body.reductionWeight + 1
  | _, _, _, _, .apply left right | _, _, _, _, .pair _ _ left right =>
    left.reductionWeight + right.reductionWeight + 1
  | _, _, _, _, .pathAbstract body => body.reductionWeight + 1
  | _, _, _, _, .pathAt _ lower upper body =>
    lower.reductionWeight + upper.reductionWeight + body.reductionWeight + 1
  | _, _, _, _, .glue _ base part => base.reductionWeight + part.reductionWeight + 1
  | _, _, _, _, .compose _ cap _ walls => cap.reductionWeight + wallWeight (fun i => (walls i).reductionWeight) + 4

theorem reductionWeight_pos {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (term : CutSource scope decls) : 0 < term.reductionWeight := by
  cases term <;> simp only [reductionWeight] <;> omega

theorem wall_reductionWeight_add_three_lt {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {arity : Nat}
    (family : Expr .formation count (scope.dimensionCount + 1)) (cap : CutSource scope decls)
    (guards : Fin arity → WrittenFace scope) (walls : ∀ i, WallSource (decls := decls) guards i) (index : Fin arity) :
    (walls index).reductionWeight + 3 < (CutSource.compose family cap guards walls).reductionWeight := by
  have bound := wallWeight_ge (fun i => (walls i).reductionWeight) index
  simp only [reductionWeight]
  omega

theorem wall_reductionWeight_lt {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {arity : Nat}
    (family : Expr .formation count (scope.dimensionCount + 1)) (cap : CutSource scope decls)
    (guards : Fin arity → WrittenFace scope) (walls : ∀ i, WallSource (decls := decls) guards i) (index : Fin arity) :
    (walls index).reductionWeight < (CutSource.compose family cap guards walls).reductionWeight :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (wall_reductionWeight_add_three_lt family cap guards walls index)

def RootDecreasing (rule : RootRelation) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls},
    rule.moves first next → next.reductionWeight < first.reductionWeight

theorem ContextStep.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    {rule : RootRelation} (step : ContextStep rule first next) (roots : RootDecreasing rule) :
    next.reductionWeight < first.reductionWeight := by
  induction step with
  | root move => exact roots move
  | composeWall family cap guards index _ others ih =>
    have table := wallWeight_lt_at index ih (fun i different => congrArg reductionWeight (others i different))
    simp only [reductionWeight]
    omega
  | _ =>
    simp only [reductionWeight]
    omega

theorem ContextStep.stronglyNormalizing {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {rule : RootRelation} (roots : RootDecreasing rule) :
    WellFounded (fun next first : CutSource scope decls => ContextStep rule first next) :=
  Subrelation.wf (fun step => step.decreases roots) (measure (reductionWeight : CutSource scope decls → Nat)).wf

abbrev ContextSteps {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (rule : RootRelation) :
    CutSource scope decls → CutSource scope decls → Prop :=
  ReductionPath (ContextStep rule)

theorem ContextSteps.toEquality {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    {rule : RootRelation} {host : Host} (steps : ContextSteps rule first next) (sound : RootSound rule host) :
    ContextualEquality host first next := by
  induction steps with
  | refl term => exact .refl term
  | more step _ ih => exact .trans (step.toEquality sound) ih

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
