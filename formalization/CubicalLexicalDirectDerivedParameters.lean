import CubicalLexicalDirectReductionContexts
import CubicalContextualMixedPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath ReductionJoin)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}

/-- A successful root lookup carries the actual written successor.
Failure certifies that the supplied principal relation has no successor. -/
structure RootSelector (rule : RootRelation) where
  next : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
    (written : CutSource scope decls), Option {target : CutSource scope decls // rule.moves written target}
  exhausted : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
    (written : CutSource scope decls), next written = none → ∀ target, ¬ rule.moves written target

abbrev ContextReduct (rule : RootRelation) (written : CutSource scope decls) :=
  {target : CutSource scope decls // ContextStep rule written target}

private theorem orElse_none_iff {α : Type u} (test : Option α) (fallback : Unit → Option α) :
    test.orElse fallback = none ↔ test = none ∧ fallback () = none := by
  cases test <;> simp [Option.orElse]

/-- Search the exact row types in their written order. The selected
row remains indexed by the guard of that row. -/
private def selectRow : {arity : Nat} → {Row : Fin arity → Type u} →
    ((i : Fin arity) → Option (Row i)) → Option (Sigma Row)
  | 0, _, _ => none
  | n + 1, _, read =>
    ((read 0).map (fun row => ⟨0, row⟩)).orElse fun _ =>
      (selectRow (fun i : Fin n => read i.succ)).map (fun row => ⟨row.1.succ, row.2⟩)

private theorem selectRow_none_iff {arity : Nat} {Row : Fin arity → Type u} (read : ∀ i, Option (Row i)) :
    selectRow read = none ↔ ∀ i, read i = none := by
  induction arity with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | succ n ih =>
    rw [selectRow, orElse_none_iff, Option.map_eq_none_iff, Option.map_eq_none_iff, ih]
    exact ⟨fun ⟨head, tail⟩ i => Fin.cases head tail i, fun checks => ⟨checks 0, fun i => checks i.succ⟩⟩

namespace RootSelector

/-- Search first at the root and then through the ordered recursive
term positions. Each recursive call uses the actual binder, face or
wall context of its operand. -/
def locate {rule : RootRelation} (selector : RootSelector rule) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} → {decls : VariableDeclarations scope} →
      (written : CutSource scope decls) → Option (ContextReduct rule written)
  | _, _, _, _, written =>
    ((selector.next written).map (fun found => ⟨found.val, .root found.property⟩)).orElse fun _ =>
      match written with
      | .ascribe _ _ | .ascribeCode _ _ | .name _ | .variable _ => none
      | .ascribeBuilt type term =>
        (locate selector term).map (fun found => ⟨_, .ascribeBuilt type found.property⟩)
      | .ascribeBuiltCode code term =>
        (locate selector term).map (fun found => ⟨_, .ascribeBuiltCode code found.property⟩)
      | .cut ctx term => (locate selector term).map (fun found => ⟨_, .cut ctx found.property⟩)
      | .lambda head term => (locate selector term).map (fun found => ⟨_, .lambda head found.property⟩)
      | .apply fn arg =>
        ((locate selector fn).map (fun found => ⟨_, .applyFn arg found.property⟩)).orElse fun _ =>
          (locate selector arg).map (fun found => ⟨_, .applyArg fn found.property⟩)
      | .pair head tail lhs rhs =>
        ((locate selector lhs).map (fun found => ⟨_, .pairLeft head tail rhs found.property⟩)).orElse fun _ =>
          (locate selector rhs).map (fun found => ⟨_, .pairRight head tail lhs found.property⟩)
      | .first term => (locate selector term).map (fun found => ⟨_, .first found.property⟩)
      | .second term => (locate selector term).map (fun found => ⟨_, .second found.property⟩)
      | .pathAbstract term => (locate selector term).map (fun found => ⟨_, .pathAbstract found.property⟩)
      | .pathAt family lower upper body =>
        ((locate selector lower).map (fun found => ⟨_, .pathLower family upper body found.property⟩)).orElse fun _ =>
          ((locate selector upper).map (fun found => ⟨_, .pathUpper family lower body found.property⟩)).orElse fun _ =>
            (locate selector body).map (fun found => ⟨_, .pathBody family lower upper found.property⟩)
      | .pathApply term position => (locate selector term).map (fun found => ⟨_, .pathApply position found.property⟩)
      | .glue formed base part =>
        ((locate selector base).map (fun found => ⟨_, .glueBase formed part found.property⟩)).orElse fun _ =>
          (locate selector part).map (fun found => ⟨_, .gluePart formed base found.property⟩)
      | .unglue term => (locate selector term).map (fun found => ⟨_, .unglue found.property⟩)
      | .compose family cap guards walls =>
        ((locate selector cap).map (fun found => ⟨_, .composeCap family guards walls found.property⟩)).orElse fun _ =>
          (selectRow (fun i => locate selector (walls i))).map fun selected =>
            ⟨.compose family cap guards (replaceWall guards walls selected.1 selected.2.val),
              ContextStep.composeAtWall family cap guards walls selected.1 selected.2.property⟩

private theorem impossible_failure {rule : RootRelation} (selector : RootSelector rule)
    {written target : CutSource scope decls} (move : ContextStep rule written target) : selector.locate written = none → False := by
  induction move
  all_goals intro missing
  all_goals rw [locate.eq_def] at missing
  all_goals simp only [orElse_none_iff, Option.map_eq_none_iff, selectRow_none_iff] at missing
  case root principal => exact selector.exhausted _ missing.1 _ principal
  case ascribeBuilt _ _ ih => exact ih missing.2
  case ascribeBuiltCode _ _ ih => exact ih missing.2
  case cut _ _ ih => exact ih missing.2
  case lambda _ _ ih => exact ih missing.2
  case applyFn _ _ ih => exact ih missing.2.1
  case applyArg _ _ ih => exact ih missing.2.2
  case pairLeft _ _ _ _ ih => exact ih missing.2.1
  case pairRight _ _ _ _ ih => exact ih missing.2.2
  case first _ ih => exact ih missing.2
  case second _ ih => exact ih missing.2
  case pathAbstract _ ih => exact ih missing.2
  case pathLower _ _ _ _ ih => exact ih missing.2.1
  case pathUpper _ _ _ _ ih => exact ih missing.2.2.1
  case pathBody _ _ _ _ ih => exact ih missing.2.2.2
  case pathApply _ _ ih => exact ih missing.2
  case glueBase _ _ _ ih => exact ih missing.2.1
  case gluePart _ _ _ ih => exact ih missing.2.2
  case unglue _ ih => exact ih missing.2
  case composeCap _ _ _ _ ih => exact ih missing.2.1
  case composeWall _ _ _ index _ _ ih => exact ih (missing.2.2 index)

theorem locate_none_iff {rule : RootRelation} (selector : RootSelector rule) (written : CutSource scope decls) :
    selector.locate written = none ↔ ∀ target, ¬ ContextStep rule written target := by
  constructor
  · intro missing target move
    exact selector.impossible_failure move missing
  · intro terminal
    cases selected : selector.locate written with
    | none => rfl
    | some found => exact (terminal found.val found.property).elim

end RootSelector

structure FinishedReduction (rule : RootRelation) (written : CutSource scope decls) where
  normal : CutSource scope decls
  path : ContextSteps rule written normal
  terminal : ∀ target, ¬ ContextStep rule normal target

/-- Iterate the executable contextual selector. Its termination uses
only the certified shrinking measure for the supplied principal moves. -/
def normalizeWith {rule : RootRelation} (selector : RootSelector rule) (decreases : RootDecreasing rule)
    (written : CutSource scope decls) : FinishedReduction rule written :=
  match chosen : selector.locate written with
  | none => ⟨written, .refl _, (selector.locate_none_iff written).mp chosen⟩
  | some found =>
    let rest := normalizeWith selector decreases found.val
    ⟨rest.normal, .more found.property rest.path, rest.terminal⟩
termination_by written.reductionWeight
decreasing_by exact found.property.decreases decreases


theorem normalizeWith_fixed {rule : RootRelation} (selector : RootSelector rule) (decreases : RootDecreasing rule)
    {written : CutSource scope decls} (terminal : ∀ target, ¬ ContextStep rule written target) :
    (normalizeWith selector decreases written).normal = written :=
  (ReductionPath.eq_of_normal terminal (normalizeWith selector decreases written).path).symm

theorem normalizeWith_idempotent {rule : RootRelation} (selector : RootSelector rule) (decreases : RootDecreasing rule)
    (written : CutSource scope decls) :
    (normalizeWith selector decreases (normalizeWith selector decreases written).normal).normal =
      (normalizeWith selector decreases written).normal :=
  normalizeWith_fixed selector decreases (normalizeWith selector decreases written).terminal

/-- The finite schedule from a sound root selector transports the
actual accepting derivation to the terminal source term. -/
theorem normalizeWith_accepts {rule : RootRelation} {host : Host} (selector : RootSelector rule)
    (decreases : RootDecreasing rule) (sound : RootSound rule host) {written : CutSource scope decls}
    {input : SurfaceReading scope} (accepted : Derives host written input) :
    ∃ output, Derives host (normalizeWith selector decreases written).normal output ∧
      input.inferredMember = output.inferredMember :=
  ((normalizeWith selector decreases written).path.toEquality sound).transport accepted

/-- Compiling before or after this executable schedule gives the same
complete readback, including the absence of an accepted result. -/
theorem normalizeWith_compiler {rule : RootRelation} {host : Host} (selector : RootSelector rule)
    (decreases : RootDecreasing rule) (sound : RootSound rule host) (written : CutSource scope decls)
    (receiver : Conversions) :
    (compile host written).bind (ParameterSurface.infer receiver) =
      (compile host (normalizeWith selector decreases written).normal).bind (ParameterSurface.infer receiver) := by
  rw [observe_compiled, observe_compiled]
  exact ((normalizeWith selector decreases written).path.toEquality sound).observe_eq

/-- If all local forks join, any two exact selectors yield the same
literal terminal term. The proof uses the supplied shrinking bound
and the actual finite paths returned by the two executions. -/
theorem normalizeWith_independent {rule : RootRelation} (first next : RootSelector rule)
    (decreases : RootDecreasing rule) (written : CutSource scope decls)
    (peaks : ∀ {source left right : CutSource scope decls}, ContextStep rule source left →
      ContextStep rule source right → ReductionJoin (ContextStep rule) left right) :
    (normalizeWith first decreases written).normal = (normalizeWith next decreases written).normal := by
  let left := normalizeWith first decreases written
  let right := normalizeWith next decreases written
  obtain ⟨_, fromLeft, fromRight⟩ := ReductionPath.newman (ContextStep.stronglyNormalizing decreases) peaks left.path right.path
  exact (ReductionPath.eq_of_normal left.terminal fromLeft).trans
    (ReductionPath.eq_of_normal right.terminal fromRight).symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
