import CubicalPathExpressionCompiler
import CubicalGuardedHigherRecursion

namespace NatCubical.Glue.Sections.CertifiedPathReadback

open BoundSides (CubeSub Dimension)
open HigherRecursion (Ty Term ExtensionalConversion)
open HigherRecursion.Guarded (Program)
open RecipeJudgement (Same)

structure TypedPath (Γ : List Ty) (d : Nat) (A : Ty) where
  body : Program Γ (d+1) A
  endpoint : Bool → Program Γ d A

namespace TypedPath

def raw (path : TypedPath Γ d A) : RawPath d :=
  ⟨path.body.toRecipe, fun side => (path.endpoint side).toRecipe⟩

def compile (path : TypedPath Γ d A) : Option (CheckedPath d) :=
  checkPath path.raw

/-- The written endpoints are checked using the full typed extensional
conversion on every signed restriction of each endpoint. -/
theorem compile_accepted (path : TypedPath Γ d A) :
    path.compile.isSome = true ↔
      ∀ side {e} (sub : CubeSub d e),
        ExtensionalConversion ((path.body.reindex (CubeSub.close side)).read sub) ((path.endpoint side).read sub) := by
  rw [compile, checkPath_accepted]
  unfold RawPath.boundary
  apply forall_congr'
  intro side
  change Same (path.body.toRecipe.reindex (CubeSub.close side)) (path.endpoint side).toRecipe ↔ _
  rw [← Program.toRecipe_reindex, ← same_iff]
where
  same_iff (first next : Program Γ d A) : Same first.toRecipe next.toRecipe ↔
      ∀ {e} (sub : CubeSub d e), ExtensionalConversion (first.read sub) (next.read sub) := by
    constructor
    · intro rawEq e sub
      have checked : Program.check .top first next = true :=
        (NormalCodeComparison.Recipe.checkEquality_iff .top first.toRecipe next.toRecipe).mpr
          (fun other _ => rawEq other)
      exact (Program.check_iff .top first next).mp checked sub rfl
    · intro ext e sub
      have checked : Program.check .top first next = true :=
        (Program.check_iff .top first next).mpr (fun other _ => ext other)
      exact (NormalCodeComparison.Recipe.checkEquality_iff .top first.toRecipe next.toRecipe).mp checked sub rfl

def reindex (path : TypedPath Γ d A) (sub : CubeSub d e) : TypedPath Γ e A :=
  ⟨path.body.reindex sub.lift, fun side => (path.endpoint side).reindex sub⟩

theorem raw_reindex (path : TypedPath Γ d A) (sub : CubeSub d e) :
    (path.reindex sub).raw = path.raw.reindex sub := by
  unfold reindex raw RawPath.reindex
  simp only [Program.toRecipe_reindex]

theorem compile_reindex (path : TypedPath Γ d A) {checked : CheckedPath d} (accepted : path.compile = some checked)
    (sub : CubeSub d e) : (path.reindex sub).compile = some (checked.reindex sub) := by
  have input := checkPath_result path.raw accepted
  unfold compile
  rw [raw_reindex, ← input]
  unfold checkPath
  simp only [(checked.val.reindex sub).check_iff.mpr (RawPath.boundary_reindex checked.property sub), dite_true]
  rfl

/-- After checking a path, its endpoint-priority application is the
normal code of the typed guarded program specialized at the position. -/
theorem apply_typed (path : TypedPath Γ d A) {checked : CheckedPath d} (accepted : path.compile = some checked)
    (position : Dimension d) :
    Same (checked.apply position) (path.body.reindex (FibreAxes.specialize position)).toRecipe := by
  rw [Program.toRecipe_reindex]
  intro e sub
  calc
    _ = (checked.val.beta position).read sub := checked.apply_beta position sub
    _ = _ := by rw [checkPath_result path.raw accepted]; rfl

end TypedPath

namespace Example

open HigherRecursion (Var)

private abbrev Arrow : Ty := .arrow .nat .nat
private def openFn (d : Nat) : Term [Arrow] d Arrow := .var .here
private def opened (d : Nat) : Term [Arrow] d Arrow := .lam (.app (openFn d).weaken (.var .here))
private def later (d : Nat) : Term [Arrow] d Arrow := .lam (.succ (.var .here))

private def typedLine (wrong : Bool) : TypedPath [Arrow] 0 Arrow where
  body := .choose (GuardedReadback.endpointGuard (.literal 0 true) false) (.pure (opened 1)) (.pure (later 1))
  endpoint side := .pure (if side || wrong then later 0 else openFn 0)

#guard (typedLine false).compile.isSome
#guard !(typedLine true).compile.isSome

end Example
end NatCubical.Glue.Sections.CertifiedPathReadback
