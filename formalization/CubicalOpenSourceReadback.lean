import CubicalOpenSystemUnrestrictedMixed

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)

variable {Γ : List Family} {family : Family} {d e : Nat}

abbrev PartialEnvironment (Γ : List Family) (d : Nat) : Type 1 :=
  {family : Family} → Variable Γ family → Option (Expr family d)

def PartialEnvironment.empty : PartialEnvironment Γ d := fun _ => none

def PartialEnvironment.extend (env : PartialEnvironment Γ d) (value : Expr family d) :
    PartialEnvironment (family :: Γ) d :=
  fun {_} name => match name with
  | .here => some value
  | .there old => env old

def PartialEnvironment.reindex (env : PartialEnvironment Γ d) (sub : CubeSub d e) :
    PartialEnvironment Γ e :=
  fun {_} name => (env name).map (fun argument => argument.reindex sub)

def PartialEnvironment.complete (known : PartialEnvironment Γ d) (fallback : Environment Γ d) :
    Environment Γ d :=
  fun {_} name => (known name).getD (fallback name)

mutual

/-- Select a closed computation using just the available ordinary
entries. A cut extends the entries by its independently selected argument. -/
def OpenExpr.selectClosed : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → PartialEnvironment Γ d → Option (Expr family d)
  | _, _, _, .closed term, _ => some term
  | _, _, _, .var name, env => env name
  | _, _, _, .unary rule child, env => (child.selectClosed env).map (Expr.unary rule)
  | _, _, _, .binary rule left right, env =>
    (left.selectClosed env).bind (fun first => (right.selectClosed env).map (Expr.binary rule first))
  | _, _, _, .compose base cap sides, env =>
    (cap.selectClosed env).bind (fun first => (sides.selectClosed env).map (Expr.compose base first))
  | _, _, _, .system base points, env => (points.selectClosed env).map (Expr.system base)
  | _, family, _, @OpenExpr.cut _ binder _ _ argument body, env =>
    (argument.selectClosed env).bind fun first =>
      (body.selectClosed (env.extend first)).map (Expr.binary (checkedBody binder family) first)

def OpenLines.selectClosed : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → PartialEnvironment Γ d → Option (Lines family d)
  | _, _, _, .nil, _ => some .nil
  | _, _, _, .cons face body rest, env =>
    (body.selectClosed (env.reindex CubeSub.weaken)).bind fun first =>
      (rest.selectClosed env).map (Lines.cons face first)

def OpenPoints.selectClosed : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → PartialEnvironment Γ d → Option (Points family d)
  | _, _, _, .nil, _ => some .nil
  | _, _, _, .cons face body rest, env =>
    (body.selectClosed env).bind fun first => (rest.selectClosed env).map (Points.cons face first)

end

private def Matches (read : Option A) (expected : A) : Prop :=
  ∀ actual, read = some actual → actual = expected

private theorem matches_some (value : A) : Matches (some value) value :=
  fun _ found => (Option.some.inj found).symm

private theorem matches_map (f : A → B) {read : Option A} {value : A}
    (agrees : Matches read value) : Matches (read.map f) (f value) := by
  intro actual found
  obtain ⟨prior, readPrior, same⟩ := Option.map_eq_some_iff.mp found
  exact same.symm.trans (congrArg f (agrees _ readPrior))

private theorem matches_bind {first : Option A} {next : A → Option B} {input : A} {expected : B}
    (read : Matches first input) (body : Matches (next input) expected) :
    Matches (first.bind next) expected := by
  intro actual found
  obtain ⟨prior, readPrior, chosen⟩ := Option.bind_eq_some_iff.mp found
  rw [read _ readPrior] at chosen
  exact body _ chosen

private def PartialEnvironment.Agrees (available : PartialEnvironment Γ d) (env : Environment Γ d) : Prop :=
  ∀ {family} (name : Variable Γ family), Matches (available name) (env name)

private theorem PartialEnvironment.Agrees.extend {available : PartialEnvironment Γ d} {env : Environment Γ d}
    (agrees : PartialEnvironment.Agrees available env) (value : Expr family d) :
    PartialEnvironment.Agrees (available.extend value) (env.extend value) := by
  intro family name
  cases name with
  | here => exact matches_some _
  | there old => exact agrees old

mutual

private theorem OpenExpr.selectClosed_matches : {Γ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → {available : PartialEnvironment Γ d} → {env : Environment Γ d} →
    PartialEnvironment.Agrees available env → Matches (term.selectClosed available) (term.instantiate env)
  | _, _, _, .closed _, _, _, _ => matches_some _
  | _, _, _, .var name, _, _, agrees => agrees name
  | _, _, _, .unary rule child, _, _, agrees => matches_map (Expr.unary rule) (child.selectClosed_matches agrees)
  | _, _, _, .binary rule left right, _, _, agrees => matches_bind (left.selectClosed_matches agrees)
    (matches_map (Expr.binary rule _) (right.selectClosed_matches agrees))
  | _, _, _, .compose base cap sides, _, _, agrees => matches_bind (cap.selectClosed_matches agrees)
    (matches_map (Expr.compose base _) (sides.selectClosed_matches agrees))
  | _, _, _, .system base points, _, _, agrees => matches_map (Expr.system base) (points.selectClosed_matches agrees)
  | _, family, _, @OpenExpr.cut _ binder _ _ argument body, _, env, agrees =>
    matches_bind (argument.selectClosed_matches agrees)
      (matches_map (Expr.binary (checkedBody binder family) _)
        (body.selectClosed_matches (PartialEnvironment.Agrees.extend agrees (argument.instantiate env))))

private theorem OpenLines.selectClosed_matches : {Γ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → {available : PartialEnvironment Γ d} → {env : Environment Γ d} →
    PartialEnvironment.Agrees available env → Matches (lines.selectClosed available) (lines.instantiate env)
  | _, _, _, .nil, _, _, _ => matches_some _
  | _, _, _, .cons face body rest, available, env, agrees => by
    have lifted : PartialEnvironment.Agrees (available.reindex CubeSub.weaken)
        (env.reindex CubeSub.weaken) := by
      intro family name
      exact matches_map (fun arg => arg.reindex CubeSub.weaken) (agrees name)
    exact matches_bind (body.selectClosed_matches lifted)
      (matches_map (Lines.cons face _) (rest.selectClosed_matches agrees))

private theorem OpenPoints.selectClosed_matches : {Γ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → {available : PartialEnvironment Γ d} → {env : Environment Γ d} →
    PartialEnvironment.Agrees available env → Matches (points.selectClosed available) (points.instantiate env)
  | _, _, _, .nil, _, _, _ => matches_some _
  | _, _, _, .cons face body rest, _, _, agrees => matches_bind (body.selectClosed_matches agrees)
    (matches_map (Points.cons face _) (rest.selectClosed_matches agrees))

end

theorem OpenExpr.selectClosed_exact {term : OpenExpr Γ family d} {value : Expr family d}
    (found : term.selectClosed PartialEnvironment.empty = some value) (env : Environment Γ d) :
    term.instantiate env = value := by
  have agrees : PartialEnvironment.Agrees (PartialEnvironment.empty (Γ := Γ) (d := d)) env := by
    intro family name actual impossible
    cases impossible
  exact (term.selectClosed_matches agrees _ found).symm

theorem OpenExpr.selectClosed_complete {term : OpenExpr Γ family d} {value : Expr family d}
    {known : PartialEnvironment Γ d} (found : term.selectClosed known = some value)
    (fallback : Environment Γ d) : term.instantiate (known.complete fallback) = value := by
  have agrees : PartialEnvironment.Agrees known (known.complete fallback) := by
    intro family name actual present
    change known name = some actual at present
    change actual = (known name).getD (fallback name)
    rw [present]
    rfl
  exact (term.selectClosed_matches agrees _ found).symm

def OpenExpr.readUnder (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d) : Option (family.Code d) :=
  (term.selectClosed known).bind (fun result => result.inferAt CubeSub.identity)

/-- Evaluate a computation whose dependencies are available, uniformly
over assignments to the remaining variables and all signed probes. -/
theorem OpenExpr.readUnder_sound (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    {code : family.Code d} (checked : term.readUnder known = some code)
    (fallback : Environment Γ d) (probe : CubeSub d e) :
    (term.inferAt (known.complete fallback) probe).map family.codes.denote =
      some (family.codes.denote (family.codes.rename code probe)) := by
  obtain ⟨expression, found, inferred⟩ := Option.bind_eq_some_iff.mp checked
  unfold OpenExpr.inferAt
  rw [OpenExpr.selectClosed_complete found fallback]
  obtain ⟨result, ready, same⟩ := expression.inferAt_stable CubeSub.identity probe inferred
  rw [cube_left_identity] at ready
  rw [ready, Option.map_some, same, family.codes.rename_denote]

def OpenExpr.closedRead (term : OpenExpr Γ family d) : Option (family.Code d) :=
  term.readUnder PartialEnvironment.empty

theorem OpenExpr.closedRead_sound (term : OpenExpr Γ family d) {code : family.Code d}
    (checked : term.closedRead = some code) : term.Same (.closed (.ordinary (.given code))) :=
  OpenExpr.Same.of_observe (fun env {_} probe => term.readUnder_sound PartialEnvironment.empty checked env probe)

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
