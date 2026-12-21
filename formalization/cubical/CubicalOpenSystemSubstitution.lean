import CubicalOpenSystemCuts

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub profileDimension)
open GeneratedGuard (clampClause)

variable {Γ Δ : List Family} {family binder : Family}

abbrev Renaming (source target : List Family) : Type 1 :=
  {family : Family} → Variable source family → Variable target family

def Renaming.lift (rename : Renaming Γ Δ) (binder : Family) : Renaming (binder :: Γ) (binder :: Δ) :=
  fun {_} name => match name with
  | .here => .here
  | .there old => .there (rename old)

def Renaming.shift (context : List Family) (binder : Family) : Renaming context (binder :: context) :=
  fun {_} name => .there name

def Environment.pullNames (env : Environment Δ d) (rename : Renaming Γ Δ) : Environment Γ d :=
  fun {_} name => env (rename name)

private theorem Environment.pullNames_extend (env : Environment Δ d) (rename : Renaming Γ Δ)
    (head : Expr binder d) :
    (Environment.pullNames (Environment.extend env head) (rename.lift binder) : Environment (binder :: Γ) d) =
      (Environment.extend (Environment.pullNames env rename) head : Environment (binder :: Γ) d) := by
  funext family name
  cases name <;> rfl

private theorem Environment.pullNames_reindex (env : Environment Δ d) (rename : Renaming Γ Δ)
    (sub : CubeSub d e) :
    (Environment.pullNames (Environment.reindex env sub) rename : Environment Γ e) =
      (Environment.reindex (Environment.pullNames env rename) sub : Environment Γ e) := rfl

mutual

/-- Renaming changes only typed ordinary variables. A cut extends
both the source and target ordinary contexts by its named argument. -/
def OpenExpr.renameVars : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → Renaming Γ Δ → OpenExpr Δ family d
  | _, _, _, _, .closed term, _ => .closed term
  | _, _, _, _, .var name, rename => .var (rename name)
  | _, _, _, _, .unary rule child, rename => .unary rule (child.renameVars rename)
  | _, _, _, _, .binary rule left right, rename => .binary rule (left.renameVars rename) (right.renameVars rename)
  | _, _, _, _, .compose base cap sides, rename => .compose base (cap.renameVars rename) (sides.renameVars rename)
  | _, _, _, _, .system base branches, rename => .system base (branches.renameVars rename)
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, rename =>
    .cut (argument.renameVars rename) (body.renameVars (rename.lift binder))

def OpenLines.renameVars : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → Renaming Γ Δ → OpenLines Δ family d
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons guard body tail, rename => .cons guard (body.renameVars rename) (tail.renameVars rename)

def OpenPoints.renameVars : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → Renaming Γ Δ → OpenPoints Δ family d
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons guard body tail, rename => .cons guard (body.renameVars rename) (tail.renameVars rename)

end

mutual

theorem OpenExpr.instantiate_after_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (rename : Renaming Γ Δ) → (env : Environment Δ d) →
    (term.renameVars rename).instantiate env = term.instantiate (env.pullNames rename)
  | _, _, _, _, .closed _, _, _ => rfl
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .unary _ child, rename, env => by
    simp only [OpenExpr.renameVars, OpenExpr.instantiate, child.instantiate_after_rename rename env]
  | _, _, _, _, .binary _ left right, rename, env => by
    simp only [OpenExpr.renameVars, OpenExpr.instantiate, left.instantiate_after_rename rename env,
      right.instantiate_after_rename rename env]
  | _, _, _, _, .compose _ cap sides, rename, env => by
    simp only [OpenExpr.renameVars, OpenExpr.instantiate, cap.instantiate_after_rename rename env,
      sides.instantiate_after_rename rename env]
  | _, _, _, _, .system _ branches, rename, env => by
    simp only [OpenExpr.renameVars, OpenExpr.instantiate, branches.instantiate_after_rename rename env]
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, rename, env => by
    simp only [OpenExpr.renameVars, OpenExpr.instantiate, argument.instantiate_after_rename rename env]
    rw [body.instantiate_after_rename, Environment.pullNames_extend]

theorem OpenLines.instantiate_after_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → (rename : Renaming Γ Δ) → (env : Environment Δ d) →
    (sides.renameVars rename).instantiate env = sides.instantiate (env.pullNames rename)
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons _ body tail, rename, env => by
    simp only [OpenLines.renameVars, OpenLines.instantiate,
      body.instantiate_after_rename rename (env.reindex CubeSub.weaken),
      tail.instantiate_after_rename rename env, Environment.pullNames_reindex]

theorem OpenPoints.instantiate_after_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (rename : Renaming Γ Δ) → (env : Environment Δ d) →
    (points.renameVars rename).instantiate env = points.instantiate (env.pullNames rename)
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons _ body tail, rename, env => by
    simp only [OpenPoints.renameVars, OpenPoints.instantiate,
      body.instantiate_after_rename rename env, tail.instantiate_after_rename rename env]

end

abbrev OrdinarySubstitution (source target : List Family) (d : Nat) : Type 1 :=
  {family : Family} → Variable source family → OpenExpr target family d

def OrdinarySubstitution.lift (substitution : OrdinarySubstitution Γ Δ d) (binder : Family) :
    OrdinarySubstitution (binder :: Γ) (binder :: Δ) d :=
  fun {_} name => match name with
  | .here => .var .here
  | .there old => (substitution old).renameVars (Renaming.shift Δ binder)

def OrdinarySubstitution.weakenDimension (substitution : OrdinarySubstitution Γ Δ d) :
    OrdinarySubstitution Γ Δ (d+1) :=
  fun {_} name => (substitution name).reindex CubeSub.weaken

def OrdinarySubstitution.instantiate (substitution : OrdinarySubstitution Γ Δ d) (env : Environment Δ d) :
    Environment Γ d :=
  fun {_} name => (substitution name).instantiate env

mutual

/-- Substitute simultaneously without capturing the ordinary variable
introduced by a cut or the composition name bound by a side. -/
def OpenExpr.substVars : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → OrdinarySubstitution Γ Δ d → OpenExpr Δ family d
  | _, _, _, _, .closed term, _ => .closed term
  | _, _, _, _, .var name, substitution => substitution name
  | _, _, _, _, .unary rule child, substitution => .unary rule (child.substVars substitution)
  | _, _, _, _, .binary rule left right, substitution =>
    .binary rule (left.substVars substitution) (right.substVars substitution)
  | _, _, _, _, .compose base cap sides, substitution => .compose base (cap.substVars substitution) (sides.substVars substitution)
  | _, _, _, _, .system base branches, substitution => .system base (branches.substVars substitution)
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, substitution =>
    .cut (argument.substVars substitution) (body.substVars (substitution.lift binder))

def OpenLines.substVars : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → OrdinarySubstitution Γ Δ d → OpenLines Δ family d
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons guard body tail, substitution =>
    .cons guard (body.substVars substitution.weakenDimension) (tail.substVars substitution)

def OpenPoints.substVars : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → OrdinarySubstitution Γ Δ d → OpenPoints Δ family d
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons guard body tail, substitution =>
    .cons guard (body.substVars substitution) (tail.substVars substitution)

end


private theorem OrdinarySubstitution.instantiate_lift
    (substitution : OrdinarySubstitution Γ Δ d) (env : Environment Δ d) (first next : Expr binder d)
    (same : ∀ {e} (probe : CubeSub d e),
      (first.inferAt probe).map binder.codes.denote = (next.inferAt probe).map binder.codes.denote) :
    Environment.Same (OrdinarySubstitution.instantiate (substitution.lift binder) (env.extend first))
      (Environment.extend (substitution.instantiate env) next) := by
  intro family name e probe
  cases name with
  | here => exact same probe
  | there old =>
    change ((((substitution old).renameVars (Renaming.shift Δ binder)).instantiate
      (Environment.extend env first)).inferAt probe).map family.codes.denote =
      (((substitution old).instantiate env).inferAt probe).map family.codes.denote
    rw [OpenExpr.instantiate_after_rename]
    rfl

private theorem OrdinarySubstitution.instantiate_weaken
    (substitution : OrdinarySubstitution Γ Δ d) (env : Environment Δ d) :
    Environment.Same
      (OrdinarySubstitution.instantiate substitution.weakenDimension (env.reindex CubeSub.weaken))
      (Environment.reindex (substitution.instantiate env) CubeSub.weaken) := by
  intro family name e probe
  exact ((substitution name).inferAt_after_reindex env CubeSub.weaken probe).trans
    (((substitution name).instantiate env).inferAt_after_reindex CubeSub.weaken probe).symm

private theorem checked_trans {first middle next : Option (CheckedTerm family d)}
    (before : Option.Rel CheckedTerm.Shape first middle) (after : Option.Rel CheckedTerm.Shape middle next) :
    Option.Rel CheckedTerm.Shape first next := by
  cases before with
  | none =>
    cases after
    exact .none
  | some related =>
    cases after with
    | some tail =>
      exact .some (.interpreted (related.inferCode_eq.trans tail.inferCode_eq))

private theorem effect_of_checked {first next : Expr family d} (probe : CubeSub d e)
    (related : Option.Rel CheckedTerm.Shape (first.elaborate probe) (next.elaborate probe)) :
    (first.inferAt probe).map family.codes.denote = (next.inferAt probe).map family.codes.denote := by
  unfold Expr.inferAt
  rw [Option.map_map, Option.map_map]
  apply option_rel_eq
  exact related_map related _ _ (fun same => same.member_eq)

mutual

/-- Apply one simultaneous substitution and then instantiate, or
instantiate in the environment computed by its replacement terms.
Both routes check the same actual result at every signed probe. -/
theorem OpenExpr.instantiate_after_subst : {Γ Δ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    (env : Environment Δ d) → (probe : CubeSub d e) →
    Option.Rel CheckedTerm.Shape (((term.substVars substitution).instantiate env).elaborate probe)
      ((term.instantiate (substitution.instantiate env)).elaborate probe)
  | _, _, _, _, _, .closed term, _, _, probe =>
    term.elaborate_equivalent (fun name valuation => rfl)
  | _, _, _, _, _, .var name, substitution, env, probe =>
    ((substitution name).instantiate env).elaborate_equivalent (fun name valuation => rfl)
  | _, _, _, _, _, .unary rule child, substitution, env, probe =>
    related_bind (child.instantiate_after_subst substitution env probe) _ _
      (fun inside => certify_related (.unary rule inside))
  | _, _, _, _, _, .binary rule left right, substitution, env, probe =>
    related_bind (left.instantiate_after_subst substitution env probe) _ _ (fun first =>
      related_bind (right.instantiate_after_subst substitution env probe) _ _
        (fun next => certify_related (.binary rule first next)))
  | _, _, _, _, _, .compose _ cap sides, substitution, env, probe =>
    related_bind (cap.instantiate_after_subst substitution env probe) _ _
      (fun value => related_bind (sides.instantiate_after_subst substitution env probe) _ _
        (fun walls => certify_related (.compose rfl value walls)))
  | _, _, _, _, _, .system _ branches, substitution, env, probe =>
    related_bind (branches.instantiate_after_subst substitution env probe) _ _
      (fun rows => finish_related rfl rows)
  | _, _, target, _, _, @OpenExpr.cut _ binder _ _ argument body, substitution, env, probe => by
    let first := (argument.substVars substitution).instantiate env
    let next := argument.instantiate (substitution.instantiate env)
    have extended : Environment.Same
        (OrdinarySubstitution.instantiate (substitution.lift binder) (Environment.extend env first))
        (Environment.extend (substitution.instantiate env) next) :=
      OrdinarySubstitution.instantiate_lift substitution env first next
        (fun atProbe => effect_of_checked atProbe (argument.instantiate_after_subst substitution env atProbe))
    have bodies := checked_trans (body.instantiate_after_subst (substitution.lift binder) (env.extend first) probe)
      (body.instantiate_related extended probe)
    exact related_bind (argument.instantiate_after_subst substitution env probe) _ _
      (fun arg => related_bind bodies _ _ (fun value => certify_related (.binary (checkedBody binder target) arg value)))

theorem OpenLines.instantiate_after_subst : {Γ Δ : List Family} → {family : Family} → {d e : Nat} →
    (sides : OpenLines Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    (env : Environment Δ d) → (probe : CubeSub d e) →
    Option.Rel Rows.SemanticShape (((sides.substVars substitution).instantiate env).elaborate probe)
      ((sides.instantiate (substitution.instantiate env)).elaborate probe)
  | _, _, _, _, _, .nil, _, _, _ => .some .nil
  | _, _, _, _, _, .cons guard body tail, substitution, env, probe => by
    let pulled : Environment _ (_+1) := Environment.reindex env CubeSub.weaken
    have same : Environment.Same (OrdinarySubstitution.instantiate substitution.weakenDimension pulled)
        (Environment.reindex (substitution.instantiate env) CubeSub.weaken) :=
      substitution.instantiate_weaken env
    have heads : Option.Rel (Aligned (fun a b => a.1 = b.1 ∧ a.2.Shape b.2))
        (atCharts (guard.subst probe) (fun chart =>
          ((body.substVars substitution.weakenDimension).instantiate pulled).elaborate
            (probe.thenDo (clampClause chart)).lift))
        (atCharts (guard.subst probe) (fun chart =>
          (body.instantiate (Environment.reindex (substitution.instantiate env) CubeSub.weaken)).elaborate
            (probe.thenDo (clampClause chart)).lift)) :=
      related_table _ _ (fun chart _ =>
        checked_trans (body.instantiate_after_subst substitution.weakenDimension pulled
          (probe.thenDo (clampClause chart)).lift)
          (body.instantiate_related same (probe.thenDo (clampClause chart)).lift))
    exact related_bind heads _ _ (fun head =>
      related_bind (tail.instantiate_after_subst substitution env probe) _ _
        (fun rest => .some (foldLines head rest)))

theorem OpenPoints.instantiate_after_subst : {Γ Δ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    (env : Environment Δ d) → (probe : CubeSub d e) →
    Option.Rel (Aligned PointRow.Shape) (((points.substVars substitution).instantiate env).elaborate probe)
      ((points.instantiate (substitution.instantiate env)).elaborate probe)
  | _, _, _, _, _, .nil, _, _, _ => .some .nil
  | _, _, _, _, _, .cons guard body tail, substitution, env, probe => by
    have heads : Option.Rel (Aligned ChartShape)
        (atCharts (guard.subst probe) (fun chart =>
          ((body.substVars substitution).instantiate env).elaborate (probe.thenDo (clampClause chart))))
        (atCharts (guard.subst probe) (fun chart =>
          (body.instantiate (substitution.instantiate env)).elaborate (probe.thenDo (clampClause chart)))) :=
      related_table _ _ (fun chart _ =>
        body.instantiate_after_subst substitution env (probe.thenDo (clampClause chart)))
    exact related_bind heads _ _ (fun head =>
      related_bind (tail.instantiate_after_subst substitution env probe) _ _
        (fun rest => .some ((head.maps pointOfChart pointOfChart
          (fun related => ⟨congrArg profileDimension related.1, related.2⟩)).append rest)))

end

theorem OpenExpr.inferAt_after_subst (term : OpenExpr Γ family d)
    (substitution : OrdinarySubstitution Γ Δ d) (env : Environment Δ d) (probe : CubeSub d e) :
    ((term.substVars substitution).inferAt env probe).map family.codes.denote =
      (term.inferAt (substitution.instantiate env) probe).map family.codes.denote :=
  effect_of_checked probe (term.instantiate_after_subst substitution env probe)


namespace SubstitutionExample

open ComposedKanInference.Example (discreteFamily)

private abbrev flags := discreteFamily Bool
private abbrev numerals := discreteFamily Nat

private def label (bound free : Bool) : Nat :=
  if bound then (if free then 9 else 7) else 3

private def classify : Binary flags flags numerals where
  valid _ _ := True
  check _ _ := true
  check_iff _ _ := by simp
  evaluate bound free _ := ⟨(), label bound.2 free.2⟩
  code bound free _ := label bound free
  sound _ _ _ := rfl
  valid_restrict _ _ := True.intro
  natural _ _ := rfl

private def source : OpenExpr [flags, flags] numerals 1 :=
  .cut (.closed (.ordinary (.given true)))
    (.compose () (.binary classify (.var .here) (.var (.there .here)))
      (.cons (.literal 0 true)
        (.system () (.cons (.literal 1 true)
          (.binary classify (.var .here) (.var (.there (.there .here)))) .nil)) .nil))

private def replacement (sideValue : Bool) : OrdinarySubstitution [flags, flags] [flags] 1 := by
  intro family name
  cases name with
  | here => exact .var .here
  | there old =>
    cases old with
    | here => exact .system () (.cons (.literal 0 true) (.closed (.ordinary (.given sideValue))) .nil)
    | there impossible => cases impossible

private def empty : Environment [] 1 := by
  intro family name
  cases name

private def environment : Environment [flags] 1 :=
  Environment.extend empty (.ordinary (.given false))

private def exposed : CubeSub 1 0 := fun _ => .top
private def hidden : CubeSub 1 0 := fun _ => .bottom

#guard (source.substVars (replacement false)).inferAt environment exposed == some 7
#guard source.inferAt (OrdinarySubstitution.instantiate (replacement false) environment) exposed == some 7
#guard ((source.substVars (replacement true)).inferAt environment exposed).isNone
#guard (source.substVars (replacement true)).inferAt environment hidden == some 7

theorem both_routes :
    ((source.substVars (replacement false)).inferAt environment exposed).map numerals.codes.denote =
      (source.inferAt (OrdinarySubstitution.instantiate (replacement false) environment) exposed).map numerals.codes.denote :=
  source.inferAt_after_subst (replacement false) environment exposed

end SubstitutionExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
