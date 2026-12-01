import CubicalNestedSystemsSubstitution
import CubicalNestedSystemsNaturality

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub Dimension profileDimension)
open GeneratedGuard (clampClause)

variable {family : Family} {Γ : List Family} {d e : Nat}

inductive Variable : List Family → Family → Type 1
  | here {Γ : List Family} {family : Family} : Variable (family :: Γ) family
  | there {Γ : List Family} {family other : Family} : Variable Γ family → Variable (other :: Γ) family

abbrev Environment (Γ : List Family) (d : Nat) : Type 1 :=
  {family : Family} → Variable Γ family → Expr family d

def Environment.extend (input : Environment Γ d) (head : Expr family d) :
    Environment (family :: Γ) d :=
  fun {_} name => match name with
  | .here => head
  | .there old => input old

def Environment.reindex (input : Environment Γ d) (sub : CubeSub d e) : Environment Γ e :=
  fun {_} name => (input name).reindex sub

mutual

/-- A typed ordinary variable ranges over the indicated formed family.
A cut checks the argument and substitutes it into the added variable
of the body. The body still allows guarded systems and bound sides. -/
inductive OpenExpr : List Family → Family → Nat → Type 1
  | closed {Γ : List Family} {family : Family} {d : Nat} : Expr family d → OpenExpr Γ family d
  | var {Γ : List Family} {family : Family} {d : Nat} : Variable Γ family → OpenExpr Γ family d
  | unary {Γ : List Family} {source target : Family} {d : Nat} :
      Unary source target → OpenExpr Γ source d → OpenExpr Γ target d
  | binary {Γ : List Family} {left right target : Family} {d : Nat} :
      Binary left right target → OpenExpr Γ left d → OpenExpr Γ right d → OpenExpr Γ target d
  | compose {Γ : List Family} {family : Family} {d : Nat} :
      family.context.Code (d+1) → OpenExpr Γ family d → OpenLines Γ family d → OpenExpr Γ family d
  | system {Γ : List Family} {family : Family} {d : Nat} :
      family.context.Code d → OpenPoints Γ family d → OpenExpr Γ family d
  | cut {Γ : List Family} {source target : Family} {d : Nat} :
      OpenExpr Γ source d → OpenExpr (source :: Γ) target d → OpenExpr Γ target d

inductive OpenLines : List Family → Family → Nat → Type 1
  | nil {Γ : List Family} {family : Family} {d : Nat} : OpenLines Γ family d
  | cons {Γ : List Family} {family : Family} {d : Nat} :
      Dimension d → OpenExpr Γ family (d+1) → OpenLines Γ family d → OpenLines Γ family d

inductive OpenPoints : List Family → Family → Nat → Type 1
  | nil {Γ : List Family} {family : Family} {d : Nat} : OpenPoints Γ family d
  | cons {Γ : List Family} {family : Family} {d : Nat} :
      Dimension d → OpenExpr Γ family d → OpenPoints Γ family d → OpenPoints Γ family d

end

/-- The left argument must pass checking even when the substituted
body makes no use of its variable. The result is the checked right
operand and carries exactly its interpreted value and literal code. -/
def checkedBody (argument target : Family) : Binary argument target target where
  valid _ _ := True
  check _ _ := true
  check_iff _ _ := by simp
  evaluate _ result _ := result
  code _ result _ := result
  sound _ _ _ := rfl
  valid_restrict _ _ := True.intro
  natural _ _ := rfl

mutual

def OpenExpr.instantiate : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → Environment Γ d → Expr family d
  | _, _, _, .closed term, _ => term
  | _, _, _, .var name, env => env name
  | _, _, _, .unary rule child, env => .unary rule (child.instantiate env)
  | _, _, _, .binary rule left right, env => .binary rule (left.instantiate env) (right.instantiate env)
  | _, _, _, .compose base cap sides, env => .compose base (cap.instantiate env) (sides.instantiate env)
  | _, _, _, .system base branches, env => .system base (branches.instantiate env)
  | _, target, _, @OpenExpr.cut _ source _ _ argument body, env =>
    let value := argument.instantiate env
    .binary (checkedBody source target) value (body.instantiate (env.extend value))

def OpenLines.instantiate : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → Environment Γ d → Lines family d
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons face body tail, env =>
    .cons face (body.instantiate (env.reindex CubeSub.weaken)) (tail.instantiate env)

def OpenPoints.instantiate : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → Environment Γ d → Points family d
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons face body tail, env => .cons face (body.instantiate env) (tail.instantiate env)

end

def OpenExpr.inferAt (term : OpenExpr Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :
    Option (family.Code e) := (term.instantiate env).inferAt sub

def OpenExpr.compileAt (term : OpenExpr Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :=
  (term.instantiate env).compileAt sub

def OpenExpr.normalAt (term : OpenExpr Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :=
  (term.instantiate env).normalAt sub

theorem OpenExpr.normalAt_exact (term : OpenExpr Γ family d) (env : Environment Γ d)
    (sub : CubeSub d e) {code : family.Code e} (ready : term.inferAt env sub = some code) :
    term.normalAt env sub = some (.given code) ∧
      ∃ checked, (term.instantiate env).elaborate sub = some checked ∧ checked.program.CutSteps (.given code) :=
  (term.instantiate env).normalAt_exact sub ready

theorem OpenExpr.compileAt_accepted (term : OpenExpr Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :
    (term.compileAt env sub).isSome = true ↔ (term.inferAt env sub).isSome = true :=
  (term.instantiate env).compileAt_accepted sub

theorem OpenExpr.inferAt_stable (term : OpenExpr Γ family d) (env : Environment Γ d)
    (first : CubeSub d e) (next : CubeSub e f) {code : family.Code e}
    (accepted : term.inferAt env first = some code) :
    ∃ result, term.inferAt env (first.thenDo next) = some result ∧
      family.codes.denote result = family.restrict (family.codes.denote code) next :=
  (term.instantiate env).inferAt_stable first next accepted

theorem certify_code {program : Term family d} {value : family.Code d}
    (accepted : program.inferCode = some value) :
    certify program = some ⟨program, value, accepted⟩ := by
  unfold certify
  split
  · rename_i missing
    rw [missing] at accepted
    cases accepted
  · rename_i computed found
    cases Option.some.inj (found.symm.trans accepted)
    rfl

/-- A principal ordinary cut computes the literal result code of the
body with its new variable substituted. The argument is also checked
at this cube, whether or not the body reads it. -/
theorem OpenExpr.cut_infer (argument : OpenExpr Γ source d) (body : OpenExpr (source :: Γ) family d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (OpenExpr.cut argument body).inferAt env sub =
      (argument.inferAt env sub).bind (fun _ => body.inferAt (env.extend (argument.instantiate env)) sub) := by
  unfold OpenExpr.inferAt Expr.inferAt
  change (((Expr.binary (checkedBody source family) (argument.instantiate env)
    (body.instantiate (env.extend (argument.instantiate env)))).elaborate sub).map CheckedTerm.code) = _
  cases left : (argument.instantiate env).elaborate sub with
  | none => simp [Expr.elaborate, left]
  | some a =>
    cases right : (body.instantiate (env.extend (argument.instantiate env))).elaborate sub with
    | none => simp [Expr.elaborate, left, right]
    | some b =>
      have code : (Term.binary (checkedBody source family) a.program b.program).inferCode = some b.code := by
        simp [Term.inferCode, a.accepted, b.accepted, checkedBody]
      simp [Expr.elaborate, left, right, certify_code code]


/-- The relation keeps acceptance and the actual value at every cube,
including probes at which a generic argument first becomes defined. -/
def Environment.Same (left right : Environment Γ d) : Prop :=
  ∀ {family} (name : Variable Γ family) {e} (probe : CubeSub d e),
    ((left name).inferAt probe).map family.codes.denote =
      ((right name).inferAt probe).map family.codes.denote

theorem Environment.Same.reindex {left right : Environment Γ d} (equal : Environment.Same left right)
    (sub : CubeSub d e) : Environment.Same (left.reindex sub) (right.reindex sub) := by
  intro family name f probe
  exact ((left name).inferAt_after_reindex sub probe).trans
    ((equal name (sub.thenDo probe)).trans ((right name).inferAt_after_reindex sub probe).symm)

theorem relate_observations {left : Expr family d} {right : Expr family f}
    (first : CubeSub d e) (next : CubeSub f e)
    (equal : (left.inferAt first).map family.codes.denote = (right.inferAt next).map family.codes.denote) :
    Option.Rel CheckedTerm.Shape (left.elaborate first) (right.elaborate next) := by
  cases a : left.elaborate first <;> cases b : right.elaborate next <;>
    simp [Expr.inferAt, a, b] at equal
  · exact .none
  · rename_i old next
    exact .some (.interpreted (by rw [old.accepted, next.accepted, Option.map_some, Option.map_some, equal]))

theorem related_members {first next : Option (CheckedTerm family d)}
    (related : Option.Rel CheckedTerm.Shape first next) :
    first.map (fun checked => family.codes.denote checked.code) =
      next.map (fun checked => family.codes.denote checked.code) := by
  cases related with
  | none => rfl
  | some same => exact congrArg some same.member_eq

private theorem observations_of_related {left : Expr family d} {right : Expr family f}
    (first : CubeSub d e) (next : CubeSub f e)
    (related : Option.Rel CheckedTerm.Shape (left.elaborate first) (right.elaborate next)) :
    (left.inferAt first).map family.codes.denote = (right.inferAt next).map family.codes.denote := by
  simpa only [Expr.inferAt, Option.map_map, Function.comp_def] using related_members related

mutual

/-- Substitution of observationally equal ordinary environments is
sound across every locally checked context, binder and principal cut. -/
theorem OpenExpr.instantiate_related : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → {left right : Environment Γ d} → Environment.Same left right →
    (sub : CubeSub d e) →
    Option.Rel CheckedTerm.Shape ((term.instantiate left).elaborate sub) ((term.instantiate right).elaborate sub)
  | _, _, _, _, .closed _, _, _, _, sub => relate_observations sub sub rfl
  | _, _, _, _, .var name, _, _, equal, sub => relate_observations sub sub (equal name sub)
  | _, _, _, _, .unary rule child, _, _, equal, sub =>
    related_bind (child.instantiate_related equal sub) _ _ (fun inside => certify_related (.unary rule inside))
  | _, _, _, _, .binary rule first next, _, _, equal, sub =>
    related_bind (first.instantiate_related equal sub) _ _ (fun left =>
      related_bind (next.instantiate_related equal sub) _ _ (fun right => certify_related (.binary rule left right)))
  | _, _, _, _, .compose _ cap sides, _, _, equal, sub =>
    related_bind (cap.instantiate_related equal sub) _ _ (fun bottom =>
      related_bind (sides.instantiate_related equal sub) _ _ (fun wall => certify_related (.compose rfl bottom wall)))
  | _, _, _, _, .system _ branches, _, _, equal, sub =>
    related_bind (branches.instantiate_related equal sub) _ _ (fun shape => finish_related rfl shape)
  | _, target, _, _, @OpenExpr.cut _ source _ _ argument body, left, right, equal, sub => by
    have extended : Environment.Same (left.extend (argument.instantiate left))
        (right.extend (argument.instantiate right)) := by
      intro family name f probe
      cases name with
      | here => exact observations_of_related probe probe (argument.instantiate_related equal probe)
      | there old => exact equal old probe
    exact related_bind (argument.instantiate_related equal sub) _ _
      (fun checked => related_bind (body.instantiate_related extended sub) _ _
        (fun result => certify_related (.binary (checkedBody source target) checked result)))

theorem OpenLines.instantiate_related : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (sides : OpenLines Γ family d) → {left right : Environment Γ d} → Environment.Same left right →
    (sub : CubeSub d e) →
    Option.Rel Rows.SemanticShape ((sides.instantiate left).elaborate sub) ((sides.instantiate right).elaborate sub)
  | _, _, _, _, .nil, _, _, _, _ => .some .nil
  | _, _, _, _, .cons guard child tail, left, right, same, sub => by
    have rows : Option.Rel (Aligned (fun a b => a.1 = b.1 ∧ a.2.Shape b.2))
        (atCharts (guard.subst sub) (fun chart =>
          (child.instantiate (left.reindex CubeSub.weaken)).elaborate (sub.thenDo (clampClause chart)).lift))
        (atCharts (guard.subst sub) (fun chart =>
          (child.instantiate (right.reindex CubeSub.weaken)).elaborate (sub.thenDo (clampClause chart)).lift)) :=
      related_table _ _ (fun chart _ =>
        child.instantiate_related (same.reindex CubeSub.weaken) (sub.thenDo (clampClause chart)).lift)
    exact related_bind rows _ _ (fun heads =>
      related_bind (tail.instantiate_related same sub) _ _ (fun rest => .some (foldLines heads rest)))

theorem OpenPoints.instantiate_related : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (branches : OpenPoints Γ family d) → {left right : Environment Γ d} → Environment.Same left right →
    (sub : CubeSub d e) → Option.Rel (Aligned PointRow.Shape)
      ((branches.instantiate left).elaborate sub) ((branches.instantiate right).elaborate sub)
  | _, _, _, _, .nil, _, _, _, _ => .some .nil
  | _, _, _, _, .cons guard child tail, left, right, same, sub => by
    have rows : Option.Rel (Aligned (fun a b => a.1 = b.1 ∧ a.2.Shape b.2))
        (atCharts (guard.subst sub) (fun chart =>
          (child.instantiate left).elaborate (sub.thenDo (clampClause chart))))
        (atCharts (guard.subst sub) (fun chart =>
          (child.instantiate right).elaborate (sub.thenDo (clampClause chart)))) :=
      related_table _ _ (fun chart _ => child.instantiate_related same (sub.thenDo (clampClause chart)))
    exact related_bind rows _ _ (fun heads =>
      related_bind (tail.instantiate_related same sub) _ _ (fun rest =>
        .some ((heads.maps pointOfChart pointOfChart (fun h =>
          ⟨congrArg profileDimension h.1, h.2⟩)).append rest)))

end

theorem OpenExpr.inferAt_environment (term : OpenExpr Γ family d)
    {left right : Environment Γ d} (equal : Environment.Same left right) (sub : CubeSub d e) :
    (term.inferAt left sub).map family.codes.denote = (term.inferAt right sub).map family.codes.denote :=
  observations_of_related sub sub (term.instantiate_related equal sub)

mutual

def OpenExpr.reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    OpenExpr Γ family d → CubeSub d e → OpenExpr Γ family e
  | _, _, _, _, .closed term, sub => .closed (term.reindex sub)
  | _, _, _, _, .var name, _ => .var name
  | _, _, _, _, .unary rule child, sub => .unary rule (child.reindex sub)
  | _, _, _, _, .binary rule first next, sub => .binary rule (first.reindex sub) (next.reindex sub)
  | _, family, _, _, .compose base cap sides, sub =>
    .compose (family.context.rename base sub.lift) (cap.reindex sub) (sides.reindex sub)
  | _, family, _, _, .system base branches, sub =>
    .system (family.context.rename base sub) (branches.reindex sub)
  | _, _, _, _, .cut argument body, sub => .cut (argument.reindex sub) (body.reindex sub)

def OpenLines.reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    OpenLines Γ family d → CubeSub d e → OpenLines Γ family e
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons guard child tail, sub => .cons (guard.subst sub) (child.reindex sub.lift) (tail.reindex sub)

def OpenPoints.reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    OpenPoints Γ family d → CubeSub d e → OpenPoints Γ family e
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons guard child tail, sub => .cons (guard.subst sub) (child.reindex sub) (tail.reindex sub)

end

/-- The ordinary substitution is compared at all signed probes, so
arguments may be checked only on their declared faces. -/
def Environment.Along (old : Environment Γ d) (new : Environment Γ e) (map : CubeSub d e) : Prop :=
  ∀ {family} (name : Variable Γ family) {f} (probe : CubeSub e f),
    ((new name).inferAt probe).map family.codes.denote =
      ((old name).inferAt (map.thenDo probe)).map family.codes.denote

theorem Environment.along_reindex (old : Environment Γ d) (map : CubeSub d e) :
    old.Along (old.reindex map) map :=
  fun {_} name {_} probe => (old name).inferAt_after_reindex map probe

theorem Environment.Along.weaken {old : Environment Γ d} {new : Environment Γ e} {map : CubeSub d e}
    (along : old.Along new map) :
    Environment.Along (old.reindex CubeSub.weaken) (new.reindex CubeSub.weaken) map.lift := by
  intro family name f probe
  have same : (CubeSub.weaken : CubeSub d (d+1)).thenDo map.lift = map.thenDo CubeSub.weaken := rfl
  calc
    (((new.reindex CubeSub.weaken) name).inferAt probe).map family.codes.denote =
        ((new name).inferAt (CubeSub.weaken.thenDo probe)).map family.codes.denote :=
      (new name).inferAt_after_reindex CubeSub.weaken probe
    _ = ((old name).inferAt (map.thenDo (CubeSub.weaken.thenDo probe))).map family.codes.denote :=
      along name _
    _ = (((old.reindex CubeSub.weaken) name).inferAt (map.lift.thenDo probe)).map family.codes.denote := by
      change ((old name).inferAt (map.thenDo (CubeSub.weaken.thenDo probe))).map family.codes.denote =
        (((old name).reindex CubeSub.weaken).inferAt (map.lift.thenDo probe)).map family.codes.denote
      rw [(old name).inferAt_after_reindex]
      rw [← cube_compose, ← cube_compose, same]

private theorem base_reindex (language : AnnotatedJudgementCheck.Language) (code : language.Code d)
    (first : CubeSub d e) (next : CubeSub e f) :
    language.denote (language.rename (language.rename code first) next) =
      language.denote (language.rename code (first.thenDo next)) := by
  simp only [language.rename_denote, language.family.compose]

mutual

/-- First reindex the open syntax and the ordinary arguments, or keep
the original syntax and use the composite signed probe. Both routes
give the same acceptance and actual checked member. -/
theorem OpenExpr.instantiate_after_reindex : {Γ : List Family} → {family : Family} → {d e f : Nat} →
    (term : OpenExpr Γ family d) → {first : CubeSub d e} → (next : CubeSub e f) →
    {old : Environment Γ d} → {new : Environment Γ e} → old.Along new first →
    Option.Rel CheckedTerm.Shape (((term.reindex first).instantiate new).elaborate next)
      ((term.instantiate old).elaborate (first.thenDo next))
  | _, _, _, _, _, .closed term, first, next, _, _, _ => term.elaborate_after_reindex first next
  | _, _, _, _, _, .var name, first, next, _, _, along =>
    relate_observations next (first.thenDo next) (along name next)
  | _, _, _, _, _, .unary rule child, _, next, _, _, along =>
    related_bind (child.instantiate_after_reindex next along) _ _ (fun inside => certify_related (.unary rule inside))
  | _, _, _, _, _, .binary rule left right, _, next, _, _, along =>
    related_bind (left.instantiate_after_reindex next along) _ _ (fun first =>
      related_bind (right.instantiate_after_reindex next along) _ _ (fun second => certify_related (.binary rule first second)))
  | _, family, _, _, _, .compose base cap sides, first, next, _, _, along => by
    have baseEq : family.context.denote (family.context.rename (family.context.rename base first.lift) next.lift) =
        family.context.denote (family.context.rename base (first.thenDo next).lift) := by
      rw [← CubeSub.lift_compose]
      exact base_reindex family.context base first.lift next.lift
    exact related_bind (cap.instantiate_after_reindex next along) _ _ (fun top =>
      related_bind (sides.instantiate_after_reindex next along) _ _ (fun wall =>
        certify_related (.compose baseEq top wall)))
  | _, family, _, _, _, .system base branches, first, next, _, _, along =>
    related_bind (branches.instantiate_after_reindex next along) _ _ (fun rows =>
      finish_related (base_reindex family.context base first next) rows)
  | _, target, _, _, _, @OpenExpr.cut _ source _ _ argument body, first, next, old, new, along => by
    have extended : Environment.Along (old.extend (argument.instantiate old))
        (new.extend ((argument.reindex first).instantiate new)) first := by
      intro family name g probe
      cases name with
      | here =>
        exact observations_of_related probe (first.thenDo probe)
          (argument.instantiate_after_reindex probe along)
      | there previous => exact along previous probe
    exact related_bind (argument.instantiate_after_reindex next along) _ _ (fun value =>
      related_bind (body.instantiate_after_reindex next extended) _ _ (fun result =>
        certify_related (.binary (checkedBody source target) value result)))

theorem OpenLines.instantiate_after_reindex : {Γ : List Family} → {family : Family} → {d e f : Nat} →
    (sides : OpenLines Γ family d) → {first : CubeSub d e} → (next : CubeSub e f) →
    {old : Environment Γ d} → {new : Environment Γ e} → old.Along new first →
    Option.Rel Rows.SemanticShape (((sides.reindex first).instantiate new).elaborate next)
      ((sides.instantiate old).elaborate (first.thenDo next))
  | _, _, _, _, _, .nil, _, _, _, _, _ => .some .nil
  | _, _, _, _, _, .cons guard child tail, first, next, old, new, along => by
    have heads : Option.Rel (Aligned (fun a b => a.1 = b.1 ∧ a.2.Shape b.2))
        (atCharts ((guard.subst first).subst next) (fun c =>
          ((child.reindex first.lift).instantiate (new.reindex CubeSub.weaken)).elaborate
            (next.thenDo (clampClause c)).lift))
        (atCharts (guard.subst (first.thenDo next)) (fun c =>
          (child.instantiate (old.reindex CubeSub.weaken)).elaborate
            ((first.thenDo next).thenDo (clampClause c)).lift)) := by
      rw [Dimension.subst_compose]
      apply related_table
      intro chart _
      have inner := child.instantiate_after_reindex (next.thenDo (clampClause chart)).lift along.weaken
      rw [CubeSub.lift_compose, ← cube_compose] at inner
      exact inner
    exact related_bind heads _ _ (fun front =>
      related_bind (tail.instantiate_after_reindex next along) _ _ (fun rest => .some (foldLines front rest)))

theorem OpenPoints.instantiate_after_reindex : {Γ : List Family} → {family : Family} → {d e f : Nat} →
    (branches : OpenPoints Γ family d) → {first : CubeSub d e} → (next : CubeSub e f) →
    {old : Environment Γ d} → {new : Environment Γ e} → old.Along new first →
    Option.Rel (Aligned PointRow.Shape) (((branches.reindex first).instantiate new).elaborate next)
      ((branches.instantiate old).elaborate (first.thenDo next))
  | _, _, _, _, _, .nil, _, _, _, _, _ => .some .nil
  | _, _, _, _, _, .cons guard child tail, first, next, old, new, along => by
    have heads : Option.Rel (Aligned (fun a b => a.1 = b.1 ∧ a.2.Shape b.2))
        (atCharts ((guard.subst first).subst next) (fun c =>
          ((child.reindex first).instantiate new).elaborate (next.thenDo (clampClause c))))
        (atCharts (guard.subst (first.thenDo next)) (fun c =>
          (child.instantiate old).elaborate ((first.thenDo next).thenDo (clampClause c)))) := by
      rw [Dimension.subst_compose]
      apply related_table
      intro chart _
      have inner := child.instantiate_after_reindex (next.thenDo (clampClause chart)) along
      rw [← cube_compose] at inner
      exact inner
    exact related_bind heads _ _ (fun front =>
      related_bind (tail.instantiate_after_reindex next along) _ _ (fun rest =>
        .some ((front.maps pointOfChart pointOfChart (fun h =>
          ⟨congrArg profileDimension h.1, h.2⟩)).append rest)))

end

theorem OpenExpr.inferAt_after_reindex (term : OpenExpr Γ family d) (env : Environment Γ d)
    (first : CubeSub d e) (next : CubeSub e f) :
    ((term.reindex first).inferAt (env.reindex first) next).map family.codes.denote =
      (term.inferAt env (first.thenDo next)).map family.codes.denote :=
  observations_of_related next _ (term.instantiate_after_reindex next (env.along_reindex first))


namespace Example

open ComposedKanInference.Example (discreteFamily)

private abbrev flags := discreteFamily Bool
private abbrev numbers := discreteFamily Nat

private def empty : Environment [] d := fun {_} name => nomatch name

private def observeFlag : Unary flags numbers where
  value := ⟨fun value => ⟨(), if value.2 then 7 else 0⟩, fun _ _ => rfl⟩
  code value := if value then 7 else 0
  sound _ := rfl

private def bound : OpenExpr [] flags 1 :=
  .closed (.ordinary (.compose () (.given true) (.cons .top (.given true) .nil)))

private def body : OpenExpr [flags] numbers 1 :=
  .compose () (.unary observeFlag (.var .here))
    (.cons (.literal 0 true)
      (.system () (.cons (.literal 1 true) (.unary observeFlag (.var .here)) .nil)) .nil)

private def withCut : OpenExpr [] numbers 1 := .cut bound body

private def reverse : CubeSub 1 1 := fun i => .literal i false
private def endpoint : CubeSub 1 0 := fun _ => .bottom

#guard (withCut.inferAt empty CubeSub.identity : Option Nat) == some 7
#guard (withCut.compileAt empty CubeSub.identity).isSome
#guard ((withCut.normalAt empty CubeSub.identity).bind Term.inferCode : Option Nat) == some 7
#guard ((withCut.reindex reverse).inferAt (empty.reindex reverse) endpoint : Option Nat) == some 7

theorem cut_and_bound_side_reindex :
    (((withCut.reindex reverse).inferAt (empty.reindex reverse) endpoint).map numbers.codes.denote) =
      ((withCut.inferAt empty (reverse.thenDo endpoint)).map numbers.codes.denote) :=
  withCut.inferAt_after_reindex empty reverse endpoint

private def unusedRejected : OpenExpr [] numbers 1 :=
  .cut (.closed (Expr.system (family := flags) () .nil)) (.closed (.ordinary (.given 9)))

#guard (unusedRejected.inferAt empty CubeSub.identity).isNone

end Example

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
