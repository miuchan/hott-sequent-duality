import CubicalOpenSystemMixedSubstitution

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub Dimension profileDimension)
open GeneratedGuard (clampClause)

variable {Γ Δ Θ Ξ : List Family} {family binder : Family}

abbrev OpenExpr.Same (first next : OpenExpr Γ family d) : Prop :=
  ∀ (env : Environment Γ d) {e} (probe : CubeSub d e),
    Option.Rel CheckedTerm.Shape ((first.instantiate env).elaborate probe)
      ((next.instantiate env).elaborate probe)

abbrev OpenLines.Same (first next : OpenLines Γ family d) : Prop :=
  ∀ (env : Environment Γ d) {e} (probe : CubeSub d e),
    Option.Rel Rows.SemanticShape ((first.instantiate env).elaborate probe)
      ((next.instantiate env).elaborate probe)

abbrev OpenPoints.Same (first next : OpenPoints Γ family d) : Prop :=
  ∀ (env : Environment Γ d) {e} (probe : CubeSub d e),
    Option.Rel (Aligned PointRow.Shape) ((first.instantiate env).elaborate probe)
      ((next.instantiate env).elaborate probe)

private theorem related_trans {before middle after : Option (CheckedTerm family d)}
    (first : Option.Rel CheckedTerm.Shape before middle) (next : Option.Rel CheckedTerm.Shape middle after) :
    Option.Rel CheckedTerm.Shape before after := by
  cases first with
  | none => cases next; exact .none
  | some head =>
    cases next with
    | some tail => exact .some (.interpreted (head.inferCode_eq.trans tail.inferCode_eq))

private theorem related_symm {first next : Option (CheckedTerm family d)}
    (same : Option.Rel CheckedTerm.Shape first next) : Option.Rel CheckedTerm.Shape next first := by
  cases same with
  | none => exact .none
  | some paired => exact .some (.interpreted paired.inferCode_eq.symm)

private theorem observe_related {first next : Expr family d} (probe : CubeSub d e)
    (both : Option.Rel CheckedTerm.Shape (first.elaborate probe) (next.elaborate probe)) :
    (first.inferAt probe).map family.codes.denote = (next.inferAt probe).map family.codes.denote := by
  unfold Expr.inferAt
  rw [Option.map_map, Option.map_map]
  exact option_rel_eq (related_map both _ _ (fun h => h.member_eq))

private theorem related_of_observe {first next : Expr family d} (probe : CubeSub d e)
    (same : (first.inferAt probe).map family.codes.denote = (next.inferAt probe).map family.codes.denote) :
    Option.Rel CheckedTerm.Shape (first.elaborate probe) (next.elaborate probe) := by
  cases left : first.elaborate probe <;> cases right : next.elaborate probe <;> simp [Expr.inferAt, left, right] at same
  · exact .none
  · rename_i a b
    exact .some (.interpreted (by rw [a.accepted, b.accepted, Option.map_some, Option.map_some, same]))

namespace OpenExpr.Same

theorem refl (term : OpenExpr Γ family d) : term.Same term :=
  fun env {_} _ => (term.instantiate env).elaborate_equivalent (fun _ _ => rfl)

theorem trans {first middle next : OpenExpr Γ family d} (left : first.Same middle) (right : middle.Same next) :
    first.Same next := fun env {_} probe => related_trans (left env probe) (right env probe)

theorem observe {first next : OpenExpr Γ family d} (same : first.Same next) (env : Environment Γ d)
    (probe : CubeSub d e) :
    (first.inferAt env probe).map family.codes.denote = (next.inferAt env probe).map family.codes.denote :=
  observe_related probe (same env probe)

theorem of_observe {first next : OpenExpr Γ family d}
    (same : ∀ (env : Environment Γ d) {e} (probe : CubeSub d e),
      (first.inferAt env probe).map family.codes.denote = (next.inferAt env probe).map family.codes.denote) :
    first.Same next := fun env {_} probe => related_of_observe probe (same env probe)

theorem closed {left right : Expr family d}
    (same : ∀ {e} (probe : CubeSub d e), (left.inferAt probe).map family.codes.denote =
      (right.inferAt probe).map family.codes.denote) :
    (OpenExpr.closed (Γ := Γ) left).Same (.closed right) :=
  fun _ {_} probe => related_of_observe probe (same probe)

theorem unary (rule : Unary source family) {left right : OpenExpr Γ source d} (same : left.Same right) :
    (OpenExpr.unary rule left).Same (.unary rule right) :=
  fun env {_} probe => related_bind (same env probe) _ _ (fun body => certify_related (.unary rule body))

theorem binary (rule : Binary source other family)
    {left nextLeft : OpenExpr Γ source d} {right nextRight : OpenExpr Γ other d}
    (first : left.Same nextLeft) (next : right.Same nextRight) :
    (OpenExpr.binary rule left right).Same (.binary rule nextLeft nextRight) :=
  fun env {_} probe => related_bind (first env probe) _ _ (fun a =>
    related_bind (next env probe) _ _ (fun b => certify_related (.binary rule a b)))

theorem compose {base nextBase : family.context.Code (d+1)}
    (baseEq : family.context.denote base = family.context.denote nextBase)
    {cap nextCap : OpenExpr Γ family d} {sides nextSides : OpenLines Γ family d}
    (first : cap.Same nextCap) (next : sides.Same nextSides) :
    (OpenExpr.compose base cap sides).Same (.compose nextBase nextCap nextSides) :=
  fun env {_} probe => related_bind (first env probe) _ _ (fun capShape =>
    related_bind (next env probe) _ _ (fun sideShape =>
      certify_related (.compose (by rw [family.context.rename_denote, family.context.rename_denote, baseEq])
        capShape sideShape)))

theorem system {base nextBase : family.context.Code d}
    (baseEq : family.context.denote base = family.context.denote nextBase)
    {branches nextBranches : OpenPoints Γ family d} (same : branches.Same nextBranches) :
    (OpenExpr.system base branches).Same (.system nextBase nextBranches) :=
  fun env {_} probe => related_bind (same env probe) _ _ (fun shape =>
    finish_related (by rw [family.context.rename_denote, family.context.rename_denote, baseEq]) shape)

theorem cut {first next : OpenExpr Γ binder d} {before after : OpenExpr (binder :: Γ) family d}
    (args : first.Same next) (bodies : before.Same after) :
    (OpenExpr.cut first before).Same (.cut next after) := by
  intro env e probe
  have extended : Environment.Same (env.extend (first.instantiate env)) (env.extend (next.instantiate env)) := by
    intro source name f map
    cases name with
    | here => exact args.observe env map
    | there _ => rfl
  have bodyEq := related_trans (bodies (env.extend (first.instantiate env)) probe)
    (after.instantiate_related extended probe)
  exact related_bind (args env probe) _ _ (fun arg =>
    related_bind bodyEq _ _ (fun body => certify_related (.binary (checkedBody binder family) arg body)))

theorem subst {first next : OpenExpr Γ family d} (same : first.Same next)
    (substitution : OrdinarySubstitution Γ Δ d) :
    (first.substVars substitution).Same (next.substVars substitution) :=
  fun env {_} probe => related_trans (first.instantiate_after_subst substitution env probe)
    (related_trans (same (substitution.instantiate env) probe)
      (related_symm (next.instantiate_after_subst substitution env probe)))

theorem subst_congr (term : OpenExpr Γ family d) (first next : OrdinarySubstitution Γ Δ d)
    (same : ∀ env : Environment Δ d, Environment.Same (first.instantiate env) (next.instantiate env)) :
    (term.substVars first).Same (term.substVars next) :=
  fun env {_} probe => related_trans (term.instantiate_after_subst first env probe)
    (related_trans (term.instantiate_related (same env) probe)
      (related_symm (term.instantiate_after_subst next env probe)))

end OpenExpr.Same

private theorem equalCharts {first next : Dimension d}
    (equal : Extent.formula first = Extent.formula next) (probe : CubeSub d e) :
    FaceCharts.canonical (first.subst probe) = FaceCharts.canonical (next.subst probe) := by
  apply (FaceCharts.canonical_eq_iff _ _).mpr
  rw [← Extent.formula_pull, ← Extent.formula_pull, equal]

theorem OpenLines.Same.cons {guard nextGuard : Dimension d}
    (guardEq : Extent.formula guard = Extent.formula nextGuard)
    {body nextBody : OpenExpr Γ family (d+1)} {tail nextTail : OpenLines Γ family d}
    (head : body.Same nextBody) (rest : tail.Same nextTail) :
    (OpenLines.cons guard body tail).Same (.cons nextGuard nextBody nextTail) := by
  intro env e probe
  have front : Option.Rel (Aligned (fun a b => a.1 = b.1 ∧ a.2.Shape b.2))
      (atCharts (guard.subst probe) (fun chart =>
        (body.instantiate (env.reindex CubeSub.weaken)).elaborate (probe.thenDo (clampClause chart)).lift))
      (atCharts (nextGuard.subst probe) (fun chart =>
        (nextBody.instantiate (env.reindex CubeSub.weaken)).elaborate (probe.thenDo (clampClause chart)).lift)) := by
    unfold atCharts
    rw [equalCharts guardEq probe]
    exact related_table _ _ (fun chart _ => head (env.reindex CubeSub.weaken) (probe.thenDo (clampClause chart)).lift)
  exact related_bind front _ _ (fun h => related_bind (rest env probe) _ _
    (fun t => .some (foldLines h t)))

theorem OpenPoints.Same.cons {guard nextGuard : Dimension d}
    (guardEq : Extent.formula guard = Extent.formula nextGuard)
    {body nextBody : OpenExpr Γ family d} {tail nextTail : OpenPoints Γ family d}
    (head : body.Same nextBody) (rest : tail.Same nextTail) :
    (OpenPoints.cons guard body tail).Same (.cons nextGuard nextBody nextTail) := by
  intro env e probe
  have front : Option.Rel (Aligned ChartShape)
      (atCharts (guard.subst probe) (fun chart => (body.instantiate env).elaborate (probe.thenDo (clampClause chart))))
      (atCharts (nextGuard.subst probe) (fun chart => (nextBody.instantiate env).elaborate (probe.thenDo (clampClause chart)))) := by
    unfold atCharts
    rw [equalCharts guardEq probe]
    exact related_table _ _ (fun chart _ => head env (probe.thenDo (clampClause chart)))
  exact related_bind front _ _ (fun h => related_bind (rest env probe) _ _
    (fun t => .some ((h.maps pointOfChart pointOfChart
      (fun same => ⟨congrArg profileDimension same.1, same.2⟩)).append t)))


private theorem rename_twice (language : AnnotatedJudgementCheck.Language) (code : language.Code d)
    (first : CubeSub d e) (next : CubeSub e f) :
    language.denote (language.rename (language.rename code first) next) =
      language.denote (language.rename code (first.thenDo next)) := by
  simp only [language.rename_denote, language.family.compose]

mutual

/-- Exterior maps compose in the open syntax with exact observations
in every target environment, including independently supplied ones. -/
theorem OpenExpr.reindex_compose : {Γ : List Family} → {family : Family} → {d e f : Nat} →
    (term : OpenExpr Γ family d) → (first : CubeSub d e) → (next : CubeSub e f) →
    ((term.reindex first).reindex next).Same (term.reindex (first.thenDo next))
  | _, _, _, _, _, .closed term, first, next => OpenExpr.Same.closed (fun probe => by
    have twice := term.inferAt_after_reindex first (next.thenDo probe)
    rw [← cube_compose] at twice
    exact ((term.reindex first).inferAt_after_reindex next probe).trans
      (twice.trans (term.inferAt_after_reindex (first.thenDo next) probe).symm))
  | _, _, _, _, _, .var name, _, _ => OpenExpr.Same.refl (.var name)
  | _, _, _, _, _, .unary rule child, first, next =>
    OpenExpr.Same.unary rule (child.reindex_compose first next)
  | _, _, _, _, _, .binary rule left right, first, next =>
    OpenExpr.Same.binary rule (left.reindex_compose first next) (right.reindex_compose first next)
  | _, family, _, _, _, .compose base cap sides, first, next =>
    OpenExpr.Same.compose (by rw [← CubeSub.lift_compose]; exact rename_twice family.context base first.lift next.lift)
      (cap.reindex_compose first next) (sides.reindex_compose first next)
  | _, family, _, _, _, .system base branches, first, next =>
    OpenExpr.Same.system (rename_twice family.context base first next) (branches.reindex_compose first next)
  | _, _, _, _, _, .cut argument body, first, next =>
    OpenExpr.Same.cut (argument.reindex_compose first next) (body.reindex_compose first next)

theorem OpenLines.reindex_compose : {Γ : List Family} → {family : Family} → {d e f : Nat} →
    (sides : OpenLines Γ family d) → (first : CubeSub d e) → (next : CubeSub e f) →
    ((sides.reindex first).reindex next).Same (sides.reindex (first.thenDo next))
  | _, _, _, _, _, .nil, _, _ => fun _ {_} _ => .some .nil
  | _, _, _, _, _, .cons guard line tail, first, next =>
    OpenLines.Same.cons (congrArg Extent.formula (Dimension.subst_compose guard first next))
      (by rw [← CubeSub.lift_compose]; exact line.reindex_compose first.lift next.lift)
      (tail.reindex_compose first next)

theorem OpenPoints.reindex_compose : {Γ : List Family} → {family : Family} → {d e f : Nat} →
    (points : OpenPoints Γ family d) → (first : CubeSub d e) → (next : CubeSub e f) →
    ((points.reindex first).reindex next).Same (points.reindex (first.thenDo next))
  | _, _, _, _, _, .nil, _, _ => fun _ {_} _ => .some .nil
  | _, _, _, _, _, .cons guard body tail, first, next =>
    OpenPoints.Same.cons (congrArg Extent.formula (Dimension.subst_compose guard first next))
      (body.reindex_compose first next) (tail.reindex_compose first next)

end

mutual

/-- The two renamings act on distinct binders and commute on the
written typed syntax. -/
theorem OpenExpr.reindex_renameVars : {Γ Δ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → (rename : Renaming Γ Δ) → (map : CubeSub d e) →
    (term.renameVars rename).reindex map = (term.reindex map).renameVars rename
  | _, _, _, _, _, .closed _, _, _ | _, _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, _, .unary _ child, rename, map => by
    simp only [OpenExpr.reindex, OpenExpr.renameVars, child.reindex_renameVars rename map]
  | _, _, _, _, _, .binary _ left right, rename, map => by
    simp only [OpenExpr.reindex, OpenExpr.renameVars, left.reindex_renameVars rename map, right.reindex_renameVars rename map]
  | _, _, _, _, _, .compose _ cap sides, rename, map => by
    simp only [OpenExpr.reindex, OpenExpr.renameVars, cap.reindex_renameVars rename map, sides.reindex_renameVars rename map]
  | _, _, _, _, _, .system _ branches, rename, map => by
    simp only [OpenExpr.reindex, OpenExpr.renameVars, branches.reindex_renameVars rename map]
  | _, _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, rename, map => by
    simp only [OpenExpr.reindex, OpenExpr.renameVars, argument.reindex_renameVars rename map,
      body.reindex_renameVars (rename.lift binder) map]

theorem OpenLines.reindex_renameVars : {Γ Δ : List Family} → {family : Family} → {d e : Nat} →
    (sides : OpenLines Γ family d) → (rename : Renaming Γ Δ) → (map : CubeSub d e) →
    (sides.renameVars rename).reindex map = (sides.reindex map).renameVars rename
  | _, _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, _, .cons _ line tail, rename, map => by
    simp only [OpenLines.reindex, OpenLines.renameVars, line.reindex_renameVars rename map.lift,
      tail.reindex_renameVars rename map]

theorem OpenPoints.reindex_renameVars : {Γ Δ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → (rename : Renaming Γ Δ) → (map : CubeSub d e) →
    (points.renameVars rename).reindex map = (points.reindex map).renameVars rename
  | _, _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, _, .cons _ body tail, rename, map => by
    simp only [OpenPoints.reindex, OpenPoints.renameVars, body.reindex_renameVars rename map, tail.reindex_renameVars rename map]

end


theorem OrdinarySubstitution.reindex_lift (substitution : OrdinarySubstitution Γ Δ d) (map : CubeSub d e)
    (binder : Family) :
    (OrdinarySubstitution.reindex (substitution.lift binder) map :
      OrdinarySubstitution (binder :: Γ) (binder :: Δ) e) =
      (OrdinarySubstitution.lift (OrdinarySubstitution.reindex substitution map) binder : OrdinarySubstitution (binder :: Γ) (binder :: Δ) e) := by
  funext family name
  cases name with
  | here => rfl
  | there old => exact (substitution old).reindex_renameVars (Renaming.shift Δ binder) map

private theorem OrdinarySubstitution.weaken_reindex_same (substitution : OrdinarySubstitution Γ Δ d)
    (map : CubeSub d e) (env : Environment Δ (e+1)) :
    Environment.Same
      (OrdinarySubstitution.instantiate (OrdinarySubstitution.reindex substitution.weakenDimension map.lift) env)
      (OrdinarySubstitution.instantiate (OrdinarySubstitution.weakenDimension (OrdinarySubstitution.reindex substitution map)) env) := by
  intro family name f probe
  have commute : (CubeSub.weaken : CubeSub d (d+1)).thenDo map.lift = map.thenDo CubeSub.weaken := rfl
  have first := ((substitution name).reindex_compose CubeSub.weaken map.lift).observe env probe
  have next := ((substitution name).reindex_compose map CubeSub.weaken).observe env probe
  rw [commute] at first
  exact first.trans next.symm

mutual

/-- Ordinary substitution can pass through signed reindexing in
every independently supplied target environment. -/
theorem OpenExpr.reindex_subst : {Γ Δ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) → (map : CubeSub d e) →
    ((term.substVars substitution).reindex map).Same ((term.reindex map).substVars (OrdinarySubstitution.reindex substitution map))
  | _, _, _, _, _, .closed term, _, map => OpenExpr.Same.refl (.closed (term.reindex map))
  | _, _, _, _, _, .var name, substitution, map => OpenExpr.Same.refl ((substitution name).reindex map)
  | _, _, _, _, _, .unary rule inside, substitution, map => OpenExpr.Same.unary rule (inside.reindex_subst substitution map)
  | _, _, _, _, _, .binary rule left right, substitution, map =>
    OpenExpr.Same.binary rule (left.reindex_subst substitution map) (right.reindex_subst substitution map)
  | _, _, _, _, _, .compose _ cap sides, substitution, map =>
    OpenExpr.Same.compose rfl (cap.reindex_subst substitution map) (sides.reindex_subst substitution map)
  | _, _, _, _, _, .system _ branches, substitution, map =>
    OpenExpr.Same.system rfl (branches.reindex_subst substitution map)
  | _, _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, substitution, map => by
    have related := body.reindex_subst (substitution.lift binder) map
    rw [OrdinarySubstitution.reindex_lift substitution map binder] at related
    exact OpenExpr.Same.cut (argument.reindex_subst substitution map) related

theorem OpenLines.reindex_subst : {Γ Δ : List Family} → {family : Family} → {d e : Nat} →
    (sides : OpenLines Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) → (map : CubeSub d e) →
    ((sides.substVars substitution).reindex map).Same ((sides.reindex map).substVars (OrdinarySubstitution.reindex substitution map))
  | _, _, _, _, _, .nil, _, _ => fun _ {_} _ => .some .nil
  | _, _, _, _, _, .cons _ body tail, substitution, map =>
    OpenLines.Same.cons rfl
      ((body.reindex_subst substitution.weakenDimension map.lift).trans
        (OpenExpr.Same.subst_congr (body.reindex map.lift) _ _ (substitution.weaken_reindex_same map)))
      (tail.reindex_subst substitution map)

theorem OpenPoints.reindex_subst : {Γ Δ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) → (map : CubeSub d e) →
    ((points.substVars substitution).reindex map).Same ((points.reindex map).substVars (OrdinarySubstitution.reindex substitution map))
  | _, _, _, _, _, .nil, _, _ => fun _ {_} _ => .some .nil
  | _, _, _, _, _, .cons _ body tail, substitution, map =>
    OpenPoints.Same.cons rfl (body.reindex_subst substitution map) (tail.reindex_subst substitution map)

end

theorem OpenExpr.inferAt_reindex_subst (term : OpenExpr Γ family d)
    (substitution : OrdinarySubstitution Γ Δ d) (map : CubeSub d e)
    (env : Environment Δ e) (probe : CubeSub e f) :
    (((term.substVars substitution).reindex map).inferAt env probe).map family.codes.denote =
      (((term.reindex map).substVars (OrdinarySubstitution.reindex substitution map)).inferAt
        env probe).map family.codes.denote :=
  (term.reindex_subst substitution map).observe env probe

theorem OrdinarySubstitution.reindex_single (argument : OpenExpr Γ binder d) (map : CubeSub d e) :
    (OrdinarySubstitution.reindex (OrdinarySubstitution.single argument) map :
      OrdinarySubstitution (binder :: Γ) Γ e) =
      (OrdinarySubstitution.single (argument.reindex map) : OrdinarySubstitution (binder :: Γ) Γ e) := by
  funext family name
  cases name <;> rfl

/-- Strict beta after a coordinate change is valid in any new ordinary
environment. The checked argument remains a premise of its body. -/
theorem OpenExpr.cut_beta_reindex_any (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) family d)
    (map : CubeSub d e) (env : Environment Γ e) (probe : CubeSub e f) :
    (((argument.cut body).reindex map).inferAt env probe).map family.codes.denote =
      ((argument.reindex map).inferAt env probe).bind (fun _ =>
        (((body.substVars (OrdinarySubstitution.single argument)).reindex map).inferAt env probe).map
          family.codes.denote) := by
  change (((argument.reindex map).cut (body.reindex map)).inferAt env probe).map family.codes.denote = _
  rw [OpenExpr.cut_beta]
  apply congrArg (((argument.reindex map).inferAt env probe).bind)
  funext _
  have same := body.inferAt_reindex_subst (OrdinarySubstitution.single argument) map env probe
  rw [OrdinarySubstitution.reindex_single] at same
  exact same.symm


namespace MixedSubstitution

/-- Successive written mixed actions and their composite agree
in every target environment, without an alignment premise. -/
theorem act_compose (first : MixedSubstitution Γ Δ d e) (next : MixedSubstitution Δ Θ e f)
    (term : OpenExpr Γ family d) :
    (next.act (first.act term)).Same ((first.thenDo next).act term) := by
  let moved : OrdinarySubstitution Γ Δ f := OrdinarySubstitution.reindex first.ordinary next.cube
  refine OpenExpr.Same.trans
    (((term.reindex first.cube).reindex_subst first.ordinary next.cube).subst next.ordinary) ?_
  refine OpenExpr.Same.trans (((term.reindex_compose first.cube next.cube).subst moved).subst next.ordinary) ?_
  exact OpenExpr.Same.of_observe (fun env {_} probe =>
    (term.reindex (first.cube.thenDo next.cube)).inferAt_subst_compose moved next.ordinary env probe)

theorem act_assoc (first : MixedSubstitution Γ Δ d e) (middle : MixedSubstitution Δ Θ e f)
    (last : MixedSubstitution Θ Ξ f g) (term : OpenExpr Γ family d) :
    (((first.thenDo middle).thenDo last).act term).Same ((first.thenDo (middle.thenDo last)).act term) := by
  let before := (first.thenDo middle).thenDo last
  let after := first.thenDo (middle.thenDo last)
  have cubeEq : before.cube = after.cube := cube_compose first.cube middle.cube last.cube
  have entries (env : Environment Ξ g) :
      Environment.Same (OrdinarySubstitution.instantiate before.ordinary env)
        (OrdinarySubstitution.instantiate after.ordinary env) := by
    intro family name h probe
    exact (middle.act_compose last (first.ordinary name)).observe env probe
  change ((term.reindex before.cube).substVars before.ordinary).Same
    ((term.reindex after.cube).substVars after.ordinary)
  rw [cubeEq]
  exact OpenExpr.Same.subst_congr _ _ _ entries

theorem act_identity (term : OpenExpr Γ family d) :
    ((identity Γ d).act term).Same term :=
  OpenExpr.Same.of_observe (fun env {_} probe => inferAt_identity term env probe)

theorem identity_thenDo (morphism : MixedSubstitution Γ Δ d e) :
    (identity Γ d).thenDo morphism = morphism := by
  cases morphism
  rfl

theorem act_right_unit (morphism : MixedSubstitution Γ Δ d e) (term : OpenExpr Γ family d) :
    ((morphism.thenDo (identity Δ e)).act term).Same (morphism.act term) :=
  fun env {_} probe => related_trans (related_symm (morphism.act_compose (identity Δ e) term env probe))
    (act_identity (morphism.act term) env probe)

end MixedSubstitution

namespace IndependentEnvironmentExample

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat
private abbrev context := [numerals]

private def source : OpenExpr context numerals 0 :=
  .cut (.var .here) (.system () (.cons .top (.var .here) .nil))

private def partialEntry : Expr numerals 1 :=
  .system () (.cons (.literal 0 true) (.ordinary (.given 7)) .nil)

private def empty : Environment [] 1 := by
  intro family impossible
  cases impossible

private def environment : Environment context 1 := Environment.extend empty partialEntry

private def first : MixedSubstitution context context 0 1 :=
  ⟨CubeSub.weaken, OrdinarySubstitution.identity context 1⟩

private def next : MixedSubstitution context context 1 1 :=
  ⟨fun index => .literal index false, OrdinarySubstitution.identity context 1⟩

private def exposed : CubeSub 1 0 := fun _ => .top
private def hidden : CubeSub 1 0 := fun _ => .bottom

#guard (next.act (first.act source)).inferAt environment exposed == some 7
#guard ((first.thenDo next).act source).inferAt environment exposed == some 7
#guard ((next.act (first.act source)).inferAt environment hidden).isNone
#guard (((first.thenDo next).act source).inferAt environment hidden).isNone

/-- Both endpoints induce the same map back to the zero cube, yet
the independent environment is defined at only one endpoint. -/
theorem no_aligned_source (original : Environment context 0) :
    ¬ (first.thenDo next).Along original environment := by
  intro alignment
  have firstRead := alignment Variable.here exposed
  have nextRead := alignment Variable.here hidden
  have sameProbe : (first.thenDo next).cube.thenDo exposed = (first.thenDo next).cube.thenDo hidden :=
    funext (fun index => index.elim0)
  rw [sameProbe] at firstRead
  have disagree := firstRead.trans nextRead.symm
  change some (numerals.codes.denote (d := 0) 7) = none at disagree
  cases disagree

theorem independent_composition :
    (next.act (first.act source)).Same ((first.thenDo next).act source) :=
  first.act_compose next source

end IndependentEnvironmentExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
