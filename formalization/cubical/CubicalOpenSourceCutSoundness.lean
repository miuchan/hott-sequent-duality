import CubicalOpenSystemUnrestrictedMixed

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)

variable {Γ Δ Θ : List Family} {family binder : Family}

def OpenExpr.strictCutReduct (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) family d) :
    OpenExpr Γ family d :=
  .binary (checkedBody binder family) argument (body.substVars (OrdinarySubstitution.single argument))

/-- Both operands must elaborate. The committed literal code is
the checked code of the body. -/
theorem OpenExpr.checkedBody_infer (first : OpenExpr Γ binder d) (next : OpenExpr Γ family d)
    (env : Environment Γ d) (probe : CubeSub d e) :
    (OpenExpr.binary (checkedBody binder family) first next).inferAt env probe =
      (first.inferAt env probe).bind (fun _ => next.inferAt env probe) := by
  unfold OpenExpr.inferAt Expr.inferAt
  cases firstReady : (first.instantiate env).elaborate probe with
  | none => simp [OpenExpr.instantiate, Expr.elaborate, firstReady]
  | some checked =>
    cases nextReady : (next.instantiate env).elaborate probe with
    | none => simp [OpenExpr.instantiate, Expr.elaborate, firstReady, nextReady]
    | some found =>
      have exactCode : (Term.binary (checkedBody binder family) checked.program found.program).inferCode = some found.code := by
        simp [Term.inferCode, checked.accepted, found.accepted, checkedBody]
      simp [OpenExpr.instantiate, Expr.elaborate, firstReady, nextReady, certify_code exactCode]

/-- A principal source cut contracts to a strict binary check of the
actual argument and the capture-avoiding substituted body. -/
theorem OpenExpr.strictCut_same (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) family d) :
    (argument.cut body).Same (argument.strictCutReduct body) := by
  apply OpenExpr.Same.of_observe
  intro env e probe
  unfold OpenExpr.strictCutReduct
  rw [OpenExpr.cut_beta, OpenExpr.checkedBody_infer]
  cases argument.inferAt env probe <;> rfl

private theorem same_symm {first next : OpenExpr Γ family d} (same : first.Same next) : next.Same first :=
  OpenExpr.Same.of_observe (fun env {_} probe => (same.observe env probe).symm)

def OrdinarySubstitution.precompose (substitution : OrdinarySubstitution Δ Θ d) (rename : Renaming Γ Δ) :
    OrdinarySubstitution Γ Θ d :=
  fun {_} name => substitution (rename name)

private theorem precompose_lift (substitution : OrdinarySubstitution Δ Θ d) (rename : Renaming Γ Δ) (binder : Family) :
    (OrdinarySubstitution.precompose (substitution.lift binder) (rename.lift binder) :
      OrdinarySubstitution (binder :: Γ) (binder :: Θ) d) =
    (OrdinarySubstitution.lift (OrdinarySubstitution.precompose substitution rename) binder :
      OrdinarySubstitution (binder :: Γ) (binder :: Θ) d) := by
  funext family name
  cases name <;> rfl

private theorem precompose_weaken (substitution : OrdinarySubstitution Δ Θ d) (rename : Renaming Γ Δ) :
    (OrdinarySubstitution.precompose substitution.weakenDimension rename : OrdinarySubstitution Γ Θ (d+1)) =
      (OrdinarySubstitution.weakenDimension (OrdinarySubstitution.precompose substitution rename) :
        OrdinarySubstitution Γ Θ (d+1)) := rfl

mutual

/-- Applying a lexical rename before a simultaneous substitution is
literal precomposition of the typed variable lookup. -/
theorem OpenExpr.subst_after_rename : {Γ Δ Θ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (rename : Renaming Γ Δ) → (substitution : OrdinarySubstitution Δ Θ d) →
    (term.renameVars rename).substVars substitution = term.substVars (OrdinarySubstitution.precompose substitution rename)
  | _, _, _, _, _, .closed _, _, _ | _, _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, _, .unary _ child, rename, substitution => by
    simp only [OpenExpr.renameVars, OpenExpr.substVars, child.subst_after_rename rename substitution]
  | _, _, _, _, _, .binary _ left right, rename, substitution => by
    simp only [OpenExpr.renameVars, OpenExpr.substVars, left.subst_after_rename rename substitution,
      right.subst_after_rename rename substitution]
  | _, _, _, _, _, .compose _ cap sides, rename, substitution => by
    simp only [OpenExpr.renameVars, OpenExpr.substVars, cap.subst_after_rename rename substitution,
      sides.subst_after_rename rename substitution]
  | _, _, _, _, _, .system _ branches, rename, substitution => by
    simp only [OpenExpr.renameVars, OpenExpr.substVars, branches.subst_after_rename rename substitution]
  | _, _, _, _, _, @OpenExpr.cut _ binder _ _ arg body, rename, substitution => by
    simp only [OpenExpr.renameVars, OpenExpr.substVars, arg.subst_after_rename rename substitution,
      body.subst_after_rename (rename.lift binder) (substitution.lift binder), precompose_lift]

theorem OpenLines.subst_after_rename : {Γ Δ Θ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → (rename : Renaming Γ Δ) → (substitution : OrdinarySubstitution Δ Θ d) →
    (sides.renameVars rename).substVars substitution = sides.substVars (OrdinarySubstitution.precompose substitution rename)
  | _, _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, _, .cons _ body tail, rename, substitution => by
    simp only [OpenLines.renameVars, OpenLines.substVars,
      body.subst_after_rename rename substitution.weakenDimension, tail.subst_after_rename rename substitution,
      precompose_weaken]

theorem OpenPoints.subst_after_rename : {Γ Δ Θ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (rename : Renaming Γ Δ) → (substitution : OrdinarySubstitution Δ Θ d) →
    (points.renameVars rename).substVars substitution = points.substVars (OrdinarySubstitution.precompose substitution rename)
  | _, _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, _, .cons _ body tail, rename, substitution => by
    simp only [OpenPoints.renameVars, OpenPoints.substVars, body.subst_after_rename rename substitution,
      tail.subst_after_rename rename substitution]

end

/-- The two orders of instantiating the fresh variable have
literally identical simultaneous replacement tables. -/
theorem OrdinarySubstitution.lift_thenDo_single (substitution : OrdinarySubstitution Γ Δ d)
    (argument : OpenExpr Γ binder d) :
    (OrdinarySubstitution.thenDo (substitution.lift binder)
      (OrdinarySubstitution.single (argument.substVars substitution)) : OrdinarySubstitution (binder :: Γ) Δ d) =
      (OrdinarySubstitution.thenDo (OrdinarySubstitution.single argument) substitution :
        OrdinarySubstitution (binder :: Γ) Δ d) := by
  funext family name
  cases name with
  | here => rfl
  | there old =>
    change (((substitution old).renameVars (Renaming.shift Δ binder)).substVars
      (OrdinarySubstitution.single (argument.substVars substitution))) = substitution old
    rw [OpenExpr.subst_after_rename]
    exact (substitution old).subst_identity


/-- Reindexing a principal source redex leaves an actual redex. Its
direct reduct agrees with the reindexed original reduct at all probes. -/
theorem OpenExpr.strictCutReduct_reindex (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) family d)
    (map : CubeSub d e) :
    ((argument.strictCutReduct body).reindex map).Same
      ((argument.reindex map).strictCutReduct (body.reindex map)) := by
  have related := body.reindex_subst (OrdinarySubstitution.single argument) map
  rw [OrdinarySubstitution.reindex_single] at related
  exact OpenExpr.Same.binary (checkedBody binder family) (.refl (argument.reindex map)) related

theorem OpenExpr.strictCut_same_reindex (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) family d)
    (map : CubeSub d e) :
    ((argument.cut body).reindex map).Same ((argument.strictCutReduct body).reindex map) :=
  (OpenExpr.strictCut_same (argument.reindex map) (body.reindex map)).trans
    (same_symm (argument.strictCutReduct_reindex body map))

/-- A simultaneous ordinary substitution leaves a cut redex. The
substituted reduct and its direct residual use the same composed
replacement table, even under bound composition sides. -/
theorem OpenExpr.strictCutReduct_subst (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) family d)
    (substitution : OrdinarySubstitution Γ Δ d) :
    ((argument.strictCutReduct body).substVars substitution).Same
      ((argument.substVars substitution).strictCutReduct (body.substVars (substitution.lift binder))) := by
  apply OpenExpr.Same.binary (checkedBody binder family) (.refl (argument.substVars substitution))
  apply OpenExpr.Same.of_observe
  intro env e probe
  have shifted := body.inferAt_subst_compose (substitution.lift binder)
    (OrdinarySubstitution.single (argument.substVars substitution)) env probe
  rw [OrdinarySubstitution.lift_thenDo_single substitution argument] at shifted
  exact (body.inferAt_subst_compose (OrdinarySubstitution.single argument) substitution env probe).trans shifted.symm

def MixedSubstitution.liftOrdinary (morphism : MixedSubstitution Γ Δ d e) (binder : Family) :
    MixedSubstitution (binder :: Γ) (binder :: Δ) d e :=
  ⟨morphism.cube, OrdinarySubstitution.lift morphism.ordinary binder⟩

/-- The direct principal step of the transported redex and the
transported original reduct agree for independently supplied target
arguments. The transported source is still a literal strict cut. -/
theorem OpenExpr.strictCutReduct_mixed (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) family d)
    (morphism : MixedSubstitution Γ Δ d e) :
    (morphism.act (argument.strictCutReduct body)).Same
      ((morphism.act argument).strictCutReduct ((morphism.liftOrdinary binder).act body)) :=
  ((argument.strictCutReduct_reindex body morphism.cube).subst morphism.ordinary).trans
    ((argument.reindex morphism.cube).strictCutReduct_subst (body.reindex morphism.cube) morphism.ordinary)

theorem OpenExpr.strictCut_same_mixed (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) family d)
    (morphism : MixedSubstitution Γ Δ d e) :
    (morphism.act (argument.cut body)).Same (morphism.act (argument.strictCutReduct body)) :=
  (argument.strictCut_same_reindex body morphism.cube).subst morphism.ordinary

private theorem instantiate_single_same {first next : OpenExpr Γ binder d} (arguments : first.Same next)
    (env : Environment Γ d) :
    Environment.Same (OrdinarySubstitution.instantiate (OrdinarySubstitution.single first) env)
      (OrdinarySubstitution.instantiate (OrdinarySubstitution.single next) env) := by
  intro family name e probe
  cases name with
  | here => exact arguments.observe env probe
  | there _ => rfl

/-- Replacing the argument changes every copy in the body, including
copies under guards or either kind of binder. The semantic comparison
uses the same replacement environment for all occurrences. -/
theorem OpenExpr.strictCutReduct_congr {first next : OpenExpr Γ binder d}
    {before after : OpenExpr (binder :: Γ) family d} (arguments : first.Same next) (bodies : before.Same after) :
    (first.strictCutReduct before).Same (next.strictCutReduct after) :=
  OpenExpr.Same.binary (checkedBody binder family) arguments
    ((bodies.subst (OrdinarySubstitution.single first)).trans
      (OpenExpr.Same.subst_congr after (OrdinarySubstitution.single first) (OrdinarySubstitution.single next)
        (instantiate_single_same arguments)))


def Renaming.thenDo (first : Renaming Γ Δ) (next : Renaming Δ Θ) : Renaming Γ Θ :=
  fun {_} name => next (first name)

private theorem rename_thenDo_lift (first : Renaming Γ Δ) (next : Renaming Δ Θ) (binder : Family) :
    (Renaming.thenDo (first.lift binder) (next.lift binder) : Renaming (binder :: Γ) (binder :: Θ)) =
      (Renaming.lift (Renaming.thenDo first next) binder : Renaming (binder :: Γ) (binder :: Θ)) := by
  funext family name
  cases name <;> rfl

mutual

theorem OpenExpr.renameVars_thenDo : {Γ Δ Θ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (first : Renaming Γ Δ) → (next : Renaming Δ Θ) →
    (term.renameVars first).renameVars next = term.renameVars (Renaming.thenDo first next)
  | _, _, _, _, _, .closed _, _, _ | _, _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, _, .unary _ child, first, next =>
    by simp only [OpenExpr.renameVars, child.renameVars_thenDo first next]
  | _, _, _, _, _, .binary _ left right, first, next =>
    by simp only [OpenExpr.renameVars, left.renameVars_thenDo first next, right.renameVars_thenDo first next]
  | _, _, _, _, _, .compose _ cap sides, first, next =>
    by simp only [OpenExpr.renameVars, cap.renameVars_thenDo first next, sides.renameVars_thenDo first next]
  | _, _, _, _, _, .system _ points, first, next =>
    by simp only [OpenExpr.renameVars, points.renameVars_thenDo first next]
  | _, _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, first, next =>
    by simp only [OpenExpr.renameVars, argument.renameVars_thenDo first next,
      body.renameVars_thenDo (first.lift binder) (next.lift binder), rename_thenDo_lift]

theorem OpenLines.renameVars_thenDo : {Γ Δ Θ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → (first : Renaming Γ Δ) → (next : Renaming Δ Θ) →
    (sides.renameVars first).renameVars next = sides.renameVars (Renaming.thenDo first next)
  | _, _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, _, .cons _ line tail, first, next =>
    by simp only [OpenLines.renameVars, line.renameVars_thenDo first next, tail.renameVars_thenDo first next]

theorem OpenPoints.renameVars_thenDo : {Γ Δ Θ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (first : Renaming Γ Δ) → (next : Renaming Δ Θ) →
    (points.renameVars first).renameVars next = points.renameVars (Renaming.thenDo first next)
  | _, _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, _, .cons _ body tail, first, next =>
    by simp only [OpenPoints.renameVars, body.renameVars_thenDo first next, tail.renameVars_thenDo first next]

end

def OrdinarySubstitution.postcompose (substitution : OrdinarySubstitution Γ Δ d) (rename : Renaming Δ Θ) :
    OrdinarySubstitution Γ Θ d :=
  fun {_} name => (substitution name).renameVars rename

private theorem postcompose_lift (substitution : OrdinarySubstitution Γ Δ d) (rename : Renaming Δ Θ) (binder : Family) :
    (OrdinarySubstitution.postcompose (substitution.lift binder) (rename.lift binder) :
      OrdinarySubstitution (binder :: Γ) (binder :: Θ) d) =
      (OrdinarySubstitution.lift (OrdinarySubstitution.postcompose substitution rename) binder :
        OrdinarySubstitution (binder :: Γ) (binder :: Θ) d) := by
  funext family name
  cases name with
  | here => rfl
  | there old =>
    change (((substitution old).renameVars (Renaming.shift Δ binder)).renameVars (rename.lift binder)) =
      (((substitution old).renameVars rename).renameVars (Renaming.shift Θ binder))
    rw [OpenExpr.renameVars_thenDo, OpenExpr.renameVars_thenDo]
    rfl

private theorem postcompose_weaken (substitution : OrdinarySubstitution Γ Δ d) (rename : Renaming Δ Θ) :
    (OrdinarySubstitution.postcompose substitution.weakenDimension rename : OrdinarySubstitution Γ Θ (d+1)) =
      (OrdinarySubstitution.weakenDimension (OrdinarySubstitution.postcompose substitution rename) :
        OrdinarySubstitution Γ Θ (d+1)) := by
  funext family name
  exact ((substitution name).reindex_renameVars rename CubeSub.weaken).symm

mutual

theorem OpenExpr.rename_after_subst : {Γ Δ Θ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) → (rename : Renaming Δ Θ) →
    (term.substVars substitution).renameVars rename = term.substVars (OrdinarySubstitution.postcompose substitution rename)
  | _, _, _, _, _, .closed _, _, _ | _, _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, _, .unary _ child, substitution, rename =>
    by simp only [OpenExpr.substVars, OpenExpr.renameVars, child.rename_after_subst substitution rename]
  | _, _, _, _, _, .binary _ left right, substitution, rename =>
    by simp only [OpenExpr.substVars, OpenExpr.renameVars, left.rename_after_subst substitution rename,
      right.rename_after_subst substitution rename]
  | _, _, _, _, _, .compose _ cap sides, substitution, rename =>
    by simp only [OpenExpr.substVars, OpenExpr.renameVars, cap.rename_after_subst substitution rename,
      sides.rename_after_subst substitution rename]
  | _, _, _, _, _, .system _ points, substitution, rename =>
    by simp only [OpenExpr.substVars, OpenExpr.renameVars, points.rename_after_subst substitution rename]
  | _, _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, substitution, rename =>
    by simp only [OpenExpr.substVars, OpenExpr.renameVars, argument.rename_after_subst substitution rename,
      body.rename_after_subst (substitution.lift binder) (rename.lift binder), postcompose_lift]

theorem OpenLines.rename_after_subst : {Γ Δ Θ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) → (rename : Renaming Δ Θ) →
    (sides.substVars substitution).renameVars rename = sides.substVars (OrdinarySubstitution.postcompose substitution rename)
  | _, _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, _, .cons _ line tail, substitution, rename =>
    by simp only [OpenLines.substVars, OpenLines.renameVars,
      line.rename_after_subst substitution.weakenDimension rename, tail.rename_after_subst substitution rename,
      postcompose_weaken]

theorem OpenPoints.rename_after_subst : {Γ Δ Θ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) → (rename : Renaming Δ Θ) →
    (points.substVars substitution).renameVars rename = points.substVars (OrdinarySubstitution.postcompose substitution rename)
  | _, _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, _, .cons _ body tail, substitution, rename =>
    by simp only [OpenPoints.substVars, OpenPoints.renameVars,
      body.rename_after_subst substitution rename, tail.rename_after_subst substitution rename]

end

/-- Lexical renaming literally commutes with the principal reduct,
including the written terms under guarded sides. -/
theorem OpenExpr.strictCutReduct_renameVars (argument : OpenExpr Γ binder d)
    (body : OpenExpr (binder :: Γ) family d) (rename : Renaming Γ Δ) :
    (argument.strictCutReduct body).renameVars rename =
      (argument.renameVars rename).strictCutReduct (body.renameVars (rename.lift binder)) := by
  have copies :
      (OrdinarySubstitution.postcompose (OrdinarySubstitution.single argument) rename :
        OrdinarySubstitution (binder :: Γ) Δ d) =
      (OrdinarySubstitution.precompose (OrdinarySubstitution.single (argument.renameVars rename))
        (rename.lift binder) : OrdinarySubstitution (binder :: Γ) Δ d) := by
    funext family name
    cases name <;> rfl
  simp only [OpenExpr.strictCutReduct, OpenExpr.renameVars, body.rename_after_subst, body.subst_after_rename, copies]


namespace StrictCutExample

open ComposedKanInference.Example (discreteFamily)

private abbrev flags := discreteFamily Bool
private abbrev numerals := discreteFamily Nat

private def decode (flag : Bool) : Nat := if flag then 7 else 3

private def readFlag : Unary flags numerals where
  value := ⟨fun entry => ⟨(), decode entry.2⟩, fun _ _ => rfl⟩
  code := decode
  sound _ := rfl

private def argument : OpenExpr [flags] flags 1 :=
  .system () (.cons (.literal 0 true) (.var .here) .nil)

private def body : OpenExpr [flags, flags] numerals 1 :=
  .compose () (.unary readFlag (.var .here))
    (.cons (.literal 0 true) (.system ()
      (.cons (.literal 1 true) (.unary readFlag (.var .here)) .nil)) .nil)

private def constantBody : OpenExpr [flags, flags] numerals 1 :=
  .closed (.ordinary (.given 7))

private def empty {d : Nat} : Environment [] d := by
  intro family impossible
  cases impossible

private def env : Environment [flags] 1 :=
  Environment.extend empty (.ordinary (.given true))

private def exposed : CubeSub 1 0 := fun _ => .top
private def hidden : CubeSub 1 0 := fun _ => .bottom

private def closing : OrdinarySubstitution [flags] [] 0 := by
  intro family name
  cases name with
  | here => exact .closed (.ordinary (.given true))
  | there impossible => cases impossible

private def mixed : MixedSubstitution [flags] [] 1 0 := ⟨exposed, closing⟩

#guard (argument.cut body).inferAt env exposed == some 7
#guard (argument.strictCutReduct body).inferAt env exposed == some 7
#guard ((argument.strictCutReduct constantBody).inferAt env hidden).isNone
#guard (mixed.act (argument.strictCutReduct body)).inferAt empty CubeSub.identity == some 7
#guard ((mixed.act argument).strictCutReduct ((mixed.liftOrdinary flags).act body)).inferAt
  empty CubeSub.identity == some 7

theorem checked_mixed_residual :
    (mixed.act (argument.strictCutReduct body)).Same
      ((mixed.act argument).strictCutReduct ((mixed.liftOrdinary flags).act body)) :=
  argument.strictCutReduct_mixed body mixed

end StrictCutExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
