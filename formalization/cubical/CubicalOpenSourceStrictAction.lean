import CubicalOpenSourceCutDuplication

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub Dimension)
open SimpleFunctions (ReductionPath)

universe u

variable {Γ Δ Θ : List Family} {family binder : Family}

/-- Literal composition is required at the written datum, rather
than assumed for every reifier admitted by the semantic interface. -/
def LiteralCubeAction {Data : Nat → Type u}
    (act : {d e : Nat} → Data d → CubeSub d e → Data e) (value : Data d) : Prop :=
  ∀ {e f} (first : CubeSub d e) (next : CubeSub e f),
    act (act value first) next = act value (first.thenDo next)

theorem LiteralCubeAction.restrict {Data : Nat → Type u}
    {act : {d e : Nat} → Data d → CubeSub d e → Data e} {value : Data d}
    (strict : LiteralCubeAction act value) (map : CubeSub d e) :
    LiteralCubeAction act (act value map) := by
  intro f g first next
  rw [strict map first, strict (map.thenDo first) next, strict map (first.thenDo next), cube_compose]

mutual

def OpenExpr.Strict : {Γ : List Family} → {family : Family} → {d : Nat} → OpenExpr Γ family d → Prop
  | _, _, _, .closed term => LiteralCubeAction Expr.reindex term
  | _, _, _, .var _ => True
  | _, _, _, .unary _ inside => inside.Strict
  | _, _, _, .binary _ left right => left.Strict ∧ right.Strict
  | _, family, _, .compose base cap sides =>
    LiteralCubeAction family.context.rename base ∧ cap.Strict ∧ sides.Strict
  | _, family, _, .system base branches => LiteralCubeAction family.context.rename base ∧ branches.Strict
  | _, _, _, .cut argument body => argument.Strict ∧ body.Strict

def OpenLines.Strict : {Γ : List Family} → {family : Family} → {d : Nat} → OpenLines Γ family d → Prop
  | _, _, _, .nil => True
  | _, _, _, .cons _ line tail => line.Strict ∧ tail.Strict

def OpenPoints.Strict : {Γ : List Family} → {family : Family} → {d : Nat} → OpenPoints Γ family d → Prop
  | _, _, _, .nil => True
  | _, _, _, .cons _ branch tail => branch.Strict ∧ tail.Strict

end

mutual

theorem OpenExpr.strict_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → term.Strict → (map : CubeSub d e) → (term.reindex map).Strict
  | _, _, _, _, .closed _, strict, map => LiteralCubeAction.restrict strict map
  | _, _, _, _, .var _, _, _ => True.intro
  | _, _, _, _, .unary _ child, strict, map => child.strict_reindex strict map
  | _, _, _, _, .binary _ left right, strict, map =>
    ⟨left.strict_reindex strict.1 map, right.strict_reindex strict.2 map⟩
  | _, _, _, _, .compose _ cap sides, strict, map =>
    ⟨LiteralCubeAction.restrict strict.1 map.lift, cap.strict_reindex strict.2.1 map,
      sides.strict_reindex strict.2.2 map⟩
  | _, _, _, _, .system _ branches, strict, map =>
    ⟨LiteralCubeAction.restrict strict.1 map, branches.strict_reindex strict.2 map⟩
  | _, _, _, _, .cut argument body, strict, map =>
    ⟨argument.strict_reindex strict.1 map, body.strict_reindex strict.2 map⟩

theorem OpenLines.strict_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (sides : OpenLines Γ family d) → sides.Strict → (map : CubeSub d e) → (sides.reindex map).Strict
  | _, _, _, _, .nil, _, _ => True.intro
  | _, _, _, _, .cons _ line tail, strict, map =>
    ⟨line.strict_reindex strict.1 map.lift, tail.strict_reindex strict.2 map⟩

theorem OpenPoints.strict_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → points.Strict → (map : CubeSub d e) → (points.reindex map).Strict
  | _, _, _, _, .nil, _, _ => True.intro
  | _, _, _, _, .cons _ branch tail, strict, map =>
    ⟨branch.strict_reindex strict.1 map, tail.strict_reindex strict.2 map⟩

end

mutual

theorem OpenExpr.strict_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → term.Strict → (rename : Renaming Γ Δ) → (term.renameVars rename).Strict
  | _, _, _, _, .closed _, strict, _ => strict
  | _, _, _, _, .var _, _, _ => True.intro
  | _, _, _, _, .unary _ child, strict, rename => child.strict_rename strict rename
  | _, _, _, _, .binary _ left right, strict, rename =>
    ⟨left.strict_rename strict.1 rename, right.strict_rename strict.2 rename⟩
  | _, _, _, _, .compose _ cap sides, strict, rename =>
    ⟨strict.1, cap.strict_rename strict.2.1 rename, sides.strict_rename strict.2.2 rename⟩
  | _, _, _, _, .system _ branches, strict, rename => ⟨strict.1, branches.strict_rename strict.2 rename⟩
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, strict, rename =>
    ⟨argument.strict_rename strict.1 rename, body.strict_rename strict.2 (rename.lift binder)⟩

theorem OpenLines.strict_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → sides.Strict → (rename : Renaming Γ Δ) → (sides.renameVars rename).Strict
  | _, _, _, _, .nil, _, _ => True.intro
  | _, _, _, _, .cons _ line tail, strict, rename => ⟨line.strict_rename strict.1 rename, tail.strict_rename strict.2 rename⟩

theorem OpenPoints.strict_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → points.Strict → (rename : Renaming Γ Δ) → (points.renameVars rename).Strict
  | _, _, _, _, .nil, _, _ => True.intro
  | _, _, _, _, .cons _ branch tail, strict, rename =>
    ⟨branch.strict_rename strict.1 rename, tail.strict_rename strict.2 rename⟩

end

mutual

theorem OpenExpr.reindex_compose_literal : {Γ : List Family} → {family : Family} → {d e f : Nat} →
    (term : OpenExpr Γ family d) → term.Strict → (first : CubeSub d e) → (next : CubeSub e f) →
    (term.reindex first).reindex next = term.reindex (first.thenDo next)
  | _, _, _, _, _, .closed _, strict, first, next => congrArg OpenExpr.closed (strict first next)
  | _, _, _, _, _, .var _, _, _, _ => rfl
  | _, _, _, _, _, .unary _ child, strict, first, next => by
    simp only [OpenExpr.reindex, child.reindex_compose_literal strict first next]
  | _, _, _, _, _, .binary _ left right, strict, first, next => by
    simp only [OpenExpr.reindex, left.reindex_compose_literal strict.1 first next,
      right.reindex_compose_literal strict.2 first next]
  | _, _, _, _, _, .compose _ cap sides, strict, first, next => by
    have baseEq := strict.1 first.lift next.lift
    rw [CubeSub.lift_compose] at baseEq
    simp only [OpenExpr.reindex, baseEq, cap.reindex_compose_literal strict.2.1 first next,
      sides.reindex_compose_literal strict.2.2 first next]
  | _, _, _, _, _, .system _ branches, strict, first, next => by
    simp only [OpenExpr.reindex, strict.1 first next, branches.reindex_compose_literal strict.2 first next]
  | _, _, _, _, _, .cut argument body, strict, first, next => by
    simp only [OpenExpr.reindex, argument.reindex_compose_literal strict.1 first next,
      body.reindex_compose_literal strict.2 first next]

theorem OpenLines.reindex_compose_literal : {Γ : List Family} → {family : Family} → {d e f : Nat} →
    (sides : OpenLines Γ family d) → sides.Strict → (first : CubeSub d e) → (next : CubeSub e f) →
    (sides.reindex first).reindex next = sides.reindex (first.thenDo next)
  | _, _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, _, .cons guard line tail, strict, first, next => by
    have lineEq := line.reindex_compose_literal strict.1 first.lift next.lift
    rw [CubeSub.lift_compose] at lineEq
    simp only [OpenLines.reindex, Dimension.subst_compose, lineEq, tail.reindex_compose_literal strict.2 first next]

theorem OpenPoints.reindex_compose_literal : {Γ : List Family} → {family : Family} → {d e f : Nat} →
    (points : OpenPoints Γ family d) → points.Strict → (first : CubeSub d e) → (next : CubeSub e f) →
    (points.reindex first).reindex next = points.reindex (first.thenDo next)
  | _, _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, _, .cons guard branch tail, strict, first, next => by
    simp only [OpenPoints.reindex, Dimension.subst_compose, branch.reindex_compose_literal strict.1 first next,
      tail.reindex_compose_literal strict.2 first next]

end


abbrev OrdinarySubstitution.Strict (substitution : OrdinarySubstitution Γ Δ d) : Prop :=
  ∀ {family} (name : Variable Γ family), (substitution name).Strict

theorem OrdinarySubstitution.strict_lift {substitution : OrdinarySubstitution Γ Δ d}
    (strict : OrdinarySubstitution.Strict substitution) (binder : Family) :
    OrdinarySubstitution.Strict (substitution.lift binder) := by
  intro family name
  cases name with
  | here => exact True.intro
  | there old => exact (substitution old).strict_rename (strict old) (Renaming.shift Δ binder)

theorem OrdinarySubstitution.strict_weaken {substitution : OrdinarySubstitution Γ Δ d}
    (strict : OrdinarySubstitution.Strict substitution) :
    OrdinarySubstitution.Strict substitution.weakenDimension :=
  fun {_} name => (substitution name).strict_reindex (strict name) CubeSub.weaken

theorem OrdinarySubstitution.strict_single {argument : OpenExpr Γ binder d} (strict : argument.Strict) :
    OrdinarySubstitution.Strict (OrdinarySubstitution.single argument) := by
  intro family name
  cases name with
  | here => exact strict
  | there _ => exact True.intro

mutual

theorem OpenExpr.strict_subst : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → term.Strict →
    (substitution : OrdinarySubstitution Γ Δ d) → OrdinarySubstitution.Strict substitution →
    (term.substVars substitution).Strict
  | _, _, _, _, .closed _, strict, _, _ => strict
  | _, _, _, _, .var name, _, _, strict => strict name
  | _, _, _, _, .unary _ child, strict, substitution, source =>
    child.strict_subst strict substitution source
  | _, _, _, _, .binary _ left right, strict, substitution, source =>
    ⟨left.strict_subst strict.1 substitution source, right.strict_subst strict.2 substitution source⟩
  | _, _, _, _, .compose _ cap sides, strict, substitution, source =>
    ⟨strict.1, cap.strict_subst strict.2.1 substitution source, sides.strict_subst strict.2.2 substitution source⟩
  | _, _, _, _, .system _ branches, strict, substitution, source =>
    ⟨strict.1, branches.strict_subst strict.2 substitution source⟩
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, strict, substitution, source =>
    ⟨argument.strict_subst strict.1 substitution source,
      body.strict_subst strict.2 (substitution.lift binder) (OrdinarySubstitution.strict_lift source binder)⟩

theorem OpenLines.strict_subst : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → sides.Strict →
    (substitution : OrdinarySubstitution Γ Δ d) → OrdinarySubstitution.Strict substitution →
    (sides.substVars substitution).Strict
  | _, _, _, _, .nil, _, _, _ => True.intro
  | _, _, _, _, .cons _ line tail, strict, substitution, source =>
    ⟨line.strict_subst strict.1 substitution.weakenDimension (OrdinarySubstitution.strict_weaken source),
      tail.strict_subst strict.2 substitution source⟩

theorem OpenPoints.strict_subst : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → points.Strict →
    (substitution : OrdinarySubstitution Γ Δ d) → OrdinarySubstitution.Strict substitution →
    (points.substVars substitution).Strict
  | _, _, _, _, .nil, _, _, _ => True.intro
  | _, _, _, _, .cons _ branch tail, strict, substitution, source =>
    ⟨branch.strict_subst strict.1 substitution source, tail.strict_subst strict.2 substitution source⟩

end

private theorem weaken_reindex_literal (substitution : OrdinarySubstitution Γ Δ d)
    (strict : OrdinarySubstitution.Strict substitution) (map : CubeSub d e) :
    (OrdinarySubstitution.reindex substitution.weakenDimension map.lift : OrdinarySubstitution Γ Δ (e+1)) =
      (OrdinarySubstitution.weakenDimension (OrdinarySubstitution.reindex substitution map) :
        OrdinarySubstitution Γ Δ (e+1)) := by
  funext family name
  change (((substitution name).reindex CubeSub.weaken).reindex map.lift) =
    (((substitution name).reindex map).reindex CubeSub.weaken)
  rw [(substitution name).reindex_compose_literal (strict name),
    (substitution name).reindex_compose_literal (strict name)]
  rfl

mutual

/-- With strict replacements, the two orders of ordinary substitution
and signed reindexing agree as written terms. -/
theorem OpenExpr.reindex_subst_literal : {Γ Δ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    OrdinarySubstitution.Strict substitution → (map : CubeSub d e) →
    (term.substVars substitution).reindex map = (term.reindex map).substVars (OrdinarySubstitution.reindex substitution map)
  | _, _, _, _, _, .closed _, _, _, _ | _, _, _, _, _, .var _, _, _, _ => rfl
  | _, _, _, _, _, .unary _ child, substitution, strict, map => by
    simp only [OpenExpr.substVars, OpenExpr.reindex, child.reindex_subst_literal substitution strict map]
  | _, _, _, _, _, .binary _ left right, substitution, strict, map => by
    simp only [OpenExpr.substVars, OpenExpr.reindex, left.reindex_subst_literal substitution strict map,
      right.reindex_subst_literal substitution strict map]
  | _, _, _, _, _, .compose _ cap sides, substitution, strict, map => by
    simp only [OpenExpr.substVars, OpenExpr.reindex, cap.reindex_subst_literal substitution strict map,
      sides.reindex_subst_literal substitution strict map]
  | _, _, _, _, _, .system _ branches, substitution, strict, map => by
    simp only [OpenExpr.substVars, OpenExpr.reindex, branches.reindex_subst_literal substitution strict map]
  | _, _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, substitution, strict, map => by
    simp only [OpenExpr.substVars, OpenExpr.reindex, argument.reindex_subst_literal substitution strict map,
      body.reindex_subst_literal (substitution.lift binder) (OrdinarySubstitution.strict_lift strict binder) map,
      OrdinarySubstitution.reindex_lift]

theorem OpenLines.reindex_subst_literal : {Γ Δ : List Family} → {family : Family} → {d e : Nat} →
    (sides : OpenLines Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    OrdinarySubstitution.Strict substitution → (map : CubeSub d e) →
    (sides.substVars substitution).reindex map = (sides.reindex map).substVars (OrdinarySubstitution.reindex substitution map)
  | _, _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, _, .cons _ line tail, substitution, strict, map => by
    simp only [OpenLines.substVars, OpenLines.reindex,
      line.reindex_subst_literal substitution.weakenDimension (OrdinarySubstitution.strict_weaken strict) map.lift,
      weaken_reindex_literal substitution strict map, tail.reindex_subst_literal substitution strict map]

theorem OpenPoints.reindex_subst_literal : {Γ Δ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    OrdinarySubstitution.Strict substitution → (map : CubeSub d e) →
    (points.substVars substitution).reindex map = (points.reindex map).substVars (OrdinarySubstitution.reindex substitution map)
  | _, _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, _, .cons _ branch tail, substitution, strict, map => by
    simp only [OpenPoints.substVars, OpenPoints.reindex, branch.reindex_subst_literal substitution strict map,
      tail.reindex_subst_literal substitution strict map]

end

theorem OpenExpr.strictCutReduct_reindex_literal (argument : OpenExpr Γ binder d)
    (body : OpenExpr (binder :: Γ) family d) (strict : argument.Strict) (map : CubeSub d e) :
    (argument.strictCutReduct body).reindex map =
      (argument.reindex map).strictCutReduct (body.reindex map) := by
  simp only [OpenExpr.strictCutReduct, OpenExpr.reindex,
    body.reindex_subst_literal (OrdinarySubstitution.single argument) (OrdinarySubstitution.strict_single strict) map,
    OrdinarySubstitution.reindex_single]


mutual

/-- In the strict fragment, contextual source steps survive an
arbitrary signed substitution as literal source steps. -/
theorem SourceCutStep.reindex_literal : ∀ {Γ family d e} {first next : OpenExpr Γ family d},
    SourceCutStep first next → first.Strict → (map : CubeSub d e) →
    SourceCutStep (first.reindex map) (next.reindex map)
  | _, _, _, _, _, _, .principal argument body, strict, map => by
    rw [argument.strictCutReduct_reindex_literal body strict.1 map]
    exact .principal (argument.reindex map) (body.reindex map)
  | _, _, _, _, _, _, .unary rule inside, strict, map => .unary rule (inside.reindex_literal strict map)
  | _, _, _, _, _, _, .binaryLeft rule right inside, strict, map =>
    .binaryLeft rule (right.reindex map) (inside.reindex_literal strict.1 map)
  | _, _, _, _, _, _, .binaryRight rule left inside, strict, map =>
    .binaryRight rule (left.reindex map) (inside.reindex_literal strict.2 map)
  | _, family, _, _, _, _, .cap base sides inside, strict, map =>
    .cap (family.context.rename base map.lift) (sides.reindex map) (inside.reindex_literal strict.2.1 map)
  | _, family, _, _, _, _, .sides base cap inside, strict, map =>
    .sides (family.context.rename base map.lift) (cap.reindex map) (inside.reindex_literal strict.2.2 map)
  | _, family, _, _, _, _, .points base inside, strict, map =>
    .points (family.context.rename base map) (inside.reindex_literal strict.2 map)
  | _, _, _, _, _, _, .cutArgument body inside, strict, map =>
    .cutArgument (body.reindex map) (inside.reindex_literal strict.1 map)
  | _, _, _, _, _, _, .cutBody argument inside, strict, map =>
    .cutBody (argument.reindex map) (inside.reindex_literal strict.2 map)

theorem SourceLineCutStep.reindex_literal : ∀ {Γ family d e} {first next : OpenLines Γ family d},
    SourceLineCutStep first next → first.Strict → (map : CubeSub d e) →
    SourceLineCutStep (first.reindex map) (next.reindex map)
  | _, _, _, _, _, _, .head guard tail inside, strict, map =>
    .head (guard.subst map) (tail.reindex map) (inside.reindex_literal strict.1 map.lift)
  | _, _, _, _, _, _, .tail guard body inside, strict, map =>
    .tail (guard.subst map) (body.reindex map.lift) (inside.reindex_literal strict.2 map)

theorem SourcePointCutStep.reindex_literal : ∀ {Γ family d e} {first next : OpenPoints Γ family d},
    SourcePointCutStep first next → first.Strict → (map : CubeSub d e) →
    SourcePointCutStep (first.reindex map) (next.reindex map)
  | _, _, _, _, _, _, .head guard tail inside, strict, map =>
    .head (guard.subst map) (tail.reindex map) (inside.reindex_literal strict.1 map)
  | _, _, _, _, _, _, .tail guard branch inside, strict, map =>
    .tail (guard.subst map) (branch.reindex map) (inside.reindex_literal strict.2 map)

end

mutual

theorem SourceCutStep.strict_target : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceCutStep first next → first.Strict → next.Strict
  | _, _, _, _, _, .principal argument body, strict =>
    ⟨strict.1, body.strict_subst strict.2 (OrdinarySubstitution.single argument)
      (OrdinarySubstitution.strict_single strict.1)⟩
  | _, _, _, _, _, .unary _ inside, strict => inside.strict_target strict
  | _, _, _, _, _, .binaryLeft _ _ inside, strict => ⟨inside.strict_target strict.1, strict.2⟩
  | _, _, _, _, _, .binaryRight _ _ inside, strict => ⟨strict.1, inside.strict_target strict.2⟩
  | _, _, _, _, _, .cap _ _ inside, strict => ⟨strict.1, inside.strict_target strict.2.1, strict.2.2⟩
  | _, _, _, _, _, .sides _ _ inside, strict => ⟨strict.1, strict.2.1, inside.strict_target strict.2.2⟩
  | _, _, _, _, _, .points _ inside, strict => ⟨strict.1, inside.strict_target strict.2⟩
  | _, _, _, _, _, .cutArgument _ inside, strict => ⟨inside.strict_target strict.1, strict.2⟩
  | _, _, _, _, _, .cutBody _ inside, strict => ⟨strict.1, inside.strict_target strict.2⟩

theorem SourceLineCutStep.strict_target : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineCutStep first next → first.Strict → next.Strict
  | _, _, _, _, _, .head _ _ inside, strict => ⟨inside.strict_target strict.1, strict.2⟩
  | _, _, _, _, _, .tail _ _ inside, strict => ⟨strict.1, inside.strict_target strict.2⟩

theorem SourcePointCutStep.strict_target : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointCutStep first next → first.Strict → next.Strict
  | _, _, _, _, _, .head _ _ inside, strict => ⟨inside.strict_target strict.1, strict.2⟩
  | _, _, _, _, _, .tail _ _ inside, strict => ⟨strict.1, inside.strict_target strict.2⟩

end

theorem SignedStages.transport_strict_step : {d e : Nat} → (maps : SignedStages d e) →
    {first next : OpenExpr Γ family d} → SourceCutStep first next → first.Strict →
    SourceCutStep (maps.apply first) (maps.apply next)
  | _, _, .nil, _, _, move, _ => move
  | _, _, .cons map rest, first, _, move, strict =>
    rest.transport_strict_step (move.reindex_literal strict map) (first.strict_reindex strict map)

theorem SourceCutStep.stable_of_strict {first next : OpenExpr Γ family d}
    (move : SourceCutStep first next) (strict : first.Strict) : StableCutPaths first next :=
  fun {_} maps => .single (maps.transport_strict_step move strict)

theorem OpenExpr.argument_peak_strict {first next : OpenExpr Γ binder d}
    (move : SourceCutStep first next) (strict : first.Strict) (body : OpenExpr (binder :: Γ) family d) :
    SourceCutSteps (first.strictCutReduct body) (next.strictCutReduct body) :=
  OpenExpr.strictCutReduct_paths (move.stable_of_strict strict) body


private theorem thenDo_lift_literal (first : OrdinarySubstitution Γ Δ d)
    (next : OrdinarySubstitution Δ Θ d) (binder : Family) :
    (OrdinarySubstitution.thenDo (first.lift binder) (next.lift binder) :
      OrdinarySubstitution (binder :: Γ) (binder :: Θ) d) =
      (OrdinarySubstitution.lift (OrdinarySubstitution.thenDo first next) binder :
        OrdinarySubstitution (binder :: Γ) (binder :: Θ) d) := by
  funext family name
  cases name with
  | here => rfl
  | there old =>
    change (((first old).renameVars (Renaming.shift Δ binder)).substVars (next.lift binder)) =
      (((first old).substVars next).renameVars (Renaming.shift Θ binder))
    rw [OpenExpr.subst_after_rename, OpenExpr.rename_after_subst]
    rfl

private theorem thenDo_weaken_literal (first : OrdinarySubstitution Γ Δ d)
    (next : OrdinarySubstitution Δ Θ d) (strict : OrdinarySubstitution.Strict next) :
    (OrdinarySubstitution.thenDo first.weakenDimension next.weakenDimension : OrdinarySubstitution Γ Θ (d+1)) =
      (OrdinarySubstitution.weakenDimension (OrdinarySubstitution.thenDo first next) :
        OrdinarySubstitution Γ Θ (d+1)) := by
  funext family name
  exact ((first name).reindex_subst_literal next strict CubeSub.weaken).symm

mutual

theorem OpenExpr.subst_compose_literal : {Γ Δ Θ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (first : OrdinarySubstitution Γ Δ d) →
    (next : OrdinarySubstitution Δ Θ d) → OrdinarySubstitution.Strict next →
    (term.substVars first).substVars next = term.substVars (OrdinarySubstitution.thenDo first next)
  | _, _, _, _, _, .closed _, _, _, _ | _, _, _, _, _, .var _, _, _, _ => rfl
  | _, _, _, _, _, .unary _ child, first, next, strict => by
    simp only [OpenExpr.substVars, child.subst_compose_literal first next strict]
  | _, _, _, _, _, .binary _ left right, first, next, strict => by
    simp only [OpenExpr.substVars, left.subst_compose_literal first next strict, right.subst_compose_literal first next strict]
  | _, _, _, _, _, .compose _ cap sides, first, next, strict => by
    simp only [OpenExpr.substVars, cap.subst_compose_literal first next strict, sides.subst_compose_literal first next strict]
  | _, _, _, _, _, .system _ branches, first, next, strict => by
    simp only [OpenExpr.substVars, branches.subst_compose_literal first next strict]
  | _, _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, first, next, strict => by
    simp only [OpenExpr.substVars, argument.subst_compose_literal first next strict,
      body.subst_compose_literal (first.lift binder) (next.lift binder) (OrdinarySubstitution.strict_lift strict binder),
      thenDo_lift_literal]

theorem OpenLines.subst_compose_literal : {Γ Δ Θ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → (first : OrdinarySubstitution Γ Δ d) →
    (next : OrdinarySubstitution Δ Θ d) → OrdinarySubstitution.Strict next →
    (lines.substVars first).substVars next = lines.substVars (OrdinarySubstitution.thenDo first next)
  | _, _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, _, .cons _ body tail, first, next, strict => by
    simp only [OpenLines.substVars, tail.subst_compose_literal first next strict,
      body.subst_compose_literal first.weakenDimension next.weakenDimension (OrdinarySubstitution.strict_weaken strict),
      thenDo_weaken_literal first next strict]

theorem OpenPoints.subst_compose_literal : {Γ Δ Θ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (first : OrdinarySubstitution Γ Δ d) →
    (next : OrdinarySubstitution Δ Θ d) → OrdinarySubstitution.Strict next →
    (points.substVars first).substVars next = points.substVars (OrdinarySubstitution.thenDo first next)
  | _, _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, _, .cons _ body tail, first, next, strict => by
    simp only [OpenPoints.substVars, body.subst_compose_literal first next strict,
      tail.subst_compose_literal first next strict]

end

theorem OpenExpr.strictCutReduct_subst_literal (argument : OpenExpr Γ binder d)
    (body : OpenExpr (binder :: Γ) family d) (strictArg : argument.Strict)
    (substitution : OrdinarySubstitution Γ Δ d) (strictSub : OrdinarySubstitution.Strict substitution) :
    (argument.strictCutReduct body).substVars substitution =
      (argument.substVars substitution).strictCutReduct (body.substVars (substitution.lift binder)) := by
  have strictNew := argument.strict_subst strictArg substitution strictSub
  simp only [OpenExpr.strictCutReduct, OpenExpr.substVars,
    body.subst_compose_literal (OrdinarySubstitution.single argument) substitution strictSub,
    body.subst_compose_literal (substitution.lift binder)
      (OrdinarySubstitution.single (argument.substVars substitution)) (OrdinarySubstitution.strict_single strictNew),
    OrdinarySubstitution.lift_thenDo_single]

mutual

/-- Ordinary substitution by strict terms preserves literal steps. -/
theorem SourceCutStep.subst_literal : ∀ {Γ Δ family d} {first next : OpenExpr Γ family d},
    SourceCutStep first next → first.Strict → (substitution : OrdinarySubstitution Γ Δ d) →
      OrdinarySubstitution.Strict substitution → SourceCutStep (first.substVars substitution) (next.substVars substitution)
  | _, _, _, _, _, _, .principal argument body, strict, substitution, checked => by
    rw [argument.strictCutReduct_subst_literal body strict.1 substitution checked]
    exact .principal (argument.substVars substitution) (body.substVars (substitution.lift _))
  | _, _, _, _, _, _, .unary rule inside, strict, substitution, checked =>
    .unary rule (inside.subst_literal strict substitution checked)
  | _, _, _, _, _, _, .binaryLeft rule right inside, strict, substitution, checked =>
    .binaryLeft rule (right.substVars substitution) (inside.subst_literal strict.1 substitution checked)
  | _, _, _, _, _, _, .binaryRight rule left inside, strict, substitution, checked =>
    .binaryRight rule (left.substVars substitution) (inside.subst_literal strict.2 substitution checked)
  | _, _, _, _, _, _, .cap base sides inside, strict, substitution, checked =>
    .cap base (sides.substVars substitution) (inside.subst_literal strict.2.1 substitution checked)
  | _, _, _, _, _, _, .sides base cap inside, strict, substitution, checked =>
    .sides base (cap.substVars substitution) (inside.subst_literal strict.2.2 substitution checked)
  | _, _, _, _, _, _, .points base inside, strict, substitution, checked =>
    .points base (inside.subst_literal strict.2 substitution checked)
  | _, _, _, _, _, _, .cutArgument body inside, strict, substitution, checked =>
    .cutArgument (body.substVars (substitution.lift _)) (inside.subst_literal strict.1 substitution checked)
  | _, _, _, _, _, _, .cutBody argument inside, strict, substitution, checked =>
    .cutBody (argument.substVars substitution)
      (inside.subst_literal strict.2 (substitution.lift _) (OrdinarySubstitution.strict_lift checked _))

theorem SourceLineCutStep.subst_literal : ∀ {Γ Δ family d} {first next : OpenLines Γ family d},
    SourceLineCutStep first next → first.Strict → (substitution : OrdinarySubstitution Γ Δ d) →
      OrdinarySubstitution.Strict substitution → SourceLineCutStep (first.substVars substitution) (next.substVars substitution)
  | _, _, _, _, _, _, .head guard tail inside, strict, substitution, checked =>
    .head guard (tail.substVars substitution)
      (inside.subst_literal strict.1 substitution.weakenDimension (OrdinarySubstitution.strict_weaken checked))
  | _, _, _, _, _, _, .tail guard body inside, strict, substitution, checked =>
    .tail guard (body.substVars substitution.weakenDimension) (inside.subst_literal strict.2 substitution checked)

theorem SourcePointCutStep.subst_literal : ∀ {Γ Δ family d} {first next : OpenPoints Γ family d},
    SourcePointCutStep first next → first.Strict → (substitution : OrdinarySubstitution Γ Δ d) →
      OrdinarySubstitution.Strict substitution → SourcePointCutStep (first.substVars substitution) (next.substVars substitution)
  | _, _, _, _, _, _, .head guard tail inside, strict, substitution, checked =>
    .head guard (tail.substVars substitution) (inside.subst_literal strict.1 substitution checked)
  | _, _, _, _, _, _, .tail guard branch inside, strict, substitution, checked =>
    .tail guard (branch.substVars substitution) (inside.subst_literal strict.2 substitution checked)

end

theorem OpenExpr.body_peak_strict (argument : OpenExpr Γ binder d) (strictArg : argument.Strict)
    {first next : OpenExpr (binder :: Γ) family d} (move : SourceCutStep first next) (strictBody : first.Strict) :
    SourceCutStep (argument.strictCutReduct first) (argument.strictCutReduct next) :=
  .binaryRight (checkedBody binder family) argument
    (move.subst_literal strictBody (OrdinarySubstitution.single argument) (OrdinarySubstitution.strict_single strictArg))


theorem SourceCutSteps.reindex_literal {first next : OpenExpr Γ family d} (steps : SourceCutSteps first next)
    (strict : first.Strict) (map : CubeSub d e) : SourceCutSteps (first.reindex map) (next.reindex map) := by
  induction steps with
  | refl => exact .refl _
  | more move _ ih => exact .more (move.reindex_literal strict map) (ih (move.strict_target strict))

theorem SourceCutSteps.subst_literal {first next : OpenExpr Γ family d} (steps : SourceCutSteps first next)
    (strict : first.Strict) (substitution : OrdinarySubstitution Γ Δ d)
    (strictSub : OrdinarySubstitution.Strict substitution) :
    SourceCutSteps (first.substVars substitution) (next.substVars substitution) := by
  induction steps with
  | refl => exact .refl _
  | more move _ ih =>
    exact .more (move.subst_literal strict substitution strictSub) (ih (move.strict_target strict))

namespace StrictActionExample

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat

private def seven (d : Nat) : OpenExpr [] numerals d := .closed (.ordinary (.given 7))

theorem seven_strict (d : Nat) : (seven d).Strict := by
  intro e f first next
  rfl

private def bothUses (d : Nat) : OpenExpr [numerals] numerals d :=
  .compose () (.var .here) (.cons .top (.var .here) .nil)

private theorem bothUses_strict (d : Nat) : (bothUses d).Strict :=
  ⟨fun _ _ => rfl, True.intro, True.intro, True.intro⟩

private def argument : OpenExpr [] numerals 0 := (seven 0).cut (bothUses 0)
private def reduced : OpenExpr [] numerals 0 := (seven 0).strictCutReduct (bothUses 0)

theorem duplicated_side_path :
    SourceCutSteps (argument.strictCutReduct (bothUses 0)) (reduced.strictCutReduct (bothUses 0)) :=
  OpenExpr.argument_peak_strict (.principal (seven 0) (bothUses 0))
    ⟨seven_strict 0, bothUses_strict 0⟩ (bothUses 0)

private def sideValue : OpenExpr [numerals] numerals 1 := .var .here

private def beforeBody : OpenExpr [numerals] numerals 0 :=
  .compose () (.var .here) (.cons .top (sideValue.cut (.var .here)) .nil)

private def afterBody : OpenExpr [numerals] numerals 0 :=
  .compose () (.var .here) (.cons .top (sideValue.strictCutReduct (.var .here)) .nil)

theorem body_side_step :
    SourceCutStep ((seven 0).strictCutReduct beforeBody) ((seven 0).strictCutReduct afterBody) :=
  OpenExpr.body_peak_strict (seven 0) (seven_strict 0)
    (SourceCutStep.sides (family := numerals) () (.var .here) (.head .top .nil (.principal sideValue (.var .here))))
    ⟨fun _ _ => rfl, True.intro, ⟨True.intro, True.intro⟩, True.intro⟩

private def empty : Environment [] 0 := by
  intro family impossible
  cases impossible

#guard (argument.strictCutReduct (bothUses 0)).inferAt empty CubeSub.identity == some 7
#guard (reduced.strictCutReduct (bothUses 0)).inferAt empty CubeSub.identity == some 7
#guard ((seven 0).strictCutReduct afterBody).inferAt empty CubeSub.identity == some 7

end StrictActionExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
