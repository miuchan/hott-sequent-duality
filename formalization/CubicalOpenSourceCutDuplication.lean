import CubicalOpenSourceCutReduction

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub Dimension)
open SimpleFunctions (ReductionPath)

variable {Γ Δ : List Family} {family binder : Family}

abbrev SourceLineCutSteps {Γ : List Family} {family : Family} {d : Nat} :=
  ReductionPath (SourceLineCutStep (Γ := Γ) (family := family) (d := d))

abbrev SourcePointCutSteps {Γ : List Family} {family : Family} {d : Nat} :=
  ReductionPath (SourcePointCutStep (Γ := Γ) (family := family) (d := d))

mutual

/-- Lexical renaming preserves the actual source step. -/
theorem SourceCutStep.renameVars : ∀ {Γ Δ family d} {first next : OpenExpr Γ family d},
    SourceCutStep first next → (rename : Renaming Γ Δ) →
    SourceCutStep (first.renameVars rename) (next.renameVars rename)
  | _, _, _, _, _, _, .principal argument body, rename => by
    rw [OpenExpr.strictCutReduct_renameVars]
    exact .principal (argument.renameVars rename) (body.renameVars (rename.lift _))
  | _, _, _, _, _, _, .unary rule inside, rename => .unary rule (inside.renameVars rename)
  | _, _, _, _, _, _, .binaryLeft rule right inside, rename =>
    .binaryLeft rule (right.renameVars rename) (inside.renameVars rename)
  | _, _, _, _, _, _, .binaryRight rule left inside, rename =>
    .binaryRight rule (left.renameVars rename) (inside.renameVars rename)
  | _, _, _, _, _, _, .cap base sides inside, rename =>
    .cap base (sides.renameVars rename) (inside.renameVars rename)
  | _, _, _, _, _, _, .sides base cap inside, rename =>
    .sides base (cap.renameVars rename) (inside.renameVars rename)
  | _, _, _, _, _, _, .points base inside, rename => .points base (inside.renameVars rename)
  | _, _, _, _, _, _, .cutArgument body inside, rename =>
    .cutArgument (body.renameVars (rename.lift _)) (inside.renameVars rename)
  | _, _, _, _, _, _, .cutBody argument inside, rename =>
    .cutBody (argument.renameVars rename) (inside.renameVars (rename.lift _))

theorem SourceLineCutStep.renameVars : ∀ {Γ Δ family d} {first next : OpenLines Γ family d},
    SourceLineCutStep first next → (rename : Renaming Γ Δ) →
    SourceLineCutStep (first.renameVars rename) (next.renameVars rename)
  | _, _, _, _, _, _, .head guard tail inside, rename =>
    .head guard (tail.renameVars rename) (inside.renameVars rename)
  | _, _, _, _, _, _, .tail guard body inside, rename =>
    .tail guard (body.renameVars rename) (inside.renameVars rename)

theorem SourcePointCutStep.renameVars : ∀ {Γ Δ family d} {first next : OpenPoints Γ family d},
    SourcePointCutStep first next → (rename : Renaming Γ Δ) →
    SourcePointCutStep (first.renameVars rename) (next.renameVars rename)
  | _, _, _, _, _, _, .head guard tail inside, rename =>
    .head guard (tail.renameVars rename) (inside.renameVars rename)
  | _, _, _, _, _, _, .tail guard body inside, rename =>
    .tail guard (body.renameVars rename) (inside.renameVars rename)

end

/-- An ordered history retains every written coordinate change.
Its action preserves intermediate code reifications. -/
inductive SignedStages : Nat → Nat → Type
  | nil : SignedStages d d
  | cons : CubeSub d e → SignedStages e f → SignedStages d f

def SignedStages.apply : {d e : Nat} → SignedStages d e → OpenExpr Γ family d → OpenExpr Γ family e
  | _, _, .nil, term => term
  | _, _, .cons map rest, term => rest.apply (term.reindex map)

private theorem SignedStages.apply_rename : {d e : Nat} → (maps : SignedStages d e) →
    (term : OpenExpr Γ family d) → (rename : Renaming Γ Δ) →
    maps.apply (term.renameVars rename) = (maps.apply term).renameVars rename
  | _, _, .nil, _, _ => rfl
  | _, _, .cons map rest, term, rename => by
    simp only [SignedStages.apply, term.reindex_renameVars rename map,
      rest.apply_rename (term.reindex map) rename]

/-- A literal source path that remains available after any ordered
sequence of coordinate changes. -/
abbrev StableCutPaths (first next : OpenExpr Γ family d) : Prop :=
  ∀ {e} (maps : SignedStages d e), SourceCutSteps (maps.apply first) (maps.apply next)

namespace StableCutPaths

theorem refl (term : OpenExpr Γ family d) : StableCutPaths term term :=
  fun {_} maps => .refl (maps.apply term)

theorem renameVars {first next : OpenExpr Γ family d} (stable : StableCutPaths first next)
    (rename : Renaming Γ Δ) :
    StableCutPaths (first.renameVars rename) (next.renameVars rename) := by
  intro e maps
  rw [maps.apply_rename, maps.apply_rename]
  exact (stable maps).lift (fun term => term.renameVars rename) (fun move => .single (move.renameVars rename))

theorem reindex {first next : OpenExpr Γ family d} (stable : StableCutPaths first next) (map : CubeSub d e) :
    StableCutPaths (first.reindex map) (next.reindex map) :=
  fun {_} maps => stable (.cons map maps)

/-- The strict cut whose body is its added variable has a literal
principal residual after every staged change of coordinates. -/
theorem identity_argument (value : OpenExpr Γ family d) :
    StableCutPaths (value.cut (.var .here)) (value.strictCutReduct (.var .here)) := by
  intro e maps
  induction maps with
  | nil => exact .single (.principal value (.var .here))
  | cons map rest ih => exact ih (value.reindex map)

end StableCutPaths

abbrev ReplacementPaths (first next : OrdinarySubstitution Γ Δ d) : Prop :=
  ∀ {family} (name : Variable Γ family), StableCutPaths (first name) (next name)

namespace ReplacementPaths

theorem lift {first next : OrdinarySubstitution Γ Δ d} (paths : ReplacementPaths first next) (binder : Family) :
    ReplacementPaths (first.lift binder) (next.lift binder) := by
  intro family name
  cases name with
  | here => exact StableCutPaths.refl (.var .here)
  | there old => exact StableCutPaths.renameVars (paths old) (Renaming.shift Δ binder)

theorem weakenDimension {first next : OrdinarySubstitution Γ Δ d} (paths : ReplacementPaths first next) :
    ReplacementPaths first.weakenDimension next.weakenDimension :=
  fun {_} name => StableCutPaths.reindex (paths name) CubeSub.weaken

theorem single {first next : OpenExpr Γ binder d} (paths : StableCutPaths first next) :
    ReplacementPaths (OrdinarySubstitution.single first) (OrdinarySubstitution.single next) := by
  intro family name
  cases name with
  | here => exact paths
  | there old => exact StableCutPaths.refl (.var old)

end ReplacementPaths


mutual

/-- Reducing the replacements induces a genuine source path in the
substituted expression. Each occurrence gets its own contextual path. -/
theorem OpenExpr.subst_paths : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → {first next : OrdinarySubstitution Γ Δ d} → ReplacementPaths first next →
    SourceCutSteps (term.substVars first) (term.substVars next)
  | _, _, _, _, .closed _, _, _, _ => .refl _
  | _, _, _, _, .var name, _, _, paths => paths name .nil
  | _, _, _, _, .unary rule child, _, _, paths =>
    (child.subst_paths paths).lift (OpenExpr.unary rule) (fun move => .single (SourceCutStep.unary rule move))
  | _, _, _, _, .binary rule left right, first, next, paths =>
    ((left.subst_paths paths).lift (fun term => OpenExpr.binary rule term (right.substVars first))
      (fun move => .single (SourceCutStep.binaryLeft rule _ move))).trans
      ((right.subst_paths paths).lift (OpenExpr.binary rule (left.substVars next))
        (fun move => .single (SourceCutStep.binaryRight rule _ move)))
  | _, _, _, _, .compose base cap sides, first, next, paths =>
    ((cap.subst_paths paths).lift (fun term => OpenExpr.compose base term (sides.substVars first))
      (fun move => .single (SourceCutStep.cap base _ move))).trans
      ((sides.subst_paths paths).lift (OpenExpr.compose base (cap.substVars next))
        (fun move => .single (SourceCutStep.sides base _ move)))
  | _, _, _, _, .system base points, _, _, paths =>
    (points.subst_paths paths).lift (OpenExpr.system base) (fun move => .single (SourceCutStep.points base move))
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, first, next, paths =>
    ((argument.subst_paths paths).lift (fun term => OpenExpr.cut term (body.substVars (first.lift binder)))
      (fun move => .single (SourceCutStep.cutArgument _ move))).trans
      ((body.subst_paths (ReplacementPaths.lift paths binder)).lift (OpenExpr.cut (argument.substVars next))
        (fun move => .single (SourceCutStep.cutBody _ move)))

theorem OpenLines.subst_paths : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → {first next : OrdinarySubstitution Γ Δ d} → ReplacementPaths first next →
    SourceLineCutSteps (sides.substVars first) (sides.substVars next)
  | _, _, _, _, .nil, _, _, _ => .refl _
  | _, _, _, _, .cons guard body tail, first, next, paths =>
    ((body.subst_paths (ReplacementPaths.weakenDimension paths)).lift
      (fun term => OpenLines.cons guard term (tail.substVars first))
      (fun move => .single (SourceLineCutStep.head guard _ move))).trans
      ((tail.subst_paths paths).lift (OpenLines.cons guard (body.substVars next.weakenDimension))
        (fun move => .single (SourceLineCutStep.tail guard _ move)))

theorem OpenPoints.subst_paths : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → {first next : OrdinarySubstitution Γ Δ d} → ReplacementPaths first next →
    SourcePointCutSteps (points.substVars first) (points.substVars next)
  | _, _, _, _, .nil, _, _, _ => .refl _
  | _, _, _, _, .cons guard body tail, first, next, paths =>
    ((body.subst_paths paths).lift (fun term => OpenPoints.cons guard term (tail.substVars first))
      (fun move => .single (SourcePointCutStep.head guard _ move))).trans
      ((tail.subst_paths paths).lift (OpenPoints.cons guard (body.substVars next))
        (fun move => .single (SourcePointCutStep.tail guard _ move)))

end

theorem OpenExpr.strictCutReduct_paths {first next : OpenExpr Γ binder d}
    (stable : StableCutPaths first next) (body : OpenExpr (binder :: Γ) family d) :
    SourceCutSteps (first.strictCutReduct body) (next.strictCutReduct body) :=
  ((stable .nil).lift
    (fun term => OpenExpr.binary (checkedBody binder family) term (body.substVars (OrdinarySubstitution.single first)))
    (fun move => .single (.binaryLeft (checkedBody binder family) _ move))).trans
    ((body.subst_paths (ReplacementPaths.single stable)).lift
      (OpenExpr.binary (checkedBody binder family) next)
      (fun move => .single (.binaryRight (checkedBody binder family) next move)))

/-- The argument-first and root-first branches meet at literally the
same strict reduct, once all the duplicated argument paths finish. -/
theorem OpenExpr.argument_peak_join {first next : OpenExpr Γ binder d}
    (stable : StableCutPaths first next) (body : OpenExpr (binder :: Γ) family d) :
    ∃ join, SourceCutSteps (next.cut body) join ∧ SourceCutSteps (first.strictCutReduct body) join :=
  ⟨next.strictCutReduct body, .single (.principal next body), OpenExpr.strictCutReduct_paths stable body⟩


namespace DuplicationExample

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat

private def value : OpenExpr [] numerals 1 := .closed (.ordinary (.given 7))

private def before : OpenExpr [] numerals 1 := value.cut (.var .here)
private def after : OpenExpr [] numerals 1 := value.strictCutReduct (.var .here)

private def deepBody : OpenExpr [numerals] numerals 1 :=
  .cut (.var .here)
    (.compose () (.var .here)
      (.cons (.literal 0 true) (.system () (.cons (.literal 1 true) (.var (.there .here)) .nil)) .nil))

theorem guarded_join :
    SourceCutSteps (after.cut deepBody) (after.strictCutReduct deepBody) ∧
      SourceCutSteps (before.strictCutReduct deepBody) (after.strictCutReduct deepBody) :=
  ⟨.single (.principal after deepBody), OpenExpr.strictCutReduct_paths (StableCutPaths.identity_argument value) deepBody⟩

private def empty : Environment [] 1 := by
  intro family impossible
  cases impossible

private def endpoint : CubeSub 1 0 := fun _ => .top

#guard (before.strictCutReduct deepBody).inferAt empty endpoint == some 7
#guard (after.strictCutReduct deepBody).inferAt empty endpoint == some 7
#guard (after.strictCutReduct deepBody).eliminateSourceCuts.normal.cutFree

end DuplicationExample

namespace LiteralObstruction

open ComposedKanInference.Example (discreteFamily)
open RecursiveKanJudgements (Codes Kernel)

private abbrev base := discreteFamily Nat

-- Record a property of the written map that has no semantic effect.
private def stamp : {d e : Nat} → CubeSub d e → Bool
  | 0, _, _ => false
  | _+1, _, map =>
    match map 0 with
    | .literal index true => index.val == 0
    | _ => false

private def stampedCodes : Codes base.context base.type where
  Code _ := Nat × Bool
  denote value := base.codes.denote value.1
  rename value map := (value.1, stamp map)
  rename_denote _ _ := rfl
  equal first next := base.codes.equal first.1 next.1
  equal_iff first next := base.codes.equal_iff first.1 next.1
  encode value := base.codes.encode value.1
  sound value := base.codes.sound value.1

private def stampedKernel : Kernel stampedCodes where
  result raw _ := raw.cap
  result_exact _ _ := rfl

private abbrev tagged : Family := ⟨base.context, base.type, base.formation, stampedCodes, stampedKernel⟩
private abbrev rule := checkedBody tagged tagged

private def value (d : Nat) (tag : Bool) : OpenExpr [] tagged d :=
  .closed (.ordinary (.given (7, tag)))

private def bothUses (d : Nat) : OpenExpr [tagged] tagged d :=
  .compose () (.var .here) (.cons .top (.var .here) .nil)

private def uncontracted : OpenExpr [] tagged 0 := (value 0 false).cut (bothUses 0)
private def contracted : OpenExpr [] tagged 0 := (value 0 false).strictCutReduct (bothUses 0)

private def source : OpenExpr [] tagged 0 := uncontracted.cut (bothUses 0)

private def underSide (tag : Bool) : OpenExpr [] tagged 1 :=
  .binary rule (value 1 false) (.compose () (value 1 false) (.cons .top (value 2 tag) .nil))

private def normal (tag : Bool) : OpenExpr [] tagged 0 :=
  .binary rule contracted (.compose () contracted (.cons .top (underSide tag) .nil))

private theorem argumentFirst : SourceCutSteps source (normal true) :=
  .more (.cutArgument (bothUses 0) (.principal (value 0 false) (bothUses 0)))
    (.single (.principal contracted (bothUses 0)))

private theorem rootFirst : SourceCutSteps source (normal false) := by
  refine .more (.principal uncontracted (bothUses 0)) ?_
  refine .more (.binaryLeft rule _ (.principal (value 0 false) (bothUses 0))) ?_
  let side : OpenLines [] tagged 0 := .cons .top (uncontracted.reindex CubeSub.weaken) .nil
  change SourceCutSteps (.binary rule contracted (.compose () uncontracted side)) (normal false)
  refine .more (.binaryRight rule contracted (.cap () side (.principal (value 0 false) (bothUses 0)))) ?_
  exact .single (.binaryRight rule contracted (.sides () contracted
    (.head .top .nil (.principal (value 1 false) (bothUses 1)))))

private theorem distinct : normal true ≠ normal false := by
  intro equal
  simp [normal, underSide, value, OpenExpr.binary.injEq, OpenExpr.compose.injEq, OpenLines.cons.injEq,
    OpenExpr.closed.injEq, Expr.ordinary.injEq] at equal
  have codes : ((7, true) : tagged.Code 2) = (7, false) := Term.given.inj equal
  exact Bool.noConfusion (congrArg Prod.snd codes)

private theorem terminal_has_no_path {before after : OpenExpr [] tagged 0} (done : before.cutFree = true)
    (steps : SourceCutSteps before after) : before = after := by
  cases steps with
  | refl => rfl
  | more move _ => exact ((before.cutFree_iff_terminal).mp done _ move).elim

/-- The admitted code interface permits a failure of literal source
confluence. Both source paths end in cut-free written terms. -/
theorem not_literal_confluent :
    ∃ start left right : OpenExpr [] tagged 0,
      SourceCutSteps start left ∧ SourceCutSteps start right ∧
        left.cutFree = true ∧ right.cutFree = true ∧
        ¬ ∃ join, SourceCutSteps left join ∧ SourceCutSteps right join := by
  refine ⟨source, normal true, normal false, argumentFirst, rootFirst, rfl, rfl, ?_⟩
  rintro ⟨join, left, right⟩
  exact distinct ((terminal_has_no_path rfl left).trans (terminal_has_no_path rfl right).symm)

theorem preserved_observation : (normal true).Same (normal false) :=
  OpenExpr.Same.of_observe (fun env {_} probe =>
    ((sourceCutSteps_sound argumentFirst).observe env probe).symm.trans
      ((sourceCutSteps_sound rootFirst).observe env probe))

private def empty : Environment [] 0 := by
  intro family impossible
  cases impossible

#guard ((normal true).inferAt empty CubeSub.identity).map (fun (code : Nat × Bool) => code.1) == some 7
#guard ((normal false).inferAt empty CubeSub.identity).map (fun (code : Nat × Bool) => code.1) == some 7

end LiteralObstruction
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
