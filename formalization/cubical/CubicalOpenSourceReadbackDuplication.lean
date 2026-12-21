import CubicalOpenSourceReadbackLiteral
import CubicalOpenSourceStrictAction

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)
open SimpleFunctions (ReductionPath)

variable {Γ Δ : List Family} {family binder : Family}

def PartialEnvironment.pullNames (env : PartialEnvironment Δ d) (rename : Renaming Γ Δ) :
    PartialEnvironment Γ d :=
  fun {_} name => env (rename name)

private theorem pulled_extend (env : PartialEnvironment Δ d) (rename : Renaming Γ Δ) (head : Expr binder d) :
    (PartialEnvironment.pullNames (env.extend head) (rename.lift binder) : PartialEnvironment (binder :: Γ) d) =
    (PartialEnvironment.extend (env.pullNames rename) head : PartialEnvironment (binder :: Γ) d) := by
  funext family name
  cases name <;> rfl

private theorem pulled_weaken (env : PartialEnvironment Δ d) (rename : Renaming Γ Δ) :
    (PartialEnvironment.pullNames (env.reindex CubeSub.weaken) rename : PartialEnvironment Γ (d+1)) =
    (PartialEnvironment.reindex (env.pullNames rename) CubeSub.weaken : PartialEnvironment Γ (d+1)) := rfl

mutual

/-- Lexical renaming selects literally the same closed program, after
precomposing the available ordinary slots with the renaming. -/
theorem OpenExpr.selectClosed_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (rename : Renaming Γ Δ) → (env : PartialEnvironment Δ d) →
    (term.renameVars rename).selectClosed env = term.selectClosed (env.pullNames rename)
  | _, _, _, _, .closed _, _, _ | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .unary _ child, rename, env => by
    simp only [OpenExpr.renameVars, OpenExpr.selectClosed, child.selectClosed_rename rename env]
  | _, _, _, _, .binary _ first next, rename, env => by
    simp only [OpenExpr.renameVars, OpenExpr.selectClosed, first.selectClosed_rename rename env,
      next.selectClosed_rename rename env]
  | _, _, _, _, .compose _ cap sides, rename, env => by
    simp only [OpenExpr.renameVars, OpenExpr.selectClosed, cap.selectClosed_rename rename env,
      sides.selectClosed_rename rename env]
  | _, _, _, _, .system _ points, rename, env => by
    simp only [OpenExpr.renameVars, OpenExpr.selectClosed, points.selectClosed_rename rename env]
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, rename, env => by
    simp only [OpenExpr.renameVars, OpenExpr.selectClosed, argument.selectClosed_rename rename env,
      body.selectClosed_rename (rename.lift binder), pulled_extend]

theorem OpenLines.selectClosed_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → (rename : Renaming Γ Δ) → (env : PartialEnvironment Δ d) →
    (lines.renameVars rename).selectClosed env = lines.selectClosed (env.pullNames rename)
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons _ body tail, rename, env => by
    simp only [OpenLines.renameVars, OpenLines.selectClosed,
      body.selectClosed_rename rename (env.reindex CubeSub.weaken), tail.selectClosed_rename rename env, pulled_weaken]

theorem OpenPoints.selectClosed_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (rename : Renaming Γ Δ) → (env : PartialEnvironment Δ d) →
    (points.renameVars rename).selectClosed env = points.selectClosed (env.pullNames rename)
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons _ body tail, rename, env => by
    simp only [OpenPoints.renameVars, OpenPoints.selectClosed, body.selectClosed_rename rename env,
      tail.selectClosed_rename rename env]

end

theorem OpenExpr.closedRead_rename (term : OpenExpr Γ family d) (rename : Renaming Γ Δ) :
    (term.renameVars rename).closedRead = term.closedRead := by
  have empty : (PartialEnvironment.pullNames (PartialEnvironment.empty (Γ := Δ) (d := d)) rename :
      PartialEnvironment Γ d) = (PartialEnvironment.empty : PartialEnvironment Γ d) := rfl
  simp only [OpenExpr.closedRead, OpenExpr.readUnder, term.selectClosed_rename, empty]

mutual

theorem OpenExpr.readSize_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (rename : Renaming Γ Δ) →
    (term.renameVars rename).readSize = term.readSize
  | _, _, _, _, .closed expr, _ => by
    cases expr with
    | ordinary term => cases term <;> rfl
    | unary _ _ | binary _ _ _ | compose _ _ _ | system _ _ => rfl
  | _, _, _, _, .var _, _ => rfl
  | _, _, _, _, .unary _ child, rename => by
    simp only [OpenExpr.renameVars, OpenExpr.readSize, child.readSize_rename rename]
  | _, _, _, _, .binary _ left right, rename => by
    simp only [OpenExpr.renameVars, OpenExpr.readSize, left.readSize_rename rename, right.readSize_rename rename]
  | _, _, _, _, .compose _ cap sides, rename => by
    simp only [OpenExpr.renameVars, OpenExpr.readSize, cap.readSize_rename rename, sides.readSize_rename rename]
  | _, _, _, _, .system _ points, rename => by
    simp only [OpenExpr.renameVars, OpenExpr.readSize, points.readSize_rename rename]
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, rename => by
    simp only [OpenExpr.renameVars, OpenExpr.readSize, argument.readSize_rename rename,
      body.readSize_rename (rename.lift binder)]

theorem OpenLines.readSize_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → (rename : Renaming Γ Δ) →
    (sides.renameVars rename).readSize = sides.readSize
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons _ body tail, rename => by
    simp only [OpenLines.renameVars, OpenLines.readSize, body.readSize_rename rename, tail.readSize_rename rename]

theorem OpenPoints.readSize_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (rename : Renaming Γ Δ) →
    (points.renameVars rename).readSize = points.readSize
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons _ branch tail, rename => by
    simp only [OpenPoints.renameVars, OpenPoints.readSize, branch.readSize_rename rename, tail.readSize_rename rename]

end

mutual

theorem SourceReadStep.renameVars : ∀ {Γ Δ family d} {first next : OpenExpr Γ family d},
    SourceReadStep first next → (rename : Renaming Γ Δ) → SourceReadStep (first.renameVars rename) (next.renameVars rename)
  | _, _, _, _, _, _, .principal term positive checked, rename =>
    .principal (term.renameVars rename) (by rwa [term.readSize_rename]) ((term.closedRead_rename rename).trans checked)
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

theorem SourceLineReadStep.renameVars : ∀ {Γ Δ family d} {first next : OpenLines Γ family d},
    SourceLineReadStep first next → (rename : Renaming Γ Δ) →
    SourceLineReadStep (first.renameVars rename) (next.renameVars rename)
  | _, _, _, _, _, _, .head guard tail inside, rename =>
    .head guard (tail.renameVars rename) (inside.renameVars rename)
  | _, _, _, _, _, _, .tail guard body inside, rename =>
    .tail guard (body.renameVars rename) (inside.renameVars rename)

theorem SourcePointReadStep.renameVars : ∀ {Γ Δ family d} {first next : OpenPoints Γ family d},
    SourcePointReadStep first next → (rename : Renaming Γ Δ) →
    SourcePointReadStep (first.renameVars rename) (next.renameVars rename)
  | _, _, _, _, _, _, .head guard tail inside, rename =>
    .head guard (tail.renameVars rename) (inside.renameVars rename)
  | _, _, _, _, _, _, .tail guard body inside, rename =>
    .tail guard (body.renameVars rename) (inside.renameVars rename)

end


abbrev AllFaithfulCodes (family : Family) : Prop := ∀ d, FaithfulCodes family d

mutual

/-- Every written result family is faithful in every dimension. In
particular this also covers a line exposed outside its current binder. -/
def OpenExpr.AllFaithful : {Γ : List Family} → {family : Family} → {d : Nat} → OpenExpr Γ family d → Prop
  | _, family, _, .closed _ | _, family, _, .var _ => AllFaithfulCodes family
  | _, family, _, .unary _ child => AllFaithfulCodes family ∧ child.AllFaithful
  | _, family, _, .binary _ left right => AllFaithfulCodes family ∧ left.AllFaithful ∧ right.AllFaithful
  | _, family, _, .compose _ cap sides => AllFaithfulCodes family ∧ cap.AllFaithful ∧ sides.AllFaithful
  | _, family, _, .system _ branches => AllFaithfulCodes family ∧ branches.AllFaithful
  | _, family, _, .cut argument body => AllFaithfulCodes family ∧ argument.AllFaithful ∧ body.AllFaithful

def OpenLines.AllFaithful : {Γ : List Family} → {family : Family} → {d : Nat} → OpenLines Γ family d → Prop
  | _, _, _, .nil => True
  | _, _, _, .cons _ line tail => line.AllFaithful ∧ tail.AllFaithful

def OpenPoints.AllFaithful : {Γ : List Family} → {family : Family} → {d : Nat} → OpenPoints Γ family d → Prop
  | _, _, _, .nil => True
  | _, _, _, .cons _ point tail => point.AllFaithful ∧ tail.AllFaithful

end

theorem OpenExpr.AllFaithful.head {term : OpenExpr Γ family d} (faithful : term.AllFaithful) : AllFaithfulCodes family := by
  cases term <;> first | exact faithful | exact faithful.1

mutual

theorem OpenExpr.faithfulAt_of_all : {Γ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → term.AllFaithful → (e : Nat) → term.FaithfulAt e
  | _, _, _, .closed _, faithful, e | _, _, _, .var _, faithful, e => faithful e
  | _, _, _, .unary _ child, faithful, e => ⟨faithful.1 e, child.faithfulAt_of_all faithful.2 e⟩
  | _, _, _, .binary _ left right, faithful, e =>
    ⟨faithful.1 e, left.faithfulAt_of_all faithful.2.1 e, right.faithfulAt_of_all faithful.2.2 e⟩
  | _, _, _, .compose _ cap sides, faithful, e =>
    ⟨faithful.1 e, cap.faithfulAt_of_all faithful.2.1 e, sides.faithfulAt_of_all faithful.2.2 e⟩
  | _, _, _, .system _ points, faithful, e => ⟨faithful.1 e, points.faithfulAt_of_all faithful.2 e⟩
  | _, _, _, .cut argument body, faithful, e =>
    ⟨faithful.1 e, argument.faithfulAt_of_all faithful.2.1 e, body.faithfulAt_of_all faithful.2.2 e⟩

theorem OpenLines.faithfulAt_of_all : {Γ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → lines.AllFaithful → (e : Nat) → lines.FaithfulAt e
  | _, _, _, .nil, _, _ => True.intro
  | _, _, _, .cons _ line tail, faithful, e => ⟨line.faithfulAt_of_all faithful.1 (e+1), tail.faithfulAt_of_all faithful.2 e⟩

theorem OpenPoints.faithfulAt_of_all : {Γ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → points.AllFaithful → (e : Nat) → points.FaithfulAt e
  | _, _, _, .nil, _, _ => True.intro
  | _, _, _, .cons _ point tail, faithful, e => ⟨point.faithfulAt_of_all faithful.1 e, tail.faithfulAt_of_all faithful.2 e⟩

end

mutual

theorem OpenExpr.allFaithful_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → term.AllFaithful → (map : CubeSub d e) → (term.reindex map).AllFaithful
  | _, _, _, _, .closed _, faithful, _ | _, _, _, _, .var _, faithful, _ => faithful
  | _, _, _, _, .unary _ child, faithful, map => ⟨faithful.1, child.allFaithful_reindex faithful.2 map⟩
  | _, _, _, _, .binary _ left right, faithful, map =>
    ⟨faithful.1, left.allFaithful_reindex faithful.2.1 map, right.allFaithful_reindex faithful.2.2 map⟩
  | _, _, _, _, .compose _ cap sides, faithful, map =>
    ⟨faithful.1, cap.allFaithful_reindex faithful.2.1 map, sides.allFaithful_reindex faithful.2.2 map⟩
  | _, _, _, _, .system _ points, faithful, map => ⟨faithful.1, points.allFaithful_reindex faithful.2 map⟩
  | _, _, _, _, .cut argument body, faithful, map =>
    ⟨faithful.1, argument.allFaithful_reindex faithful.2.1 map, body.allFaithful_reindex faithful.2.2 map⟩

theorem OpenLines.allFaithful_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (lines : OpenLines Γ family d) → lines.AllFaithful → (map : CubeSub d e) → (lines.reindex map).AllFaithful
  | _, _, _, _, .nil, _, _ => True.intro
  | _, _, _, _, .cons _ line tail, faithful, map => ⟨line.allFaithful_reindex faithful.1 map.lift, tail.allFaithful_reindex faithful.2 map⟩

theorem OpenPoints.allFaithful_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → points.AllFaithful → (map : CubeSub d e) → (points.reindex map).AllFaithful
  | _, _, _, _, .nil, _, _ => True.intro
  | _, _, _, _, .cons _ point tail, faithful, map => ⟨point.allFaithful_reindex faithful.1 map, tail.allFaithful_reindex faithful.2 map⟩

end

abbrev SourceReadPaths {Γ : List Family} {family : Family} {d : Nat} :=
  ReductionPath (SourceReadStep (Γ := Γ) (family := family) (d := d))

abbrev SourceLineReadPaths {Γ : List Family} {family : Family} {d : Nat} :=
  ReductionPath (SourceLineReadStep (Γ := Γ) (family := family) (d := d))

abbrev SourcePointReadPaths {Γ : List Family} {family : Family} {d : Nat} :=
  ReductionPath (SourcePointReadStep (Γ := Γ) (family := family) (d := d))

theorem SignedStages.transport_read_step : {d e : Nat} → (maps : SignedStages d e) →
    {first next : OpenExpr Γ family d} → SourceReadStep first next → first.AllFaithful →
    SourceReadStep (maps.apply first) (maps.apply next)
  | _, _, .nil, _, _, move, _ => move
  | _, _, .cons map rest, first, _, move, faithful =>
    rest.transport_read_step
      (move.reindex_literal map (first.faithfulAt_of_all faithful _))
      (first.allFaithful_reindex faithful map)

/-- Actual read paths for every written sequence of cube maps. -/
abbrev StableReadPaths (first next : OpenExpr Γ family d) : Prop :=
  ∀ {e} (maps : SignedStages d e), SourceReadPaths (maps.apply first) (maps.apply next)

private theorem staged_rename : {d e : Nat} → (maps : SignedStages d e) →
    (term : OpenExpr Γ family d) → (rename : Renaming Γ Δ) →
    maps.apply (term.renameVars rename) = (maps.apply term).renameVars rename
  | _, _, .nil, _, _ => rfl
  | _, _, .cons map tail, term, rename => by
    simp only [SignedStages.apply, term.reindex_renameVars rename map, staged_rename tail (term.reindex map) rename]

theorem SourceReadStep.stable_paths {first next : OpenExpr Γ family d} (move : SourceReadStep first next)
    (faithful : first.AllFaithful) : StableReadPaths first next :=
  fun {_} maps => .single (maps.transport_read_step move faithful)

namespace StableReadPaths

theorem refl (term : OpenExpr Γ family d) : StableReadPaths term term := fun {_} _ => .refl _

theorem reindex {first next : OpenExpr Γ family d} (stable : StableReadPaths first next) (map : CubeSub d e) :
    StableReadPaths (first.reindex map) (next.reindex map) :=
  fun {_} maps => stable (.cons map maps)

theorem renameVars {first next : OpenExpr Γ family d} (stable : StableReadPaths first next)
    (rename : Renaming Γ Δ) : StableReadPaths (first.renameVars rename) (next.renameVars rename) := by
  intro e maps
  rw [staged_rename maps first rename, staged_rename maps next rename]
  exact (stable maps).lift (fun term => term.renameVars rename) (fun move => .single (move.renameVars rename))

end StableReadPaths
abbrev ReplacementReadPaths (first next : OrdinarySubstitution Γ Δ d) : Prop :=
  ∀ {family} (name : Variable Γ family), StableReadPaths (first name) (next name)

namespace ReplacementReadPaths

theorem lift {first next : OrdinarySubstitution Γ Δ d} (paths : ReplacementReadPaths first next) (binder : Family) :
    ReplacementReadPaths (first.lift binder) (next.lift binder) := by
  intro family name
  cases name with
  | here => exact StableReadPaths.refl (.var .here)
  | there old => exact StableReadPaths.renameVars (paths old) (Renaming.shift Δ binder)

theorem weakenDimension {first next : OrdinarySubstitution Γ Δ d} (paths : ReplacementReadPaths first next) :
    ReplacementReadPaths first.weakenDimension next.weakenDimension :=
  fun {_} name => StableReadPaths.reindex (paths name) CubeSub.weaken

theorem single {first next : OpenExpr Γ binder d} (paths : StableReadPaths first next) :
    ReplacementReadPaths (OrdinarySubstitution.single first) (OrdinarySubstitution.single next) := by
  intro family name
  cases name with
  | here => exact paths
  | there old => exact StableReadPaths.refl (.var old)

end ReplacementReadPaths


mutual

/-- Reducing the replacements induces a genuine source path in the
substituted expression. Each occurrence gets its own contextual path. -/
theorem OpenExpr.subst_read_paths : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → {first next : OrdinarySubstitution Γ Δ d} → ReplacementReadPaths first next →
    SourceReadPaths (term.substVars first) (term.substVars next)
  | _, _, _, _, .closed _, _, _, _ => .refl _
  | _, _, _, _, .var name, _, _, paths => paths name .nil
  | _, _, _, _, .unary rule child, _, _, paths =>
    (child.subst_read_paths paths).lift (OpenExpr.unary rule) (fun move => .single (SourceReadStep.unary rule move))
  | _, _, _, _, .binary rule left right, first, next, paths =>
    ((left.subst_read_paths paths).lift (fun term => OpenExpr.binary rule term (right.substVars first))
      (fun move => .single (SourceReadStep.binaryLeft rule _ move))).trans
      ((right.subst_read_paths paths).lift (OpenExpr.binary rule (left.substVars next))
        (fun move => .single (SourceReadStep.binaryRight rule _ move)))
  | _, _, _, _, .compose base cap sides, first, next, paths =>
    ((cap.subst_read_paths paths).lift (fun term => OpenExpr.compose base term (sides.substVars first))
      (fun move => .single (SourceReadStep.cap base _ move))).trans
      ((sides.subst_read_paths paths).lift (OpenExpr.compose base (cap.substVars next))
        (fun move => .single (SourceReadStep.sides base _ move)))
  | _, _, _, _, .system base points, _, _, paths =>
    (points.subst_read_paths paths).lift (OpenExpr.system base) (fun move => .single (SourceReadStep.points base move))
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, first, next, paths =>
    ((argument.subst_read_paths paths).lift (fun term => OpenExpr.cut term (body.substVars (first.lift binder)))
      (fun move => .single (SourceReadStep.cutArgument _ move))).trans
      ((body.subst_read_paths (ReplacementReadPaths.lift paths binder)).lift (OpenExpr.cut (argument.substVars next))
        (fun move => .single (SourceReadStep.cutBody _ move)))

theorem OpenLines.subst_read_paths : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → {first next : OrdinarySubstitution Γ Δ d} → ReplacementReadPaths first next →
    SourceLineReadPaths (sides.substVars first) (sides.substVars next)
  | _, _, _, _, .nil, _, _, _ => .refl _
  | _, _, _, _, .cons guard body tail, first, next, paths =>
    ((body.subst_read_paths (ReplacementReadPaths.weakenDimension paths)).lift
      (fun term => OpenLines.cons guard term (tail.substVars first))
      (fun move => .single (SourceLineReadStep.head guard _ move))).trans
      ((tail.subst_read_paths paths).lift (OpenLines.cons guard (body.substVars next.weakenDimension))
        (fun move => .single (SourceLineReadStep.tail guard _ move)))

theorem OpenPoints.subst_read_paths : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → {first next : OrdinarySubstitution Γ Δ d} → ReplacementReadPaths first next →
    SourcePointReadPaths (points.substVars first) (points.substVars next)
  | _, _, _, _, .nil, _, _, _ => .refl _
  | _, _, _, _, .cons guard body tail, first, next, paths =>
    ((body.subst_read_paths paths).lift (fun term => OpenPoints.cons guard term (tail.substVars first))
      (fun move => .single (SourcePointReadStep.head guard _ move))).trans
      ((tail.subst_read_paths paths).lift (OpenPoints.cons guard (body.substVars next))
        (fun move => .single (SourcePointReadStep.tail guard _ move)))

end

theorem OpenExpr.strictCutReduct_read_paths {first next : OpenExpr Γ binder d}
    (stable : StableReadPaths first next) (body : OpenExpr (binder :: Γ) family d) :
    SourceReadPaths (first.strictCutReduct body) (next.strictCutReduct body) :=
  ((stable .nil).lift
    (fun term => OpenExpr.binary (checkedBody binder family) term (body.substVars (OrdinarySubstitution.single first)))
    (fun move => .single (.binaryLeft (checkedBody binder family) _ move))).trans
    ((body.subst_read_paths (ReplacementReadPaths.single stable)).lift
      (OpenExpr.binary (checkedBody binder family) next)
      (fun move => .single (.binaryRight (checkedBody binder family) next move)))

/-- When a principal cut overlaps a checked read in its argument,
argument-first and root-first reach the same written strict reduct. -/
theorem OpenExpr.argument_read_peak {first next : OpenExpr Γ binder d} (read : SourceReadStep first next)
    (faithful : first.AllFaithful) (body : OpenExpr (binder :: Γ) family d) :
    ∃ join, SourceComputationSteps (next.cut body) join ∧ SourceComputationSteps (first.strictCutReduct body) join :=
  ⟨next.strictCutReduct body, .single (.inl (.principal next body)),
    (OpenExpr.strictCutReduct_read_paths (read.stable_paths faithful) body).lift id
      (fun move => .single (.inr move))⟩


mutual

theorem OpenExpr.allFaithful_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → term.AllFaithful → (rename : Renaming Γ Δ) → (term.renameVars rename).AllFaithful
  | _, _, _, _, .closed _, faithful, _ | _, _, _, _, .var _, faithful, _ => faithful
  | _, _, _, _, .unary _ child, faithful, rename => ⟨faithful.1, child.allFaithful_rename faithful.2 rename⟩
  | _, _, _, _, .binary _ left right, faithful, rename =>
    ⟨faithful.1, left.allFaithful_rename faithful.2.1 rename, right.allFaithful_rename faithful.2.2 rename⟩
  | _, _, _, _, .compose _ cap sides, faithful, rename =>
    ⟨faithful.1, cap.allFaithful_rename faithful.2.1 rename, sides.allFaithful_rename faithful.2.2 rename⟩
  | _, _, _, _, .system _ points, faithful, rename => ⟨faithful.1, points.allFaithful_rename faithful.2 rename⟩
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, faithful, rename =>
    ⟨faithful.1, argument.allFaithful_rename faithful.2.1 rename,
      body.allFaithful_rename faithful.2.2 (rename.lift binder)⟩

theorem OpenLines.allFaithful_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → lines.AllFaithful → (rename : Renaming Γ Δ) → (lines.renameVars rename).AllFaithful
  | _, _, _, _, .nil, _, _ => True.intro
  | _, _, _, _, .cons _ line tail, faithful, rename =>
    ⟨line.allFaithful_rename faithful.1 rename, tail.allFaithful_rename faithful.2 rename⟩

theorem OpenPoints.allFaithful_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → points.AllFaithful → (rename : Renaming Γ Δ) → (points.renameVars rename).AllFaithful
  | _, _, _, _, .nil, _, _ => True.intro
  | _, _, _, _, .cons _ point tail, faithful, rename =>
    ⟨point.allFaithful_rename faithful.1 rename, tail.allFaithful_rename faithful.2 rename⟩

end

abbrev FaithfulReplacements (substitution : OrdinarySubstitution Γ Δ d) : Prop :=
  ∀ {family} (name : Variable Γ family), AllFaithfulCodes family → (substitution name).AllFaithful

private theorem lift_faithful {substitution : OrdinarySubstitution Γ Δ d} (faithful : FaithfulReplacements substitution)
    (binder : Family) : FaithfulReplacements (substitution.lift binder) := by
  intro family name available
  cases name with
  | here => exact available
  | there old => exact (substitution old).allFaithful_rename (faithful old available) (Renaming.shift Δ binder)

private theorem weaken_faithful {substitution : OrdinarySubstitution Γ Δ d} (faithful : FaithfulReplacements substitution) :
    FaithfulReplacements substitution.weakenDimension :=
  fun {_} name available => (substitution name).allFaithful_reindex (faithful name available) CubeSub.weaken

private theorem single_faithful {argument : OpenExpr Γ binder d} (faithful : argument.AllFaithful) :
    FaithfulReplacements (OrdinarySubstitution.single argument) := by
  intro family name available
  cases name with
  | here => exact faithful
  | there _ => exact available

mutual

theorem OpenExpr.allFaithful_subst : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → term.AllFaithful → (substitution : OrdinarySubstitution Γ Δ d) →
    FaithfulReplacements substitution → (term.substVars substitution).AllFaithful
  | _, _, _, _, .closed _, faithful, _, _ => faithful
  | _, _, _, _, .var name, faithful, _, replacements => replacements name faithful
  | _, _, _, _, .unary _ child, faithful, substitution, replacements =>
    ⟨faithful.1, child.allFaithful_subst faithful.2 substitution replacements⟩
  | _, _, _, _, .binary _ left right, faithful, substitution, replacements =>
    ⟨faithful.1, left.allFaithful_subst faithful.2.1 substitution replacements,
      right.allFaithful_subst faithful.2.2 substitution replacements⟩
  | _, _, _, _, .compose _ cap sides, faithful, substitution, replacements =>
    ⟨faithful.1, cap.allFaithful_subst faithful.2.1 substitution replacements,
      sides.allFaithful_subst faithful.2.2 substitution replacements⟩
  | _, _, _, _, .system _ points, faithful, substitution, replacements =>
    ⟨faithful.1, points.allFaithful_subst faithful.2 substitution replacements⟩
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, faithful, substitution, replacements =>
    ⟨faithful.1, argument.allFaithful_subst faithful.2.1 substitution replacements,
      body.allFaithful_subst faithful.2.2 (substitution.lift binder) (lift_faithful replacements binder)⟩

theorem OpenLines.allFaithful_subst : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → lines.AllFaithful → (substitution : OrdinarySubstitution Γ Δ d) →
    FaithfulReplacements substitution → (lines.substVars substitution).AllFaithful
  | _, _, _, _, .nil, _, _, _ => True.intro
  | _, _, _, _, .cons _ line tail, faithful, substitution, replacements =>
    ⟨line.allFaithful_subst faithful.1 substitution.weakenDimension (weaken_faithful replacements),
      tail.allFaithful_subst faithful.2 substitution replacements⟩

theorem OpenPoints.allFaithful_subst : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → points.AllFaithful → (substitution : OrdinarySubstitution Γ Δ d) →
    FaithfulReplacements substitution → (points.substVars substitution).AllFaithful
  | _, _, _, _, .nil, _, _, _ => True.intro
  | _, _, _, _, .cons _ point tail, faithful, substitution, replacements =>
    ⟨point.allFaithful_subst faithful.1 substitution replacements, tail.allFaithful_subst faithful.2 substitution replacements⟩

end

mutual

theorem SourceCutStep.allFaithful_target : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceCutStep first next → first.AllFaithful → next.AllFaithful
  | _, _, _, _, _, .principal argument body, faithful =>
    ⟨faithful.1, faithful.2.1, body.allFaithful_subst faithful.2.2
      (OrdinarySubstitution.single argument) (single_faithful faithful.2.1)⟩
  | _, _, _, _, _, .unary _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2⟩
  | _, _, _, _, _, .binaryLeft _ _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2.1, faithful.2.2⟩
  | _, _, _, _, _, .binaryRight _ _ inside, faithful => ⟨faithful.1, faithful.2.1, inside.allFaithful_target faithful.2.2⟩
  | _, _, _, _, _, .cap _ _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2.1, faithful.2.2⟩
  | _, _, _, _, _, .sides _ _ inside, faithful => ⟨faithful.1, faithful.2.1, inside.allFaithful_target faithful.2.2⟩
  | _, _, _, _, _, .points _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2⟩
  | _, _, _, _, _, .cutArgument _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2.1, faithful.2.2⟩
  | _, _, _, _, _, .cutBody _ inside, faithful => ⟨faithful.1, faithful.2.1, inside.allFaithful_target faithful.2.2⟩

theorem SourceLineCutStep.allFaithful_target : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineCutStep first next → first.AllFaithful → next.AllFaithful
  | _, _, _, _, _, .head _ _ inside, faithful => ⟨inside.allFaithful_target faithful.1, faithful.2⟩
  | _, _, _, _, _, .tail _ _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2⟩

theorem SourcePointCutStep.allFaithful_target : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointCutStep first next → first.AllFaithful → next.AllFaithful
  | _, _, _, _, _, .head _ _ inside, faithful => ⟨inside.allFaithful_target faithful.1, faithful.2⟩
  | _, _, _, _, _, .tail _ _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2⟩

end


mutual

theorem SourceReadStep.allFaithful_target : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceReadStep first next → first.AllFaithful → next.AllFaithful
  | _, _, _, _, _, .principal _ _ _, faithful => faithful.head
  | _, _, _, _, _, .unary _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2⟩
  | _, _, _, _, _, .binaryLeft _ _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2.1, faithful.2.2⟩
  | _, _, _, _, _, .binaryRight _ _ inside, faithful => ⟨faithful.1, faithful.2.1, inside.allFaithful_target faithful.2.2⟩
  | _, _, _, _, _, .cap _ _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2.1, faithful.2.2⟩
  | _, _, _, _, _, .sides _ _ inside, faithful => ⟨faithful.1, faithful.2.1, inside.allFaithful_target faithful.2.2⟩
  | _, _, _, _, _, .points _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2⟩
  | _, _, _, _, _, .cutArgument _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2.1, faithful.2.2⟩
  | _, _, _, _, _, .cutBody _ inside, faithful => ⟨faithful.1, faithful.2.1, inside.allFaithful_target faithful.2.2⟩

theorem SourceLineReadStep.allFaithful_target : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineReadStep first next → first.AllFaithful → next.AllFaithful
  | _, _, _, _, _, .head _ _ inside, faithful => ⟨inside.allFaithful_target faithful.1, faithful.2⟩
  | _, _, _, _, _, .tail _ _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2⟩

theorem SourcePointReadStep.allFaithful_target : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointReadStep first next → first.AllFaithful → next.AllFaithful
  | _, _, _, _, _, .head _ _ inside, faithful => ⟨inside.allFaithful_target faithful.1, faithful.2⟩
  | _, _, _, _, _, .tail _ _ inside, faithful => ⟨faithful.1, inside.allFaithful_target faithful.2⟩

end

/-- Faithfulness in every dimension makes literal the two renamings
of a freshly read code. -/
theorem strict_faithful_atom (code : family.Code d) (faithful : AllFaithfulCodes family) :
    (OpenExpr.closed (Γ := Γ) (.ordinary (.given code))).Strict := by
  intro e f first next
  have equal : family.codes.rename (family.codes.rename code first) next =
      family.codes.rename code (first.thenDo next) := faithful f (by
    simp only [family.codes.rename_denote, family.type.family.total.compose])
  simp only [Expr.reindex, Term.reindex, equal]

mutual

theorem SourceReadStep.strict_target_of_faithful : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceReadStep first next → first.Strict → first.AllFaithful → next.Strict
  | context, _, _, _, _, @SourceReadStep.principal _ _ _ _ code _ _, _, faithful => by
    intro first next
    exact (strict_faithful_atom (Γ := context) code faithful.head) first next
  | _, _, _, _, _, .unary _ inside, strict, faithful => inside.strict_target_of_faithful strict faithful.2
  | _, _, _, _, _, .binaryLeft _ _ inside, strict, faithful =>
    ⟨inside.strict_target_of_faithful strict.1 faithful.2.1, strict.2⟩
  | _, _, _, _, _, .binaryRight _ _ inside, strict, faithful =>
    ⟨strict.1, inside.strict_target_of_faithful strict.2 faithful.2.2⟩
  | _, _, _, _, _, .cap _ _ inside, strict, faithful =>
    ⟨strict.1, inside.strict_target_of_faithful strict.2.1 faithful.2.1, strict.2.2⟩
  | _, _, _, _, _, .sides _ _ inside, strict, faithful =>
    ⟨strict.1, strict.2.1, inside.strict_target_of_faithful strict.2.2 faithful.2.2⟩
  | _, _, _, _, _, .points _ inside, strict, faithful =>
    ⟨strict.1, inside.strict_target_of_faithful strict.2 faithful.2⟩
  | _, _, _, _, _, .cutArgument _ inside, strict, faithful =>
    ⟨inside.strict_target_of_faithful strict.1 faithful.2.1, strict.2⟩
  | _, _, _, _, _, .cutBody _ inside, strict, faithful =>
    ⟨strict.1, inside.strict_target_of_faithful strict.2 faithful.2.2⟩

theorem SourceLineReadStep.strict_target_of_faithful : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineReadStep first next → first.Strict → first.AllFaithful → next.Strict
  | _, _, _, _, _, .head _ _ inside, strict, faithful =>
    ⟨inside.strict_target_of_faithful strict.1 faithful.1, strict.2⟩
  | _, _, _, _, _, .tail _ _ inside, strict, faithful =>
    ⟨strict.1, inside.strict_target_of_faithful strict.2 faithful.2⟩

theorem SourcePointReadStep.strict_target_of_faithful : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointReadStep first next → first.Strict → first.AllFaithful → next.Strict
  | _, _, _, _, _, .head _ _ inside, strict, faithful =>
    ⟨inside.strict_target_of_faithful strict.1 faithful.1, strict.2⟩
  | _, _, _, _, _, .tail _ _ inside, strict, faithful =>
    ⟨strict.1, inside.strict_target_of_faithful strict.2 faithful.2⟩

end


namespace MixedReadPeakExample

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat

private def atom (d : Nat) : OpenExpr [] numerals d := .closed (.ordinary (.given 7))

private def argument : OpenExpr [] numerals 1 :=
  .compose () (atom 1) (.cons (.literal 0 true) (atom 2) .nil)

private def body : OpenExpr [numerals] numerals 1 :=
  .cut (.var .here)
    (.compose () (.var .here)
      (.cons (.literal 0 true) (.system () (.cons (.literal 1 true) (.var (.there .here)) .nil)) .nil))

private theorem faithful : argument.AllFaithful :=
  ⟨ClosedCanonicalExample.faithful, ClosedCanonicalExample.faithful,
    ClosedCanonicalExample.faithful, True.intro⟩

private theorem read : SourceReadStep argument (atom 1) :=
  .principal argument (by decide) rfl

/-- Actual read paths reach the copies in a nested ordinary cut and
its guarded composition side. -/
theorem guarded_mixed_peak :
    ∃ join, SourceComputationSteps ((atom 1).cut body) join ∧
      SourceComputationSteps (argument.strictCutReduct body) join :=
  OpenExpr.argument_read_peak read faithful body

private def exposed : CubeSub 1 0 := fun _ => .top

#guard (argument.strictCutReduct body).inferAt emptyEnvironment exposed == some 7
#guard ((atom 1).strictCutReduct body).inferAt emptyEnvironment exposed == some 7

end MixedReadPeakExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
