import CubicalFaithfulNatElimination

namespace NatCubical.Glue.Sections.ComposedKanInference

open BoundSides (CubeSub Dimension)

def Unary.thenRule (first : Unary source middle) (next : Unary middle target) : Unary source target where
  value :=
    ⟨fun x => next.value.apply (first.value.apply x), fun x sub =>
      (next.value.natural _ sub).trans (congrArg next.value.apply (first.value.natural x sub))⟩
  code x := next.code (first.code x)
  sound x := (next.sound (first.code x)).trans (congrArg next.value.apply (first.sound x))

theorem Unary.thenRule_assoc (first : Unary firstFamily secondFamily) (middle : Unary secondFamily thirdFamily)
    (last : Unary thirdFamily fourthFamily) :
    (first.thenRule middle).thenRule last = first.thenRule (middle.thenRule last) := rfl

theorem Unary.quote_thenRule (first : Unary source middle) (next : Unary middle target) :
    FaithfulCodeQuotient.unary (first.thenRule next) =
      (FaithfulCodeQuotient.unary first).thenRule (FaithfulCodeQuotient.unary next) := by
  have codes :
      @Unary.code _ _ (FaithfulCodeQuotient.unary (first.thenRule next)) =
        @Unary.code _ _ ((FaithfulCodeQuotient.unary first).thenRule (FaithfulCodeQuotient.unary next)) := by
    funext d input
    refine Quotient.inductionOn input ?_
    intro raw
    rfl
  rw [Unary.mk.injEq]
  exact ⟨rfl, codes⟩

namespace NestedSystems.OpenPrograms

open SimpleFunctions (ReductionPath ReductionJoin)

theorem OpenExpr.infer_fused_unary (first : Unary source middle) (next : Unary middle target)
    (child : OpenExpr Γ source d) (env : Environment Γ d) (probe : CubeSub d e) :
    (OpenExpr.unary next (.unary first child)).inferAt env probe =
      (OpenExpr.unary (first.thenRule next) child).inferAt env probe := by
  simp only [OpenExpr.inferAt_unary, Option.map_map]
  rfl

mutual

/-- Compose adjacent registered unary rules even if their operand
still contains a free term variable. -/
inductive UnaryFusion : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → OpenExpr Γ family d → Prop
  | principal (first : Unary source intermediate) (next : Unary intermediate result) (child : OpenExpr Γ source d) :
      UnaryFusion (.unary next (.unary first child)) (.unary (first.thenRule next) child)
  | unary {Γ : List Family} {source family : Family} {d : Nat}
      (rule : Unary source family) {before after : OpenExpr Γ source d}
      (move : UnaryFusion before after) : UnaryFusion (.unary rule before) (.unary rule after)
  | binaryLeft {Γ : List Family} {source target family : Family} {d : Nat}
      (rule : Binary source target family) {before after : OpenExpr Γ source d}
      (right : OpenExpr Γ target d) (move : UnaryFusion before after) :
      UnaryFusion (.binary rule before right) (.binary rule after right)
  | binaryRight {Γ : List Family} {source target family : Family} {d : Nat}
      (rule : Binary source target family) (left : OpenExpr Γ source d)
      {before after : OpenExpr Γ target d} (move : UnaryFusion before after) :
      UnaryFusion (.binary rule left before) (.binary rule left after)
  | cap {Γ : List Family} {family : Family} {d : Nat}
      (base : family.context.Code (d+1)) {before after : OpenExpr Γ family d}
      (sides : OpenLines Γ family d) (move : UnaryFusion before after) :
      UnaryFusion (.compose base before sides) (.compose base after sides)
  | sides {Γ : List Family} {family : Family} {d : Nat}
      (base : family.context.Code (d+1)) (cap : OpenExpr Γ family d)
      {before after : OpenLines Γ family d} (move : LineFusion before after) :
      UnaryFusion (.compose base cap before) (.compose base cap after)
  | points {Γ : List Family} {family : Family} {d : Nat}
      (base : family.context.Code d) {before after : OpenPoints Γ family d}
      (move : PointFusion before after) : UnaryFusion (.system base before) (.system base after)
  | cutArgument {Γ : List Family} {source family : Family} {d : Nat}
      {before after : OpenExpr Γ source d} (body : OpenExpr (source :: Γ) family d)
      (move : UnaryFusion before after) : UnaryFusion (.cut before body) (.cut after body)
  | cutBody {Γ : List Family} {source family : Family} {d : Nat}
      (argument : OpenExpr Γ source d) {before after : OpenExpr (source :: Γ) family d}
      (move : UnaryFusion before after) : UnaryFusion (.cut argument before) (.cut argument after)

inductive LineFusion : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → OpenLines Γ family d → Prop
  | head {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) {before after : OpenExpr Γ family (d+1)}
      (tail : OpenLines Γ family d) (move : UnaryFusion before after) :
      LineFusion (.cons guard before tail) (.cons guard after tail)
  | tail {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) (body : OpenExpr Γ family (d+1))
      {before after : OpenLines Γ family d} (move : LineFusion before after) :
      LineFusion (.cons guard body before) (.cons guard body after)

inductive PointFusion : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → OpenPoints Γ family d → Prop
  | head {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) {before after : OpenExpr Γ family d}
      (tail : OpenPoints Γ family d) (move : UnaryFusion before after) :
      PointFusion (.cons guard before tail) (.cons guard after tail)
  | tail {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) (body : OpenExpr Γ family d)
      {before after : OpenPoints Γ family d} (move : PointFusion before after) :
      PointFusion (.cons guard body before) (.cons guard body after)

end

mutual

theorem UnaryFusion.sound : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    UnaryFusion first next → first.Same next
  | _, _, _, _, _, .principal first next child =>
    OpenExpr.Same.of_observe (fun env {_} probe =>
      congrArg (Option.map _) (OpenExpr.infer_fused_unary first next child env probe))
  | _, _, _, _, _, .unary rule move => OpenExpr.Same.unary rule move.sound
  | _, _, _, _, _, .binaryLeft rule right move => OpenExpr.Same.binary rule move.sound (.refl right)
  | _, _, _, _, _, .binaryRight rule left move => OpenExpr.Same.binary rule (.refl left) move.sound
  | _, _, _, _, _, .cap _ sides move => OpenExpr.Same.compose rfl move.sound (.refl sides)
  | _, _, _, _, _, .sides _ cap move => OpenExpr.Same.compose rfl (.refl cap) move.sound
  | _, _, _, _, _, .points _ move => OpenExpr.Same.system rfl move.sound
  | _, _, _, _, _, .cutArgument body move => OpenExpr.Same.cut move.sound (.refl body)
  | _, _, _, _, _, .cutBody arg move => OpenExpr.Same.cut (.refl arg) move.sound

theorem LineFusion.sound : ∀ {Γ family d} {first next : OpenLines Γ family d},
    LineFusion first next → first.Same next
  | _, _, _, _, _, .head _ tail move => OpenLines.Same.cons rfl move.sound (.refl tail)
  | _, _, _, _, _, .tail _ body move => OpenLines.Same.cons rfl (.refl body) move.sound

theorem PointFusion.sound : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    PointFusion first next → first.Same next
  | _, _, _, _, _, .head _ tail move => OpenPoints.Same.cons rfl move.sound (.refl tail)
  | _, _, _, _, _, .tail _ body move => OpenPoints.Same.cons rfl (.refl body) move.sound

end

private theorem fused_selection (first : Unary source middle) (next : Unary middle target)
    {left right : Expr source d} (same : left.ProbeSame right) :
    (Expr.unary next (.unary first left)).ProbeSame (.unary (first.thenRule next) right) := by
  have composition : (Expr.unary next (.unary first right)).ProbeSame
      (.unary (first.thenRule next) right) := by
    apply Expr.ProbeSame.of_observe
    intro e probe
    exact congrArg (Option.map target.codes.denote)
      (OpenExpr.infer_fused_unary first next (.closed right) emptyEnvironment probe)
  exact fun {_} probe =>
    Expr.ProbeSame.trans (Expr.ProbeSame.unary next (Expr.ProbeSame.unary first same)) composition probe

mutual

/-- Fusion preserves the optional checked shape selected under partial
assignments. The argument has no need to select or check successfully. -/
theorem UnaryFusion.selection : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    UnaryFusion first next → {left right : PartialEnvironment Γ d} →
    PartialEnvironment.SelectionRelated left right →
    Option.Rel Expr.ProbeSame (first.selectClosed left) (next.selectClosed right)
  | _, _, _, _, _, .principal first next child, _, _, related => by
    simp only [OpenExpr.selectClosed, Option.map_map]
    exact related_map (child.selectClosed_related related) _ _ (fused_selection first next)
  | _, _, _, _, _, .unary rule child, _, _, related =>
    related_map (child.selection related) _ _ (Expr.ProbeSame.unary rule)
  | _, _, _, _, _, .binaryLeft rule right child, _, _, related =>
    related_bind (child.selection related) _ _ (fun head =>
      related_map (right.selectClosed_related related) _ _ (Expr.ProbeSame.binary rule head))
  | _, _, _, _, _, .binaryRight rule left child, _, _, related =>
    related_bind (left.selectClosed_related related) _ _ (fun head =>
      related_map (child.selection related) _ _ (Expr.ProbeSame.binary rule head))
  | _, _, _, _, _, .cap base sides child, _, _, related =>
    related_bind (child.selection related) _ _ (fun head =>
      related_map (sides.selectClosed_related related) _ _ (Expr.ProbeSame.compose base head))
  | _, _, _, _, _, .sides base cap child, _, _, related =>
    related_bind (cap.selectClosed_related related) _ _ (fun head =>
      related_map (child.selection related) _ _ (Expr.ProbeSame.compose base head))
  | _, _, _, _, _, .points base child, _, _, related =>
    related_map (child.selection related) _ _ (Expr.ProbeSame.system base)
  | _, family, _, _, _, @UnaryFusion.cutArgument _ binder _ _ _ _ body child, _, _, related =>
    related_bind (child.selection related) _ _ (fun head =>
      related_map (body.selectClosed_related (related.extend head)) _ _
        (Expr.ProbeSame.binary (checkedBody binder family) head))
  | _, family, _, _, _, @UnaryFusion.cutBody _ binder _ _ arg _ _ child, _, _, related =>
    related_bind (arg.selectClosed_related related) _ _ (fun head =>
      related_map (child.selection (related.extend head)) _ _
        (Expr.ProbeSame.binary (checkedBody binder family) head))

theorem LineFusion.selection : ∀ {Γ family d} {first next : OpenLines Γ family d},
    LineFusion first next → {left right : PartialEnvironment Γ d} →
    PartialEnvironment.SelectionRelated left right →
    Option.Rel Lines.ProbeSame (first.selectClosed left) (next.selectClosed right)
  | _, _, _, _, _, .head guard tail child, _, _, related =>
    related_bind (child.selection (related.reindex CubeSub.weaken)) _ _ (fun head =>
      related_map (tail.selectClosed_related related) _ _ (Lines.ProbeSame.cons guard head))
  | _, _, _, _, _, .tail guard body child, _, _, related =>
    related_bind (body.selectClosed_related (related.reindex CubeSub.weaken)) _ _ (fun head =>
      related_map (child.selection related) _ _ (Lines.ProbeSame.cons guard head))

theorem PointFusion.selection : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    PointFusion first next → {left right : PartialEnvironment Γ d} →
    PartialEnvironment.SelectionRelated left right →
    Option.Rel Points.ProbeSame (first.selectClosed left) (next.selectClosed right)
  | _, _, _, _, _, .head guard tail child, _, _, related =>
    related_bind (child.selection related) _ _ (fun head =>
      related_map (tail.selectClosed_related related) _ _ (Points.ProbeSame.cons guard head))
  | _, _, _, _, _, .tail guard body child, _, _, related =>
    related_bind (body.selectClosed_related related) _ _ (fun head =>
      related_map (child.selection related) _ _ (Points.ProbeSame.cons guard head))

end

private theorem same_selected_codes {first next : Option (Expr family d)}
    (compared : Option.Rel Expr.ProbeSame first next) (faithful : FaithfulCodes family d) :
    (first.bind (fun term => term.inferAt CubeSub.identity)) =
      (next.bind (fun term => term.inferAt CubeSub.identity)) := by
  cases compared with
  | none => rfl
  | @some first next same =>
    simp only [Option.bind_some]
    have interpreted := same.observe CubeSub.identity
    cases left : first.inferAt CubeSub.identity <;> cases right : next.inferAt CubeSub.identity <;>
      rw [left, right] at interpreted
    · cases interpreted
    · cases interpreted
    · exact congrArg some (faithful (Option.some.inj interpreted))

theorem UnaryFusion.readUnder_eq {first next : OpenExpr Γ family d}
    (move : UnaryFusion first next) (known : PartialEnvironment Γ d)
    (faithful : FaithfulCodes family d) : first.readUnder known = next.readUnder known :=
  same_selected_codes (move.selection (PartialEnvironment.SelectionRelated.refl known)) faithful

/-- A readable root absorbs a fusion at any written position, with the
same literal readback atom under the faithful code hypothesis. -/
theorem UnaryFusion.readable_root_join {first next : OpenExpr Γ family d}
    (move : UnaryFusion first next) (faithful : FaithfulCodes family d) {code : family.Code d}
    (read : first.closedRead = some code) : SourceComputationSteps next (.closed (.ordinary (.given code))) :=
  next.reaches_closedRead faithful ((move.readUnder_eq PartialEnvironment.empty faithful).symm.trans read)

mutual

theorem UnaryFusion.rank : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    UnaryFusion first next → (weights : VariableWeights Γ) →
    first.cutWeight weights = next.cutWeight weights ∧ next.readSize < first.readSize
  | _, _, _, _, _, .principal _ _ child, _ => ⟨rfl, Nat.lt_succ_self (child.readSize+1)⟩
  | _, _, _, _, _, .unary _ move, weights =>
    let inner := move.rank weights
    ⟨inner.1, Nat.add_lt_add_right inner.2 _⟩
  | _, _, _, _, _, .binaryLeft _ _ move, weights =>
    let inner := move.rank weights
    ⟨congrArg (· + _) inner.1, Nat.add_lt_add_right (Nat.add_lt_add_right inner.2 _) _⟩
  | _, _, _, _, _, .binaryRight _ _ move, weights =>
    let inner := move.rank weights
    ⟨congrArg (_ + ·) inner.1, Nat.add_lt_add_right (Nat.add_lt_add_left inner.2 _) _⟩
  | _, _, _, _, _, .cap _ _ move, weights =>
    let inner := move.rank weights
    ⟨congrArg (· + _) inner.1, Nat.add_lt_add_right (Nat.add_lt_add_right inner.2 _) _⟩
  | _, _, _, _, _, .sides _ _ move, weights =>
    let inner := move.rank weights
    ⟨congrArg (_ + ·) inner.1, Nat.add_lt_add_right (Nat.add_lt_add_left inner.2 _) _⟩
  | _, _, _, _, _, .points _ move, weights =>
    let inner := move.rank weights
    ⟨inner.1, Nat.add_lt_add_right inner.2 _⟩
  | _, _, _, _, _, .cutArgument body move, weights => by
    obtain ⟨same, less⟩ := move.rank weights
    constructor
    · simp only [OpenExpr.cutWeight, same]
    · exact Nat.add_lt_add_right (Nat.add_lt_add_right less _) _
  | _, _, _, _, _, .cutBody arg move, weights =>
    let inner := move.rank (weights.extend (arg.cutWeight weights))
    ⟨congrArg (fun value => arg.cutWeight weights + value + 1) inner.1,
      Nat.add_lt_add_right (Nat.add_lt_add_left inner.2 _) _⟩

theorem LineFusion.rank : ∀ {Γ family d} {first next : OpenLines Γ family d},
    LineFusion first next → (weights : VariableWeights Γ) →
    first.cutWeight weights = next.cutWeight weights ∧ next.readSize < first.readSize
  | _, _, _, _, _, .head _ _ move, weights =>
    let inner := move.rank weights
    ⟨congrArg (· + _) inner.1, Nat.add_lt_add_right inner.2 _⟩
  | _, _, _, _, _, .tail _ _ move, weights =>
    let inner := move.rank weights
    ⟨congrArg (_ + ·) inner.1, Nat.add_lt_add_left inner.2 _⟩

theorem PointFusion.rank : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    PointFusion first next → (weights : VariableWeights Γ) →
    first.cutWeight weights = next.cutWeight weights ∧ next.readSize < first.readSize
  | _, _, _, _, _, .head _ _ move, weights =>
    let inner := move.rank weights
    ⟨congrArg (· + _) inner.1, Nat.add_lt_add_right inner.2 _⟩
  | _, _, _, _, _, .tail _ _ move, weights =>
    let inner := move.rank weights
    ⟨congrArg (_ + ·) inner.1, Nat.add_lt_add_left inner.2 _⟩

end

mutual

theorem UnaryFusion.reindex : ∀ {Γ family d e} {before after : OpenExpr Γ family d},
    UnaryFusion before after → (map : CubeSub d e) →
    UnaryFusion (before.reindex map) (after.reindex map)
  | _, _, _, _, _, _, .principal first next child, map => .principal first next (child.reindex map)
  | _, _, _, _, _, _, .unary rule inside, map =>
    .unary rule (inside.reindex map)
  | _, _, _, _, _, _, .binaryLeft rule right inside, map =>
    .binaryLeft rule (right.reindex map) (inside.reindex map)
  | _, _, _, _, _, _, .binaryRight rule left inside, map =>
    .binaryRight rule (left.reindex map) (inside.reindex map)
  | _, family, _, _, _, _, .cap base sides inside, map =>
    .cap (family.context.rename base map.lift) (sides.reindex map) (inside.reindex map)
  | _, family, _, _, _, _, .sides base cap inside, map =>
    .sides (family.context.rename base map.lift) (cap.reindex map) (inside.reindex map)
  | _, family, _, _, _, _, .points base inside, map =>
    .points (family.context.rename base map) (inside.reindex map)
  | _, _, _, _, _, _, .cutArgument body inside, map =>
    .cutArgument (body.reindex map) (inside.reindex map)
  | _, _, _, _, _, _, .cutBody argument inside, map =>
    .cutBody (argument.reindex map)
      (inside.reindex map)

theorem LineFusion.reindex : ∀ {Γ family d e} {before after : OpenLines Γ family d},
    LineFusion before after → (map : CubeSub d e) →
    LineFusion (before.reindex map) (after.reindex map)
  | _, _, _, _, _, _, .head guard tail inside, map =>
    .head (guard.subst map) (tail.reindex map) (inside.reindex map.lift)
  | _, _, _, _, _, _, .tail guard body inside, map =>
    .tail (guard.subst map) (body.reindex map.lift) (inside.reindex map)

theorem PointFusion.reindex : ∀ {Γ family d e} {before after : OpenPoints Γ family d},
    PointFusion before after → (map : CubeSub d e) →
    PointFusion (before.reindex map) (after.reindex map)
  | _, _, _, _, _, _, .head guard tail inside, map =>
    .head (guard.subst map) (tail.reindex map) (inside.reindex map)
  | _, _, _, _, _, _, .tail guard body inside, map =>
    .tail (guard.subst map) (body.reindex map) (inside.reindex map)

end
mutual

theorem UnaryFusion.substVars : ∀ {Γ Δ family d} {first next : OpenExpr Γ family d},
    UnaryFusion first next → (substitution : OrdinarySubstitution Γ Δ d) →
      UnaryFusion (first.substVars substitution) (next.substVars substitution)
  | _, _, _, _, _, _, .principal first next child, substitution =>
    .principal first next (child.substVars substitution)
  | _, _, _, _, _, _, .unary rule child, substitution => .unary rule (child.substVars substitution)
  | _, _, _, _, _, _, .binaryLeft rule right child, substitution =>
    .binaryLeft rule (right.substVars substitution) (child.substVars substitution)
  | _, _, _, _, _, _, .binaryRight rule left child, substitution =>
    .binaryRight rule (left.substVars substitution) (child.substVars substitution)
  | _, _, _, _, _, _, .cap base sides child, substitution =>
    .cap base (sides.substVars substitution) (child.substVars substitution)
  | _, _, _, _, _, _, .sides base cap child, substitution =>
    .sides base (cap.substVars substitution) (child.substVars substitution)
  | _, _, _, _, _, _, .points base child, substitution => .points base (child.substVars substitution)
  | _, _, _, _, _, _, .cutArgument body child, substitution =>
    .cutArgument (body.substVars (substitution.lift _)) (child.substVars substitution)
  | _, _, _, _, _, _, .cutBody argument child, substitution =>
    .cutBody (argument.substVars substitution) (child.substVars (substitution.lift _))

theorem LineFusion.substVars : ∀ {Γ Δ family d} {first next : OpenLines Γ family d},
    LineFusion first next → (substitution : OrdinarySubstitution Γ Δ d) →
      LineFusion (first.substVars substitution) (next.substVars substitution)
  | _, _, _, _, _, _, .head guard rest child, substitution =>
    .head guard (rest.substVars substitution) (child.substVars substitution.weakenDimension)
  | _, _, _, _, _, _, .tail guard body child, substitution =>
    .tail guard (body.substVars substitution.weakenDimension) (child.substVars substitution)

theorem PointFusion.substVars : ∀ {Γ Δ family d} {first next : OpenPoints Γ family d},
    PointFusion first next → (substitution : OrdinarySubstitution Γ Δ d) →
      PointFusion (first.substVars substitution) (next.substVars substitution)
  | _, _, _, _, _, _, .head guard rest child, substitution =>
    .head guard (rest.substVars substitution) (child.substVars substitution)
  | _, _, _, _, _, _, .tail guard body child, substitution =>
    .tail guard (body.substVars substitution) (child.substVars substitution)

end

theorem UnaryFusion.mixed {first next : OpenExpr Γ family d}
    (move : UnaryFusion first next) (substitution : MixedSubstitution Γ Δ d e) :
    UnaryFusion (substitution.act first) (substitution.act next) :=
  (move.reindex substitution.cube).substVars substitution.ordinary

abbrev ComputationWithFusion (first next : OpenExpr Γ family d) : Prop :=
  SourceComputationStep first next ∨ UnaryFusion first next

theorem ComputationWithFusion.stronglyNormalizing :
    WellFounded (fun next first : OpenExpr Γ family d => ComputationWithFusion first next) := by
  apply Subrelation.wf ?_ (InvImage.wf OpenExpr.computationRank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  intro next first step
  rcases step with old | fused
  · exact old.decreases
  · obtain ⟨same, less⟩ := fused.rank VariableWeights.zero
    change Prod.Lex Nat.lt Nat.lt (next.cutWeight _, next.readSize) (first.cutWeight _, first.readSize)
    rw [same]
    exact Prod.Lex.right _ less

theorem ComputationWithFusion.sound {first next : OpenExpr Γ family d} (move : ComputationWithFusion first next) :
    first.Same next := move.elim SourceComputationStep.sound UnaryFusion.sound

theorem UnaryFusion.renameVars {first next : OpenExpr Γ family d}
    (move : UnaryFusion first next) (rename : Renaming Γ Δ) :
    UnaryFusion (first.renameVars rename) (next.renameVars rename) := by
  rw [← (first.renameVars rename).subst_identity, ← (next.renameVars rename).subst_identity,
    OpenExpr.subst_after_rename, OpenExpr.subst_after_rename]
  exact move.substVars (OrdinarySubstitution.precompose (OrdinarySubstitution.identity Δ d) rename)

abbrev FusionPaths {Γ : List Family} {family : Family} {d : Nat} :=
  ReductionPath (UnaryFusion (Γ := Γ) (family := family) (d := d))

private abbrev LineFusionPaths {Γ : List Family} {family : Family} {d : Nat} :=
  ReductionPath (LineFusion (Γ := Γ) (family := family) (d := d))

private abbrev PointFusionPaths {Γ : List Family} {family : Family} {d : Nat} :=
  ReductionPath (PointFusion (Γ := Γ) (family := family) (d := d))

private abbrev ReplacementFusionPaths (first next : OrdinarySubstitution Γ Δ d) : Prop :=
  ∀ {family} (name : Variable Γ family), FusionPaths (first name) (next name)

namespace ReplacementFusionPaths

theorem lift {first next : OrdinarySubstitution Γ Δ d} (paths : ReplacementFusionPaths first next)
    (binder : Family) : ReplacementFusionPaths (first.lift binder) (next.lift binder) := by
  intro family name
  cases name with
  | here => exact .refl _
  | there old =>
    exact (paths old).lift (fun expr => expr.renameVars (Renaming.shift Δ binder))
      (fun step => .single (step.renameVars (Renaming.shift Δ binder)))

theorem weakenDimension {first next : OrdinarySubstitution Γ Δ d} (paths : ReplacementFusionPaths first next) :
    ReplacementFusionPaths first.weakenDimension next.weakenDimension :=
  fun name => (paths name).lift (fun expr => expr.reindex CubeSub.weaken)
    (fun step => .single (step.reindex CubeSub.weaken))

theorem single {first next : OpenExpr Γ binder d} (path : FusionPaths first next) :
    ReplacementFusionPaths (OrdinarySubstitution.single first) (OrdinarySubstitution.single next) := by
  intro family name
  cases name with
  | here => exact path
  | there _ => exact .refl _

end ReplacementFusionPaths

mutual

/-- Reducing the replacements induces a genuine source path in the
substituted expression. Each occurrence gets its own contextual path. -/
theorem OpenExpr.subst_fusion_paths : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → {first next : OrdinarySubstitution Γ Δ d} → ReplacementFusionPaths first next →
    FusionPaths (term.substVars first) (term.substVars next)
  | _, _, _, _, .closed _, _, _, _ => .refl _
  | _, _, _, _, .var name, _, _, paths => paths name
  | _, _, _, _, .unary rule child, _, _, paths =>
    (child.subst_fusion_paths paths).lift (OpenExpr.unary rule) (fun move => .single (UnaryFusion.unary rule move))
  | _, _, _, _, .binary rule left right, first, next, paths =>
    ((left.subst_fusion_paths paths).lift (fun term => OpenExpr.binary rule term (right.substVars first))
      (fun move => .single (UnaryFusion.binaryLeft rule _ move))).trans
      ((right.subst_fusion_paths paths).lift (OpenExpr.binary rule (left.substVars next))
        (fun move => .single (UnaryFusion.binaryRight rule _ move)))
  | _, _, _, _, .compose base cap sides, first, next, paths =>
    ((cap.subst_fusion_paths paths).lift (fun term => OpenExpr.compose base term (sides.substVars first))
      (fun move => .single (UnaryFusion.cap base _ move))).trans
      ((sides.subst_fusion_paths paths).lift (OpenExpr.compose base (cap.substVars next))
        (fun move => .single (UnaryFusion.sides base _ move)))
  | _, _, _, _, .system base points, _, _, paths =>
    (points.subst_fusion_paths paths).lift (OpenExpr.system base) (fun move => .single (UnaryFusion.points base move))
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, first, next, paths =>
    ((argument.subst_fusion_paths paths).lift (fun term => OpenExpr.cut term (body.substVars (first.lift binder)))
      (fun move => .single (UnaryFusion.cutArgument _ move))).trans
      ((body.subst_fusion_paths (ReplacementFusionPaths.lift paths binder)).lift (OpenExpr.cut (argument.substVars next))
        (fun move => .single (UnaryFusion.cutBody _ move)))

private theorem OpenLines.subst_fusion_paths : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (sides : OpenLines Γ family d) → {first next : OrdinarySubstitution Γ Δ d} → ReplacementFusionPaths first next →
    LineFusionPaths (sides.substVars first) (sides.substVars next)
  | _, _, _, _, .nil, _, _, _ => .refl _
  | _, _, _, _, .cons guard body tail, first, next, paths =>
    ((body.subst_fusion_paths (ReplacementFusionPaths.weakenDimension paths)).lift
      (fun term => OpenLines.cons guard term (tail.substVars first))
      (fun move => .single (LineFusion.head guard _ move))).trans
      ((tail.subst_fusion_paths paths).lift (OpenLines.cons guard (body.substVars next.weakenDimension))
        (fun move => .single (LineFusion.tail guard _ move)))

private theorem OpenPoints.subst_fusion_paths : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → {first next : OrdinarySubstitution Γ Δ d} → ReplacementFusionPaths first next →
    PointFusionPaths (points.substVars first) (points.substVars next)
  | _, _, _, _, .nil, _, _, _ => .refl _
  | _, _, _, _, .cons guard body tail, first, next, paths =>
    ((body.subst_fusion_paths paths).lift (fun term => OpenPoints.cons guard term (tail.substVars first))
      (fun move => .single (PointFusion.head guard _ move))).trans
      ((tail.subst_fusion_paths paths).lift (OpenPoints.cons guard (body.substVars next))
        (fun move => .single (PointFusion.tail guard _ move)))

end

theorem UnaryFusion.cut_argument_join {first next : OpenExpr Γ binder d}
    (move : UnaryFusion first next) (body : OpenExpr (binder :: Γ) family d) :
    ReductionJoin ComputationWithFusion (first.strictCutReduct body) (.cut next body) := by
  let check := checkedBody binder family
  have replacements : ReplacementFusionPaths (OrdinarySubstitution.single first) (OrdinarySubstitution.single next) :=
    ReplacementFusionPaths.single (.single move)
  have left : FusionPaths (first.strictCutReduct body) (.binary check next (body.substVars (OrdinarySubstitution.single first))) :=
    .single (.binaryLeft check _ move)
  have right := (body.subst_fusion_paths replacements).lift (OpenExpr.binary check next)
    (fun step => ReductionPath.single (UnaryFusion.binaryRight check _ step))
  exact ⟨next.strictCutReduct body, (left.trans right).lift id (fun step => .single (.inr step)),
    .single (.inl (.inl (.principal _ _)))⟩

theorem UnaryFusion.cut_body_join {first next : OpenExpr (binder :: Γ) family d}
    (move : UnaryFusion first next) (argument : OpenExpr Γ binder d) :
    ReductionJoin ComputationWithFusion (argument.strictCutReduct first) (.cut argument next) :=
  ⟨argument.strictCutReduct next, .single (.inr (.binaryRight (checkedBody binder family) _
    (move.substVars (OrdinarySubstitution.single argument)))), .single (.inl (.inl (.principal _ _)))⟩

private theorem root_overlap (first : Unary source middle) (next : Unary middle target)
    {term : OpenExpr Γ source d} {after : OpenExpr Γ middle d}
    (inside : UnaryFusion (.unary first term) after) :
    ReductionJoin UnaryFusion (.unary (first.thenRule next) term) (.unary next after) := by
  cases inside with
  | principal earlier _ child =>
    exact ⟨_, .single (.principal earlier (first.thenRule next) child),
      .single (.principal (earlier.thenRule first) next child)⟩
  | unary _ move =>
    exact ⟨_, .single (.unary (first.thenRule next) move), .single (.principal first next _)⟩

mutual

theorem UnaryFusion.local_peak : ∀ {Γ family d} {source first next : OpenExpr Γ family d},
    (left : UnaryFusion source first) → UnaryFusion source next →
    ReductionJoin UnaryFusion first next
  | _, _, _, _, _, _, .principal first next child, right => by
    cases right with
    | principal _ _ _ => exact ReductionJoin.refl _ _
    | unary _ inside => exact root_overlap first next inside
  | _, _, _, _, _, _, .unary rule inside, right => by
    cases right with
    | principal first _ _ => exact (root_overlap first rule inside).symm
    | unary _ other =>
      exact ReductionJoin.map (OpenExpr.unary rule) (UnaryFusion.unary rule) (inside.local_peak other)
  | _, _, _, _, _, _, .binaryLeft rule rightTerm inside, right => by
    cases right with
    | binaryLeft _ _ other =>
      exact ReductionJoin.map (fun term => OpenExpr.binary rule term rightTerm)
        (UnaryFusion.binaryLeft rule rightTerm) (inside.local_peak other)
    | binaryRight _ _ other =>
      exact ⟨_, .single (UnaryFusion.binaryRight rule _ other), .single (UnaryFusion.binaryLeft rule _ inside)⟩
  | _, _, _, _, _, _, .binaryRight rule leftTerm inside, right => by
    cases right with
    | binaryLeft _ _ other =>
      exact ⟨_, .single (UnaryFusion.binaryLeft rule _ other), .single (UnaryFusion.binaryRight rule _ inside)⟩
    | binaryRight _ _ other =>
      exact ReductionJoin.map (OpenExpr.binary rule leftTerm) (UnaryFusion.binaryRight rule leftTerm)
        (inside.local_peak other)
  | _, _, _, _, _, _, .cap base sides inside, right => by
    cases right with
    | cap _ _ other =>
      exact ReductionJoin.map (fun term => OpenExpr.compose base term sides) (UnaryFusion.cap base sides)
        (inside.local_peak other)
    | sides _ _ other =>
      exact ⟨_, .single (UnaryFusion.sides base _ other), .single (UnaryFusion.cap base _ inside)⟩
  | _, _, _, _, _, _, .sides base cap inside, right => by
    cases right with
    | cap _ _ other =>
      exact ⟨_, .single (UnaryFusion.cap base _ other), .single (UnaryFusion.sides base _ inside)⟩
    | sides _ _ other =>
      exact ReductionJoin.map (OpenExpr.compose base cap) (UnaryFusion.sides base cap)
        (inside.local_peak other)
  | _, _, _, _, _, _, .points base inside, right => by
    cases right with
    | points _ other =>
      exact ReductionJoin.map (OpenExpr.system base) (UnaryFusion.points base)
        (inside.local_peak other)
  | _, _, _, _, _, _, .cutArgument body inside, right => by
    cases right with
    | cutArgument _ other =>
      exact ReductionJoin.map (fun term => OpenExpr.cut term body) (UnaryFusion.cutArgument body)
        (inside.local_peak other)
    | cutBody _ other =>
      exact ⟨_, .single (UnaryFusion.cutBody _ other), .single (UnaryFusion.cutArgument _ inside)⟩
  | _, _, _, _, _, _, .cutBody argument inside, right => by
    cases right with
    | cutArgument _ other =>
      exact ⟨_, .single (UnaryFusion.cutArgument _ other), .single (UnaryFusion.cutBody _ inside)⟩
    | cutBody _ other =>
      exact ReductionJoin.map (OpenExpr.cut argument) (UnaryFusion.cutBody argument)
        (inside.local_peak other)

theorem LineFusion.local_peak : ∀ {Γ family d} {source first next : OpenLines Γ family d},
    (left : LineFusion source first) → LineFusion source next →
    ReductionJoin LineFusion first next
  | _, _, _, _, _, _, .head guard tail inside, right => by
    cases right with
    | head _ _ other =>
      exact ReductionJoin.map (fun term => OpenLines.cons guard term tail) (LineFusion.head guard tail)
        (inside.local_peak other)
    | tail _ _ other =>
      exact ⟨_, .single (LineFusion.tail guard _ other), .single (LineFusion.head guard _ inside)⟩
  | _, _, _, _, _, _, .tail guard body inside, right => by
    cases right with
    | head _ _ other =>
      exact ⟨_, .single (LineFusion.head guard _ other), .single (LineFusion.tail guard _ inside)⟩
    | tail _ _ other =>
      exact ReductionJoin.map (OpenLines.cons guard body) (LineFusion.tail guard body)
        (inside.local_peak other)

theorem PointFusion.local_peak : ∀ {Γ family d} {source first next : OpenPoints Γ family d},
    (left : PointFusion source first) → PointFusion source next →
    ReductionJoin PointFusion first next
  | _, _, _, _, _, _, .head guard tail inside, right => by
    cases right with
    | head _ _ other =>
      exact ReductionJoin.map (fun term => OpenPoints.cons guard term tail) (PointFusion.head guard tail)
        (inside.local_peak other)
    | tail _ _ other =>
      exact ⟨_, .single (PointFusion.tail guard _ other), .single (PointFusion.head guard _ inside)⟩
  | _, _, _, _, _, _, .tail guard branch inside, right => by
    cases right with
    | head _ _ other =>
      exact ⟨_, .single (PointFusion.head guard _ other), .single (PointFusion.tail guard _ inside)⟩
    | tail _ _ other =>
      exact ReductionJoin.map (OpenPoints.cons guard branch) (PointFusion.tail guard branch)
        (inside.local_peak other)

end

theorem unaryFusion_confluent {term first next : OpenExpr Γ family d}
    (left : ReductionPath UnaryFusion term first) (right : ReductionPath UnaryFusion term next) :
    ReductionJoin UnaryFusion first next :=
  ReductionPath.newman
    (Subrelation.wf (fun move => Or.inr move) ComputationWithFusion.stronglyNormalizing)
    UnaryFusion.local_peak left right

end NestedSystems.OpenPrograms

namespace NativeNat.Methods

open NestedSystems.OpenPrograms

theorem successor_rules {context : AnnotatedJudgementCheck.Language}
    {motive : OpenDependentResult.Motive (family context)} (methods : Methods motive) :
    (successor context).thenRule methods.rule = methods.rule.thenRule methods.step := rfl

/-- The actual open successor redex and its unfolding have a common
one-step reduct, including when the input itself is an ordinary variable. -/
theorem open_successor_peak {context : AnnotatedJudgementCheck.Language}
    {motive : OpenDependentResult.Motive (family context)} (methods : Methods motive)
    (input : OpenExpr Γ (family context) d) :
    ∃ join, UnaryFusion (methods.eliminate (.unary (successor context) input)) join ∧
      UnaryFusion (.unary methods.step (methods.eliminate input)) join := by
  refine ⟨.unary (methods.rule.thenRule methods.step) input, ?_, .principal _ _ _⟩
  exact methods.successor_rules ▸ UnaryFusion.principal (successor context) methods.rule input

end NativeNat.Methods
end NatCubical.Glue.Sections.ComposedKanInference

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open BoundSides (CubeSub)
open ComposedKanInference (Family)
open ComposedKanInference.NestedSystems.OpenPrograms
open SimpleFunctions (ReductionPath)

variable {Γ : List Family} {original : Family} {d e : Nat}

mutual

theorem quoteFusion : ∀ {Γ original d} {first next : OpenExpr Γ original d},
    UnaryFusion first next → UnaryFusion (quoteOpen first) (quoteOpen next)
  | _, _, _, _, _, .principal first next input => by
    simpa only [quoteOpen, first.quote_thenRule next] using
      (UnaryFusion.principal (unary first) (unary next) (quoteOpen input))
  | _, _, _, _, _, .unary rule inside => .unary (unary rule) (quoteFusion inside)
  | _, _, _, _, _, .binaryLeft rule right inside =>
    .binaryLeft (binary rule) (quoteOpen right) (quoteFusion inside)
  | _, _, _, _, _, .binaryRight rule left inside =>
    .binaryRight (binary rule) (quoteOpen left) (quoteFusion inside)
  | _, resultFamily, _, _, _, .cap base sides inside => by
    simp only [quoteOpen]
    exact .cap (quote resultFamily.context base) (quoteOpenLines sides) (quoteFusion inside)
  | _, resultFamily, _, _, _, .sides base cap inside => by
    simp only [quoteOpen]
    exact .sides (quote resultFamily.context base) (quoteOpen cap) (quoteLineFusion inside)
  | _, resultFamily, _, _, _, .points base inside => by
    simp only [quoteOpen]
    exact .points (quote resultFamily.context base) (quotePointFusion inside)
  | _, _, _, _, _, .cutArgument body inside =>
    .cutArgument (quoteOpen body) (quoteFusion inside)
  | _, _, _, _, _, .cutBody arg inside => .cutBody (quoteOpen arg) (quoteFusion inside)

theorem quoteLineFusion : ∀ {Γ original d} {first next : OpenLines Γ original d},
    LineFusion first next → LineFusion (quoteOpenLines first) (quoteOpenLines next)
  | _, _, _, _, _, .head guard tail inside => .head guard (quoteOpenLines tail) (quoteFusion inside)
  | _, _, _, _, _, .tail guard line inside => .tail guard (quoteOpen line) (quoteLineFusion inside)

theorem quotePointFusion : ∀ {Γ original d} {first next : OpenPoints Γ original d},
    PointFusion first next → PointFusion (quoteOpenPoints first) (quoteOpenPoints next)
  | _, _, _, _, _, .head guard tail inside => .head guard (quoteOpenPoints tail) (quoteFusion inside)
  | _, _, _, _, _, .tail guard point inside => .tail guard (quoteOpen point) (quotePointFusion inside)

end

namespace SourceQuotient

/-- Native fusion is an actual extra step of the faithful written
presentation. The cut, readback and fusion relation has the same rank. -/
def StepWithFusion (first next : SourceQuotient Γ original d) : Prop :=
  ComputationWithFusion first.written next.written

theorem StepWithFusion.stronglyNormalizing :
    WellFounded (fun next first : SourceQuotient Γ original d => StepWithFusion first next) :=
  InvImage.wf written ComputationWithFusion.stronglyNormalizing

theorem fusion_presents {first next : OpenExpr Γ original d} (step : UnaryFusion first next) :
    StepWithFusion (present first) (present next) :=
  .inr (quoteFusion step)

theorem StepWithFusion.inferAt_eq {first next : SourceQuotient Γ original d}
    (step : StepWithFusion first next) (env : Environment Γ d) (probe : CubeSub d e) :
    first.inferAt env probe = next.inferAt env probe := by
  have meanings := (ComputationWithFusion.sound step).observe (quoteEnvironment Γ env) probe
  change (first.inferAt env probe).map (family original).codes.denote =
      (next.inferAt env probe).map (family original).codes.denote at meanings
  cases left : first.inferAt env probe <;> cases right : next.inferAt env probe <;>
    rw [left, right] at meanings
  · cases meanings
  · cases meanings
  · exact congrArg some (family_faithful original e (Option.some.inj meanings))

end SourceQuotient
end NatCubical.Glue.Sections.FaithfulCodeQuotient

namespace NatCubical.Glue.Sections.ComposedKanInference.NativeNat.Methods

open NestedSystems.OpenPrograms (OpenExpr)
open FaithfulCodeQuotient (SourceQuotient)

theorem quotient_open_successor_peak {context : AnnotatedJudgementCheck.Language}
    {motive : OpenDependentResult.Motive (family context)} (methods : Methods motive)
    (input : OpenExpr Γ (family context) d) :
    ∃ join, SourceQuotient.StepWithFusion (SourceQuotient.present
        (methods.eliminate (.unary (successor context) input))) join ∧
      SourceQuotient.StepWithFusion (SourceQuotient.present (.unary methods.step (methods.eliminate input))) join := by
  obtain ⟨term, first, second⟩ := methods.open_successor_peak input
  exact ⟨SourceQuotient.present term, SourceQuotient.fusion_presents first, SourceQuotient.fusion_presents second⟩

end NatCubical.Glue.Sections.ComposedKanInference.NativeNat.Methods
