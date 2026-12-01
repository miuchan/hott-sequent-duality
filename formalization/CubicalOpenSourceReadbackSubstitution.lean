import CubicalOpenSourceReadbackPeaks

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)

variable {Γ Δ : List Family} {family binder : Family} {d : Nat}

/-- A successful selection only reads its available variables.
Their replacements must refer to slots carrying the same expressions. -/
def PartialEnvironment.SlotTransport (old : PartialEnvironment Γ d)
    (substitution : OrdinarySubstitution Γ Δ d) (next : PartialEnvironment Δ d) : Prop :=
  ∀ {family} (name : Variable Γ family) {entry : Expr family d}, old name = some entry →
    ∃ target : Variable Δ family, substitution name = .var target ∧ next target = some entry

theorem PartialEnvironment.SlotTransport.lift {old : PartialEnvironment Γ d}
    {substitution : OrdinarySubstitution Γ Δ d} {next : PartialEnvironment Δ d}
    (along : PartialEnvironment.SlotTransport old substitution next) (value : Expr binder d) :
    PartialEnvironment.SlotTransport (old.extend value) (substitution.lift binder) (next.extend value) := by
  intro family name entry found
  cases name with
  | here => exact ⟨.here, rfl, found⟩
  | there previous =>
    obtain ⟨target, variableEq, recorded⟩ := along previous found
    change substitution previous = OpenExpr.var target at variableEq
    refine ⟨.there target, ?_, recorded⟩
    change ((substitution previous).renameVars (Renaming.shift Δ binder)) = _
    rw [variableEq]
    rfl

theorem PartialEnvironment.SlotTransport.weaken {old : PartialEnvironment Γ d}
    {substitution : OrdinarySubstitution Γ Δ d} {next : PartialEnvironment Δ d}
    (along : PartialEnvironment.SlotTransport old substitution next) :
    PartialEnvironment.SlotTransport (old.reindex CubeSub.weaken) substitution.weakenDimension
      (next.reindex CubeSub.weaken) := by
  intro family name entry found
  change ((old name).map (fun value => value.reindex CubeSub.weaken)) = some entry at found
  obtain ⟨original, prior, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨target, variableEq, recorded⟩ := along name prior
  change substitution name = OpenExpr.var target at variableEq
  change next target = some original at recorded
  refine ⟨target, ?_, ?_⟩
  · change (substitution name).reindex CubeSub.weaken = _
    rw [variableEq]
    rfl
  · change ((next target).map (fun value => value.reindex CubeSub.weaken)) = _
    rw [recorded]
    rfl

private theorem select_map {first next : Option A} {f : A → B} {result : B}
    (preserve : ∀ {value}, first = some value → next = some value)
    (found : first.map f = some result) : next.map f = some result := by
  obtain ⟨input, read, chosen⟩ := Option.map_eq_some_iff.mp found
  exact Option.map_eq_some_iff.mpr ⟨input, preserve read, chosen⟩

private theorem select_bind {first next : Option A} {f g : A → Option B} {result : B}
    (preserve : ∀ {value}, first = some value → next = some value)
    (continuation : ∀ value, f value = some result → g value = some result)
    (found : first.bind f = some result) : next.bind g = some result := by
  obtain ⟨input, read, chosen⟩ := Option.bind_eq_some_iff.mp found
  exact Option.bind_eq_some_iff.mpr ⟨input, preserve read, continuation input chosen⟩

mutual

theorem OpenExpr.selectClosed_subst_slots : ∀ {Γ Δ family d}
    (term : OpenExpr Γ family d) (substitution : OrdinarySubstitution Γ Δ d)
    {old : PartialEnvironment Γ d} {next : PartialEnvironment Δ d},
    PartialEnvironment.SlotTransport old substitution next →
    ∀ {selected}, term.selectClosed old = some selected →
      (term.substVars substitution).selectClosed next = some selected
  | _, _, _, _, .closed _, _, _, _, _, _, found => found
  | _, _, _, _, .var name, substitution, _, next, along, _, found => by
    obtain ⟨target, variableEq, recorded⟩ := along name found
    change substitution name = OpenExpr.var target at variableEq
    change (substitution name).selectClosed next = _
    rw [variableEq]
    exact recorded
  | _, _, _, _, .unary _ child, substitution, _, _, along, _, found =>
    select_map (child.selectClosed_subst_slots substitution along) found
  | _, _, _, _, .binary _ left right, substitution, _, _, along, _, found =>
    select_bind (left.selectClosed_subst_slots substitution along)
      (fun _ => select_map (right.selectClosed_subst_slots substitution along)) found
  | _, _, _, _, .compose _ cap sides, substitution, _, _, along, _, found =>
    select_bind (cap.selectClosed_subst_slots substitution along)
      (fun _ => select_map (sides.selectClosed_subst_slots substitution along)) found
  | _, _, _, _, .system _ points, substitution, _, _, along, _, found =>
    select_map (points.selectClosed_subst_slots substitution along) found
  | _, _, _, _, .cut argument body, substitution, _, _, along, _, found =>
    select_bind (argument.selectClosed_subst_slots substitution along)
      (fun value => select_map (body.selectClosed_subst_slots (substitution.lift _)
        (PartialEnvironment.SlotTransport.lift along value))) found

theorem OpenLines.selectClosed_subst_slots : ∀ {Γ Δ family d}
    (sides : OpenLines Γ family d) (substitution : OrdinarySubstitution Γ Δ d)
    {old : PartialEnvironment Γ d} {next : PartialEnvironment Δ d},
    PartialEnvironment.SlotTransport old substitution next →
    ∀ {selected}, sides.selectClosed old = some selected →
      (sides.substVars substitution).selectClosed next = some selected
  | _, _, _, _, .nil, _, _, _, _, _, found => found
  | _, _, _, _, .cons _ body rest, substitution, _, _, along, _, found =>
    select_bind (body.selectClosed_subst_slots substitution.weakenDimension (PartialEnvironment.SlotTransport.weaken along))
      (fun _ => select_map (rest.selectClosed_subst_slots substitution along)) found

theorem OpenPoints.selectClosed_subst_slots : ∀ {Γ Δ family d}
    (points : OpenPoints Γ family d) (substitution : OrdinarySubstitution Γ Δ d)
    {old : PartialEnvironment Γ d} {next : PartialEnvironment Δ d},
    PartialEnvironment.SlotTransport old substitution next →
    ∀ {selected}, points.selectClosed old = some selected →
      (points.substVars substitution).selectClosed next = some selected
  | _, _, _, _, .nil, _, _, _, _, _, found => found
  | _, _, _, _, .cons _ body rest, substitution, _, _, along, _, found =>
    select_bind (body.selectClosed_subst_slots substitution along)
      (fun _ => select_map (rest.selectClosed_subst_slots substitution along)) found

end

theorem OpenExpr.closedRead_subst (term : OpenExpr Γ family d)
    (substitution : OrdinarySubstitution Γ Δ d)
    (selected : (term.selectClosed PartialEnvironment.empty).isSome = true) :
    (term.substVars substitution).closedRead = term.closedRead := by
  obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp selected
  have slots : PartialEnvironment.SlotTransport PartialEnvironment.empty substitution PartialEnvironment.empty := by
    intro family name entry impossible
    cases impossible
  have still := term.selectClosed_subst_slots substitution slots found
  simp only [OpenExpr.closedRead, OpenExpr.readUnder, still, found]

private theorem positive_subst (term : OpenExpr Γ family d) (substitution : OrdinarySubstitution Γ Δ d)
    (positive : 0 < term.readSize) : 0 < (term.substVars substitution).readSize := by
  cases term with
  | closed expression =>
    cases expression with
    | ordinary program => cases program <;> simp_all [OpenExpr.readSize, OpenExpr.substVars]
    | _ => simp [OpenExpr.readSize, OpenExpr.substVars]
  | var => simp [OpenExpr.readSize] at positive
  | _ => simp [OpenExpr.readSize, OpenExpr.substVars]

mutual

/-- A closed readback transports through any ordinary substitution
as a literal step, even under both forms of binding. -/
theorem SourceReadStep.subst_literal : ∀ {Γ Δ family d} {first next : OpenExpr Γ family d},
    SourceReadStep first next → (substitution : OrdinarySubstitution Γ Δ d) →
      SourceReadStep (first.substVars substitution) (next.substVars substitution)
  | _, _, _, _, _, _, .principal term positive read, substitution => by
    obtain ⟨_, selected, _⟩ := Option.bind_eq_some_iff.mp read
    have found : (term.selectClosed PartialEnvironment.empty).isSome = true := by rw [selected]; rfl
    exact .principal _ (positive_subst term substitution positive) ((term.closedRead_subst substitution found).trans read)
  | _, _, _, _, _, _, .unary rule child, substitution => .unary rule (child.subst_literal substitution)
  | _, _, _, _, _, _, .binaryLeft rule right child, substitution =>
    .binaryLeft rule (right.substVars substitution) (child.subst_literal substitution)
  | _, _, _, _, _, _, .binaryRight rule left child, substitution =>
    .binaryRight rule (left.substVars substitution) (child.subst_literal substitution)
  | _, _, _, _, _, _, .cap base sides child, substitution =>
    .cap base (sides.substVars substitution) (child.subst_literal substitution)
  | _, _, _, _, _, _, .sides base cap child, substitution =>
    .sides base (cap.substVars substitution) (child.subst_literal substitution)
  | _, _, _, _, _, _, .points base child, substitution => .points base (child.subst_literal substitution)
  | _, _, _, _, _, _, .cutArgument body child, substitution =>
    .cutArgument (body.substVars (substitution.lift _)) (child.subst_literal substitution)
  | _, _, _, _, _, _, .cutBody argument child, substitution =>
    .cutBody (argument.substVars substitution) (child.subst_literal (substitution.lift _))

theorem SourceLineReadStep.subst_literal : ∀ {Γ Δ family d} {first next : OpenLines Γ family d},
    SourceLineReadStep first next → (substitution : OrdinarySubstitution Γ Δ d) →
      SourceLineReadStep (first.substVars substitution) (next.substVars substitution)
  | _, _, _, _, _, _, .head guard rest child, substitution =>
    .head guard (rest.substVars substitution) (child.subst_literal substitution.weakenDimension)
  | _, _, _, _, _, _, .tail guard body child, substitution =>
    .tail guard (body.substVars substitution.weakenDimension) (child.subst_literal substitution)

theorem SourcePointReadStep.subst_literal : ∀ {Γ Δ family d} {first next : OpenPoints Γ family d},
    SourcePointReadStep first next → (substitution : OrdinarySubstitution Γ Δ d) →
      SourcePointReadStep (first.substVars substitution) (next.substVars substitution)
  | _, _, _, _, _, _, .head guard rest child, substitution =>
    .head guard (rest.substVars substitution) (child.subst_literal substitution)
  | _, _, _, _, _, _, .tail guard body child, substitution =>
    .tail guard (body.substVars substitution) (child.subst_literal substitution)

end

theorem SourceComputationStep.subst_literal {first next : OpenExpr Γ family d}
    (move : SourceComputationStep first next) (strict : first.Strict) (substitution : OrdinarySubstitution Γ Δ d)
    (checked : OrdinarySubstitution.Strict substitution) :
    SourceComputationStep (first.substVars substitution) (next.substVars substitution) :=
  move.elim (fun cut => .inl (cut.subst_literal strict substitution checked))
    (fun read => .inr (read.subst_literal substitution))

/-- The ordinary-cut root and a readback in its body join literally
after one further step on each side. -/
theorem OpenExpr.body_read_peak (argument : OpenExpr Γ binder d)
    {first next : OpenExpr (binder :: Γ) family d} (read : SourceReadStep first next) :
    SourceComputationStep (argument.strictCutReduct first) (argument.strictCutReduct next) ∧
      SourceComputationStep (argument.cut next) (argument.strictCutReduct next) :=
  ⟨.inr (.binaryRight (checkedBody binder family) argument
    (read.subst_literal (OrdinarySubstitution.single argument))), .inl (.principal argument next)⟩

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
