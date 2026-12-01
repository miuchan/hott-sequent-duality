import CubicalFaithfulOpenSubstitution
import CubicalOpenSourceNormalizedAction

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open BoundSides (CubeSub)
open SimpleFunctions (ReductionPath ReductionJoin)
open ComposedKanInference (Family)
open ComposedKanInference.NestedSystems (Expr)
open ComposedKanInference.NestedSystems.OpenPrograms

variable {Γ Δ : List Family} {original binder : Family} {d e : Nat}

def quotePartial : (context : List Family) → PartialEnvironment context d →
    {image : Family} → Variable (context.map family) image → Option (Expr image d)
  | [], _, _, name => nomatch name
  | _ :: rest, available, _, name => by
    cases name with
    | here => exact (available .here).map quoteExpr
    | there previous => exact quotePartial rest (fun {_} slot => available (.there slot)) previous

theorem quotePartial_at : {context : List Family} → {original : Family} →
    (name : Variable context original) → (available : PartialEnvironment context d) →
    quotePartial context available (quoteVariable name) = (available name).map quoteExpr
  | _, _, .here, _ => rfl
  | _, _, .there name, available => quotePartial_at name (fun {_} slot => available (.there slot))

private theorem quotePartial_extend (available : PartialEnvironment Γ d) (entry : Expr original d) :
    (quotePartial (original :: Γ) (available.extend entry) : PartialEnvironment ((original :: Γ).map family) d) =
    (PartialEnvironment.extend (quotePartial Γ available) (quoteExpr entry) :
      PartialEnvironment ((original :: Γ).map family) d) := by
  funext _ slot
  cases slot <;> rfl

private theorem quotePartial_reindex (context : List Family) (available : PartialEnvironment context d)
    (sub : CubeSub d e) :
    (quotePartial context (available.reindex sub) : PartialEnvironment (context.map family) e) =
      (PartialEnvironment.reindex (quotePartial context available) sub : PartialEnvironment (context.map family) e) := by
  induction context with
  | nil =>
    funext _ slot
    nomatch slot
  | cons head tail ih =>
    funext _ slot
    cases slot with
    | here =>
      change (((available .here).map (fun result => result.reindex sub)).map quoteExpr) =
        (((available .here).map quoteExpr).map (fun result => result.reindex sub))
      cases ready : available .here with
      | none => rfl
      | some value => exact congrArg some (quoteExpr_reindex value sub)
    | there earlier => exact congrFun (congrFun (ih (fun {_} slot => available (.there slot))) _) earlier

private theorem quotePartial_empty (context : List Family) :
    (quotePartial context (PartialEnvironment.empty (d := d)) : PartialEnvironment (context.map family) d) =
      (PartialEnvironment.empty : PartialEnvironment (context.map family) d) := by
  induction context with
  | nil =>
    funext _ slot
    nomatch slot
  | cons _ tail ih =>
    funext _ slot
    cases slot with
    | here => rfl
    | there prior => exact congrFun (congrFun ih _) prior

mutual

theorem quoteOpen_selectClosed : {context : List Family} → {original : Family} → {d : Nat} →
    (term : OpenExpr context original d) → (available : PartialEnvironment context d) →
    (quoteOpen term).selectClosed (quotePartial context available) = (term.selectClosed available).map quoteExpr
  | _, _, _, .closed _, _ => rfl
  | _, _, _, .var name, available => quotePartial_at name available
  | _, _, _, .unary _ child, available => by
    simp only [quoteOpen, OpenExpr.selectClosed, quoteOpen_selectClosed child available, Option.map_map, Function.comp_def]
    rfl
  | _, _, _, .binary _ left right, available => by
    simp only [quoteOpen, OpenExpr.selectClosed, quoteOpen_selectClosed left available, quoteOpen_selectClosed right available]
    cases left.selectClosed available <;> cases right.selectClosed available <;> rfl
  | _, _, _, .compose _ cap sides, available => by
    simp only [quoteOpen, OpenExpr.selectClosed, quoteOpen_selectClosed cap available, quoteOpenLines_selectClosed sides available]
    cases cap.selectClosed available <;> cases sides.selectClosed available <;> rfl
  | _, _, _, .system _ points, available => by
    simp only [quoteOpen, OpenExpr.selectClosed, quoteOpenPoints_selectClosed points available, Option.map_map, Function.comp_def]
    rfl
  | _, _, _, .cut argument body, available => by
    simp only [quoteOpen, OpenExpr.selectClosed, quoteOpen_selectClosed argument available]
    cases argument.selectClosed available with
    | none => rfl
    | some chosen =>
      simp only [Option.map_some, Option.bind_some]
      rw [← quotePartial_extend available chosen, quoteOpen_selectClosed body, Option.map_map, Option.map_map]
      simp only [Function.comp_def, quoteExpr, quote_checkedBody]

theorem quoteOpenLines_selectClosed : {context : List Family} → {original : Family} → {d : Nat} →
    (lines : OpenLines context original d) → (available : PartialEnvironment context d) →
    (quoteOpenLines lines).selectClosed (quotePartial context available) = (lines.selectClosed available).map quoteLines
  | _, _, _, .nil, _ => rfl
  | context, _, _, .cons _ line rest, available => by
    simp only [quoteOpenLines, OpenLines.selectClosed, ← quotePartial_reindex context available CubeSub.weaken,
      quoteOpen_selectClosed line, quoteOpenLines_selectClosed rest available]
    cases line.selectClosed (available.reindex CubeSub.weaken) <;> cases rest.selectClosed available <;> rfl

theorem quoteOpenPoints_selectClosed : {context : List Family} → {original : Family} → {d : Nat} →
    (points : OpenPoints context original d) → (available : PartialEnvironment context d) →
    (quoteOpenPoints points).selectClosed (quotePartial context available) = (points.selectClosed available).map quotePoints
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ point rest, available => by
    simp only [quoteOpenPoints, OpenPoints.selectClosed, quoteOpen_selectClosed point available,
      quoteOpenPoints_selectClosed rest available]
    cases point.selectClosed available <;> cases rest.selectClosed available <;> rfl

end

theorem quote_closedRead (term : OpenExpr Γ original d) :
    (quoteOpen term).closedRead = term.closedRead.map (quote original.codes.language) := by
  unfold OpenExpr.closedRead OpenExpr.readUnder
  rw [← quotePartial_empty Γ, quoteOpen_selectClosed term]
  cases term.selectClosed PartialEnvironment.empty with
  | none => rfl
  | some computation => exact quote_expr_infer computation CubeSub.identity

theorem quote_strictCutReduct (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) original d) :
    quoteOpen (argument.strictCutReduct body) = (quoteOpen argument).strictCutReduct (quoteOpen body) := by
  have substituted := quoteOpen_subst body (OrdinarySubstitution.single argument)
    (OrdinarySubstitution.single (quoteOpen argument)) (by intro _ name; cases name <;> rfl)
  simp only [OpenExpr.strictCutReduct, quoteOpen, quote_checkedBody, substituted]

mutual

theorem quote_cut_step : ∀ {Γ original d} {first next : OpenExpr Γ original d},
    SourceCutStep first next → SourceCutStep (quoteOpen first) (quoteOpen next)
  | _, _, _, _, _, .principal arg body => by
    rw [quote_strictCutReduct]
    exact .principal (quoteOpen arg) (quoteOpen body)
  | _, _, _, _, _, .unary rule inside => .unary (unary rule) (quote_cut_step inside)
  | _, _, _, _, _, .binaryLeft rule right inside =>
    .binaryLeft (binary rule) (quoteOpen right) (quote_cut_step inside)
  | _, _, _, _, _, .binaryRight rule left inside =>
    .binaryRight (binary rule) (quoteOpen left) (quote_cut_step inside)
  | _, resultFamily, _, _, _, .cap base sides inside => by
    simp only [quoteOpen]
    exact .cap (quote resultFamily.context base) (quoteOpenLines sides) (quote_cut_step inside)
  | _, resultFamily, _, _, _, .sides base cap inside => by
    simp only [quoteOpen]
    exact .sides (quote resultFamily.context base) (quoteOpen cap) (quote_line_cut inside)
  | _, resultFamily, _, _, _, .points base inside => by
    simp only [quoteOpen]
    exact .points (quote resultFamily.context base) (quote_point_cut inside)
  | _, _, _, _, _, .cutArgument body inside =>
    .cutArgument (quoteOpen body) (quote_cut_step inside)
  | _, _, _, _, _, .cutBody arg inside => .cutBody (quoteOpen arg) (quote_cut_step inside)

theorem quote_line_cut : ∀ {Γ original d} {first next : OpenLines Γ original d},
    SourceLineCutStep first next → SourceLineCutStep (quoteOpenLines first) (quoteOpenLines next)
  | _, _, _, _, _, .head guard tail inside => .head guard (quoteOpenLines tail) (quote_cut_step inside)
  | _, _, _, _, _, .tail guard line inside => .tail guard (quoteOpen line) (quote_line_cut inside)

theorem quote_point_cut : ∀ {Γ original d} {first next : OpenPoints Γ original d},
    SourcePointCutStep first next → SourcePointCutStep (quoteOpenPoints first) (quoteOpenPoints next)
  | _, _, _, _, _, .head guard tail inside => .head guard (quoteOpenPoints tail) (quote_cut_step inside)
  | _, _, _, _, _, .tail guard point inside => .tail guard (quoteOpen point) (quote_point_cut inside)

end

private abbrev LineSteps {context : List Family} {result : Family} {size : Nat} :=
  ReductionPath (fun a b : OpenLines context result size => SourceLineCutStep a b ∨ SourceLineReadStep a b)

private abbrev PointSteps {context : List Family} {result : Family} {size : Nat} :=
  ReductionPath (fun a b : OpenPoints context result size => SourcePointCutStep a b ∨ SourcePointReadStep a b)

mutual

/-- A translated readback reaches its literal quoted atom. A source
read of a stored leaf can translate directly to that atom. -/
theorem quote_read_step : ∀ {Γ original d} {first next : OpenExpr Γ original d},
    SourceReadStep first next → SourceComputationSteps (quoteOpen first) (quoteOpen next)
  | _, original, d, _, _, .principal term _ checked => by
    have quoted := (quote_closedRead term).trans (congrArg (Option.map (quote original.codes.language)) checked)
    exact (quoteOpen term).reaches_closedRead (family_faithful original d) quoted
  | _, _, _, _, _, .unary rule inside =>
    (quote_read_step inside).lift (OpenExpr.unary (unary rule)) (fun move =>
      .single (move.elim (fun cut => .inl (.unary (unary rule) cut)) (fun read => .inr (.unary (unary rule) read))))
  | _, _, _, _, _, .binaryLeft rule right inside =>
    (quote_read_step inside).lift (fun term => OpenExpr.binary (binary rule) term (quoteOpen right)) (fun move =>
      .single (move.elim (fun cut => .inl (.binaryLeft (binary rule) (quoteOpen right) cut))
        (fun read => .inr (.binaryLeft (binary rule) (quoteOpen right) read))))
  | _, _, _, _, _, .binaryRight rule left inside =>
    (quote_read_step inside).lift (OpenExpr.binary (binary rule) (quoteOpen left)) (fun move =>
      .single (move.elim (fun cut => .inl (.binaryRight (binary rule) (quoteOpen left) cut))
        (fun read => .inr (.binaryRight (binary rule) (quoteOpen left) read))))
  | _, original, _, _, _, .cap base sides inside =>
    let site := quote original.context base
    (quote_read_step inside).lift (fun term => OpenExpr.compose site term (quoteOpenLines sides)) (fun move =>
      .single (move.elim (fun cut => .inl (.cap site (quoteOpenLines sides) cut))
        (fun read => .inr (.cap site (quoteOpenLines sides) read))))
  | _, original, _, _, _, .sides base cap inside =>
    let site := quote original.context base
    (quote_line_read inside).lift (OpenExpr.compose site (quoteOpen cap)) (fun move =>
      .single (move.elim (fun cut => .inl (.sides site (quoteOpen cap) cut))
        (fun read => .inr (.sides site (quoteOpen cap) read))))
  | _, original, _, _, _, .points base inside =>
    let site := quote original.context base
    (quote_point_read inside).lift (OpenExpr.system site) (fun move =>
      .single (move.elim (fun cut => .inl (.points site cut)) (fun read => .inr (.points site read))))
  | _, _, _, _, _, .cutArgument body inside =>
    (quote_read_step inside).lift (fun arg => OpenExpr.cut arg (quoteOpen body)) (fun move =>
      .single (move.elim (fun cut => .inl (.cutArgument (quoteOpen body) cut))
        (fun read => .inr (.cutArgument (quoteOpen body) read))))
  | _, _, _, _, _, .cutBody arg inside =>
    (quote_read_step inside).lift (OpenExpr.cut (quoteOpen arg)) (fun move =>
      .single (move.elim (fun cut => .inl (.cutBody (quoteOpen arg) cut))
        (fun read => .inr (.cutBody (quoteOpen arg) read))))

private theorem quote_line_read : ∀ {Γ original d} {first next : OpenLines Γ original d},
    SourceLineReadStep first next → LineSteps (quoteOpenLines first) (quoteOpenLines next)
  | _, _, _, _, _, .head guard tail inside =>
    (quote_read_step inside).lift (fun line => OpenLines.cons guard line (quoteOpenLines tail)) (fun move =>
      .single (move.elim (fun cut => .inl (.head guard (quoteOpenLines tail) cut))
        (fun read => .inr (.head guard (quoteOpenLines tail) read))))
  | _, _, _, _, _, .tail guard line inside =>
    (quote_line_read inside).lift (OpenLines.cons guard (quoteOpen line)) (fun move =>
      .single (move.elim (fun cut => .inl (.tail guard (quoteOpen line) cut))
        (fun read => .inr (.tail guard (quoteOpen line) read))))

private theorem quote_point_read : ∀ {Γ original d} {first next : OpenPoints Γ original d},
    SourcePointReadStep first next → PointSteps (quoteOpenPoints first) (quoteOpenPoints next)
  | _, _, _, _, _, .head guard tail inside =>
    (quote_read_step inside).lift (fun point => OpenPoints.cons guard point (quoteOpenPoints tail)) (fun move =>
      .single (move.elim (fun cut => .inl (.head guard (quoteOpenPoints tail) cut))
        (fun read => .inr (.head guard (quoteOpenPoints tail) read))))
  | _, _, _, _, _, .tail guard point inside =>
    (quote_point_read inside).lift (OpenPoints.cons guard (quoteOpen point)) (fun move =>
      .single (move.elim (fun cut => .inl (.tail guard (quoteOpen point) cut))
        (fun read => .inr (.tail guard (quoteOpen point) read))))

end

theorem quote_computation_paths {first next : OpenExpr Γ original d} (path : SourceComputationSteps first next) :
    SourceComputationSteps (quoteOpen first) (quoteOpen next) :=
  path.lift quoteOpen (fun move => move.elim (fun cut => .single (.inl (quote_cut_step cut))) quote_read_step)

theorem quote_source_join {term left right : OpenExpr Γ original d}
    (toLeft : SourceComputationSteps term left) (toRight : SourceComputationSteps term right) :
    ReductionJoin SourceComputationStep (quoteOpen left) (quoteOpen right) :=
  quote_open_confluent term (quote_computation_paths toLeft) (quote_computation_paths toRight)

private theorem positive_before_quote (term : OpenExpr Γ original d)
    (positive : 0 < (quoteOpen term).readSize) : 0 < term.readSize := by
  cases term with
  | closed expression =>
    cases expression with
    | ordinary program => cases program <;> simp_all [quoteOpen, quoteExpr, quoteTerm, OpenExpr.readSize]
    | _ => simp [OpenExpr.readSize]
  | var => simp [quoteOpen, OpenExpr.readSize] at positive
  | _ => simp [OpenExpr.readSize]

private theorem reflect_root_read (term : OpenExpr Γ original d)
    (positive : 0 < (quoteOpen term).readSize) {code : (family original).Code d}
    (checked : (quoteOpen term).closedRead = some code) :
    ∃ next, SourceReadStep term next ∧ quoteOpen next = .closed (.ordinary (.given code)) := by
  rw [quote_closedRead] at checked
  obtain ⟨before, read, quoted⟩ := Option.map_eq_some_iff.mp checked
  exact ⟨.closed (.ordinary (.given before)), .principal term (positive_before_quote term positive) read,
    by simp only [quoteOpen, quoteExpr, quoteTerm, quoted]⟩

mutual

theorem quote_reflect_read : {Γ : List Family} → {original : Family} → {d : Nat} →
    (term : OpenExpr Γ original d) → {next : OpenExpr (Γ.map family) (family original) d} →
    SourceReadStep (quoteOpen term) next →
      ∃ before, SourceReadStep term before ∧ quoteOpen before = next
  | _, _, _, .closed expression, _, move => by
    cases move with
    | principal _ positive checked => exact reflect_root_read (.closed expression) positive checked
  | _, _, _, .var name, _, move => by
    cases move with
    | principal _ positive checked => exact reflect_root_read (.var name) positive checked
  | _, _, _, .unary rule child, _, move => by
    cases move with
    | principal _ positive checked => exact reflect_root_read (.unary rule child) positive checked
    | unary _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_read child nested
      exact ⟨_, .unary rule before, by simp only [quoteOpen, quoted]⟩
  | _, _, _, .binary rule left right, _, move => by
    cases move with
    | principal _ positive checked => exact reflect_root_read (.binary rule left right) positive checked
    | binaryLeft _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_read left nested
      exact ⟨_, .binaryLeft rule right before, by simp only [quoteOpen, quoted]⟩
    | binaryRight _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_read right nested
      exact ⟨_, .binaryRight rule left before, by simp only [quoteOpen, quoted]⟩
  | _, _, _, .compose base cap sides, _, move => by
    cases move with
    | principal _ positive checked => exact reflect_root_read (.compose base cap sides) positive checked
    | cap _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_read cap nested
      exact ⟨_, .cap base sides before, by simp only [quoteOpen, quoted]⟩
    | sides _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_line_read sides nested
      exact ⟨_, .sides base cap before, by simp only [quoteOpen, quoted]⟩
  | _, _, _, .system base points, _, move => by
    cases move with
    | principal _ positive checked => exact reflect_root_read (.system base points) positive checked
    | points _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_point_read points nested
      exact ⟨_, .points base before, by simp only [quoteOpen, quoted]⟩
  | _, _, _, .cut arg body, _, move => by
    cases move with
    | principal _ positive checked => exact reflect_root_read (.cut arg body) positive checked
    | cutArgument _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_read arg nested
      exact ⟨_, .cutArgument body before, by simp only [quoteOpen, quoted]⟩
    | cutBody _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_read body nested
      exact ⟨_, .cutBody arg before, by simp only [quoteOpen, quoted]⟩

theorem quote_reflect_line_read : {Γ : List Family} → {original : Family} → {d : Nat} →
    (lines : OpenLines Γ original d) → {next : OpenLines (Γ.map family) (family original) d} →
    SourceLineReadStep (quoteOpenLines lines) next →
      ∃ before, SourceLineReadStep lines before ∧ quoteOpenLines before = next
  | _, _, _, .nil, _, move => by cases move
  | _, _, _, .cons guard line tail, _, move => by
    cases move with
    | head _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_read line nested
      exact ⟨_, .head guard tail before, by simp only [quoteOpenLines, quoted]⟩
    | tail _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_line_read tail nested
      exact ⟨_, .tail guard line before, by simp only [quoteOpenLines, quoted]⟩

theorem quote_reflect_point_read : {Γ : List Family} → {original : Family} → {d : Nat} →
    (points : OpenPoints Γ original d) → {next : OpenPoints (Γ.map family) (family original) d} →
    SourcePointReadStep (quoteOpenPoints points) next →
      ∃ before, SourcePointReadStep points before ∧ quoteOpenPoints before = next
  | _, _, _, .nil, _, move => by cases move
  | _, _, _, .cons guard point tail, _, move => by
    cases move with
    | head _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_read point nested
      exact ⟨_, .head guard tail before, by simp only [quoteOpenPoints, quoted]⟩
    | tail _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_point_read tail nested
      exact ⟨_, .tail guard point before, by simp only [quoteOpenPoints, quoted]⟩

end

mutual

theorem quote_reflect_cut : {Γ : List Family} → {original : Family} → {d : Nat} →
    (term : OpenExpr Γ original d) → {next : OpenExpr (Γ.map family) (family original) d} →
    SourceCutStep (quoteOpen term) next →
      ∃ before, SourceCutStep term before ∧ quoteOpen before = next
  | _, _, _, .closed _, _, move => by cases move
  | _, _, _, .var _, _, move => by cases move
  | _, _, _, .unary rule child, _, move => by
    cases move with
    | unary _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_cut child nested
      exact ⟨_, .unary rule before, by simp only [quoteOpen, quoted]⟩
  | _, _, _, .binary rule left right, _, move => by
    cases move with
    | binaryLeft _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_cut left nested
      exact ⟨_, .binaryLeft rule right before, by simp only [quoteOpen, quoted]⟩
    | binaryRight _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_cut right nested
      exact ⟨_, .binaryRight rule left before, by simp only [quoteOpen, quoted]⟩
  | _, _, _, .compose base cap sides, _, move => by
    cases move with
    | cap _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_cut cap nested
      exact ⟨_, .cap base sides before, by simp only [quoteOpen, quoted]⟩
    | sides _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_line_cut sides nested
      exact ⟨_, .sides base cap before, by simp only [quoteOpen, quoted]⟩
  | _, _, _, .system base points, _, move => by
    cases move with
    | points _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_point_cut points nested
      exact ⟨_, .points base before, by simp only [quoteOpen, quoted]⟩
  | _, _, _, .cut arg body, _, move => by
    cases move with
    | principal _ _ => exact ⟨_, .principal arg body, quote_strictCutReduct arg body⟩
    | cutArgument _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_cut arg nested
      exact ⟨_, .cutArgument body before, by simp only [quoteOpen, quoted]⟩
    | cutBody _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_cut body nested
      exact ⟨_, .cutBody arg before, by simp only [quoteOpen, quoted]⟩

theorem quote_reflect_line_cut : {Γ : List Family} → {original : Family} → {d : Nat} →
    (terms : OpenLines Γ original d) → {next : OpenLines (Γ.map family) (family original) d} →
    SourceLineCutStep (quoteOpenLines terms) next → ∃ before, SourceLineCutStep terms before ∧ quoteOpenLines before = next
  | _, _, _, .nil, _, move => by cases move
  | _, _, _, .cons guard line tail, _, move => by
    cases move with
    | head _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_cut line nested
      exact ⟨_, .head guard tail before, by simp only [quoteOpenLines, quoted]⟩
    | tail _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_line_cut tail nested
      exact ⟨_, .tail guard line before, by simp only [quoteOpenLines, quoted]⟩

theorem quote_reflect_point_cut : {Γ : List Family} → {original : Family} → {d : Nat} →
    (terms : OpenPoints Γ original d) → {next : OpenPoints (Γ.map family) (family original) d} →
    SourcePointCutStep (quoteOpenPoints terms) next → ∃ before, SourcePointCutStep terms before ∧ quoteOpenPoints before = next
  | _, _, _, .nil, _, move => by cases move
  | _, _, _, .cons guard point tail, _, move => by
    cases move with
    | head _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_cut point nested
      exact ⟨_, .head guard tail before, by simp only [quoteOpenPoints, quoted]⟩
    | tail _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_point_cut tail nested
      exact ⟨_, .tail guard point before, by simp only [quoteOpenPoints, quoted]⟩

end

/-- The translated relation does not introduce a new redex. Every
quotient step has a source step at the same written position. -/
theorem quote_reflect_step {first : OpenExpr Γ original d}
    {next : OpenExpr (Γ.map family) (family original) d}
    (move : SourceComputationStep (quoteOpen first) next) :
    ∃ before, SourceComputationStep first before ∧ quoteOpen before = next := by
  rcases move with cut | read
  · obtain ⟨before, atSource, quoted⟩ := quote_reflect_cut first cut
    exact ⟨before, .inl atSource, quoted⟩
  · obtain ⟨before, atSource, quoted⟩ := quote_reflect_read first read
    exact ⟨before, .inr atSource, quoted⟩

private theorem quote_lift_path {start finish : OpenExpr (Γ.map family) (family original) d}
    (path : SourceComputationSteps start finish) (source : OpenExpr Γ original d)
    (image : quoteOpen source = start) :
    ∃ result, SourceComputationSteps source result ∧ quoteOpen result = finish := by
  induction path generalizing source with
  | refl => exact ⟨source, .refl _, image⟩
  | more step _ ih =>
    rw [← image] at step
    obtain ⟨before, stepped, quoted⟩ := quote_reflect_step step
    obtain ⟨last, tail, finished⟩ := ih before quoted
    exact ⟨last, .more stepped tail, finished⟩

theorem quote_reflect_paths {first : OpenExpr Γ original d}
    {next : OpenExpr (Γ.map family) (family original) d}
    (path : SourceComputationSteps (quoteOpen first) next) :
    ∃ before, SourceComputationSteps first before ∧ quoteOpen before = next :=
  quote_lift_path path first rfl

theorem source_join_modulo_codes {term left right : OpenExpr Γ original d}
    (toLeft : SourceComputationSteps term left) (toRight : SourceComputationSteps term right) :
    ∃ joinedLeft joinedRight, SourceComputationSteps left joinedLeft ∧
      SourceComputationSteps right joinedRight ∧ quoteOpen joinedLeft = quoteOpen joinedRight := by
  obtain ⟨_, first, next⟩ := quote_source_join toLeft toRight
  obtain ⟨leftResult, leftPath, leftQuoted⟩ := quote_reflect_paths first
  obtain ⟨rightResult, rightPath, rightQuoted⟩ := quote_reflect_paths next
  exact ⟨leftResult, rightResult, leftPath, rightPath, leftQuoted.trans rightQuoted.symm⟩

theorem quote_terminal {term : OpenExpr Γ original d} (stopped : term.computationTerminal) :
    (quoteOpen term).computationTerminal := by
  intro next move
  obtain ⟨before, step, _⟩ := quote_reflect_step move
  exact stopped before step

theorem quote_normal (term : OpenExpr Γ original d) :
    (quoteOpen term).normalizeComputations.normal = quoteOpen term.normalizeComputations.normal :=
  sourceComputation_normal_unique_strict_faithful (quoteOpen_strict term) (quoteOpen_faithful term)
    (quote_computation_paths term.normalizeComputations.path)
    (quote_terminal term.normalizeComputations.terminal)

def quoteMixed (substitution : MixedSubstitution Γ Δ d e) : MixedSubstitution (Γ.map family) (Δ.map family) d e :=
  ⟨substitution.cube, quoteSubstitution Γ substitution.ordinary⟩

theorem quote_mixed_act (substitution : MixedSubstitution Γ Δ d e) (term : OpenExpr Γ original d) :
    quoteOpen (substitution.act term) = (quoteMixed substitution).act (quoteOpen term) := by
  simp only [MixedSubstitution.act, quoteMixed, quote_open_substitute, quoteOpen_reindex]

private theorem quoteSubstitution_strict (context : List Family) (substitution : OrdinarySubstitution context Δ d) :
    OrdinarySubstitution.Strict (quoteSubstitution context substitution) := by
  induction context with
  | nil =>
    intro _ name
    nomatch name
  | cons head rest ih =>
    intro _ name
    cases name with
    | here => exact quoteOpen_strict (substitution .here)
    | there prior => exact ih (fun {_} slot => substitution (.there slot)) prior

/-- Even a presentation with nonfaithful raw codes transports paths
through mixed substitution modulo their literal faithful quotations. -/
theorem quote_mixed_paths {first next : OpenExpr Γ original d}
    (path : SourceComputationSteps first next) (substitution : MixedSubstitution Γ Δ d e) :
    SourceComputationSteps (quoteOpen (substitution.act first)) (quoteOpen (substitution.act next)) := by
  rw [quote_mixed_act substitution first, quote_mixed_act substitution next]
  exact SourceComputationSteps.mixed_literal (quote_computation_paths path)
    (quoteOpen_strict first) (quoteOpen_faithful first) (quoteMixed substitution)
    (quoteSubstitution_strict Γ substitution.ordinary)

theorem source_mixed_modulo_codes {first next : OpenExpr Γ original d}
    (path : SourceComputationSteps first next) (substitution : MixedSubstitution Γ Δ d e) :
    ∃ result, SourceComputationSteps (substitution.act first) result ∧
      quoteOpen result = quoteOpen (substitution.act next) :=
  quote_reflect_paths (quote_mixed_paths path substitution)

end NatCubical.Glue.Sections.FaithfulCodeQuotient
