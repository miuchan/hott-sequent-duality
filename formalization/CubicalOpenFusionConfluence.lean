import CubicalOpenUnaryFusion

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub Dimension)
open SimpleFunctions (ReductionJoin ReductionPath)

abbrev LineComputationWithFusion (first next : OpenLines Γ family d) : Prop :=
  SourceLineComputationStep first next ∨ LineFusion first next

abbrev PointComputationWithFusion (first next : OpenPoints Γ family d) : Prop :=
  SourcePointComputationStep first next ∨ PointFusion first next

namespace ComputationWithFusion

theorem unary (rule : Unary source target) {first next : OpenExpr Γ source d}
    (step : ComputationWithFusion first next) :
    ComputationWithFusion (.unary rule first) (.unary rule next) :=
  step.elim (fun old => .inl (ComputationView.unary rule old).step) (fun fuse => .inr (.unary rule fuse))

theorem binaryLeft (rule : Binary source middle target) (right : OpenExpr Γ middle d)
    {first next : OpenExpr Γ source d} (step : ComputationWithFusion first next) :
    ComputationWithFusion (.binary rule first right) (.binary rule next right) :=
  step.elim (fun old => .inl (ComputationView.binaryLeft rule right old).step)
    (fun fuse => .inr (.binaryLeft rule right fuse))

theorem binaryRight (rule : Binary source middle target) (left : OpenExpr Γ source d)
    {first next : OpenExpr Γ middle d} (step : ComputationWithFusion first next) :
    ComputationWithFusion (.binary rule left first) (.binary rule left next) :=
  step.elim (fun old => .inl (ComputationView.binaryRight rule left old).step)
    (fun fuse => .inr (.binaryRight rule left fuse))

theorem cap (base : family.context.Code (d+1)) (sides : OpenLines Γ family d)
    {first next : OpenExpr Γ family d} (step : ComputationWithFusion first next) :
    ComputationWithFusion (.compose base first sides) (.compose base next sides) :=
  step.elim (fun old => .inl (ComputationView.cap base sides old).step) (fun fuse => .inr (.cap base sides fuse))

theorem sides (base : family.context.Code (d+1)) (cap : OpenExpr Γ family d)
    {first next : OpenLines Γ family d} (step : LineComputationWithFusion first next) :
    ComputationWithFusion (.compose base cap first) (.compose base cap next) :=
  step.elim (fun old => .inl (ComputationView.sides base cap old).step) (fun fuse => .inr (.sides base cap fuse))

theorem points (base : family.context.Code d) {first next : OpenPoints Γ family d}
    (step : PointComputationWithFusion first next) :
    ComputationWithFusion (.system base first) (.system base next) :=
  step.elim (fun old => .inl (ComputationView.points base old).step) (fun fuse => .inr (.points base fuse))

theorem cutArgument (body : OpenExpr (binder :: Γ) family d) {first next : OpenExpr Γ binder d}
    (step : ComputationWithFusion first next) :
    ComputationWithFusion (.cut first body) (.cut next body) :=
  step.elim (fun old => .inl (ComputationView.cutArgument body old).step) (fun fuse => .inr (.cutArgument body fuse))

theorem cutBody (arg : OpenExpr Γ binder d) {first next : OpenExpr (binder :: Γ) family d}
    (step : ComputationWithFusion first next) :
    ComputationWithFusion (.cut arg first) (.cut arg next) :=
  step.elim (fun old => .inl (ComputationView.cutBody arg old).step) (fun fuse => .inr (.cutBody arg fuse))

end ComputationWithFusion

namespace LineComputationWithFusion

theorem head (guard : Dimension d) (tail : OpenLines Γ family d) {first next : OpenExpr Γ family (d+1)}
    (step : ComputationWithFusion first next) :
    LineComputationWithFusion (.cons guard first tail) (.cons guard next tail) :=
  step.elim (fun old => .inl (LineComputationView.head guard tail old).step)
    (fun fuse => .inr (.head guard tail fuse))

theorem tail (guard : Dimension d) (head : OpenExpr Γ family (d+1)) {first next : OpenLines Γ family d}
    (step : LineComputationWithFusion first next) :
    LineComputationWithFusion (.cons guard head first) (.cons guard head next) :=
  step.elim (fun old => .inl (LineComputationView.tail guard head old).step)
    (fun fuse => .inr (.tail guard head fuse))

end LineComputationWithFusion

namespace PointComputationWithFusion

theorem head (guard : Dimension d) (tail : OpenPoints Γ family d) {first next : OpenExpr Γ family d}
    (step : ComputationWithFusion first next) :
    PointComputationWithFusion (.cons guard first tail) (.cons guard next tail) :=
  step.elim (fun old => .inl (PointComputationView.head guard tail old).step)
    (fun fuse => .inr (.head guard tail fuse))

theorem tail (guard : Dimension d) (head : OpenExpr Γ family d) {first next : OpenPoints Γ family d}
    (step : PointComputationWithFusion first next) :
    PointComputationWithFusion (.cons guard head first) (.cons guard head next) :=
  step.elim (fun old => .inl (PointComputationView.tail guard head old).step)
    (fun fuse => .inr (.tail guard head fuse))

end PointComputationWithFusion

private theorem join_read {term first : OpenExpr Γ family d} {code : family.Code d}
    (fusion : UnaryFusion term first) (faithful : term.AllFaithful)
    (checked : term.closedRead = some code) :
    ReductionJoin ComputationWithFusion first (.closed (.ordinary (.given code))) :=
  ⟨_, (fusion.readable_root_join (faithful.head d) checked).lift id (fun move => .single (.inl move)), .refl _⟩

private theorem join_root_fusion (first : Unary source middle) (next : Unary middle target)
    (child : OpenExpr Γ source d) {result : OpenExpr Γ target d}
    (old : ComputationView (.unary next (.unary first child)) result)
    (faithful : (OpenExpr.unary next (.unary first child)).AllFaithful) :
    ReductionJoin ComputationWithFusion (.unary (first.thenRule next) child) result := by
  cases old with
  | readback _ _ checked =>
    exact join_read (.principal first next child) faithful checked
  | unary _ inside =>
    cases ComputationView.expose inside with
    | readback _ _ checked =>
      rename_i code _positive
      have rootRead : (OpenExpr.unary next (.unary first child)).closedRead = some (next.code code) := by
        rw [OpenExpr.closedRead_unary, checked, Option.map_some]
      have fusedPath := (UnaryFusion.principal first next child).readable_root_join (faithful.1 d) rootRead
      have otherPath := SourceComputationSteps.readback_join
        (.single (ComputationView.unary next inside).step) (faithful.1 d) rootRead
      exact ⟨_, fusedPath.lift id (fun move => .single (.inl move)),
        otherPath.lift id (fun move => .single (.inl move))⟩
    | unary _ nested =>
      exact ⟨_, .single (.inl (ComputationView.unary (first.thenRule next) nested).step),
        .single (.inr (.principal first next _))⟩

mutual

/-- Every contextual fusion and ordinary computation peak joins in the
union of the two relations. -/
theorem UnaryFusion.computation_peak : ∀ {Γ family d} {term left right : OpenExpr Γ family d},
    (fusion : UnaryFusion term left) → (old : SourceComputationStep term right) →
    term.AllFaithful → ReductionJoin ComputationWithFusion left right
  | _, _, _, _, _, _, .principal first next child, old, faithful =>
    join_root_fusion first next child (ComputationView.expose old) faithful
  | _, _, _, _, _, _, .unary rule inside, old, faithful => by
    cases ComputationView.expose old with
    | readback _ _ checked => exact join_read (.unary rule inside) faithful checked
    | unary _ step =>
      exact ReductionJoin.map (OpenExpr.unary rule) (ComputationWithFusion.unary rule)
        (inside.computation_peak step faithful.2)
  | _, _, _, _, _, _, .binaryLeft rule right inside, old, faithful => by
    cases ComputationView.expose old with
    | readback _ _ checked => exact join_read (.binaryLeft rule right inside) faithful checked
    | binaryLeft _ _ step =>
      exact ReductionJoin.map (fun expr => OpenExpr.binary rule expr right) (ComputationWithFusion.binaryLeft rule right)
        (inside.computation_peak step faithful.2.1)
    | binaryRight _ _ step =>
      exact ⟨_, .single (.inl (ComputationView.binaryRight rule _ step).step), .single (.inr (.binaryLeft rule _ inside))⟩
  | _, _, _, _, _, _, .binaryRight rule left inside, old, faithful => by
    cases ComputationView.expose old with
    | readback _ _ checked => exact join_read (.binaryRight rule left inside) faithful checked
    | binaryLeft _ _ step =>
      exact ⟨_, .single (.inl (ComputationView.binaryLeft rule _ step).step), .single (.inr (.binaryRight rule _ inside))⟩
    | binaryRight _ _ step =>
      exact ReductionJoin.map (OpenExpr.binary rule left) (ComputationWithFusion.binaryRight rule left)
        (inside.computation_peak step faithful.2.2)
  | _, _, _, _, _, _, .cap base sides inside, old, faithful => by
    cases ComputationView.expose old with
    | readback _ _ checked => exact join_read (.cap base sides inside) faithful checked
    | cap _ _ step =>
      exact ReductionJoin.map (fun expr => OpenExpr.compose base expr sides) (ComputationWithFusion.cap base sides)
        (inside.computation_peak step faithful.2.1)
    | sides _ _ step =>
      exact ⟨_, .single (.inl (ComputationView.sides base _ step).step), .single (.inr (.cap base _ inside))⟩
  | _, _, _, _, _, _, .sides base cap inside, old, faithful => by
    cases ComputationView.expose old with
    | readback _ _ checked => exact join_read (.sides base cap inside) faithful checked
    | cap _ _ step =>
      exact ⟨_, .single (.inl (ComputationView.cap base _ step).step), .single (.inr (.sides base _ inside))⟩
    | sides _ _ step =>
      exact ReductionJoin.map (OpenExpr.compose base cap) (ComputationWithFusion.sides base cap)
        (inside.computation_peak step faithful.2.2)
  | _, _, _, _, _, _, .points base inside, old, faithful => by
    cases ComputationView.expose old with
    | readback _ _ checked => exact join_read (.points base inside) faithful checked
    | points _ step =>
      exact ReductionJoin.map (OpenExpr.system base) (ComputationWithFusion.points base)
        (inside.computation_peak step faithful.2)
  | _, _, _, _, _, _, .cutArgument body inside, old, faithful => by
    cases ComputationView.expose old with
    | readback _ _ checked => exact join_read (.cutArgument body inside) faithful checked
    | principal _ _ => exact (inside.cut_argument_join body).symm
    | cutArgument _ step =>
      exact ReductionJoin.map (fun expr => OpenExpr.cut expr body) (ComputationWithFusion.cutArgument body)
        (inside.computation_peak step faithful.2.1)
    | cutBody _ step =>
      exact ⟨_, .single (.inl (ComputationView.cutBody _ step).step), .single (.inr (.cutArgument _ inside))⟩
  | _, _, _, _, _, _, .cutBody argument inside, old, faithful => by
    cases ComputationView.expose old with
    | readback _ _ checked => exact join_read (.cutBody argument inside) faithful checked
    | principal _ _ => exact (inside.cut_body_join argument).symm
    | cutArgument _ step =>
      exact ⟨_, .single (.inl (ComputationView.cutArgument _ step).step), .single (.inr (.cutBody _ inside))⟩
    | cutBody _ step =>
      exact ReductionJoin.map (OpenExpr.cut argument) (ComputationWithFusion.cutBody argument)
        (inside.computation_peak step faithful.2.2)

theorem LineFusion.computation_peak : ∀ {Γ family d} {term left right : OpenLines Γ family d},
    (fusion : LineFusion term left) → (old : SourceLineComputationStep term right) →
    term.AllFaithful → ReductionJoin LineComputationWithFusion left right
  | _, _, _, _, _, _, .head guard tail inside, old, faithful => by
    cases LineComputationView.expose old with
    | head _ _ step =>
      exact ReductionJoin.map (fun expr => OpenLines.cons guard expr tail) (LineComputationWithFusion.head guard tail)
        (inside.computation_peak step faithful.1)
    | tail _ _ step =>
      exact ⟨_, .single (.inl (LineComputationView.tail guard _ step).step), .single (.inr (.head guard _ inside))⟩
  | _, _, _, _, _, _, .tail guard body inside, old, faithful => by
    cases LineComputationView.expose old with
    | head _ _ step =>
      exact ⟨_, .single (.inl (LineComputationView.head guard _ step).step), .single (.inr (.tail guard _ inside))⟩
    | tail _ _ step =>
      exact ReductionJoin.map (OpenLines.cons guard body) (LineComputationWithFusion.tail guard body)
        (inside.computation_peak step faithful.2)

theorem PointFusion.computation_peak : ∀ {Γ family d} {term left right : OpenPoints Γ family d},
    (fusion : PointFusion term left) → (old : SourcePointComputationStep term right) →
    term.AllFaithful → ReductionJoin PointComputationWithFusion left right
  | _, _, _, _, _, _, .head guard tail inside, old, faithful => by
    cases PointComputationView.expose old with
    | head _ _ step =>
      exact ReductionJoin.map (fun expr => OpenPoints.cons guard expr tail) (PointComputationWithFusion.head guard tail)
        (inside.computation_peak step faithful.1)
    | tail _ _ step =>
      exact ⟨_, .single (.inl (PointComputationView.tail guard _ step).step), .single (.inr (.head guard _ inside))⟩
  | _, _, _, _, _, _, .tail guard body inside, old, faithful => by
    cases PointComputationView.expose old with
    | head _ _ step =>
      exact ⟨_, .single (.inl (PointComputationView.head guard _ step).step), .single (.inr (.tail guard _ inside))⟩
    | tail _ _ step =>
      exact ReductionJoin.map (OpenPoints.cons guard body) (PointComputationWithFusion.tail guard body)
        (inside.computation_peak step faithful.2)

end

mutual

theorem UnaryFusion.preserves_literal_data : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    UnaryFusion first next → first.Strict → first.AllFaithful → next.Strict ∧ next.AllFaithful
  | _, _, _, _, _, .principal _ _ _, strict, faithful => ⟨strict, ⟨faithful.1, faithful.2.2⟩⟩
  | _, _, _, _, _, .unary _ step, strict, faithful =>
    let child := step.preserves_literal_data strict faithful.2
    ⟨child.1, ⟨faithful.1, child.2⟩⟩
  | _, _, _, _, _, .binaryLeft _ _ step, strict, faithful =>
    let child := step.preserves_literal_data strict.1 faithful.2.1
    ⟨⟨child.1, strict.2⟩, ⟨faithful.1, child.2, faithful.2.2⟩⟩
  | _, _, _, _, _, .binaryRight _ _ step, strict, faithful =>
    let child := step.preserves_literal_data strict.2 faithful.2.2
    ⟨⟨strict.1, child.1⟩, ⟨faithful.1, faithful.2.1, child.2⟩⟩
  | _, _, _, _, _, .cap _ _ step, strict, faithful =>
    let child := step.preserves_literal_data strict.2.1 faithful.2.1
    ⟨⟨strict.1, child.1, strict.2.2⟩, ⟨faithful.1, child.2, faithful.2.2⟩⟩
  | _, _, _, _, _, .sides _ _ step, strict, faithful =>
    let child := step.preserves_literal_data strict.2.2 faithful.2.2
    ⟨⟨strict.1, strict.2.1, child.1⟩, ⟨faithful.1, faithful.2.1, child.2⟩⟩
  | _, _, _, _, _, .points _ step, strict, faithful =>
    let child := step.preserves_literal_data strict.2 faithful.2
    ⟨⟨strict.1, child.1⟩, ⟨faithful.1, child.2⟩⟩
  | _, _, _, _, _, .cutArgument _ step, strict, faithful =>
    let child := step.preserves_literal_data strict.1 faithful.2.1
    ⟨⟨child.1, strict.2⟩, ⟨faithful.1, child.2, faithful.2.2⟩⟩
  | _, _, _, _, _, .cutBody _ step, strict, faithful =>
    let child := step.preserves_literal_data strict.2 faithful.2.2
    ⟨⟨strict.1, child.1⟩, ⟨faithful.1, faithful.2.1, child.2⟩⟩

theorem LineFusion.preserves_literal_data : ∀ {Γ family d} {first next : OpenLines Γ family d},
    LineFusion first next → first.Strict → first.AllFaithful → next.Strict ∧ next.AllFaithful
  | _, _, _, _, _, .head _ _ step, strict, faithful =>
    let child := step.preserves_literal_data strict.1 faithful.1
    ⟨⟨child.1, strict.2⟩, ⟨child.2, faithful.2⟩⟩
  | _, _, _, _, _, .tail _ _ step, strict, faithful =>
    let child := step.preserves_literal_data strict.2 faithful.2
    ⟨⟨strict.1, child.1⟩, ⟨faithful.1, child.2⟩⟩

theorem PointFusion.preserves_literal_data : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    PointFusion first next → first.Strict → first.AllFaithful → next.Strict ∧ next.AllFaithful
  | _, _, _, _, _, .head _ _ step, strict, faithful =>
    let child := step.preserves_literal_data strict.1 faithful.1
    ⟨⟨child.1, strict.2⟩, ⟨child.2, faithful.2⟩⟩
  | _, _, _, _, _, .tail _ _ step, strict, faithful =>
    let child := step.preserves_literal_data strict.2 faithful.2
    ⟨⟨strict.1, child.1⟩, ⟨faithful.1, child.2⟩⟩

end

abbrev ComputationsWithFusion {Γ : List Family} {family : Family} {d : Nat} :=
  ReductionPath (ComputationWithFusion (Γ := Γ) (family := family) (d := d))

theorem ComputationWithFusion.preserves_literal_data {first next : OpenExpr Γ family d}
    (move : ComputationWithFusion first next) (strict : first.Strict) (faithful : first.AllFaithful) :
    next.Strict ∧ next.AllFaithful :=
  move.elim (fun old => old.preserves_literal_data strict faithful)
    (fun fuse => fuse.preserves_literal_data strict faithful)

theorem ComputationWithFusion.local_peak {term left right : OpenExpr Γ family d}
    (l : ComputationWithFusion term left) (r : ComputationWithFusion term right)
    (strict : term.Strict) (faithful : term.AllFaithful) :
    ReductionJoin ComputationWithFusion left right := by
  rcases l with oldLeft | fuseLeft <;> rcases r with oldRight | fuseRight
  · exact ReductionJoin.map (id : OpenExpr Γ family d → OpenExpr Γ family d)
      (fun move => .inl move) (term.computation_local_peak strict faithful oldLeft oldRight)
  · exact (fuseRight.computation_peak oldLeft faithful).symm
  · exact fuseLeft.computation_peak oldRight faithful
  · exact ReductionJoin.map (id : OpenExpr Γ family d → OpenExpr Γ family d)
      (fun move => .inr move) (fuseLeft.local_peak fuseRight)

private abbrev LiteralTerm (Γ : List Family) (family : Family) (d : Nat) :=
  {term : OpenExpr Γ family d // term.Strict ∧ term.AllFaithful}

private abbrev LiteralMove (first next : LiteralTerm Γ family d) :=
  ComputationWithFusion first.val next.val

private theorem lift_literal_path {first next : OpenExpr Γ family d}
    (path : ComputationsWithFusion first next) (data : first.Strict ∧ first.AllFaithful) :
    ∃ nextData : next.Strict ∧ next.AllFaithful, ReductionPath LiteralMove ⟨first, data⟩ ⟨next, nextData⟩ := by
  induction path with
  | refl => exact ⟨data, .refl _⟩
  | more move _ ih =>
    obtain ⟨nextData, tail⟩ := ih (ComputationWithFusion.preserves_literal_data move data.1 data.2)
    exact ⟨nextData, .more move tail⟩

private theorem literal_local_peak {term left right : LiteralTerm Γ family d}
    (l : LiteralMove term left) (r : LiteralMove term right) : ReductionJoin LiteralMove left right := by
  obtain ⟨join, first, next⟩ := ComputationWithFusion.local_peak l r term.property.1 term.property.2
  obtain ⟨data, fromLeft⟩ := lift_literal_path first left.property
  obtain ⟨_, fromRight⟩ := lift_literal_path next right.property
  exact ⟨⟨join, data⟩, fromLeft, fromRight⟩

/-- Literal confluence for ordinary cuts, checked readbacks and
native unary fusion on the same registered source. -/
theorem computationsWithFusion_confluent {term left right : OpenExpr Γ family d}
    (strict : term.Strict) (faithful : term.AllFaithful)
    (l : ComputationsWithFusion term left) (r : ComputationsWithFusion term right) :
    ReductionJoin ComputationWithFusion left right := by
  obtain ⟨_, first⟩ := lift_literal_path l ⟨strict, faithful⟩
  obtain ⟨_, next⟩ := lift_literal_path r ⟨strict, faithful⟩
  obtain ⟨join, fromLeft, fromRight⟩ := ReductionPath.newman
    (InvImage.wf Subtype.val ComputationWithFusion.stronglyNormalizing) literal_local_peak first next
  exact ⟨join.val, fromLeft.lift Subtype.val (fun move => .single move),
    fromRight.lift Subtype.val (fun move => .single move)⟩

private def OpenExpr.fusionHere (term : OpenExpr Γ family d) : Option {next // UnaryFusion term next} :=
  match term with
  | .unary next (.unary first child) => some ⟨_, .principal first next child⟩
  | _ => none

mutual

def OpenExpr.nextFusion : {Γ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → Option {next // UnaryFusion term next}
  | _, _, _, term => term.fusionHere.orElse fun _ =>
    match term with
    | .closed _ | .var _ => none
    | .unary rule child =>
      child.nextFusion.map (fun ⟨next, move⟩ => ⟨.unary rule next, .unary rule move⟩)
    | .binary rule left right =>
      (left.nextFusion.map (fun ⟨next, move⟩ => ⟨.binary rule next right, .binaryLeft rule right move⟩)).orElse
        (fun _ => right.nextFusion.map (fun ⟨next, move⟩ => ⟨.binary rule left next, .binaryRight rule left move⟩))
    | .compose base cap sides =>
      (cap.nextFusion.map (fun ⟨next, move⟩ => ⟨.compose base next sides, .cap base sides move⟩)).orElse
        (fun _ => sides.nextFusion.map (fun ⟨next, move⟩ => ⟨.compose base cap next, .sides base cap move⟩))
    | .system base points =>
      points.nextFusion.map (fun ⟨next, move⟩ => ⟨.system base next, .points base move⟩)
    | .cut argument body =>
      (argument.nextFusion.map (fun ⟨next, move⟩ => ⟨.cut next body, .cutArgument body move⟩)).orElse
        (fun _ => body.nextFusion.map (fun ⟨next, move⟩ => ⟨.cut argument next, .cutBody argument move⟩))

def OpenLines.nextFusion : {Γ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → Option {next // LineFusion lines next}
  | _, _, _, .nil => none
  | _, _, _, .cons guard body rest =>
    (body.nextFusion.map (fun ⟨next, move⟩ => ⟨.cons guard next rest, .head guard rest move⟩)).orElse
      (fun _ => rest.nextFusion.map (fun ⟨next, move⟩ => ⟨.cons guard body next, .tail guard body move⟩))

def OpenPoints.nextFusion : {Γ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → Option {next // PointFusion points next}
  | _, _, _, .nil => none
  | _, _, _, .cons guard body rest =>
    (body.nextFusion.map (fun ⟨next, move⟩ => ⟨.cons guard next rest, .head guard rest move⟩)).orElse
      (fun _ => rest.nextFusion.map (fun ⟨next, move⟩ => ⟨.cons guard body next, .tail guard body move⟩))

end

private theorem found_left {left : Option A} {right : Unit → Option A} (found : left.isSome = true) :
    (left.orElse right).isSome = true := by
  cases left <;> simp_all

private theorem found_right {left : Option A} {right : Unit → Option A} (found : (right ()).isSome = true) :
    (left.orElse right).isSome = true := by
  cases left <;> simp_all

private theorem found_map {value : Option A} {f : A → B} (found : value.isSome = true) :
    (value.map f).isSome = true := by
  rw [Option.isSome_map]
  exact found

mutual

theorem UnaryFusion.search_complete : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    UnaryFusion first next → first.nextFusion.isSome = true
  | _, _, _, _, _, .principal _ _ _ => by
    rw [OpenExpr.nextFusion.eq_def]
    exact found_left rfl
  | _, _, _, _, _, .unary _ step => found_right (found_map step.search_complete)
  | _, _, _, _, _, .binaryLeft _ _ step => found_right (found_left (found_map step.search_complete))
  | _, _, _, _, _, .binaryRight _ _ step => found_right (found_right (found_map step.search_complete))
  | _, _, _, _, _, .cap _ _ step => found_right (found_left (found_map step.search_complete))
  | _, _, _, _, _, .sides _ _ step => found_right (found_right (found_map step.search_complete))
  | _, _, _, _, _, .points _ step => found_right (found_map step.search_complete)
  | _, _, _, _, _, .cutArgument _ step => found_right (found_left (found_map step.search_complete))
  | _, _, _, _, _, .cutBody _ step => found_right (found_right (found_map step.search_complete))

theorem LineFusion.search_complete : ∀ {Γ family d} {first next : OpenLines Γ family d},
    LineFusion first next → first.nextFusion.isSome = true
  | _, _, _, _, _, .head _ _ step => found_left (found_map step.search_complete)
  | _, _, _, _, _, .tail _ _ step => found_right (found_map step.search_complete)

theorem PointFusion.search_complete : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    PointFusion first next → first.nextFusion.isSome = true
  | _, _, _, _, _, .head _ _ step => found_left (found_map step.search_complete)
  | _, _, _, _, _, .tail _ _ step => found_right (found_map step.search_complete)

end

def OpenExpr.nextComputationWithFusion (term : OpenExpr Γ family d) :
    Option {next // ComputationWithFusion term next} :=
  (term.nextComputation.map (fun ⟨next, step⟩ => ⟨next, .inl step⟩)).orElse
    (fun _ => term.nextFusion.map (fun ⟨next, step⟩ => ⟨next, .inr step⟩))

theorem ComputationWithFusion.search_complete {first next : OpenExpr Γ family d}
    (move : ComputationWithFusion first next) : first.nextComputationWithFusion.isSome = true :=
  move.elim (fun old => found_left (found_map old.search_complete))
    (fun fuse => found_right (found_map fuse.search_complete))

theorem ComputationWithFusion.decreases {first next : OpenExpr Γ family d}
    (move : ComputationWithFusion first next) :
    Prod.Lex Nat.lt Nat.lt next.computationRank first.computationRank := by
  rcases move with old | fuse
  · exact old.decreases
  · obtain ⟨same, less⟩ := fuse.rank VariableWeights.zero
    change Prod.Lex Nat.lt Nat.lt (next.cutWeight _, next.readSize) (first.cutWeight _, first.readSize)
    rw [same]
    exact Prod.Lex.right _ less

def OpenExpr.fusionTerminal (term : OpenExpr Γ family d) : Prop :=
  ∀ next, ¬ ComputationWithFusion term next

structure FusionNormal (term : OpenExpr Γ family d) where
  normal : OpenExpr Γ family d
  path : ComputationsWithFusion term normal
  terminal : normal.fusionTerminal

/-- The executable normalizer searches all positions for all three
rules and returns the trace it actually followed. -/
def OpenExpr.normalizeWithFusion (term : OpenExpr Γ family d) : FusionNormal term :=
  match found : term.nextComputationWithFusion with
  | none => ⟨term, .refl _, fun next move => by
      have present := ComputationWithFusion.search_complete move
      rw [found] at present
      cases present⟩
  | some ⟨next, move⟩ =>
    let rest := next.normalizeWithFusion
    ⟨rest.normal, .more move rest.path, rest.terminal⟩
termination_by term.computationRank
decreasing_by exact ComputationWithFusion.decreases move

theorem OpenExpr.fusionTerminal_cutFree {term : OpenExpr Γ family d} (terminal : term.fusionTerminal) :
    term.cutFree = true :=
  OpenExpr.computationTerminal_cutFree (fun next move => terminal next (.inl move))

theorem OpenExpr.normalizeWithFusion_unique {term result : OpenExpr Γ family d}
    (strict : term.Strict) (faithful : term.AllFaithful)
    (path : ComputationsWithFusion term result) (terminal : result.fusionTerminal) :
    term.normalizeWithFusion.normal = result := by
  obtain ⟨_, first, next⟩ := computationsWithFusion_confluent strict faithful term.normalizeWithFusion.path path
  exact (first.eq_of_normal term.normalizeWithFusion.terminal).trans (next.eq_of_normal terminal).symm


end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
