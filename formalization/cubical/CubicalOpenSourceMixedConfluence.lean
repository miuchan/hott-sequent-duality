import CubicalOpenSourceReadbackSubstitution
import CubicalOpenSourcePartialSelection
import CubicalContextualMixedPeaks

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub Dimension)
open SimpleFunctions (ReductionPath ReductionJoin)

variable {Γ : List Family} {family binder : Family} {d : Nat}

abbrev SourceLineComputationStep (first next : OpenLines Γ family d) :=
  SourceLineCutStep first next ∨ SourceLineReadStep first next

abbrev SourcePointComputationStep (first next : OpenPoints Γ family d) :=
  SourcePointCutStep first next ∨ SourcePointReadStep first next

/-- Expose the location of a step uniformly for cuts and reads. -/
inductive ComputationView : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → OpenExpr Γ family d → Prop
  | principal {Γ : List Family} {source family : Family} {d : Nat}
      (argument : OpenExpr Γ source d) (body : OpenExpr (source :: Γ) family d) :
      ComputationView (.cut argument body) (argument.strictCutReduct body)
  | readback {Γ : List Family} {family : Family} {d : Nat}
      (term : OpenExpr Γ family d) {code : family.Code d}
      (positive : 0 < term.readSize) (checked : term.closedRead = some code) :
      ComputationView term (.closed (.ordinary (.given code)))
  | unary {Γ : List Family} {source family : Family} {d : Nat}
      (rule : Unary source family) {before after : OpenExpr Γ source d}
      (move : SourceComputationStep before after) : ComputationView (.unary rule before) (.unary rule after)
  | binaryLeft {Γ : List Family} {source target family : Family} {d : Nat}
      (rule : Binary source target family) {before after : OpenExpr Γ source d}
      (right : OpenExpr Γ target d) (move : SourceComputationStep before after) :
      ComputationView (.binary rule before right) (.binary rule after right)
  | binaryRight {Γ : List Family} {source target family : Family} {d : Nat}
      (rule : Binary source target family) (left : OpenExpr Γ source d)
      {before after : OpenExpr Γ target d} (move : SourceComputationStep before after) :
      ComputationView (.binary rule left before) (.binary rule left after)
  | cap {Γ : List Family} {family : Family} {d : Nat}
      (base : family.context.Code (d+1)) {before after : OpenExpr Γ family d}
      (sides : OpenLines Γ family d) (move : SourceComputationStep before after) :
      ComputationView (.compose base before sides) (.compose base after sides)
  | sides {Γ : List Family} {family : Family} {d : Nat}
      (base : family.context.Code (d+1)) (cap : OpenExpr Γ family d)
      {before after : OpenLines Γ family d} (move : SourceLineComputationStep before after) :
      ComputationView (.compose base cap before) (.compose base cap after)
  | points {Γ : List Family} {family : Family} {d : Nat}
      (base : family.context.Code d) {before after : OpenPoints Γ family d}
      (move : SourcePointComputationStep before after) : ComputationView (.system base before) (.system base after)
  | cutArgument {Γ : List Family} {source family : Family} {d : Nat}
      {before after : OpenExpr Γ source d} (body : OpenExpr (source :: Γ) family d)
      (move : SourceComputationStep before after) : ComputationView (.cut before body) (.cut after body)
  | cutBody {Γ : List Family} {source family : Family} {d : Nat}
      (argument : OpenExpr Γ source d) {before after : OpenExpr (source :: Γ) family d}
      (move : SourceComputationStep before after) : ComputationView (.cut argument before) (.cut argument after)

inductive LineComputationView : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → OpenLines Γ family d → Prop
  | head {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) {before after : OpenExpr Γ family (d+1)}
      (tail : OpenLines Γ family d) (move : SourceComputationStep before after) :
      LineComputationView (.cons guard before tail) (.cons guard after tail)
  | tail {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) (body : OpenExpr Γ family (d+1))
      {before after : OpenLines Γ family d} (move : SourceLineComputationStep before after) :
      LineComputationView (.cons guard body before) (.cons guard body after)

inductive PointComputationView : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → OpenPoints Γ family d → Prop
  | head {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) {before after : OpenExpr Γ family d}
      (tail : OpenPoints Γ family d) (move : SourceComputationStep before after) :
      PointComputationView (.cons guard before tail) (.cons guard after tail)
  | tail {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) (body : OpenExpr Γ family d)
      {before after : OpenPoints Γ family d} (move : SourcePointComputationStep before after) :
      PointComputationView (.cons guard body before) (.cons guard body after)


theorem ComputationView.expose {first next : OpenExpr Γ family d}
    (move : SourceComputationStep first next) : ComputationView first next := by
  rcases move with cut | read
  · cases cut with
    | principal argument body => exact .principal argument body
    | unary rule child => exact .unary rule (.inl child)
    | binaryLeft rule right child => exact .binaryLeft rule right (.inl child)
    | binaryRight rule left child => exact .binaryRight rule left (.inl child)
    | cap base sides child => exact .cap base sides (.inl child)
    | sides base cap child => exact .sides base cap (.inl child)
    | points base child => exact .points base (.inl child)
    | cutArgument body child => exact .cutArgument body (.inl child)
    | cutBody argument child => exact .cutBody argument (.inl child)
  · cases read with
    | principal _ positive checked => exact .readback _ positive checked
    | unary rule child => exact .unary rule (.inr child)
    | binaryLeft rule right child => exact .binaryLeft rule right (.inr child)
    | binaryRight rule left child => exact .binaryRight rule left (.inr child)
    | cap base sides child => exact .cap base sides (.inr child)
    | sides base cap child => exact .sides base cap (.inr child)
    | points base child => exact .points base (.inr child)
    | cutArgument body child => exact .cutArgument body (.inr child)
    | cutBody argument child => exact .cutBody argument (.inr child)

theorem ComputationView.step {first next : OpenExpr Γ family d}
    (move : ComputationView first next) : SourceComputationStep first next := by
  cases move with
  | principal argument body => exact .inl (.principal argument body)
  | readback _ positive checked => exact .inr (.principal _ positive checked)
  | unary rule child => exact child.elim (fun cut => .inl (.unary rule cut)) (fun read => .inr (.unary rule read))
  | binaryLeft rule right child => exact child.elim (fun cut => .inl (.binaryLeft rule right cut)) (fun read => .inr (.binaryLeft rule right read))
  | binaryRight rule left child => exact child.elim (fun cut => .inl (.binaryRight rule left cut)) (fun read => .inr (.binaryRight rule left read))
  | cap base sides child => exact child.elim (fun cut => .inl (.cap base sides cut)) (fun read => .inr (.cap base sides read))
  | sides base cap child => exact child.elim (fun cut => .inl (.sides base cap cut)) (fun read => .inr (.sides base cap read))
  | points base child => exact child.elim (fun cut => .inl (.points base cut)) (fun read => .inr (.points base read))
  | cutArgument body child => exact child.elim (fun cut => .inl (.cutArgument body cut)) (fun read => .inr (.cutArgument body read))
  | cutBody argument child => exact child.elim (fun cut => .inl (.cutBody argument cut)) (fun read => .inr (.cutBody argument read))

theorem LineComputationView.expose {first next : OpenLines Γ family d}
    (move : SourceLineComputationStep first next) : LineComputationView first next := by
  rcases move with cut | read
  · cases cut with
    | head guard rest child => exact .head guard rest (.inl child)
    | tail guard body child => exact .tail guard body (.inl child)
  · cases read with
    | head guard rest child => exact .head guard rest (.inr child)
    | tail guard body child => exact .tail guard body (.inr child)

theorem LineComputationView.step {first next : OpenLines Γ family d}
    (move : LineComputationView first next) : SourceLineComputationStep first next := by
  cases move with
  | head guard rest child => exact child.elim (fun cut => .inl (.head guard rest cut)) (fun read => .inr (.head guard rest read))
  | tail guard body child => exact child.elim (fun cut => .inl (.tail guard body cut)) (fun read => .inr (.tail guard body read))

theorem PointComputationView.expose {first next : OpenPoints Γ family d}
    (move : SourcePointComputationStep first next) : PointComputationView first next := by
  rcases move with cut | read
  · cases cut with
    | head guard rest child => exact .head guard rest (.inl child)
    | tail guard body child => exact .tail guard body (.inl child)
  · cases read with
    | head guard rest child => exact .head guard rest (.inr child)
    | tail guard body child => exact .tail guard body (.inr child)

theorem PointComputationView.step {first next : OpenPoints Γ family d}
    (move : PointComputationView first next) : SourcePointComputationStep first next := by
  cases move with
  | head guard rest child => exact child.elim (fun cut => .inl (.head guard rest cut)) (fun read => .inr (.head guard rest read))
  | tail guard body child => exact child.elim (fun cut => .inl (.tail guard body cut)) (fun read => .inr (.tail guard body read))

mutual

/-- Actual source steps preserve checked selection under related partial
assignments. This observes closed operands without inhabiting unused slots. -/
theorem OpenExpr.selection_step : ∀ {Γ family d} (term : OpenExpr Γ family d)
    {result : OpenExpr Γ family d} {first next : PartialEnvironment Γ d},
    SourceComputationStep term result → PartialEnvironment.SelectionRelated first next →
    Option.Rel Expr.ProbeSame (term.selectClosed first) (result.selectClosed next)
  | _, _, _, .closed _, _, _, _, move, _ => by
    cases ComputationView.expose move with
    | readback _ _ checked => exact OpenExpr.selectClosed_readable _ _ checked
  | _, _, _, .var _, _, _, _, move, _ => by
    cases ComputationView.expose move with
    | readback _ _ checked => exact OpenExpr.selectClosed_readable _ _ checked
  | _, _, _, .unary rule child, _, _, _, move, along => by
    cases ComputationView.expose move with
    | readback _ _ checked => exact OpenExpr.selectClosed_readable _ _ checked
    | unary _ step =>
      exact related_map (child.selection_step step along) _ _ (Expr.ProbeSame.unary rule)
  | _, _, _, .binary rule left right, _, _, _, move, along => by
    cases ComputationView.expose move with
    | readback _ _ checked => exact OpenExpr.selectClosed_readable _ _ checked
    | binaryLeft _ _ step =>
      exact related_bind (left.selection_step step along) _ _ (fun head =>
        related_map (right.selectClosed_related along) _ _ (Expr.ProbeSame.binary rule head))
    | binaryRight _ _ step =>
      exact related_bind (left.selectClosed_related along) _ _ (fun head =>
        related_map (right.selection_step step along) _ _ (Expr.ProbeSame.binary rule head))
  | _, _, _, .compose base cap sides, _, _, _, move, along => by
    cases ComputationView.expose move with
    | readback _ _ checked => exact OpenExpr.selectClosed_readable _ _ checked
    | cap _ _ step =>
      exact related_bind (cap.selection_step step along) _ _ (fun head =>
        related_map (sides.selectClosed_related along) _ _ (Expr.ProbeSame.compose base head))
    | sides _ _ step =>
      exact related_bind (cap.selectClosed_related along) _ _ (fun head =>
        related_map (sides.selection_step step along) _ _ (Expr.ProbeSame.compose base head))
  | _, _, _, .system base points, _, _, _, move, along => by
    cases ComputationView.expose move with
    | readback _ _ checked => exact OpenExpr.selectClosed_readable _ _ checked
    | points _ step =>
      exact related_map (points.selection_step step along) _ _ (Expr.ProbeSame.system base)
  | _, family, _, @OpenExpr.cut _ binder _ _ argument body, _, _, _, move, along => by
    cases ComputationView.expose move with
    | readback _ _ checked => exact OpenExpr.selectClosed_readable _ _ checked
    | principal _ _ => exact argument.selectClosed_principalCut body along
    | cutArgument _ step =>
      exact related_bind (argument.selection_step step along) _ _ (fun head =>
        related_map (body.selectClosed_related (along.extend head)) _ _
          (Expr.ProbeSame.binary (checkedBody binder family) head))
    | cutBody _ step =>
      exact related_bind (argument.selectClosed_related along) _ _ (fun head =>
        related_map (body.selection_step step (along.extend head)) _ _
          (Expr.ProbeSame.binary (checkedBody binder family) head))

private theorem OpenLines.selection_step : ∀ {Γ family d} (lines : OpenLines Γ family d)
    {result : OpenLines Γ family d} {first next : PartialEnvironment Γ d},
    SourceLineComputationStep lines result → PartialEnvironment.SelectionRelated first next →
    Option.Rel Lines.ProbeSame (lines.selectClosed first) (result.selectClosed next)
  | _, _, _, .nil, _, _, _, move, _ => by cases LineComputationView.expose move
  | _, _, _, .cons guard line tail, _, _, _, move, along => by
    cases LineComputationView.expose move with
    | head _ _ step =>
      exact related_bind (line.selection_step step (along.reindex CubeSub.weaken)) _ _ (fun head =>
        related_map (tail.selectClosed_related along) _ _ (Lines.ProbeSame.cons guard head))
    | tail _ _ step =>
      exact related_bind (line.selectClosed_related (along.reindex CubeSub.weaken)) _ _ (fun head =>
        related_map (tail.selection_step step along) _ _ (Lines.ProbeSame.cons guard head))

private theorem OpenPoints.selection_step : ∀ {Γ family d} (points : OpenPoints Γ family d)
    {result : OpenPoints Γ family d} {first next : PartialEnvironment Γ d},
    SourcePointComputationStep points result → PartialEnvironment.SelectionRelated first next →
    Option.Rel Points.ProbeSame (points.selectClosed first) (result.selectClosed next)
  | _, _, _, .nil, _, _, _, move, _ => by cases PointComputationView.expose move
  | _, _, _, .cons guard point tail, _, _, _, move, along => by
    cases PointComputationView.expose move with
    | head _ _ step =>
      exact related_bind (point.selection_step step along) _ _ (fun head =>
        related_map (tail.selectClosed_related along) _ _ (Points.ProbeSame.cons guard head))
    | tail _ _ step =>
      exact related_bind (point.selectClosed_related along) _ _ (fun head =>
        related_map (tail.selection_step step along) _ _ (Points.ProbeSame.cons guard head))

end

private theorem selection_trans {first middle next : Option (Expr family d)}
    (left : Option.Rel Expr.ProbeSame first middle) (right : Option.Rel Expr.ProbeSame middle next) :
    Option.Rel Expr.ProbeSame first next := by
  cases left with
  | none => cases right; exact .none
  | some left =>
    cases right with
    | some right => exact .some (Expr.ProbeSame.trans left right)

theorem SourceComputationSteps.selection {first next : OpenExpr Γ family d}
    (path : SourceComputationSteps first next) (known : PartialEnvironment Γ d) :
    Option.Rel Expr.ProbeSame (first.selectClosed known) (next.selectClosed known) := by
  have identical : PartialEnvironment.SelectionRelated known known :=
    PartialEnvironment.SelectionRelated.refl known
  induction path with
  | refl term => exact term.selectClosed_related identical
  | @more start middle _ move _ ih =>
    exact selection_trans (start.selection_step move identical) ih

private theorem selection_inferAt_identity {first next : Option (Expr family d)}
    (compared : Option.Rel Expr.ProbeSame first next) (faithful : FaithfulCodes family d) :
    (first.bind (fun term => term.inferAt CubeSub.identity)) =
      (next.bind (fun term => term.inferAt CubeSub.identity)) := by
  cases compared with
  | none => rfl
  | @some first next same =>
    simp only [Option.bind_some]
    have meanings := same.observe CubeSub.identity
    cases left : first.inferAt CubeSub.identity <;> cases right : next.inferAt CubeSub.identity <;>
      simp only [left, right, Option.map_none, Option.map_some] at meanings
    · rfl
    · cases meanings
    · cases meanings
    · exact congrArg some (faithful (Option.some.inj meanings))

/-- Code fidelity turns partial semantic agreement into a literal
readback equality. No total ordinary assignment is required. -/
theorem SourceComputationSteps.closedRead_exact {first next : OpenExpr Γ family d}
    (path : SourceComputationSteps first next) (known : PartialEnvironment Γ d)
    (faithful : FaithfulCodes family d) : first.readUnder known = next.readUnder known :=
  selection_inferAt_identity (path.selection known) faithful

theorem SourceComputationSteps.readback_join {first next : OpenExpr Γ family d}
    (path : SourceComputationSteps first next) (faithful : FaithfulCodes family d)
    {code : family.Code d} (successful : first.closedRead = some code) :
    SourceComputationSteps next (.closed (.ordinary (.given code))) :=
  next.reaches_closedRead faithful ((path.closedRead_exact PartialEnvironment.empty faithful).symm.trans successful)

theorem sourceComputation_confluent_readable {term left right : OpenExpr Γ family d}
    (faithful : FaithfulCodes family d) {code : family.Code d} (successful : term.closedRead = some code)
    (l : SourceComputationSteps term left) (r : SourceComputationSteps term right) :
    SourceComputationSteps left (.closed (.ordinary (.given code))) ∧
      SourceComputationSteps right (.closed (.ordinary (.given code))) :=
  ⟨l.readback_join faithful successful, r.readback_join faithful successful⟩

private theorem rootRead {source next : OpenExpr Γ family d} {code : family.Code d}
    (checked : source.closedRead = some code) (right : SourceComputationStep source next)
    (faithful : source.AllFaithful) :
    ReductionJoin SourceComputationStep (.closed (.ordinary (.given code))) next :=
  ⟨_, .refl _, SourceComputationSteps.readback_join (.single right) (faithful.head d) checked⟩

private theorem rootCut (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) family d)
    {next : OpenExpr Γ family d} (right : ComputationView (argument.cut body) next)
    (strict : (argument.cut body).Strict) (faithful : (argument.cut body).AllFaithful) :
    ReductionJoin SourceComputationStep (argument.strictCutReduct body) next := by
  cases right with
  | principal => exact ReductionJoin.refl _ _
  | readback _ _ checked =>
    exact (rootRead checked (.inl (.principal argument body)) faithful).symm
  | cutArgument _ inside =>
    rcases inside with cut | read
    · exact ⟨_, (OpenExpr.argument_peak_strict cut strict.1 body).lift id (fun step => .single (.inl step)),
        .single (.inl (.principal _ body))⟩
    · exact (show ReductionJoin SourceComputationStep _ _ from
        OpenExpr.argument_read_peak read faithful.2.1 body).symm
  | cutBody _ inside =>
    rcases inside with cut | read
    · exact ⟨_, .single (.inl (OpenExpr.body_peak_strict argument strict.1 cut strict.2)),
        .single (.inl (.principal argument _))⟩
    · have joined := OpenExpr.body_read_peak argument read
      exact ⟨_, .single joined.1, .single joined.2⟩

mutual

/-- Mixed peaks at different positions commute. At a common child
use its local peak, and at a root use the corresponding principal join. -/
theorem OpenExpr.computation_local_peak : ∀ {Γ family d}
    (source : OpenExpr Γ family d), source.Strict → source.AllFaithful →
    ∀ {first next}, SourceComputationStep source first → SourceComputationStep source next →
      ReductionJoin SourceComputationStep first next
  | _, _, _, .closed _, _, faithful, _, _, left, right => by
    cases ComputationView.expose left with
    | readback _ _ checked => exact rootRead checked right faithful
  | _, _, _, .var _, _, faithful, _, _, left, right => by
    cases ComputationView.expose left with
    | readback _ _ checked => exact rootRead checked right faithful
  | _, _, _, .unary rule child, strict, faithful, _, _, left, right => by
    cases ComputationView.expose left with
    | readback _ _ checked => exact rootRead checked right faithful
    | unary _ inside =>
      cases ComputationView.expose right with
      | readback _ _ checked => exact (rootRead checked left faithful).symm
      | unary _ other =>
        exact ReductionJoin.map (OpenExpr.unary rule) (fun move => (ComputationView.unary rule move).step)
          (child.computation_local_peak strict faithful.2 inside other)
  | _, _, _, .binary rule arg rest, strict, faithful, _, _, left, right => by
    cases ComputationView.expose left with
    | readback _ _ checked => exact rootRead checked right faithful
    | binaryLeft _ _ inside =>
      cases ComputationView.expose right with
      | readback _ _ checked => exact (rootRead checked left faithful).symm
      | binaryLeft _ _ other =>
        exact ReductionJoin.map (fun value => OpenExpr.binary rule value rest)
          (fun move => (ComputationView.binaryLeft rule rest move).step)
          (arg.computation_local_peak strict.1 faithful.2.1 inside other)
      | binaryRight _ _ other =>
        exact ⟨_, .single (ComputationView.binaryRight rule _ other).step,
          .single (ComputationView.binaryLeft rule _ inside).step⟩
    | binaryRight _ _ inside =>
      cases ComputationView.expose right with
      | readback _ _ checked => exact (rootRead checked left faithful).symm
      | binaryLeft _ _ other =>
        exact ⟨_, .single (ComputationView.binaryLeft rule _ other).step,
          .single (ComputationView.binaryRight rule _ inside).step⟩
      | binaryRight _ _ other =>
        exact ReductionJoin.map (OpenExpr.binary rule arg)
          (fun move => (ComputationView.binaryRight rule arg move).step)
          (rest.computation_local_peak strict.2 faithful.2.2 inside other)
  | _, _, _, .compose base cap sides, strict, faithful, _, _, left, right => by
    cases ComputationView.expose left with
    | readback _ _ checked => exact rootRead checked right faithful
    | cap _ _ inside =>
      cases ComputationView.expose right with
      | readback _ _ checked => exact (rootRead checked left faithful).symm
      | cap _ _ other =>
        exact ReductionJoin.map (fun value => OpenExpr.compose base value sides)
          (fun move => (ComputationView.cap base sides move).step)
          (cap.computation_local_peak strict.2.1 faithful.2.1 inside other)
      | sides _ _ other =>
        exact ⟨_, .single (ComputationView.sides base _ other).step,
          .single (ComputationView.cap base _ inside).step⟩
    | sides _ _ inside =>
      cases ComputationView.expose right with
      | readback _ _ checked => exact (rootRead checked left faithful).symm
      | cap _ _ other =>
        exact ⟨_, .single (ComputationView.cap base _ other).step,
          .single (ComputationView.sides base _ inside).step⟩
      | sides _ _ other =>
        exact ReductionJoin.map (OpenExpr.compose base cap)
          (fun move => (ComputationView.sides base cap move).step)
          (sides.computation_local_peak strict.2.2 faithful.2.2 inside other)
  | _, _, _, .system base points, strict, faithful, _, _, left, right => by
    cases ComputationView.expose left with
    | readback _ _ checked => exact rootRead checked right faithful
    | points _ inside =>
      cases ComputationView.expose right with
      | readback _ _ checked => exact (rootRead checked left faithful).symm
      | points _ other =>
        exact ReductionJoin.map (OpenExpr.system base)
          (fun move => (ComputationView.points base move).step)
          (points.computation_local_peak strict.2 faithful.2 inside other)
  | _, _, _, .cut argument body, strict, faithful, _, _, left, right => by
    cases ComputationView.expose left with
    | readback _ _ checked => exact rootRead checked right faithful
    | principal _ _ => exact rootCut argument body (ComputationView.expose right) strict faithful
    | cutArgument _ inside =>
      cases ComputationView.expose right with
      | readback _ _ checked => exact (rootRead checked left faithful).symm
      | principal _ _ => exact (rootCut argument body (ComputationView.expose left) strict faithful).symm
      | cutArgument _ other =>
        exact ReductionJoin.map (fun value => OpenExpr.cut value body)
          (fun move => (ComputationView.cutArgument body move).step)
          (argument.computation_local_peak strict.1 faithful.2.1 inside other)
      | cutBody _ other =>
        exact ⟨_, .single (ComputationView.cutBody _ other).step,
          .single (ComputationView.cutArgument _ inside).step⟩
    | cutBody _ inside =>
      cases ComputationView.expose right with
      | readback _ _ checked => exact (rootRead checked left faithful).symm
      | principal _ _ => exact (rootCut argument body (ComputationView.expose left) strict faithful).symm
      | cutArgument _ other =>
        exact ⟨_, .single (ComputationView.cutArgument _ other).step,
          .single (ComputationView.cutBody _ inside).step⟩
      | cutBody _ other =>
        exact ReductionJoin.map (OpenExpr.cut argument)
          (fun move => (ComputationView.cutBody argument move).step)
          (body.computation_local_peak strict.2 faithful.2.2 inside other)

theorem OpenLines.computation_local_peak : ∀ {Γ family d}
    (source : OpenLines Γ family d), source.Strict → source.AllFaithful →
    ∀ {first next}, SourceLineComputationStep source first → SourceLineComputationStep source next →
      ReductionJoin SourceLineComputationStep first next
  | _, _, _, .nil, _, _, _, _, left, _ => by cases LineComputationView.expose left
  | _, _, _, .cons guard line rest, strict, faithful, _, _, left, right => by
    cases LineComputationView.expose left with
    | head _ _ inside =>
      cases LineComputationView.expose right with
      | head _ _ other =>
        exact ReductionJoin.map (fun value => OpenLines.cons guard value rest)
          (fun move => (LineComputationView.head guard rest move).step)
          (line.computation_local_peak strict.1 faithful.1 inside other)
      | tail _ _ other =>
        exact ⟨_, .single (LineComputationView.tail guard _ other).step,
          .single (LineComputationView.head guard _ inside).step⟩
    | tail _ _ inside =>
      cases LineComputationView.expose right with
      | head _ _ other =>
        exact ⟨_, .single (LineComputationView.head guard _ other).step,
          .single (LineComputationView.tail guard _ inside).step⟩
      | tail _ _ other =>
        exact ReductionJoin.map (OpenLines.cons guard line)
          (fun move => (LineComputationView.tail guard line move).step)
          (rest.computation_local_peak strict.2 faithful.2 inside other)

theorem OpenPoints.computation_local_peak : ∀ {Γ family d}
    (source : OpenPoints Γ family d), source.Strict → source.AllFaithful →
    ∀ {first next}, SourcePointComputationStep source first → SourcePointComputationStep source next →
      ReductionJoin SourcePointComputationStep first next
  | _, _, _, .nil, _, _, _, _, left, _ => by cases PointComputationView.expose left
  | _, _, _, .cons guard point rest, strict, faithful, _, _, left, right => by
    cases PointComputationView.expose left with
    | head _ _ inside =>
      cases PointComputationView.expose right with
      | head _ _ other =>
        exact ReductionJoin.map (fun value => OpenPoints.cons guard value rest)
          (fun move => (PointComputationView.head guard rest move).step)
          (point.computation_local_peak strict.1 faithful.1 inside other)
      | tail _ _ other =>
        exact ⟨_, .single (PointComputationView.tail guard _ other).step,
          .single (PointComputationView.head guard _ inside).step⟩
    | tail _ _ inside =>
      cases PointComputationView.expose right with
      | head _ _ other =>
        exact ⟨_, .single (PointComputationView.head guard _ other).step,
          .single (PointComputationView.tail guard _ inside).step⟩
      | tail _ _ other =>
        exact ReductionJoin.map (OpenPoints.cons guard point)
          (fun move => (PointComputationView.tail guard point move).step)
          (rest.computation_local_peak strict.2 faithful.2 inside other)

end

theorem SourceComputationStep.preserves_literal_data {first next : OpenExpr Γ family d}
    (move : SourceComputationStep first next) (strict : first.Strict) (faithful : first.AllFaithful) :
    next.Strict ∧ next.AllFaithful :=
  move.elim (fun cut => ⟨cut.strict_target strict, cut.allFaithful_target faithful⟩)
    (fun read => ⟨read.strict_target_of_faithful strict faithful, read.allFaithful_target faithful⟩)

private abbrev LiteralSource (Γ : List Family) (family : Family) (d : Nat) :=
  {term : OpenExpr Γ family d // term.Strict ∧ term.AllFaithful}

private abbrev LiteralStep (first next : LiteralSource Γ family d) : Prop :=
  SourceComputationStep first.val next.val

private theorem literal_wf :
    WellFounded (fun next first : LiteralSource Γ family d => LiteralStep first next) :=
  InvImage.wf Subtype.val SourceComputationStep.stronglyNormalizing

private theorem lift_path {first next : OpenExpr Γ family d} (path : SourceComputationSteps first next)
    (data : first.Strict ∧ first.AllFaithful) :
    ∃ nextData : next.Strict ∧ next.AllFaithful, ReductionPath LiteralStep ⟨first, data⟩ ⟨next, nextData⟩ := by
  induction path with
  | refl => exact ⟨data, .refl _⟩
  | more move _ ih =>
    obtain ⟨nextData, tail⟩ := ih (SourceComputationStep.preserves_literal_data move data.1 data.2)
    exact ⟨nextData, .more move tail⟩

private theorem literal_peak {source left right : LiteralSource Γ family d}
    (l : LiteralStep source left) (r : LiteralStep source right) : ReductionJoin LiteralStep left right := by
  obtain ⟨common, fromLeft, fromRight⟩ := source.val.computation_local_peak source.property.1 source.property.2 l r
  obtain ⟨data, l'⟩ := lift_path fromLeft left.property
  obtain ⟨_, r'⟩ := lift_path fromRight right.property
  exact ⟨⟨common, data⟩, l', r'⟩

/-- Arbitrary open source paths consisting of both ordinary cuts and
checked readbacks join on written syntax in the strict faithful fragment. -/
theorem sourceComputation_confluent_strict_faithful {source left right : OpenExpr Γ family d}
    (strict : source.Strict) (faithful : source.AllFaithful)
    (toLeft : SourceComputationSteps source left) (toRight : SourceComputationSteps source right) :
    ReductionJoin SourceComputationStep left right := by
  obtain ⟨_, l⟩ := lift_path toLeft ⟨strict, faithful⟩
  obtain ⟨_, r⟩ := lift_path toRight ⟨strict, faithful⟩
  obtain ⟨common, fromLeft, fromRight⟩ := ReductionPath.newman literal_wf literal_peak l r
  exact ⟨common.val, fromLeft.lift Subtype.val (fun step => .single step),
    fromRight.lift Subtype.val (fun step => .single step)⟩

theorem sourceComputation_normal_unique_strict_faithful {source result : OpenExpr Γ family d}
    (strict : source.Strict) (faithful : source.AllFaithful)
    (path : SourceComputationSteps source result) (terminal : result.computationTerminal) :
    source.normalizeComputations.normal = result := by
  let expected := source.normalizeComputations
  obtain ⟨_, first, next⟩ := sourceComputation_confluent_strict_faithful strict faithful expected.path path
  exact (first.eq_of_normal expected.terminal).trans (next.eq_of_normal terminal).symm

namespace MixedConfluenceExample

open ComposedKanInference.Example (discreteFamily)

private abbrev scalar := discreteFamily Nat

private def atom : OpenExpr [scalar] scalar 1 := .closed (.ordinary (.given 7))
private def box : OpenExpr [scalar] scalar 1 :=
  .compose () atom (.cons .top (.closed (.ordinary (.given 7))) .nil)

private def body : OpenExpr [scalar, scalar] scalar 1 :=
  .binary (checkedBody scalar scalar) (.var .here) (.var (.there .here))

private def program : OpenExpr [scalar] scalar 1 := box.cut body

private def ambient : Environment [scalar] 1 :=
  Environment.extend emptyEnvironment (.ordinary (.given 11) : Expr scalar 1)

private theorem faithful : program.AllFaithful :=
  let codes := ClosedCanonicalExample.faithful
  ⟨codes, ⟨codes, codes, ⟨codes, True.intro⟩⟩, ⟨codes, codes, codes⟩⟩

private theorem strict : program.Strict :=
  ⟨⟨by intro e f first next; rfl, by intro e f first next; rfl,
    ⟨by intro e f first next; rfl, True.intro⟩⟩, ⟨True.intro, True.intro⟩⟩

#guard program.closedRead.isNone
#guard (program.normalizeComputations.normal.inferAt ambient CubeSub.identity : Option Nat) == some 11

theorem literal_open_peak :
    ReductionJoin SourceComputationStep (box.strictCutReduct body) (atom.cut body) :=
  sourceComputation_confluent_strict_faithful strict faithful
    (.single (.inl (.principal box body)))
    (.single (.inr (.cutArgument body (.principal box (by decide) rfl))))

end MixedConfluenceExample

namespace ReadablePeakExample

open ComposedKanInference.Example (discreteFamily)

private abbrev scalar := discreteFamily Nat

private def cap : OpenExpr [scalar] scalar 1 := .closed (.ordinary (.given 7))

private def box : OpenExpr [scalar] scalar 1 :=
  .compose () cap (.cons (.literal 0 true) (.closed (.ordinary (.given 7))) .nil)

private def body : OpenExpr [scalar, scalar] scalar 1 :=
  .binary (checkedBody scalar scalar) (.var .here) (.var .here)

private def input : OpenExpr [scalar] scalar 1 := box.cut body

theorem actual_peak :
    SourceComputationSteps (box.strictCutReduct body) cap ∧ SourceComputationSteps (cap.cut body) cap := by
  have first : SourceComputationStep input (box.strictCutReduct body) := .inl (.principal box body)
  have second : SourceComputationStep input (cap.cut body) :=
    .inr (.cutArgument body (.principal box (by decide) rfl))
  exact sourceComputation_confluent_readable (ClosedCanonicalExample.faithful 1) rfl
    (.single first) (.single second)

end ReadablePeakExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
