import CubicalOpenSourceSpecialization
import CubicalOpenSourceCutResidual

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems

open BoundSides (CubeSub Dimension profileDimension)
open GeneratedGuard (clampClause)
open SimpleFunctions (ReductionPath)

variable {Γ : List Family} {family binder : Family}

def Expr.ProbeSame (first next : Expr family d) : Prop :=
  ∀ {e} (probe : CubeSub d e), Option.Rel CheckedTerm.Shape (first.elaborate probe) (next.elaborate probe)

def Lines.ProbeSame (first next : Lines family d) : Prop :=
  ∀ {e} (probe : CubeSub d e), Option.Rel Rows.SemanticShape (first.elaborate probe) (next.elaborate probe)

def Points.ProbeSame (first next : Points family d) : Prop :=
  ∀ {e} (probe : CubeSub d e), Option.Rel (Aligned PointRow.Shape) (first.elaborate probe) (next.elaborate probe)

theorem Expr.ProbeSame.observe {first next : Expr family d} (same : first.ProbeSame next)
    (probe : CubeSub d e) :
    (first.inferAt probe).map family.codes.denote = (next.inferAt probe).map family.codes.denote := by
  unfold Expr.inferAt
  rw [Option.map_map, Option.map_map]
  exact option_rel_eq (related_map (same probe) _ _ (fun h => h.member_eq))

theorem Expr.ProbeSame.of_observe {first next : Expr family d}
    (same : ∀ {e} (probe : CubeSub d e), (first.inferAt probe).map family.codes.denote =
      (next.inferAt probe).map family.codes.denote) :
    first.ProbeSame next := by
  intro e probe
  have compared := same probe
  cases l : first.elaborate probe <;> cases r : next.elaborate probe <;> simp [Expr.inferAt, l, r] at compared
  · exact .none
  · rename_i a b
    exact .some (.interpreted (by rw [a.accepted, b.accepted, Option.map_some, Option.map_some, compared]))

theorem Expr.ProbeSame.binary (rule : Binary firstFamily nextFamily family)
    {first next : Expr firstFamily d} {left right : Expr nextFamily d} (a : first.ProbeSame next) (b : left.ProbeSame right) :
    (Expr.binary rule first left).ProbeSame (.binary rule next right) :=
  fun {_} probe => related_bind (a probe) _ _ (fun first =>
    related_bind (b probe) _ _ (fun next => certify_related (.binary rule first next)))

theorem Lines.ProbeSame.cons (face : Dimension d)
    {first next : Expr family (d+1)} {rest after : Lines family d}
    (head : first.ProbeSame next) (tail : rest.ProbeSame after) :
    (Lines.cons face first rest).ProbeSame (.cons face next after) := by
  intro e probe
  have heads : Option.Rel (Aligned (fun a b => a.1 = b.1 ∧ a.2.Shape b.2))
      (atCharts (face.subst probe) (fun chart => first.elaborate (probe.thenDo (clampClause chart)).lift))
      (atCharts (face.subst probe) (fun chart => next.elaborate (probe.thenDo (clampClause chart)).lift)) :=
    related_table _ _ (fun chart _ => head (probe.thenDo (clampClause chart)).lift)
  exact related_bind heads _ _ (fun h => related_bind (tail probe) _ _ (fun t => .some (foldLines h t)))

theorem Points.ProbeSame.cons (face : Dimension d)
    {first next : Expr family d} {rest after : Points family d}
    (head : first.ProbeSame next) (tail : rest.ProbeSame after) :
    (Points.cons face first rest).ProbeSame (.cons face next after) := by
  intro e probe
  have heads : Option.Rel (Aligned ChartShape)
      (atCharts (face.subst probe) (fun chart => first.elaborate (probe.thenDo (clampClause chart))))
      (atCharts (face.subst probe) (fun chart => next.elaborate (probe.thenDo (clampClause chart)))) :=
    related_table _ _ (fun chart _ => head (probe.thenDo (clampClause chart)))
  exact related_bind heads _ _ (fun h => related_bind (tail probe) _ _
    (fun t => .some ((h.maps pointOfChart pointOfChart
      (fun same => ⟨congrArg profileDimension same.1, same.2⟩)).append t)))

namespace OpenPrograms

/-- Two partial assignments agree on entries selected on both sides
of a signed map. Unused slots need no term at either cube. -/
def PartialEnvironment.ProbeAlong (first : PartialEnvironment Γ d)
    (next : PartialEnvironment Γ e) (map : CubeSub d e) : Prop :=
  ∀ {family} (name : Variable Γ family) {a : Expr family d} {b : Expr family e},
    first name = some a → next name = some b → b.ProbeSame (a.reindex map)

theorem PartialEnvironment.ProbeAlong.reindex (known : PartialEnvironment Γ d)
    (map : CubeSub d e) : PartialEnvironment.ProbeAlong known (known.reindex map) map := by
  intro family name a b first next
  change (known name).map (fun value => value.reindex map) = some b at next
  rw [show known name = some a from first, Option.map_some] at next
  rw [← Option.some.inj next]
  exact fun probe => (a.reindex map).elaborate_equivalent (fun _ _ => rfl)

private theorem PartialEnvironment.ProbeAlong.extend {known : PartialEnvironment Γ d}
    {next : PartialEnvironment Γ e} {map : CubeSub d e}
    (along : PartialEnvironment.ProbeAlong known next map)
    {a : Expr binder d} {b : Expr binder e} (head : b.ProbeSame (a.reindex map)) :
    PartialEnvironment.ProbeAlong (known.extend a) (next.extend b) map := by
  intro family name first last oldRead newRead
  cases name with
  | here =>
    change some a = some first at oldRead
    change some b = some last at newRead
    rw [← Option.some.inj oldRead, ← Option.some.inj newRead]
    exact head
  | there old => exact along old oldRead newRead

private theorem PartialEnvironment.ProbeAlong.weaken {known : PartialEnvironment Γ d}
    {next : PartialEnvironment Γ e} {map : CubeSub d e}
    (along : PartialEnvironment.ProbeAlong known next map) :
    PartialEnvironment.ProbeAlong (known.reindex CubeSub.weaken) (next.reindex CubeSub.weaken) map.lift := by
  intro family name old new oldRead newRead
  change (known name).map (fun value => value.reindex CubeSub.weaken) = some old at oldRead
  change (next name).map (fun value => value.reindex CubeSub.weaken) = some new at newRead
  obtain ⟨a, oldSlot, rfl⟩ := Option.map_eq_some_iff.mp oldRead
  obtain ⟨b, newSlot, rfl⟩ := Option.map_eq_some_iff.mp newRead
  apply Expr.ProbeSame.of_observe
  intro f probe
  have commute : (CubeSub.weaken : CubeSub d (d+1)).thenDo (map.lift.thenDo probe) =
      map.thenDo (CubeSub.weaken.thenDo probe) := by
    rw [← cube_compose, ← cube_compose]
    rfl
  calc
    _ = (b.inferAt (CubeSub.weaken.thenDo probe)).map family.codes.denote :=
      b.inferAt_after_reindex CubeSub.weaken probe
    _ = ((a.reindex map).inferAt (CubeSub.weaken.thenDo probe)).map family.codes.denote :=
      Expr.ProbeSame.observe (along name oldSlot newSlot) _
    _ = (a.inferAt (CubeSub.weaken.thenDo (map.lift.thenDo probe))).map family.codes.denote := by
      rw [a.inferAt_after_reindex map, commute]
    _ = ((a.reindex CubeSub.weaken).inferAt (map.lift.thenDo probe)).map family.codes.denote :=
      (a.inferAt_after_reindex CubeSub.weaken (map.lift.thenDo probe)).symm
    _ = _ := ((a.reindex CubeSub.weaken).inferAt_after_reindex map.lift probe).symm

mutual

/-- Pull back a selected closed expression and compare its checked
shape directly with the new selection. The proof uses only partial slots. -/
theorem OpenExpr.selectClosed_pull_selected : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → {old : PartialEnvironment Γ d} → {next : PartialEnvironment Γ e} →
    (map : CubeSub d e) → PartialEnvironment.ProbeAlong old next map →
    {a : Expr family d} → {b : Expr family e} →
    term.selectClosed old = some a → (term.reindex map).selectClosed next = some b →
    b.ProbeSame (a.reindex map)
  | _, _, _, _, .closed term, _, _, map, _, _, _, first, next => by
    cases Option.some.inj first
    cases Option.some.inj next
    exact fun probe => (term.reindex map).elaborate_equivalent (fun _ _ => rfl)
  | _, _, _, _, .var name, _, _, _, along, _, _, first, next =>
    along name first next
  | _, _, _, _, .unary rule child, _, _, map, along, _, _, first, next => by
    obtain ⟨a, oldSelected, rfl⟩ := Option.map_eq_some_iff.mp first
    obtain ⟨b, newSelected, rfl⟩ := Option.map_eq_some_iff.mp next
    exact fun probe => related_bind (child.selectClosed_pull_selected map along oldSelected newSelected probe) _ _
      (fun checked => certify_related (.unary rule checked))
  | _, _, _, _, .binary rule left right, _, _, map, along, _, _, first, next => by
    obtain ⟨a, firstLeft, firstRight⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨a', oldRight, rfl⟩ := Option.map_eq_some_iff.mp firstRight
    obtain ⟨b, nextLeft, nextRight⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨b', newRight, rfl⟩ := Option.map_eq_some_iff.mp nextRight
    exact Expr.ProbeSame.binary rule (left.selectClosed_pull_selected map along firstLeft nextLeft)
      (right.selectClosed_pull_selected map along oldRight newRight)
  | _, family, _, _, .compose base cap sides, _, _, map, along, _, _, first, next => by
    obtain ⟨a, firstCap, firstSides⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨a', oldSides, rfl⟩ := Option.map_eq_some_iff.mp firstSides
    obtain ⟨b, nextCap, nextSides⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨b', newSides, rfl⟩ := Option.map_eq_some_iff.mp nextSides
    exact fun probe => related_bind (cap.selectClosed_pull_selected map along firstCap nextCap probe) _ _
      (fun value => related_bind (sides.selectClosed_pull_selected map along oldSides newSides probe) _ _
        (fun wall => certify_related (.compose rfl value wall)))
  | _, _, _, _, .system _ points, _, _, map, along, _, _, first, next => by
    obtain ⟨a, oldSelected, rfl⟩ := Option.map_eq_some_iff.mp first
    obtain ⟨b, newSelected, rfl⟩ := Option.map_eq_some_iff.mp next
    exact fun probe => related_bind (points.selectClosed_pull_selected map along oldSelected newSelected probe) _ _
      (fun rows => finish_related rfl rows)
  | _, family, _, _, @OpenExpr.cut _ binder _ _ argument body, _, _, map, along, _, _, first, next => by
    obtain ⟨a, firstArgument, firstBody⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨a', oldBody, rfl⟩ := Option.map_eq_some_iff.mp firstBody
    obtain ⟨b, nextArgument, nextBody⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨b', newBody, rfl⟩ := Option.map_eq_some_iff.mp nextBody
    have head : b.ProbeSame (a.reindex map) :=
      argument.selectClosed_pull_selected map along firstArgument nextArgument
    exact Expr.ProbeSame.binary (checkedBody binder family) head
      (body.selectClosed_pull_selected map (along.extend head) oldBody newBody)

theorem OpenLines.selectClosed_pull_selected : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (lines : OpenLines Γ family d) → {old : PartialEnvironment Γ d} → {next : PartialEnvironment Γ e} →
    (map : CubeSub d e) → PartialEnvironment.ProbeAlong old next map →
    {a : Lines family d} → {b : Lines family e} →
    lines.selectClosed old = some a → (lines.reindex map).selectClosed next = some b →
    b.ProbeSame (a.reindex map)
  | _, _, _, _, .nil, _, _, _, _, _, _, first, next => by
    cases Option.some.inj first
    cases Option.some.inj next
    exact fun _ => .some .nil
  | _, _, _, _, .cons guard line rest, _, _, map, along, _, _, first, next => by
    obtain ⟨a, firstLine, firstRest⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨a', oldRest, rfl⟩ := Option.map_eq_some_iff.mp firstRest
    obtain ⟨b, nextLine, nextRest⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨b', newRest, rfl⟩ := Option.map_eq_some_iff.mp nextRest
    exact Lines.ProbeSame.cons (guard.subst map)
      (line.selectClosed_pull_selected map.lift along.weaken firstLine nextLine)
      (rest.selectClosed_pull_selected map along oldRest newRest)

theorem OpenPoints.selectClosed_pull_selected : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → {old : PartialEnvironment Γ d} → {next : PartialEnvironment Γ e} →
    (map : CubeSub d e) → PartialEnvironment.ProbeAlong old next map →
    {a : Points family d} → {b : Points family e} →
    points.selectClosed old = some a → (points.reindex map).selectClosed next = some b →
    b.ProbeSame (a.reindex map)
  | _, _, _, _, .nil, _, _, _, _, _, _, first, next => by
    cases Option.some.inj first
    cases Option.some.inj next
    exact fun _ => .some .nil
  | _, _, _, _, .cons guard branch rest, _, _, map, along, _, _, first, next => by
    obtain ⟨a, firstBranch, firstRest⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨a', oldRest, rfl⟩ := Option.map_eq_some_iff.mp firstRest
    obtain ⟨b, nextBranch, nextRest⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨b', newRest, rfl⟩ := Option.map_eq_some_iff.mp nextRest
    exact Points.ProbeSame.cons (guard.subst map)
      (branch.selectClosed_pull_selected map along firstBranch nextBranch)
      (rest.selectClosed_pull_selected map along oldRest newRest)

end

theorem OpenExpr.readUnder_pull_selected (term : OpenExpr Γ family d)
    {old : PartialEnvironment Γ d} {next : PartialEnvironment Γ e}
    (map : CubeSub d e) (along : PartialEnvironment.ProbeAlong old next map)
    {code : family.Code d} {chosen : Expr family e}
    (checked : term.readUnder old = some code)
    (selected : (term.reindex map).selectClosed next = some chosen) (probe : CubeSub e f) :
    (chosen.inferAt probe).map family.codes.denote =
      some (family.codes.denote (family.codes.rename code (map.thenDo probe))) := by
  obtain ⟨value, found, inferred⟩ := Option.bind_eq_some_iff.mp checked
  have same := Expr.ProbeSame.observe (term.selectClosed_pull_selected map along found selected) probe
  refine same.trans ((value.inferAt_after_reindex map probe).trans ?_)
  obtain ⟨output, ready, actual⟩ := value.inferAt_stable CubeSub.identity (map.thenDo probe) inferred
  rw [cube_left_identity] at ready
  rw [ready, Option.map_some, actual, family.codes.rename_denote]

private def Environment.asPartial (env : Environment Γ d) : PartialEnvironment Γ d :=
  fun {_} name => some (env name)

private theorem Environment.asPartial_extend (env : Environment Γ d) (head : Expr binder d) :
    (PartialEnvironment.extend env.asPartial head : PartialEnvironment (binder :: Γ) d) =
      (Environment.asPartial (env.extend head) : PartialEnvironment (binder :: Γ) d) := by
  funext family name
  cases name <;> rfl

private theorem Environment.asPartial_reindex (env : Environment Γ d) (map : CubeSub d e) :
    (PartialEnvironment.reindex env.asPartial map : PartialEnvironment Γ e) =
      (Environment.asPartial (env.reindex map) : PartialEnvironment Γ e) := rfl

mutual

private theorem OpenExpr.selectClosed_full : {Γ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (env : Environment Γ d) →
    term.selectClosed env.asPartial = some (term.instantiate env)
  | _, _, _, .closed _, _ | _, _, _, .var _, _ => rfl
  | _, _, _, .unary _ child, env => by
    simp only [OpenExpr.selectClosed, OpenExpr.instantiate, child.selectClosed_full env, Option.map_some]
  | _, _, _, .binary _ left right, env => by
    simp only [OpenExpr.selectClosed, OpenExpr.instantiate, left.selectClosed_full env,
      right.selectClosed_full env, Option.bind_some, Option.map_some]
  | _, _, _, .compose _ cap sides, env => by
    simp only [OpenExpr.selectClosed, OpenExpr.instantiate, cap.selectClosed_full env,
      sides.selectClosed_full env, Option.bind_some, Option.map_some]
  | _, _, _, .system _ points, env => by
    simp only [OpenExpr.selectClosed, OpenExpr.instantiate, points.selectClosed_full env, Option.map_some]
  | _, _, _, .cut argument body, env => by
    simp only [OpenExpr.selectClosed, OpenExpr.instantiate, argument.selectClosed_full env,
      Option.bind_some, env.asPartial_extend, body.selectClosed_full _, Option.map_some]

private theorem OpenLines.selectClosed_full : {Γ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → (env : Environment Γ d) →
    lines.selectClosed env.asPartial = some (lines.instantiate env)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ line rest, env => by
    simp only [OpenLines.selectClosed, OpenLines.instantiate, env.asPartial_reindex,
      line.selectClosed_full _, rest.selectClosed_full env, Option.bind_some, Option.map_some]

private theorem OpenPoints.selectClosed_full : {Γ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (env : Environment Γ d) →
    points.selectClosed env.asPartial = some (points.instantiate env)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ point rest, env => by
    simp only [OpenPoints.selectClosed, OpenPoints.instantiate, point.selectClosed_full env,
      rest.selectClosed_full env, Option.bind_some, Option.map_some]

end

private theorem PartialEnvironment.CompletedBy.probeAlong {known : PartialEnvironment Γ d}
    {map : CubeSub d e} {env : Environment Γ e}
    (agrees : PartialEnvironment.CompletedBy (known.reindex map) env) :
    PartialEnvironment.ProbeAlong known env.asPartial map := by
  intro family name a b first next
  change some (env name) = some b at next
  rw [← Option.some.inj next]
  have listed : (known.reindex map) name = some (a.reindex map) := by
    change (known name).map (fun value => value.reindex map) = _
    rw [show known name = some a from first, Option.map_some]
  apply Expr.ProbeSame.of_observe
  intro f probe
  exact (agrees name listed probe).symm

/-- A total instantiation is the special case in which every target slot
is present. Only the source slots used by the selector need agree. -/
theorem OpenExpr.selectClosed_pull (term : OpenExpr Γ family d)
    {known : PartialEnvironment Γ d} {value : Expr family d}
    (found : term.selectClosed known = some value) (map : CubeSub d e) {env : Environment Γ e}
    (agrees : PartialEnvironment.CompletedBy (known.reindex map) env) :
    ((term.reindex map).instantiate env).ProbeSame (value.reindex map) :=
  term.selectClosed_pull_selected map agrees.probeAlong found ((term.reindex map).selectClosed_full env)

theorem OpenLines.selectClosed_pull (lines : OpenLines Γ family d)
    {known : PartialEnvironment Γ d} {value : Lines family d}
    (found : lines.selectClosed known = some value) (map : CubeSub d e) {env : Environment Γ e}
    (agrees : PartialEnvironment.CompletedBy (known.reindex map) env) :
    ((lines.reindex map).instantiate env).ProbeSame (value.reindex map) :=
  lines.selectClosed_pull_selected map agrees.probeAlong found ((lines.reindex map).selectClosed_full env)

theorem OpenPoints.selectClosed_pull (points : OpenPoints Γ family d)
    {known : PartialEnvironment Γ d} {value : Points family d}
    (found : points.selectClosed known = some value) (map : CubeSub d e) {env : Environment Γ e}
    (agrees : PartialEnvironment.CompletedBy (known.reindex map) env) :
    ((points.reindex map).instantiate env).ProbeSame (value.reindex map) :=
  points.selectClosed_pull_selected map agrees.probeAlong found ((points.reindex map).selectClosed_full env)

/-- A checked read needs agreement only on the assigned ordinary
slots. No ordinary source environment is required for the pull. -/
theorem OpenExpr.readUnder_pull_sound (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    {code : family.Code d} (checked : term.readUnder known = some code)
    (map : CubeSub d e) (env : Environment Γ e)
    (agrees : PartialEnvironment.CompletedBy (known.reindex map) env) (probe : CubeSub e f) :
    ((term.reindex map).inferAt env probe).map family.codes.denote =
      some (family.restrict (family.codes.denote code) (map.thenDo probe)) := by
  obtain ⟨expression, found, inferred⟩ := Option.bind_eq_some_iff.mp checked
  have same := Expr.ProbeSame.observe (term.selectClosed_pull found map agrees) probe
  refine same.trans ((expression.inferAt_after_reindex map probe).trans ?_)
  obtain ⟨value, ready, actual⟩ := expression.inferAt_stable CubeSub.identity (map.thenDo probe) inferred
  rw [cube_left_identity] at ready
  rw [ready, Option.map_some, actual]

theorem OpenExpr.closedRead_pull_sound (term : OpenExpr Γ family d) {code : family.Code d}
    (checked : term.closedRead = some code) (map : CubeSub d e) :
    (term.reindex map).Same ((OpenExpr.closed (.ordinary (.given code)) : OpenExpr Γ family d).reindex map) := by
  apply OpenExpr.Same.of_observe
  intro env f probe
  have empty : PartialEnvironment.CompletedBy
      (PartialEnvironment.reindex (PartialEnvironment.empty (Γ := Γ) (d := d)) map) env := by
    intro family name actual impossible
    cases impossible
  have read := term.readUnder_pull_sound PartialEnvironment.empty checked map env empty probe
  refine read.trans ?_
  change some (family.restrict (family.codes.denote code) (map.thenDo probe)) =
    some (family.codes.denote (family.codes.rename (family.codes.rename code map) probe))
  rw [family.codes.rename_denote, family.codes.rename_denote]
  exact congrArg some (family.type.family.total.compose (family.codes.denote code) map probe).symm

mutual

/-- Source readback remains sound after reindexing, with arbitrary
independently supplied ordinary environments at the target cube. -/
theorem SourceReadStep.reindex_sound : ∀ {Γ family d e} {first next : OpenExpr Γ family d},
    SourceReadStep first next → (map : CubeSub d e) → (first.reindex map).Same (next.reindex map)
  | _, _, _, _, _, _, .principal term _ checked, map => term.closedRead_pull_sound checked map
  | _, _, _, _, _, _, .unary rule inside, map => OpenExpr.Same.unary rule (inside.reindex_sound map)
  | _, _, _, _, _, _, .binaryLeft rule right inside, map =>
    OpenExpr.Same.binary rule (inside.reindex_sound map) (OpenExpr.Same.refl (right.reindex map))
  | _, _, _, _, _, _, .binaryRight rule left inside, map =>
    OpenExpr.Same.binary rule (OpenExpr.Same.refl (left.reindex map)) (inside.reindex_sound map)
  | _, _, _, _, _, _, .cap _ sides inside, map =>
    OpenExpr.Same.compose rfl (inside.reindex_sound map) (OpenLines.Same.refl (sides.reindex map))
  | _, _, _, _, _, _, .sides _ cap inside, map =>
    OpenExpr.Same.compose rfl (OpenExpr.Same.refl (cap.reindex map)) (inside.reindex_sound map)
  | _, _, _, _, _, _, .points _ inside, map => OpenExpr.Same.system rfl (inside.reindex_sound map)
  | _, _, _, _, _, _, .cutArgument body inside, map =>
    OpenExpr.Same.cut (inside.reindex_sound map) (OpenExpr.Same.refl (body.reindex map))
  | _, _, _, _, _, _, .cutBody argument inside, map =>
    OpenExpr.Same.cut (OpenExpr.Same.refl (argument.reindex map)) (inside.reindex_sound map)

theorem SourceLineReadStep.reindex_sound : ∀ {Γ family d e} {first next : OpenLines Γ family d},
    SourceLineReadStep first next → (map : CubeSub d e) → (first.reindex map).Same (next.reindex map)
  | _, _, _, _, _, _, .head _ tail inside, map =>
    OpenLines.Same.cons rfl (inside.reindex_sound map.lift) (OpenLines.Same.refl (tail.reindex map))
  | _, _, _, _, _, _, .tail _ body inside, map =>
    OpenLines.Same.cons rfl (OpenExpr.Same.refl (body.reindex map.lift)) (inside.reindex_sound map)

theorem SourcePointReadStep.reindex_sound : ∀ {Γ family d e} {first next : OpenPoints Γ family d},
    SourcePointReadStep first next → (map : CubeSub d e) → (first.reindex map).Same (next.reindex map)
  | _, _, _, _, _, _, .head _ tail inside, map =>
    OpenPoints.Same.cons rfl (inside.reindex_sound map) (OpenPoints.Same.refl (tail.reindex map))
  | _, _, _, _, _, _, .tail _ body inside, map =>
    OpenPoints.Same.cons rfl (OpenExpr.Same.refl (body.reindex map)) (inside.reindex_sound map)

end

theorem SourceReadStep.mixed_sound {first next : OpenExpr Γ family d} (move : SourceReadStep first next)
    (morphism : MixedSubstitution Γ Δ d e) :
    (morphism.act first).Same (morphism.act next) :=
  (move.reindex_sound morphism.cube).subst morphism.ordinary

theorem SourceComputationStep.mixed_readback_sound {first next : OpenExpr Γ family d}
    (move : SourceComputationStep first next) (morphism : MixedSubstitution Γ Δ d e) :
    (morphism.act first).Same (morphism.act next) := by
  rcases move with cut | read
  · obtain ⟨_, actual, same⟩ := cut.mixedResidual morphism
    exact actual.sound.trans same
  · exact read.mixed_sound morphism

theorem SourceComputationSteps.reindex_readback_sound {first next : OpenExpr Γ family d}
    (path : SourceComputationSteps first next) (map : CubeSub d e) :
    (first.reindex map).Same (next.reindex map) := by
  let morphism : MixedSubstitution Γ Γ d e := ⟨map, OrdinarySubstitution.identity Γ e⟩
  induction path with
  | refl term => exact OpenExpr.Same.refl _
  | more move _ ih =>
    have foremost := SourceComputationStep.mixed_readback_sound move morphism
    simp only [MixedSubstitution.act, morphism, OpenExpr.subst_identity] at foremost
    exact foremost.trans ih

/-- Normalize before reindexing or specialize and normalize after
reindexing. Both residuals agree in every typed target environment. -/
theorem OpenExpr.specialize_reindex_any (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    (map : CubeSub d e) :
    (((term.specialize known).normal).reindex map).Same
      (((term.reindex map).specialize (known.reindex map)).normal) := by
  have previous := SourceComputationSteps.reindex_readback_sound (term.specialize known).path map
  exact (OpenExpr.Same.of_observe (fun env {_} probe => (previous.observe env probe).symm)).trans
    (term.specialize_after_install_reindex known map)

/-- When the pulled known slots are realized, the residual also
agrees with the actual instantiation of the original pulled term. -/
theorem OpenExpr.specialize_completed_after_reindex (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    (map : CubeSub d e) (env : Environment Γ e)
    (agrees : PartialEnvironment.CompletedBy (known.reindex map) env) (probe : CubeSub e f) :
    ((((term.specialize known).normal).reindex map).inferAt env probe).map family.codes.denote =
      ((term.reindex map).inferAt env probe).map family.codes.denote :=
  ((term.specialize_reindex_any known map).observe env probe).trans
    ((term.reindex map).specialize_completed (known.reindex map) env agrees probe)


namespace IndependentReadbackExample

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat
private abbrev context := [numerals, numerals]

private def successor : Unary numerals numerals where
  value := ⟨fun point => ⟨(), point.2 + 1⟩, fun _ _ => rfl⟩
  code value := value + 1
  sound _ := rfl

private def add : Binary numerals numerals numerals where
  valid _ _ := True
  check _ _ := true
  check_iff _ _ := by simp
  evaluate left right _ := ⟨(), left.2 + right.2⟩
  code left right _ := left + right
  sound _ _ _ := rfl
  valid_restrict ready _ := ready
  natural _ _ := rfl

private def knownPart : OpenExpr context numerals 0 :=
  .cut (.var (.there .here))
    (.compose () (.unary successor (.var .here))
      (.cons .top (.unary successor (.var .here)) .nil))

private def source : OpenExpr context numerals 0 := .binary add knownPart (.var .here)

private def known : PartialEnvironment context 0 := by
  intro family name
  cases name with
  | here => exact none
  | there previous =>
    cases previous with
    | here => exact some (.ordinary (.given 7))
    | there impossible => cases impossible

private def empty : Environment [] 1 := by
  intro family impossible
  cases impossible

private def replacement : Expr numerals 1 := .ordinary (.compose () (.given 7) .nil)

private def partialEntry : Expr numerals 1 :=
  .system () (.cons (.literal 0 true) (.ordinary (.given 5)) .nil)

private def independent : Environment context 1 :=
  Environment.extend (Environment.extend empty replacement) partialEntry

private def across : CubeSub 0 1 := CubeSub.weaken
private def exposed : CubeSub 1 0 := fun _ => .top
private def hidden : CubeSub 1 0 := fun _ => .bottom

private theorem completion : PartialEnvironment.CompletedBy (known.reindex across) independent := by
  intro family name entry found e probe
  cases name with
  | here => cases found
  | there previous =>
    cases previous with
    | here =>
      have selected : some ((Expr.ordinary (.given 7) : Expr numerals 0).reindex across) =
          some entry := found
      cases Option.some.inj selected
      rfl
    | there impossible => cases impossible

/-- The unassigned slot is defined at one endpoint only. Both
endpoints have the same composite probe into the source zero cube. -/
theorem no_source_environment (sourceEnv : Environment context 0) :
    ¬ sourceEnv.Along independent across := by
  intro aligned
  have first := aligned Variable.here exposed
  have next := aligned Variable.here hidden
  have same : across.thenDo exposed = across.thenDo hidden := funext (fun name => name.elim0)
  rw [same] at first
  have incompatible := first.trans next.symm
  change some (numerals.codes.denote (d := 0) 5) = none at incompatible
  cases incompatible

private def firstResidual := ((source.specialize known).normal).reindex across

private def secondResidual :=
  ((source.reindex across).specialize (known.reindex across)).normal

#guard firstResidual.inferAt independent exposed == some 13
#guard secondResidual.inferAt independent exposed == some 13
#guard (firstResidual.inferAt independent hidden).isNone
#guard (secondResidual.inferAt independent hidden).isNone

theorem actual_restriction (probe : CubeSub 1 e) :
    (firstResidual.inferAt independent probe).map numerals.codes.denote =
      ((source.reindex across).inferAt independent probe).map numerals.codes.denote :=
  source.specialize_completed_after_reindex known across independent completion probe

theorem selected_read_survives (probe : CubeSub 1 e) :
    ((knownPart.reindex across).inferAt independent probe).map numerals.codes.denote =
      some (numerals.codes.denote (d := e) 8) :=
  knownPart.readUnder_pull_sound known (by rfl) across independent completion probe

end IndependentReadbackExample
end OpenPrograms
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems
