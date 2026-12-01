import CubicalFaithfulCodeQuotient

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open BoundSides (Dimension)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)

private def rowValues (source : Language) (rows : List (Row source d)) :
    List (Dimension d × source.family.At (d + 1)) :=
  rows.map (fun row => (row.guard, source.denote row.line))

private def RowsSetoid (source : Language) (d : Nat) : Setoid (List (Row source d)) where
  r first next := rowValues source first = rowValues source next
  iseqv := ⟨fun _ => rfl, fun same => same.symm, fun a b => a.trans b⟩

private abbrev RowsClass (source : Language) (d : Nat) := Quotient (RowsSetoid source d)

/-- Assemble a quotient class of whole written rows, keeping every
guard and its position. No representative is chosen by an axiom. -/
private def packRows {source : Language} : List (Row (language source) d) → RowsClass source d
  | [] => Quotient.mk _ []
  | row :: tail =>
    Quotient.liftOn₂ row.line (packRows tail)
      (fun line rest => Quotient.mk _ (⟨row.guard, line⟩ :: rest))
      (fun first rest next after sameLine sameRest => Quotient.sound (by
        change source.denote first = source.denote next at sameLine
        change rowValues source rest = rowValues source after at sameRest
        change (row.guard, source.denote first) :: rowValues source rest =
          (row.guard, source.denote next) :: rowValues source after
        rw [sameLine, sameRest]))

private theorem packRows_quote {source : Language} (rows : List (Row source d)) :
    packRows (rows.map quoteRow) = Quotient.mk (RowsSetoid source d) rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    rw [List.map_cons, packRows, ih]
    rfl

private def values {source target : Language} (raw : RawBox source target d) :
    target.family.At (d+1) × source.family.At d × List (Dimension d × source.family.At (d+1)) :=
  (target.denote raw.parameter, source.denote raw.cap, rowValues source raw.rows)

private def BoxSetoid (source target : Language) (d : Nat) : Setoid (RawBox source target d) where
  r first next := values first = values next
  iseqv := ⟨fun _ => rfl, fun same => same.symm, fun a b => a.trans b⟩

private abbrev BoxClass (source target : Language) (d : Nat) := Quotient (BoxSetoid source target d)

private def assembleBox {source target : Language}
    (parameter : Code target (d+1)) (cap : Code source d) (rows : RowsClass source d) :
    BoxClass source target d :=
  Quotient.liftOn₂ parameter cap
    (fun parameter cap => Quotient.liftOn rows
      (fun rows => Quotient.mk _ ⟨parameter, cap, rows⟩) (fun first next same => Quotient.sound (by
        change rowValues source first = rowValues source next at same
        exact congrArg (fun fields => (target.denote parameter, source.denote cap, fields)) same)))
    (fun p cap p' cap' sameBase sameCap => Quotient.inductionOn rows fun rows => by
      apply Quotient.sound
      change target.denote p = target.denote p' at sameBase
      change source.denote cap = source.denote cap' at sameCap
      change (target.denote p, source.denote cap, rowValues source rows) =
        (target.denote p', source.denote cap', rowValues source rows)
      rw [sameBase, sameCap])

private def packBox {source target : Language} (raw : RawBox (language source) (language target) d) :
    BoxClass source target d :=
  assembleBox raw.parameter raw.cap (packRows raw.rows)

private theorem packBox_quote {source target : Language} (raw : RawBox source target d) :
    packBox (quoteBox raw) = Quotient.mk (BoxSetoid source target d) raw := by
  change assembleBox (quote target raw.parameter) (quote source raw.cap) (packRows (raw.rows.map quoteRow)) =
    Quotient.mk (BoxSetoid source target d) raw
  rw [packRows_quote]
  cases raw
  rfl

private theorem quoteRows_surjective {source : Language} (rows : List (Row (language source) d)) :
    ∃ original : List (Row source d), original.map quoteRow = rows := by
  induction rows with
  | nil => exact ⟨[], rfl⟩
  | cons row rest ih =>
    obtain ⟨old, read⟩ := ih
    cases row with
    | mk guard line =>
      exact Quotient.inductionOn line (fun entry => ⟨⟨guard, entry⟩ :: old, by
        rw [List.map_cons, read]
        rfl⟩)

theorem quoteBox_surjective {source target : Language} (raw : RawBox (language source) (language target) d) :
    ∃ original : RawBox source target d, quoteBox original = raw := by
  cases raw with
  | mk parameter cap rows =>
    obtain ⟨old, found⟩ := quoteRows_surjective rows
    exact Quotient.inductionOn₂ parameter cap (fun p c => ⟨⟨p, c, old⟩, by simp only [quoteBox, found]; rfl⟩)

private theorem quoteRows_eq {source : Language} (first next : List (Row source d))
    (same : rowValues source first = rowValues source next) : first.map quoteRow = next.map quoteRow := by
  induction first generalizing next with
  | nil =>
    cases next with
    | nil => rfl
    | cons => simp [rowValues] at same
  | cons head tail ih =>
    cases next with
    | nil => simp [rowValues] at same
    | cons other rest =>
      simp only [rowValues, List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
      have line : quote source head.line = quote source other.line := Quotient.sound same.1.2
      have row : quoteRow head = quoteRow other := by
        unfold quoteRow
        rw [same.1.1, line]
      simp only [List.map_cons, row, ih rest same.2]

private theorem quoteBox_eq {source target : Language} {first next : RawBox source target d}
    (same : values first = values next) : quoteBox first = quoteBox next := by
  have base : quote target first.parameter = quote target next.parameter :=
    Quotient.sound (congrArg Prod.fst same)
  have cap : quote source first.cap = quote source next.cap :=
    Quotient.sound (congrArg (fun data : target.family.At (d+1) × source.family.At d ×
      List (Dimension d × source.family.At (d+1)) => data.2.1) same)
  have sides := quoteRows_eq first.rows next.rows (congrArg (fun data : target.family.At (d+1) ×
    source.family.At d × List (Dimension d × source.family.At (d+1)) => data.2.2) same)
  simp only [quoteBox, base, cap, sides]

section Kernel

variable {target : Language} {type : Small target.family} {original : Codes target type}

private def checkedOutput (kernel : Kernel original) (raw : RawBox original.language target d) :
    Option (Code original.language d) :=
  if accepted : raw.check original.projection = true then
    some (quote original.language (kernel.result raw ((raw.check_iff original.projection).mp accepted)))
  else none

private theorem certified_eq {source target : Language} {map : CodedMap source target} {a b : RawBox source target d}
    (equal : a = b) (aReady : a.check map = true) (bReady : b.check map = true) :
    (a.certify map aReady).box = (b.certify map bReady).box := by
  subst b
  rfl

private theorem identical_boxes {source target : Language} {map : CodedMap source target} {a b : RawBox source target d}
    (same : quoteBox a = quoteBox b) (aReady : a.check map = true) (bReady : b.check map = true) :
    (a.certify map aReady).box = (b.certify map bReady).box := by
  have firstReady : (quoteBox a).check (reifyMap map) = true := (check_quote map a).trans aReady
  have nextReady : (quoteBox b).check (reifyMap map) = true := (check_quote map b).trans bReady
  exact (checked_box_quote (a.certify map aReady) ((quoteBox a).certify (reifyMap map) firstReady)).trans
    ((certified_eq same firstReady nextReady).trans
      (checked_box_quote (b.certify map bReady) ((quoteBox b).certify (reifyMap map) nextReady)).symm)

private theorem checkedOutput_respects (kernel : Kernel original) {first next : RawBox original.language target d}
    (same : values first = values next) : checkedOutput kernel first = checkedOutput kernel next := by
  have sameBox := quoteBox_eq same
  have accepts : first.check original.projection = next.check original.projection :=
    (check_quote original.projection first).symm.trans
      ((congrArg (fun raw => raw.check (reifyMap original.projection)) sameBox).trans
        (check_quote original.projection next))
  by_cases ready : first.check original.projection = true
  · have nextReady := accepts.symm.trans ready
    rw [checkedOutput, checkedOutput, dite_eq_left ready, dite_eq_left nextReady]
    apply congrArg some
    apply Quotient.sound
    change original.denote (kernel.result first ((first.check_iff original.projection).mp ready)) =
      original.denote (kernel.result next ((next.check_iff original.projection).mp nextReady))
    rw [kernel.result_exact, kernel.result_exact]
    exact type.kan.compose_equal (identical_boxes sameBox ready nextReady) _ _
  · have failed : next.check original.projection ≠ true := fun success => ready (accepts.trans success)
    rw [checkedOutput, checkedOutput, dite_eq_right ready, dite_eq_right failed]

/-- Run the old finite checker and kernel on the quotient box. The
eliminator lifts an operation proved independent of its representatives. -/
def computeBox (kernel : Kernel original) (raw : RawBox (language original.language) (language target) d) :
    Option (Code original.language d) :=
  Quotient.lift (checkedOutput kernel) (fun _ _ same => checkedOutput_respects kernel same) (packBox raw)

theorem computeBox_quote (kernel : Kernel original) (raw : RawBox original.language target d)
    (valid : RawBox.Valid original.projection raw) :
    computeBox kernel (quoteBox raw) = some (quote original.language (kernel.result raw valid)) := by
  unfold computeBox
  rw [packBox_quote]
  change checkedOutput kernel raw = _
  rw [checkedOutput, dite_eq_left ((raw.check_iff original.projection).mpr valid)]

private theorem computeBox_present (kernel : Kernel original)
    (raw : RawBox (language original.language) (language target) d)
    (valid : RawBox.Valid (codes original).projection raw) : (computeBox kernel raw).isSome = true := by
  obtain ⟨suspect, rfl⟩ := quoteBox_surjective raw
  have oldValid := (valid_quote_iff original.projection suspect).mp valid
  rw [computeBox_quote kernel suspect oldValid]
  rfl

private def computeAccepted (kernel : Kernel original)
    (raw : RawBox (language original.language) (language target) d)
    (valid : RawBox.Valid (codes original).projection raw) : Code original.language d :=
  (computeBox kernel raw).get (computeBox_present kernel raw valid)

def kernel (old : Kernel original) : Kernel (codes original) where
  result := computeAccepted old
  result_exact raw valid := by
    obtain ⟨before, rfl⟩ := quoteBox_surjective (source := original.language) (target := target) raw
    have accepted := (valid_quote_iff original.projection before).mp valid
    have found := computeBox_quote old before accepted
    have result : computeAccepted old (quoteBox before) valid = quote original.language (old.result before accepted) :=
      Option.some.inj ((Option.some_get (computeBox_present old (quoteBox before) valid)).trans found)
    rw [result]
    exact (old.result_exact before accepted).trans
      (type.kan.compose_equal (checked_box_quote
        (before.certify original.projection ((before.check_iff original.projection).mpr accepted))
        ((quoteBox before).certify (codes original).projection (((quoteBox before).check_iff _).mpr valid))) _ _)

theorem kernel_quote (old : Kernel original) (raw : RawBox original.language target d)
    (valid : RawBox.Valid original.projection raw) :
    (kernel old).result (quoteBox raw) ((valid_quote_iff original.projection raw).mpr valid) =
      quote original.language (old.result raw valid) :=
  Option.some.inj ((Option.some_get (computeBox_present old _ ((valid_quote_iff original.projection raw).mpr valid))).trans
    (computeBox_quote old raw valid))

end Kernel
end NatCubical.Glue.Sections.FaithfulCodeQuotient
