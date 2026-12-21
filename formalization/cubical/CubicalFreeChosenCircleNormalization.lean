import CubicalFreeChosenCircleNormalCode

namespace NatCubical.Glue.Sections.FreeChosenCircleNormalization

open BoundSides (CubeSub Dimension Profile profileDimension)
open NatCubical.DependentVectors (CircleAtom)
open NatCubical.DependentVectors.RecursiveCircle (Expr SystemTyped)
open FreeCircleInterpretation (forget node Compatible)
open FreeChosenCircle (Syntax Rows Valid ValidRows Checked Cube quote)
open FreeChosenCircleNormalCode (Code SideCodes chartLines)
open GeneratedGuard (clampClause)
open ScheduledCircleSystems (WholeRow systemExtent systemExtent_iff systemExtent_allowed gluedWall_onRow)

private def Rows.guard : Rows d → Dimension d
  | .nil => .bottom
  | .cons face _ tail => .join (profileDimension face) (Rows.guard tail)

private def Rows.pick (probe : CubeSub d e) : Rows d → Option (Syntax (d+1))
  | .nil => none
  | .cons face line tail => if (.face (profileDimension face) : GeneratedGuard d).check probe then
      some line else Rows.pick probe tail

mutual
private def Syntax.rank : Syntax d → Nat
  | .seed term _ => term.height
  | .pull _ body => Syntax.rank body + 1
  | .hcomp cap rows => max (Syntax.rank cap) (Rows.rank rows) + 1

private def Rows.rank : Rows d → Nat
  | .nil => 0
  | .cons _ line tail => max (Syntax.rank line) (Rows.rank tail)
end

private theorem seedRank (rows : NatCubical.DependentVectors.RecursiveCircle.Rows d)
    (typed : ∀ row ∈ rows.entries, SystemTyped row.2) :
    Rows.rank (FreeChosenCircle.seedRows rows typed) = rows.height := by
  cases rows with
  | empty => rfl
  | cons face line tail =>
    simp only [FreeChosenCircle.seedRows, Rows.rank, Syntax.rank,
      NatCubical.DependentVectors.RecursiveCircle.Rows.height, seedRank tail]
termination_by sizeOf rows
decreasing_by all_goals simp_wf; subst_vars; simp_wf; omega

private theorem pickRank (probe : CubeSub d e) (rows : Rows d) {line : Syntax (d+1)}
    (found : Rows.pick probe rows = some line) : Syntax.rank line ≤ Rows.rank rows := by
  cases rows with
  | nil => contradiction
  | cons face term rest =>
    unfold Rows.pick at found
    split at found
    · cases Option.some.inj found
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (pickRank probe rest found) (Nat.le_max_right _ _)
termination_by sizeOf rows
decreasing_by all_goals simp_wf; subst_vars; simp_wf; omega

private theorem pick_spec (probe : CubeSub d e) (rows : Rows d) :
    (Rows.pick probe rows).isSome = true ↔ (Extent.formula (Rows.guard rows)).holds probe := by
  cases rows with
  | nil => exact Iff.rfl
  | cons face line rest =>
    change (if (.face (profileDimension face) : GeneratedGuard d).check probe then
        some line else Rows.pick probe rest).isSome = true ↔ _
    rw [Rows.guard, ← Extent.formula_union]
    change _ ↔ (Extent.formula (profileDimension face)).holds probe ∨
      (Extent.formula (Rows.guard rest)).holds probe
    split
    · next whole =>
      exact ⟨fun _ => .inl ((GeneratedGuard.check_iff _ _).mp whole), fun _ => rfl⟩
    · next off =>
      exact (pick_spec probe rest).trans ⟨Or.inr, fun together =>
        together.resolve_left (fun now => off ((GeneratedGuard.check_iff _ _).mpr now))⟩
termination_by sizeOf rows
decreasing_by all_goals simp_wf; subst_vars; simp_wf; omega

private theorem source_guard (rows : Rows d) (typed : ValidRows rows) :
    Extent.formula (Rows.guard rows) = systemExtent (FreeChosenCircle.quotientRows rows typed) := by
  cases rows with
  | nil => rfl
  | cons face line rest =>
    cases typed with
    | cons lineTyped restTyped =>
      unfold Rows.guard FreeChosenCircle.quotientRows systemExtent
      rw [← Extent.formula_union, source_guard rest restTyped]
      rfl
termination_by sizeOf rows
decreasing_by all_goals simp_wf; subst_vars; simp_wf; omega

private theorem pickRow (probe : CubeSub d e) (rows : Rows d) (sides : ValidRows rows)
    {line : Syntax (d+1)} (found : Rows.pick probe rows = some line) :
    ∃ typed : Valid line, ∃ row ∈ FreeChosenCircle.quotientRows rows sides,
      row.face.holds probe ∧ row.line = quote typed := by
  cases rows with
  | nil => contradiction
  | cons face written rest =>
    cases sides with
    | cons writeTyped restTyped =>
      unfold Rows.pick at found
      split at found
      · next whole =>
        cases Option.some.inj found
        exact ⟨writeTyped, _, List.mem_cons_self, (GeneratedGuard.check_iff _ _).mp whole, rfl⟩
      · obtain ⟨typed, row, listed, active, exactLine⟩ := pickRow probe rest restTyped found
        exact ⟨typed, row, List.mem_cons_of_mem _ listed, active, exactLine⟩
termination_by sizeOf rows
decreasing_by all_goals simp_wf; subst_vars; simp_wf; omega

private def SideCodes.ofList : List (Code (d+1)) → SideCodes d
  | [] => .nil
  | line :: rest => .cons line (SideCodes.ofList rest)

private abbrev Reader := ∀ {d e : Nat}, Syntax d → CubeSub d e → Option (Code e)

private def runBox (read : Reader) (cap : Syntax d) (rows : Rows d) (sub : CubeSub d e) :
    Option (Code e) :=
  match Rows.pick sub rows with
  | some upper => read upper (sub.lift.thenDo (CubeSub.close true))
  | none => do
    let canonical := FaceCharts.canonical ((Rows.guard rows).subst sub)
    let lower ← read cap sub
    let sides ← canonical.attach.mapM fun chart => do
      let probe := sub.thenDo (clampClause chart.val)
      let chosen ← Rows.pick probe rows
      read chosen probe.lift
    return .box canonical lower (SideCodes.ofList sides)

/-- Compute at a generalized cube. At a full face follow the actual
upper side; otherwise retain canonical whole wall lines and the cap. -/
private def normalAtAux : Nat → Reader
  | 0, _, _, _, _ => none
  | _fuel+1, _, _, .seed (.atom written) _, sub => some (.atom (written.reindex sub))
  | fuel+1, _, _, .seed (.hcomp cap rows) typed, sub =>
    runBox (normalAtAux fuel) (.seed cap (FreeChosenCircle.seedCap_typed typed))
      (FreeChosenCircle.seedRows rows (FreeChosenCircle.seedRows_typed typed)) sub
  | fuel+1, _, _, .pull earlier body, sub => normalAtAux fuel body (earlier.thenDo sub)
  | fuel+1, _, _, .hcomp cap rows, sub => runBox (normalAtAux fuel) cap rows sub

private def ReaderExact (read : Reader) (fuel : Nat) : Prop :=
  ∀ {d e : Nat} (term : Syntax d) (typed : Valid term) (sub : CubeSub d e),
    Syntax.rank term ≤ fuel → ∃ code, read term sub = some code ∧ code.Reads (FreeChosenCircle.substitute (quote typed) sub)

private theorem mapReads {α : Type} (items : List α) (run : α → Option (Code (d+1)))
    (value : α → Cube (d+1))
    (reads : ∀ i ∈ items, ∃ code, run i = some code ∧ code.Reads (value i)) :
    ∃ codes, items.mapM run = some codes ∧ (SideCodes.ofList codes).Reads (items.map value) := by
  induction items with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons a items ih =>
    obtain ⟨head, headRun, headReads⟩ := reads a List.mem_cons_self
    obtain ⟨tail, tailRun, tailReads⟩ := ih (fun item listed => reads item (List.mem_cons_of_mem _ listed))
    refine ⟨head :: tail, ?_, .cons headReads tailReads⟩
    simp only [List.mapM_cons, headRun, tailRun]
    rfl

private theorem selectedLine {cap : Syntax d} {rows : Rows d} (lower : Valid cap)
    (sides : ValidRows rows) (laws) (probe : CubeSub d e) {selected : Syntax (d+1)}
    (picked : Rows.pick probe rows = some selected)
    (active : (systemExtent (FreeChosenCircle.quotientRows rows sides)).holds probe) :
    ∃ checked : Valid selected,
      (node (FreeChosenCircle.quotientRows_compatible lower sides laws)).baseBox.side.value probe active =
        FreeChosenCircle.substitute (quote checked) probe.lift := by
  obtain ⟨checked, row, listed, whole, read⟩ := pickRow probe rows sides picked
  refine ⟨checked, ?_⟩
  let fit := FreeChosenCircle.quotientRows_compatible lower sides laws
  exact (gluedWall_onRow fit.overlap listed probe whole active).trans
    (congrArg (fun line => FreeChosenCircle.substitute line probe.lift) read)

/-- Semantic soundness for a single native box, using only recursive
calls on its written cap and on actual selected written rows. -/
private theorem runBox_exact (read : Reader) (ih : ReaderExact read fuel)
    (cap : Syntax d) (rows : Rows d) (lower : Valid cap) (sides : ValidRows rows) (laws)
    (sub : CubeSub d e) (capRank : Syntax.rank cap ≤ fuel) (rowRank : Rows.rank rows ≤ fuel) :
    ∃ code, runBox read cap rows sub = some code ∧
      code.Reads (FreeChosenCircle.substitute (quote (.hcomp lower sides laws)) sub) := by
  let fit := FreeChosenCircle.quotientRows_compatible lower sides laws
  let source := (node fit).baseBox
  let box := source.pull sub
  let guard := (Rows.guard rows).subst sub
  have named : Extent.formula guard = box.extent :=
    (Extent.formula_pull _ _).symm.trans (congrArg (fun (guard : Extent d) => guard.pull sub) (source_guard rows sides))
  let allowed := systemExtent_allowed (FreeChosenCircle.quotientRows rows sides)
  have equal : FreeChosenCircle.substitute (quote (.hcomp lower sides laws)) sub =
      FreeChosenCircle.compose box ⟨guard, named⟩ := by
    exact (congrArg (fun value => FreeChosenCircle.substitute value sub)
      (FreeChosenCircle.written_hcomp lower sides laws)).trans
      (FreeChosenCircle.kan.natural source allowed sub)
  cases picked : Rows.pick sub rows with
  | none =>
    have off : ¬ box.extent.holds CubeSub.identity := by
      intro active
      change source.extent.holds (sub.thenDo CubeSub.identity) at active
      rw [cube_right_identity] at active
      have seen := (pick_spec sub rows).mpr ((source_guard rows sides).symm ▸ active)
      rw [picked] at seen
      contradiction
    obtain ⟨lowerCode, lowerResult, lowerReads⟩ := ih cap lower sub capRank
    let charts := (FaceCharts.canonical guard).attach
    let runChart (chart : {p // p ∈ FaceCharts.canonical guard}) := do
      let probe := sub.thenDo (clampClause chart.val)
      let line ← Rows.pick probe rows
      read line probe.lift
    let lineAt (chart : {p // p ∈ FaceCharts.canonical guard}) :=
      box.side.value (clampClause chart.val) (FreeChosenCircle.activeOfChart box named chart.property)
    have localReads (chart : {p // p ∈ FaceCharts.canonical guard}) :
        ∃ code, runChart chart = some code ∧ code.Reads (lineAt chart) := by
      let probe := sub.thenDo (clampClause chart.val)
      have active : source.extent.holds probe := FreeChosenCircle.activeOfChart box named chart.property
      have hasPick := (pick_spec probe rows).mpr ((source_guard rows sides).symm ▸ active)
      obtain ⟨selected, fromPick⟩ := Option.isSome_iff_exists.mp hasPick
      obtain ⟨typed, exactLine⟩ := selectedLine lower sides laws probe fromPick active
      obtain ⟨code, selectedResult, selectedReads⟩ := ih selected typed probe.lift
        (Nat.le_trans (pickRank probe rows fromPick) rowRank)
      refine ⟨code, ?_, ?_⟩
      · unfold runChart
        change (do let line ← Rows.pick probe rows; read line probe.lift) = some code
        rw [fromPick]
        exact selectedResult
      · change code.Reads (source.side.value probe active)
        rw [exactLine]
        exact selectedReads
    obtain ⟨codes, codesResult, codesRead⟩ :=
      mapReads charts runChart lineAt (fun chart _ => localReads chart)
    refine ⟨.box (FaceCharts.canonical guard) lowerCode (SideCodes.ofList codes), ?_, ?_⟩
    · unfold runBox
      rw [picked]
      change (do let a ← read cap sub
                 let b ← charts.mapM runChart
                 pure (Code.box (FaceCharts.canonical guard) a (SideCodes.ofList b))) = _
      change read cap sub = some lowerCode at lowerResult
      rw [lowerResult]
      change (do let b ← charts.mapM runChart
                 pure (Code.box (FaceCharts.canonical guard) lowerCode (SideCodes.ofList b))) = _
      rw [codesResult]
      rfl
    · exact equal.symm ▸ (Code.Reads.box box guard named off lowerReads codesRead)
  | some selected =>
    have seen : (Rows.pick sub rows).isSome = true := by rw [picked]; rfl
    have active : source.extent.holds sub := by
      change (systemExtent (FreeChosenCircle.quotientRows rows sides)).holds sub
      rw [← source_guard rows sides]
      exact (pick_spec sub rows).mp seen
    obtain ⟨typed, whole⟩ := selectedLine lower sides laws sub picked active
    obtain ⟨code, run, reads⟩ := ih selected typed (sub.lift.thenDo (CubeSub.close true))
      (Nat.le_trans (pickRank sub rows picked) rowRank)
    have selectedEquality :
        FreeChosenCircle.substitute (quote (.hcomp lower sides laws)) sub =
          FreeChosenCircle.substitute (quote typed) (sub.lift.thenDo (CubeSub.close true)) := by
      have firstStep : FreeChosenCircle.substitute (quote (.hcomp lower sides laws)) sub =
          FreeChosenCircle.substitute (source.side.value sub active) (CubeSub.close true) :=
        (congrArg (fun value => FreeChosenCircle.substitute value sub)
          (FreeChosenCircle.written_hcomp lower sides laws)).trans
          (FreeChosenCircle.kan.onSide source allowed sub active)
      have secondStep := congrArg (fun (value : Cube (e+1)) => FreeChosenCircle.substitute value
        (CubeSub.close true)) whole
      exact firstStep.trans (secondStep.trans (FreeChosenCircle.space.compose (quote typed) sub.lift (CubeSub.close true)))
    refine ⟨code, ?_, selectedEquality.symm ▸ reads⟩
    unfold runBox
    rw [picked]
    exact run

private theorem rank_positive (term : Syntax d) : 0 < Syntax.rank term := by
  cases term with
  | seed expr typed => cases expr <;> simp [Syntax.rank, Expr.height]
  | pull sub body => simp [Syntax.rank]
  | hcomp cap sides => simp [Syntax.rank]

private theorem normalAtAux_exact (fuel : Nat) : ReaderExact (normalAtAux fuel) fuel := by
  induction fuel with
  | zero =>
    intro d e term typed sub enough
    exact False.elim (Nat.not_lt_of_ge enough (rank_positive term))
  | succ fuel ih =>
    intro d e term typed sub enough
    cases typed with
    | seed expr checked =>
      cases expr with
      | atom written =>
        refine ⟨.atom (written.reindex sub), rfl, ?_⟩
        have step := FreeChosenCircle.embed_substitute (.atom written) checked sub
        exact step.symm ▸ Code.Reads.atom (written.reindex sub)
      | hcomp cap rows =>
        obtain ⟨laws, equal⟩ := FreeChosenCircle.embed_hcomp checked
        have bound : max cap.height rows.height + 1 ≤ fuel + 1 := enough
        have rank := Nat.le_of_succ_le_succ bound
        let rowTyped := FreeChosenCircle.seedRows_typed checked
        have rowBound : Rows.rank (FreeChosenCircle.seedRows rows rowTyped) ≤ fuel := by
          rw [seedRank rows rowTyped]
          exact Nat.le_trans (Nat.le_max_right _ _) rank
        obtain ⟨code, read, sound⟩ := runBox_exact _ ih _ _ (.seed cap (FreeChosenCircle.seedCap_typed checked))
          (FreeChosenCircle.seedRows_valid rows rowTyped) laws sub
          (Nat.le_trans (Nat.le_max_left _ _) rank) rowBound
        exact ⟨code, read, (congrArg (fun value => FreeChosenCircle.substitute value sub) equal).symm ▸ sound⟩
    | pull old bodyValid =>
      have rank := Nat.le_of_succ_le_succ enough
      obtain ⟨code, read, exactRead⟩ := ih _ bodyValid (old.thenDo sub) rank
      have comp := FreeChosenCircle.space.compose (quote bodyValid) old sub
      refine ⟨code, read, ?_⟩
      change code.Reads (FreeChosenCircle.space.restrict (FreeChosenCircle.space.restrict (quote bodyValid) old) sub)
      rw [comp]
      exact exactRead
    | hcomp lower sides laws =>
      have rank := Nat.le_of_succ_le_succ enough
      exact runBox_exact _ ih _ _ lower sides laws sub
        (Nat.le_trans (Nat.le_max_left _ _) rank) (Nat.le_trans (Nat.le_max_right _ _) rank)

/-- A total executable normal code from checked syntax in any dimension. -/
def normalAt (term : Syntax d) (typed : Valid term) (sub : CubeSub d e) : Code e :=
  (normalAtAux (Syntax.rank term) term sub).get
    (by obtain ⟨_, some, _⟩ := normalAtAux_exact (Syntax.rank term) term typed sub (Nat.le_refl _)
        change normalAtAux (Syntax.rank term) term sub = _ at some
        rw [some]
        rfl)

theorem normalAt_exact (term : Syntax d) (typed : Valid term) (sub : CubeSub d e) :
    (normalAt term typed sub).Reads (FreeChosenCircle.substitute (quote typed) sub) := by
  obtain ⟨code, found, reads⟩ := normalAtAux_exact (Syntax.rank term) term typed sub (Nat.le_refl _)
  have same : normalAt term typed sub = code := by
    unfold normalAt
    change normalAtAux (Syntax.rank term) term sub = some code at found
    exact Option.get_of_eq_some _ found
  exact same.symm ▸ reads

/-- Compare checked representatives at arbitrary probes of one common dimension. -/
def compareAt (first : Checked d) (next : Checked f) (firstSub : CubeSub d e) (nextSub : CubeSub f e) : Bool :=
  (normalAt first.val first.property firstSub).compare (normalAt next.val next.property nextSub)

theorem compareAt_exact (first : Checked d) (next : Checked f) (firstSub : CubeSub d e) (nextSub : CubeSub f e) :
    compareAt first next firstSub nextSub = true ↔
      FreeChosenCircle.substitute (quote first.property) firstSub =
        FreeChosenCircle.substitute (quote next.property) nextSub :=
  Code.compare_exact (normalAt_exact first.val first.property firstSub) (normalAt_exact next.val next.property nextSub)

private theorem compareRep_exact (first next : Checked d) :
    compareAt first next CubeSub.identity CubeSub.identity = true ↔ quote first.property = quote next.property := by
  refine (compareAt_exact first next CubeSub.identity CubeSub.identity).trans ?_
  change FreeChosenCircle.space.restrict (quote first.property) CubeSub.identity =
    FreeChosenCircle.space.restrict (quote next.property) CubeSub.identity ↔ _
  erw [FreeChosenCircle.space.identity, FreeChosenCircle.space.identity]
  rfl

/-- A representative-independent, executable equality test for every
cube of the whole free chosen-Kan Circle. -/
def compareCube (left right : Cube d) : Bool :=
  Quotient.liftOn₂ left right (fun a b => compareAt a b CubeSub.identity CubeSub.identity)
    (fun a b c e first next => by
      apply Bool.eq_iff_iff.mpr
      rw [compareRep_exact, compareRep_exact]
      have firstEq : quote a.property = quote c.property := Quotient.sound first
      have nextEq : quote b.property = quote e.property := Quotient.sound next
      rw [firstEq, nextEq])

theorem compareCube_exact (left right : Cube d) : compareCube left right = true ↔ left = right :=
  Quotient.inductionOn₂ left right compareRep_exact

/-- Decidable equality at all dimensions of the actual initial Circle. -/
def decideCube (left right : Cube d) : Decidable (left = right) :=
  decidable_of_iff (compareCube left right = true) (compareCube_exact left right)

end NatCubical.Glue.Sections.FreeChosenCircleNormalization
