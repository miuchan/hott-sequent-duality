import CubicalRecipeJudgement
import CubicalScheduledPresheafPathKanCuts
import CubicalScheduledCircleMotive

namespace NatCubical.Glue.Sections.CheckedPathComposition

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)
open ScheduledPathKanCuts (PathBoxFields)

variable {source target : Language} {coded : CodedMap source target}
  {base context family : Presheaf.{0}} {over : Map family context} {data : PathLine base over}
  {parameter : Map target.family base} {d : Nat}

/-- A denoted path code is a section in the actual ambient line, with its
two endpoint equations retained by the displayed family. -/
abbrev Interpretation (coded : CodedMap source target) (data : PathLine base over)
    (parameter : Map target.family base) :=
  FamilyMap coded.map data.displayed.projection parameter

variable (model : Interpretation coded data parameter)
  {raw : RawBox source target d} (checked : RawBox.Checked coded raw)

abbrev interpretedBox : Box data.displayed.projection d := model.mapBox checked.box

theorem interpretedBox_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    interpretedBox model pulled = (interpretedBox model checked).pull sub :=
  (congrArg model.mapBox (checked.reindex_box sub pulled)).trans (model.mapBox_pull checked.box sub).symm

/-- Interpret the finite read graphs before installing the cap and entire
wall in the actual path box. -/
def fields : PathBoxFields (interpretedBox model checked) where
  cap := checked.cap.compile.map fun cap => ⟨model.value.apply cap.val, congrArg model.value.apply cap.property⟩
  side := checked.sides.compile.map fun wall => ⟨wall.val.map model.value, congrArg (fun wall => wall.map model.value) wall.property⟩

variable (ambient : Kan Cofibrations.original over)

def selectedPath : data.displayed.total.At d :=
  (data.kan ambient).compose (interpretedBox model checked) checked.allowed

abbrev Applied (upper : base.At d) (position : Dimension d) :=
  {value : family.At d // over.apply value = context.restrict (data.line upper) (FibreAxes.specialize position)}

def result (position : Dimension d) : Applied (data := data) (interpretedBox model checked).upper position :=
  let member := (selectedPath model checked ambient).2
  ⟨member.evaluate position, member.evaluate_at position⟩

/-- Schedule the actual path composition and then apply its selected path
to the written scoped dimension. The result carries its ambient index. -/
def compile (position : Dimension d) : ReadyCuts.Rooted (Applied (data := data) (interpretedBox model checked).upper position) :=
  ScheduledPathKanCuts.cutGraph (fields model checked) ambient checked.allowed
    (.atom fun path => ⟨path.evaluate position, path.evaluate_at position⟩)

theorem compile_canonical (position : Dimension d) :
    (compile model checked ambient position).canonical = result model checked ambient position := by
  unfold compile
  erw [ScheduledPathKanCuts.cutGraph_canonical, ReadyCuts.Rooted.canonical_atom]
  rfl

theorem compile_terminal (position : Dimension d)
    {state : ReadyCuts.State (compile model checked ambient position).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (compile model checked ambient position).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compile model checked ambient position
    (state.values graph.root).map (cast graph.resultType) = some (result model checked ambient position) :=
  ((compile model checked ambient position).terminal_value reaches terminal).trans
    (congrArg some (compile_canonical model checked ambient position))

theorem selectedPath_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    data.displayed.total.restrict (selectedPath model checked ambient) sub =
      selectedPath model pulled ambient :=
  ((data.kan ambient).natural (interpretedBox model checked) checked.allowed sub).trans
    ((data.kan ambient).compose_equal (interpretedBox_reindex model checked sub pulled).symm _ _)

private def evaluateTotal (position : Dimension d) (value : data.displayed.total.At d) : family.At d :=
  value.2.evaluate position

theorem result_reindex (position : Dimension d) (sub : CubeSub d e)
    (pulled : RawBox.Checked coded (raw.reindex sub)) :
    family.restrict (result model checked ambient position).val sub =
      (result model pulled ambient (position.subst sub)).val := by
  exact ((selectedPath model checked ambient).2.evaluate_natural position sub).trans
    (congrArg (evaluateTotal (data := data) (position.subst sub)) (selectedPath_reindex model checked ambient sub pulled))

theorem result_endpoint (side : Bool) :
    (result model checked ambient (if side then .top else .bottom)).val =
      (data.endpoint side).apply (interpretedBox model checked).upper :=
  (selectedPath model checked ambient).2.evaluate_endpoint side

theorem compile_reindex (position : Dimension d) (sub : CubeSub d e)
    (pulled : RawBox.Checked coded (raw.reindex sub)) :
    family.restrict (compile model checked ambient position).canonical.val sub =
      (compile model pulled ambient (position.subst sub)).canonical.val := by
  rw [compile_canonical model checked ambient position, compile_canonical model pulled ambient]
  exact result_reindex model checked ambient position sub pulled

theorem appliedIndex_reindex (position : Dimension d) (sub : CubeSub d e)
    (pulled : RawBox.Checked coded (raw.reindex sub)) :
    context.restrict (context.restrict (data.line (interpretedBox model checked).upper)
      (FibreAxes.specialize position)) sub =
        context.restrict (data.line (interpretedBox model pulled).upper)
          (FibreAxes.specialize (position.subst sub)) := by
  have basePull : base.restrict (interpretedBox model checked).upper sub =
      (interpretedBox model pulled).upper :=
    (Box.end_restrict (interpretedBox model checked).parameter sub true).trans
      (congrArg Box.upper (interpretedBox_reindex model checked sub pulled).symm)
  have linePull := (data.natural (interpretedBox model checked).upper sub).trans
    (congrArg data.line basePull)
  rw [context.compose, PathLine.Member.specialize_restrict, ← context.compose, linePull]

/-- The literal rechecking equation holds for the indexed scheduled
result, including the actual ambient fibre after pullback. -/
theorem compile_indexed_reindex (position : Dimension d) (sub : CubeSub d e)
    (pulled : RawBox.Checked coded (raw.reindex sub)) :
    (⟨family.restrict (compile model checked ambient position).canonical.val sub,
      (over.natural _ sub).symm.trans
        ((congrArg (fun index => context.restrict index sub)
          (compile model checked ambient position).canonical.property).trans
          (appliedIndex_reindex model checked position sub pulled))⟩ :
      Applied (data := data) (interpretedBox model pulled).upper (position.subst sub)) =
      (compile model pulled ambient (position.subst sub)).canonical := by
  apply Subtype.ext
  exact compile_reindex model checked ambient position sub pulled

/-- An application whose sign expression becomes an endpoint over a
restriction computes there to the indicated dependent endpoint. -/
theorem result_onEndpoint (position : Dimension d) (side : Bool) (sub : CubeSub d e)
    (pulled : RawBox.Checked coded (raw.reindex sub))
    (active : (Extent.newest e side).holds (FibreAxes.specialize (position.subst sub))) :
    family.restrict (result model checked ambient position).val sub =
      (data.endpoint side).apply (base.restrict (interpretedBox model checked).upper sub) := by
  have same : CubeEquivalent (FibreAxes.specialize (position.subst sub)) (CubeSub.close side) := by
    intro name valuation
    refine Fin.cases ?_ (fun _ => rfl) name
    have coordinate := Extent.newest_evaluates side _ active valuation
    cases side <;> exact coordinate
  have ambientValue := family.congruent (selectedPath model pulled ambient).2.value same
  have atEndpoint := (selectedPath model pulled ambient).2.endpoint side
  have basePull := congrArg Sigma.fst (selectedPath_reindex model checked ambient sub pulled)
  exact (result_reindex model checked ambient position sub pulled).trans
    (ambientValue.trans (atEndpoint.trans (congrArg (data.endpoint side).apply basePull.symm)))

def writtenUpper (row : Row source d) (sub : CubeSub d e) : data.displayed.total.At e :=
  data.displayed.total.restrict
    (data.displayed.total.restrict (model.value.apply (source.denote row.line)) sub.lift)
    (CubeSub.close true)

theorem selectedPath_onRow (row : Row source d) (listed : row ∈ raw.rows) (sub : CubeSub d e)
    (active : (Extent.formula row.guard).holds sub) :
    data.displayed.total.restrict (selectedPath model checked ambient) sub = writtenUpper model row sub := by
  have present : (interpretedBox model checked).extent.holds sub :=
    (checked.extent_exact sub).mpr ⟨row, listed, active⟩
  have upper := (data.kan ambient).onSide (interpretedBox model checked) checked.allowed sub present
  change _ = data.displayed.total.restrict (model.value.apply (checked.box.side.value sub present))
    (CubeSub.close true) at upper
  rw [checked.row_exact sub present row listed active] at upper
  exact upper.trans (congrArg (fun value => data.displayed.total.restrict value (CubeSub.close true))
    (model.value.natural (source.denote row.line) sub.lift).symm)

/-- The upper written side remains an entire path, so application at a
nonendpoint dimension as well as at either endpoint preserves it. -/
theorem result_onRow (position : Dimension d) (row : Row source d) (listed : row ∈ raw.rows)
    (sub : CubeSub d e) (active : (Extent.formula row.guard).holds sub) :
    family.restrict (result model checked ambient position).val sub =
      (writtenUpper model row sub).2.evaluate (position.subst sub) :=
  ((selectedPath model checked ambient).2.evaluate_natural position sub).trans
    (congrArg (evaluateTotal (data := data) (position.subst sub))
      (selectedPath_onRow model checked ambient row listed sub active))

def checkAndCompile (raw : RawBox source target d) (position : Dimension d) :
    Option ((accepted : RawBox.Checked coded raw) ×
      ReadyCuts.Rooted (Applied (data := data) (interpretedBox model accepted).upper position)) :=
  (raw.checkBox coded).map fun accepted => ⟨accepted, compile model accepted ambient position⟩

theorem checkAndCompile_accepted (raw : RawBox source target d) (position : Dimension d) :
    (checkAndCompile model ambient raw position).isSome = true ↔ RawBox.Valid coded raw := by
  rw [checkAndCompile, Option.isSome_map, RawBox.checkBox_accepted, RawBox.check_iff]

namespace Example

open AnnotatedJudgementCheck (terminalLanguage)
open NormalCodeComparison (Recipe View)
open RecipeJudgement (language overTerminal)
open ScheduledCircleMotive.Cofree.Example (atomAt motiveProjection motiveKan)

private abbrev Probe (d : Nat) := (representable d).At 1
private abbrev Grade (flag : Bool) := Fin (if flag then 2 else 1)

private abbrev flagLine (d : Nat) : Probe (d+1) → Bool := (atomAt (0 : Fin (d+1))).base

private def pathData : PathLine terminalLanguage.family motiveProjection where
  line {d} _ := flagLine d
  natural parameter sub := by
    funext probe
    induction probe using Quot.ind with
    | mk query => rfl
  endpoint _ :=
    ⟨fun _ _ => ⟨false, 0⟩, fun _ _ => rfl⟩
  endpoint_at side _ := by
    funext probe
    induction probe using Quot.ind with
    | mk query => cases side <;> rfl

private theorem observe_congruent (member : RecipeJudgement.presheaf.At d)
    {first next : CubeSub d 1} (same : CubeEquivalent first next) :
    RecipeJudgement.observe member first = RecipeJudgement.observe member next :=
  Quotient.inductionOn member fun recipe => RecipeJudgement.read_congruent recipe same

private def mark (view : View 1) : Bool :=
  match view with
  | .atom 1 => true
  | _ => false

private def label (flag : Bool) (marked : Bool) : Sigma Grade :=
  match flag with
  | false => ⟨false, 0⟩
  | true => ⟨true, if marked then 1 else 0⟩

private theorem label_grade (flag marked : Bool) : (label flag marked).1 = flag := by
  cases flag <;> rfl

private def memberLine (member : RecipeJudgement.presheaf.At d) : Probe (d+1) → Sigma Grade :=
  fun probe => label (flagLine d probe)
    (Quot.lift (fun query => mark (RecipeJudgement.observe member (exteriorMap query)))
      (fun _ _ same => congrArg mark (observe_congruent member (fun name => same name.succ))) probe)

private def readPath (member : RecipeJudgement.presheaf.At d) : pathData.displayed.total.At d :=
  ⟨(), ⟨memberLine member, by
    funext probe
    exact label_grade _ _, fun side => by
      funext probe
      induction probe using Quot.ind with
      | mk query => cases side <;> rfl⟩⟩

private def interpretation : Interpretation overTerminal pathData (Map.identityMap _) where
  value := {
    apply := readPath
    natural := by
      intro d e member sub
      apply Sigma.ext (by rfl)
      apply PathLine.Member.heq_value (by rfl)
      funext probe
      induction probe using Quot.ind with
      | mk query =>
        change memberLine member (Quot.mk _ (sub.lift.thenDo query)) =
          memberLine (RecipeJudgement.presheaf.restrict member sub) (Quot.mk _ query)
        change label (flagLine d (Quot.mk _ (sub.lift.thenDo query)))
            (mark (RecipeJudgement.observe member (exteriorMap (sub.lift.thenDo query)))) =
          label (flagLine e (Quot.mk _ query))
            (mark (RecipeJudgement.observe (RecipeJudgement.presheaf.restrict member sub) (exteriorMap query)))
        rw [exteriorMap_lift, RecipeJudgement.observe_restrict]
        rfl }
  over _ := rfl

private def low : Recipe d := .fixed (.atom 0)
private def high : Recipe d := .fixed (.atom 1)
private def sideLine : Recipe 3 := .choose (.face (.literal 0 true)) high low
private def firstRow : Row language 2 := ⟨.literal 0 false, sideLine⟩
private def secondRow : Row language 2 := ⟨.literal 1 false, sideLine⟩
private def wrongRow : Row language 2 := ⟨.literal 1 false, low⟩

private def good : RawBox language terminalLanguage 2 := ⟨(), low, [firstRow, secondRow]⟩
private def bad : RawBox language terminalLanguage 2 := ⟨(), low, [firstRow, wrongRow]⟩
private def activeProbe : CubeSub 2 1 := Fin.cases .bottom (fun _ => .literal 0 true)
private def reverseFirst : CubeSub 2 2 := Fin.cases (.literal 0 false) (fun _ => .literal 1 true)
private def position : Dimension 2 := .literal 1 true

-- Only the finite chart and row proofs drive acceptance.
#guard (good.checkBox overTerminal).isSome
#guard !(bad.checkBox overTerminal).isSome
#guard ((good.reindex reverseFirst).checkBox overTerminal).isSome

private def certified : RawBox.Checked overTerminal good := good.certify overTerminal (by decide +kernel)

private def generic : Probe 1 := Quot.mk _ (CubeSub.identity : CubeSub 1 1)

theorem properExterior : (interpretedBox interpretation certified).extent.holds activeProbe ∧
    ¬ (interpretedBox interpretation certified).extent.holds CubeSub.identity := by
  constructor
  · exact (certified.extent_exact activeProbe).mpr ⟨firstRow, by simp [good], by rfl⟩
  · intro active
    obtain ⟨row, listed, exposed⟩ := (certified.extent_exact CubeSub.identity).mp active
    simp only [good, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl <;> cases exposed

/-- The proper written side retains a nonzero label in the two-element
interior fibre at the generic path argument. -/
theorem selectedInterior :
    (result interpretation certified motiveKan position).val (Quot.mk _ activeProbe) = ⟨true, 1⟩ := by
  have onRow := result_onRow interpretation certified motiveKan position firstRow
    (by simp [good]) activeProbe (by rfl)
  have sampled := congrFun onRow generic
  change (result interpretation certified motiveKan position).val (Quot.mk _ (activeProbe.thenDo CubeSub.identity)) = _ at sampled
  rw [cube_right_identity] at sampled
  exact sampled

theorem selectedEndpoint (side : Bool) :
    (result interpretation certified motiveKan (if side then .top else .bottom)).val
      (Quot.mk _ activeProbe) = ⟨false, 0⟩ :=
  congrFun (result_endpoint interpretation certified motiveKan side) _

private def endpointProbe : CubeSub 2 1 := Fin.cases (.literal 0 true) (fun _ => .bottom)

theorem signedEndpoint :
    (result interpretation certified motiveKan position).val (Quot.mk _ endpointProbe) = ⟨false, 0⟩ := by
  let pulled := (good.reindex endpointProbe).certify overTerminal
    (RawBox.check_reindex (by decide +kernel) endpointProbe)
  have endpoint := result_onEndpoint interpretation certified motiveKan position false endpointProbe pulled (by rfl)
  have sampled := congrFun endpoint generic
  change (result interpretation certified motiveKan position).val (Quot.mk _ (endpointProbe.thenDo CubeSub.identity)) = _ at sampled
  rw [cube_right_identity] at sampled
  exact sampled

theorem terminalInterior
    {state : ReadyCuts.State (compile interpretation certified motiveKan position).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (compile interpretation certified motiveKan position).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compile interpretation certified motiveKan position
    ((state.values graph.root).map (cast graph.resultType)).map (fun value => value.val (Quot.mk _ activeProbe)) =
      some ⟨true, 1⟩ := by
  change _ = _
  rw [compile_terminal interpretation certified motiveKan position reaches terminal]
  simp [selectedInterior]

end Example
end NatCubical.Glue.Sections.CheckedPathComposition
