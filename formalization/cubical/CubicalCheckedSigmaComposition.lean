import CubicalRecipeJudgement
import CubicalPresheafSigmaKan
import CubicalScheduledCircleMotive

namespace NatCubical.Glue.Sections.CheckedSigmaComposition

open BoundSides (CubeSub)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)
open JudgementCompiler (ValueAt WallAt)

variable {source target : Language} {coded : CodedMap source target}
  {context firstFamily secondFamily : Presheaf.{0}}
  {first : Map firstFamily context} {second : Map secondFamily firstFamily}

/-- Each finite pair code is interpreted as an actual nested section,
so its second component has the first projection of that very section. -/
abbrev Interpretation (coded : CodedMap source target) (first : Map firstFamily context)
    (second : Map secondFamily firstFamily) (parameter : Map target.family context) :=
  FamilyMap coded.map (second.thenMap first) parameter

variable {parameter : Map target.family context} (model : Interpretation coded first second parameter)
  {raw : RawBox source target d} (checked : RawBox.Checked coded raw)

def interpretedBox : Box (second.thenMap first) d := model.mapBox checked.box

theorem interpretedBox_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    interpretedBox model pulled = (interpretedBox model checked).pull sub :=
  (congrArg model.mapBox (checked.reindex_box sub pulled)).trans (model.mapBox_pull checked.box sub).symm

private def install {box : Box coded.map d} (cap : ValueAt box.cap) (wall : WallAt box.side) :
    Box coded.map d where
  parameter := box.parameter
  extent := box.extent
  cap := cap.val
  side := wall.val
  capAt := (congrArg coded.map.apply cap.property).trans box.capAt
  sideAt sub active := by rw [wall.property]; exact box.sideAt sub active
  lower sub active := by rw [wall.property, cap.property]; exact box.lower sub active

private theorem install_exact {box : Box coded.map d} (cap : ValueAt box.cap) (wall : WallAt box.side) :
    install cap wall = box := by
  obtain ⟨_, rfl⟩ := cap
  obtain ⟨_, rfl⟩ := wall
  rfl

def pairGraph : ReadyCuts.Rooted {box : Box (second.thenMap first) d // box = interpretedBox model checked} :=
  checked.cap.compile.map₂ checked.sides.compile fun cap wall =>
    ⟨model.mapBox (install cap wall), congrArg model.mapBox (install_exact cap wall)⟩

variable (firstKan : Kan Cofibrations.original first) (secondKan : Kan Cofibrations.original second)

def firstLine : firstFamily.At (d+1) :=
  firstKan.cchmFilling.fill (DependentSum.firstBox (interpretedBox model checked)) checked.allowed

def selectedFirst : firstFamily.At d :=
  firstFamily.restrict (firstLine model checked firstKan) (CubeSub.close true)

theorem selectedFirst_eq :
    selectedFirst model checked firstKan =
      firstKan.compose (DependentSum.firstBox (interpretedBox model checked)) checked.allowed :=
  firstKan.cchmFilling.upper _ _

def secondBox : Box second d :=
  DependentSum.secondBox firstKan (interpretedBox model checked) checked.allowed

/-- The graph passes both the interpreted whole boundary and the
chosen first filler to the node assembling the dependent second box. -/
structure Filled where
  boundary : {box : Box (second.thenMap first) d // box = interpretedBox model checked}
  line : ValueAt (family := firstFamily)
    (firstKan.cchmFilling.fill (DependentSum.firstBox boundary.val) (boundary.property.symm ▸ checked.allowed))

def firstGraph : ReadyCuts.Rooted (Filled model checked firstKan) :=
  (pairGraph model checked).map fun boundary =>
    ⟨boundary, ⟨firstKan.cchmFilling.fill (DependentSum.firstBox boundary.val)
      (boundary.property.symm ▸ checked.allowed), rfl⟩⟩

private def dependentBox (filled : Filled model checked firstKan) : Box second d where
  parameter := filled.line.val
  extent := filled.boundary.val.extent
  cap := filled.boundary.val.cap
  side := filled.boundary.val.side
  capAt := (firstKan.cchmFilling.lower _ _).symm.trans
    (congrArg (fun value => firstFamily.restrict value (CubeSub.close false)) filled.line.property).symm
  sideAt sub active := (firstKan.cchmFilling.onSide _ _ sub active).symm.trans
    (congrArg (fun value => firstFamily.restrict value sub.lift) filled.line.property).symm
  lower := filled.boundary.val.lower

private theorem dependentBox_exact (filled : Filled model checked firstKan) :
    dependentBox model checked firstKan filled = secondBox model checked firstKan := by
  obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ := filled
  rfl

def secondGraph : ReadyCuts.Rooted {box : Box second d // box = secondBox model checked firstKan} :=
  (firstGraph model checked firstKan).map fun filled =>
    ⟨dependentBox model checked firstKan filled, dependentBox_exact model checked firstKan filled⟩

def result : secondFamily.At d :=
  (DependentSum.composedKan firstKan secondKan).compose (interpretedBox model checked) checked.allowed

theorem result_at : second.apply (result model checked firstKan secondKan) =
    selectedFirst model checked firstKan :=
  secondKan.atUpper (secondBox model checked firstKan) checked.allowed

/-- Every selected value lives over the actual upper endpoint of the
scheduled first filler. Its proof is retained by the output type. -/
def compile : ReadyCuts.Rooted
    {value : secondFamily.At d // second.apply value = selectedFirst model checked firstKan} :=
  (secondGraph model checked firstKan).map fun box =>
    ⟨secondKan.compose box.val (box.property.symm ▸ checked.allowed),
      (secondKan.atUpper box.val _).trans (congrArg Box.upper box.property)⟩

theorem compile_canonical : (compile model checked firstKan secondKan).canonical =
    ⟨result model checked firstKan secondKan, result_at model checked firstKan secondKan⟩ := by
  unfold compile
  rw [ReadyCuts.Rooted.canonical_map]
  exact Subtype.ext (secondKan.compose_equal (secondGraph model checked firstKan).canonical.property _ _)

theorem compile_terminal
    {state : ReadyCuts.State (compile model checked firstKan secondKan).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (compile model checked firstKan secondKan).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compile model checked firstKan secondKan
    (state.values graph.root).map (cast graph.resultType) =
      some ⟨result model checked firstKan secondKan, result_at model checked firstKan secondKan⟩ :=
  ((compile model checked firstKan secondKan).terminal_value reaches terminal).trans
    (congrArg some (compile_canonical model checked firstKan secondKan))

private theorem secondBox_equal {left right : Box (second.thenMap first) e} (same : left = right)
    (l : Cofibrations.original.allows left.extent) (r : Cofibrations.original.allows right.extent) :
    DependentSum.secondBox firstKan left l = DependentSum.secondBox firstKan right r := by
  subst right
  rfl

theorem secondBox_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    (secondBox model checked firstKan).pull sub = secondBox model pulled firstKan :=
  (DependentSum.secondBox_pull firstKan (interpretedBox model checked) checked.allowed sub).trans
    (secondBox_equal firstKan (interpretedBox_reindex model checked sub pulled).symm _ _)

theorem firstLine_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    firstFamily.restrict (firstLine model checked firstKan) sub.lift = firstLine model pulled firstKan :=
  congrArg Box.parameter (secondBox_reindex model checked firstKan sub pulled)

theorem selectedFirst_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    firstFamily.restrict (selectedFirst model checked firstKan) sub = selectedFirst model pulled firstKan :=
  (Box.end_restrict (firstLine model checked firstKan) sub true).trans
    (congrArg (fun value => firstFamily.restrict value (CubeSub.close true))
      (firstLine_reindex model checked firstKan sub pulled))

theorem result_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    secondFamily.restrict (result model checked firstKan secondKan) sub =
      result model pulled firstKan secondKan :=
  (secondKan.natural (secondBox model checked firstKan) checked.allowed sub).trans
    (secondKan.compose_equal (secondBox_reindex model checked firstKan sub pulled) _ _)

/-- Rechecking preserves the dependent pair, including the equality
witness that indexes its second member at the reindexed first value. -/
theorem compile_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    (⟨secondFamily.restrict (compile model checked firstKan secondKan).canonical.val sub,
      (second.natural _ sub).symm.trans
        ((congrArg (fun value => firstFamily.restrict value sub)
          (compile model checked firstKan secondKan).canonical.property).trans
            (selectedFirst_reindex model checked firstKan sub pulled))⟩ :
      {value : secondFamily.At e // second.apply value = selectedFirst model pulled firstKan}) =
        (compile model pulled firstKan secondKan).canonical := by
  apply Subtype.ext
  rw [compile_canonical model checked firstKan secondKan, compile_canonical model pulled firstKan secondKan]
  exact result_reindex model checked firstKan secondKan sub pulled

def writtenUpper (row : Row source d) (sub : CubeSub d e) : secondFamily.At e :=
  secondFamily.restrict
    (secondFamily.restrict (model.value.apply (source.denote row.line)) sub.lift)
    (CubeSub.close true)

theorem result_onRow (row : Row source d) (listed : row ∈ raw.rows) (sub : CubeSub d e)
    (active : (Extent.formula row.guard).holds sub) :
    secondFamily.restrict (result model checked firstKan secondKan) sub = writtenUpper model row sub := by
  have present : (interpretedBox model checked).extent.holds sub :=
    (checked.extent_exact sub).mpr ⟨row, listed, active⟩
  have upper := (DependentSum.composedKan firstKan secondKan).onSide
    (interpretedBox model checked) checked.allowed sub present
  change _ = secondFamily.restrict (model.value.apply (checked.box.side.value sub present))
    (CubeSub.close true) at upper
  rw [checked.row_exact sub present row listed active] at upper
  exact upper.trans (congrArg (fun value => secondFamily.restrict value (CubeSub.close true))
    (model.value.natural (source.denote row.line) sub.lift).symm)

def checkAndCompile (raw : RawBox source target d) :
    Option ((accepted : RawBox.Checked coded raw) × ReadyCuts.Rooted
      {value : secondFamily.At d // second.apply value = selectedFirst model accepted firstKan}) :=
  (raw.checkBox coded).map fun accepted => ⟨accepted, compile model accepted firstKan secondKan⟩

theorem checkAndCompile_accepted (raw : RawBox source target d) :
    (checkAndCompile model firstKan secondKan raw).isSome = true ↔ RawBox.Valid coded raw := by
  rw [checkAndCompile, Option.isSome_map, RawBox.checkBox_accepted, RawBox.check_iff]

section Displayed

variable (head : Displayed.{0,0} context) (tail : Displayed.{0,0} head.total)
  (codes : FamilyMap coded.map (head.sigma tail).projection parameter)

/-- Convert an interpretation into a displayed Σ type to its nested
projection representation without changing any field. -/
def nest : Interpretation coded head.projection tail.projection parameter where
  value := codes.value.thenMap (head.sigmaNested tail).value
  over value := ((head.sigmaNested tail).over (codes.value.apply value)).trans (codes.over value)

theorem interpretedBox_nested :
    (head.sigmaNested tail).mapBox (codes.mapBox checked.box) =
      interpretedBox (nest head tail codes) checked := by
  apply Box.ext_components rfl rfl rfl
  intros
  rfl

/-- The scheduled nested value is the actual chosen composition of the
displayed Σ type, via the canonical nested-pair isomorphism. -/
theorem result_is_displayedSigma (headKan : Kan Cofibrations.original head.projection)
    (tailKan : Kan Cofibrations.original tail.projection) :
    result (nest head tail codes) checked headKan tailKan =
      (head.sigmaNested tail).value.apply
        ((head.sigmaKan tail headKan tailKan).compose (codes.mapBox checked.box) checked.allowed) := by
  have nested := head.sigmaKan_nested tail headKan tailKan (codes.mapBox checked.box) checked.allowed
  exact (nested.trans (tailKan.compose_equal
    (secondBox_equal headKan (interpretedBox_nested checked head tail codes) _ _) _ _)).symm

end Displayed

namespace Example

open BoundSides (Dimension)
open AnnotatedJudgementCheck (terminalLanguage)
open NormalCodeComparison (Recipe View)
open RecipeJudgement (language overTerminal)
open ScheduledCircleMotive.Cofree.Example (circleProjection motiveProjection circleKan motiveKan)

private theorem observe_congruent (member : RecipeJudgement.presheaf.At d)
    {first next : CubeSub d 1} (same : CubeEquivalent first next) :
    RecipeJudgement.observe member first = RecipeJudgement.observe member next :=
  Quotient.inductionOn member fun recipe => RecipeJudgement.read_congruent recipe same

private def decode : View 1 → Sigma (fun flag : Bool => Fin (if flag then 2 else 1))
  | .atom 1 => ⟨true, 1⟩
  | _ => ⟨false, 0⟩

private def interpretation : Interpretation overTerminal circleProjection motiveProjection
    ⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩ where
  value := {
    apply := fun value => Quot.lift (fun probe => decode (RecipeJudgement.observe value probe))
      (fun first next same => by rw [observe_congruent value same])
    natural := by
      intro d e value sub
      funext probe
      induction probe using Quot.ind with
      | mk query =>
        change decode (RecipeJudgement.observe value (sub.thenDo query)) =
          decode (RecipeJudgement.observe (RecipeJudgement.presheaf.restrict value sub) query)
        rw [RecipeJudgement.observe_restrict] }
  over _ := rfl

private def base : Recipe d := .fixed (.atom 0)
private def upper : Recipe d := .fixed (.atom 1)
private def timeLine : Recipe 3 := .choose (.face (.literal 0 true)) upper base
private def firstRow : Row language 2 := ⟨.literal 0 false, timeLine⟩
private def secondRow : Row language 2 := ⟨.literal 1 false, timeLine⟩
private def wrongRow : Row language 2 := ⟨.literal 1 false, base⟩

private def accepted : RawBox language terminalLanguage 2 := ⟨(), base, [firstRow, secondRow]⟩
private def rejected : RawBox language terminalLanguage 2 := ⟨(), base, [firstRow, wrongRow]⟩

private def activeProbe : CubeSub 2 1 := Fin.cases .bottom (fun _ => .literal 0 true)
private def reverse : CubeSub 2 2 := Fin.cases (.literal 0 false) (fun _ => .literal 1 true)

#guard (accepted.checkBox overTerminal).isSome
#guard !(rejected.checkBox overTerminal).isSome
#guard ((accepted.reindex reverse).checkBox overTerminal).isSome

private def certified : RawBox.Checked overTerminal accepted :=
  accepted.certify overTerminal (by decide +kernel)

theorem properExterior : (interpretedBox interpretation certified).extent.holds activeProbe ∧
    ¬ (interpretedBox interpretation certified).extent.holds CubeSub.identity := by
  constructor
  · exact (certified.extent_exact activeProbe).mpr ⟨firstRow, by simp [accepted], by rfl⟩
  · intro active
    obtain ⟨row, listed, exposed⟩ := (certified.extent_exact CubeSub.identity).mp active
    simp only [accepted, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl <;> cases exposed

/-- At the active probe, the certified pair takes its second field from
the moving upper first coordinate, so it can retain the index 1. -/
theorem selectedResult :
    (result interpretation certified circleKan motiveKan) (Quot.mk _ activeProbe) = ⟨true, 1⟩ := by
  have onRow := result_onRow interpretation certified circleKan motiveKan firstRow
    (by simp [accepted]) activeProbe (by rfl)
  have sampled := congrFun onRow (Quot.mk _ (CubeSub.identity : CubeSub 1 1))
  change (result interpretation certified circleKan motiveKan)
    (Quot.mk _ (activeProbe.thenDo CubeSub.identity)) = _ at sampled
  rw [cube_right_identity] at sampled
  exact sampled

theorem movingFirstLine :
    ((firstLine interpretation certified circleKan) (Quot.mk _ ((CubeSub.close false).thenDo activeProbe)) = false) ∧
    ((firstLine interpretation certified circleKan) (Quot.mk _ ((CubeSub.close true).thenDo activeProbe)) = true) := by
  constructor
  · have lower := circleKan.cchmFilling.lower (DependentSum.firstBox (interpretedBox interpretation certified))
      certified.allowed
    exact congrFun lower (Quot.mk _ activeProbe)
  · have upper := result_at interpretation certified circleKan motiveKan
    have sampled := congrFun upper (Quot.mk _ activeProbe)
    exact sampled.symm.trans (congrArg Sigma.fst selectedResult)

theorem terminalSelectedResult
    {state : ReadyCuts.State (compile interpretation certified circleKan motiveKan).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (compile interpretation certified circleKan motiveKan).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compile interpretation certified circleKan motiveKan
    ((state.values graph.root).map (cast graph.resultType)).map (fun value => value.val (Quot.mk _ activeProbe)) =
      some ⟨true, 1⟩ := by
  change _ = _
  rw [compile_terminal interpretation certified circleKan motiveKan reaches terminal]
  simp [selectedResult]

end Example

end NatCubical.Glue.Sections.CheckedSigmaComposition
