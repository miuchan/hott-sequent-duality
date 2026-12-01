import CubicalRecipeJudgement
import CubicalScheduledGlueRussell
import CubicalScheduledCircleMotive

namespace NatCubical.Glue.Sections.CheckedRussellComposition

open BoundSides (CubeSub)
open AnnotatedJudgementCheck (Language CodedMap Row RawBox terminalLanguage)
open Russell (universeProjection universeKan)

universe u

variable {source : Language} {over : CodedMap source terminalLanguage}

/-- A code interpretation is an actual natural map into the Russell universe.
It carries every signed restriction and may identify more codes than the
finite input language does. The boundary checker compares input codes. -/
abbrev Interpretation (source : Language) := Map source.family russellUniverse.{u}

def interpretedBox (interpret : Interpretation.{u} source) {raw : RawBox source terminalLanguage d}
    (checked : RawBox.Checked over raw) : Box universeProjection.{u} d :=
  checked.box.map interpret (fun _ => Unit.ext _ _)

theorem interpretedBox_reindex (interpret : Interpretation.{u} source)
    {raw : RawBox source terminalLanguage d} (checked : RawBox.Checked over raw) (sub : CubeSub d e)
    (pulled : RawBox.Checked over (raw.reindex sub)) :
    interpretedBox interpret pulled = (interpretedBox interpret checked).pull sub :=
  (congrArg (fun box : Box over.map e => box.map (targetOver := universeProjection.{u}) interpret
    (fun _ => Unit.ext _ _)) (checked.reindex_box sub pulled)).trans
    (checked.box.map_pull (targetOver := universeProjection.{u}) interpret (fun _ => Unit.ext _ _) sub).symm

/-- The extent decision uses precisely the written rows. It does not
extract a classical representative from the proof of cofibrancy. -/
def writtenExtentTest {raw : RawBox source terminalLanguage d}
    (checked : RawBox.Checked over raw) (sub : CubeSub d e) :
    Decidable (checked.box.extent.holds sub) :=
  decidable_of_iff (raw.rows.any (fun row => (GeneratedGuard.face row.guard).check sub) = true) (by
    change _ ↔ checked.box.extent.holds sub
    rw [List.any_eq_true, checked.extent_exact sub]
    constructor
    · rintro ⟨row, listed, active⟩
      exact ⟨row, listed, (GeneratedGuard.check_iff (.face row.guard) sub).mp active⟩
    · rintro ⟨row, listed, active⟩
      exact ⟨row, listed, (GeneratedGuard.check_iff (.face row.guard) sub).mpr active⟩)

/-- Interpret the selected cap and whole wall after their verified
schedules. Widening the graph keeps the original cap and wall nodes. -/
def interpretedFields (interpret : Interpretation.{u} source)
    {raw : RawBox source terminalLanguage d} (checked : RawBox.Checked over raw) :
    ScheduledKanBox.Fields (interpretedBox interpret checked) :=
  ⟨(ReadyCuts.Rooted.lift.{u+1,0} checked.cap.compile).map fun lower =>
    ⟨interpret.apply lower.down.val, congrArg interpret.apply lower.down.property⟩,
   (ReadyCuts.Rooted.lift.{u+1,0} checked.sides.compile).map fun whole =>
    ⟨whole.down.val.map interpret, congrArg (fun wall => wall.map interpret) whole.down.property⟩⟩

/-- Feed the interpreted fields through the existing chart and
reversed-line fibre schedules, then decode the exact Russell output. -/
def compile (interpret : Interpretation.{u} source) {raw : RawBox source terminalLanguage d}
    (checked : RawBox.Checked over raw) :
    ReadyCuts.Rooted (ScheduledRussell.DecodedOutput (interpretedBox interpret checked) checked.allowed) :=
  ScheduledRussell.decodedGraph (interpretedBox interpret checked) checked.allowed
    (writtenExtentTest checked) (interpretedFields interpret checked)

def checkAndCompile (interpret : Interpretation.{u} source)
    (over : CodedMap source terminalLanguage) (raw : RawBox source terminalLanguage d) :
    Option ((checked : RawBox.Checked over raw) ×
      ReadyCuts.Rooted (ScheduledRussell.DecodedOutput (interpretedBox interpret checked) checked.allowed)) :=
  (raw.checkBox over).map fun checked => ⟨checked, compile interpret checked⟩

theorem checkAndCompile_accepted (interpret : Interpretation.{u} source)
    (over : CodedMap source terminalLanguage) (raw : RawBox source terminalLanguage d) :
    (checkAndCompile interpret over raw).isSome = true ↔ RawBox.Valid over raw := by
  rw [checkAndCompile, Option.isSome_map, RawBox.checkBox_accepted, RawBox.check_iff]

theorem compile_canonical (interpret : Interpretation.{u} source) {raw : RawBox source terminalLanguage d}
    (checked : RawBox.Checked over raw) :
    (compile interpret checked).canonical =
      ScheduledRussell.chosenDecoded (interpretedBox interpret checked) checked.allowed :=
  ScheduledRussell.decodedGraph_canonical _ _ _ _

theorem compile_terminal (interpret : Interpretation.{u} source) {raw : RawBox source terminalLanguage d}
    (checked : RawBox.Checked over raw) {state : ReadyCuts.State (compile interpret checked).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (compile interpret checked).program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values (compile interpret checked).root).map (cast (compile interpret checked).resultType) =
      some (ScheduledRussell.chosenDecoded (interpretedBox interpret checked) checked.allowed) :=
  ((compile interpret checked).terminal_value reaches terminal).trans
    (congrArg some (compile_canonical interpret checked))

theorem compile_code_reindex (interpret : Interpretation.{u} source)
    {raw : RawBox source terminalLanguage d} (checked : RawBox.Checked over raw) (sub : CubeSub d e)
    (pulled : RawBox.Checked over (raw.reindex sub)) :
    russellUniverse.restrict (compile interpret checked).canonical.code sub =
      (compile interpret pulled).canonical.code := by
  rw [(compile interpret checked).canonical.selected, (compile interpret pulled).canonical.selected]
  exact (universeKan.natural (interpretedBox interpret checked) checked.allowed sub).trans
    (universeKan.compose_equal (interpretedBox_reindex interpret checked sub pulled).symm _ _)

/-- Rechecking and interpreting a signed pull preserves the entire
decoded fibrant family, including the chosen Kan operation. -/
theorem compile_decoded_reindex (interpret : Interpretation.{u} source)
    {raw : RawBox source terminalLanguage d} (checked : RawBox.Checked over raw) (sub : CubeSub d e)
    (pulled : RawBox.Checked over (raw.reindex sub)) :
    (compile interpret checked).canonical.decoded.reindex (cubeMap sub) =
      (compile interpret pulled).canonical.decoded := by
  rw [(compile interpret checked).canonical.decodedCode, (compile interpret pulled).canonical.decodedCode]
  exact compile_code_reindex interpret checked sub pulled

/-- Every written row identifies the restriction of the chosen output
with the actual upper code of that row, even when other rows also apply. -/
theorem compile_onRow (interpret : Interpretation.{u} source) {raw : RawBox source terminalLanguage d}
    (checked : RawBox.Checked over raw) (row : Row source d) (listed : row ∈ raw.rows)
    (sub : CubeSub d e) (active : (Extent.formula row.guard).holds sub) :
    (compile interpret checked).canonical.decoded.reindex (cubeMap sub) =
      russellUniverse.restrict (russellUniverse.restrict (interpret.apply (source.denote row.line)) sub.lift)
        (CubeSub.close true) := by
  have present : (interpretedBox interpret checked).extent.holds sub :=
    (checked.extent_exact sub).mpr ⟨row, listed, active⟩
  rw [(compile interpret checked).canonical.decodedCode, (compile interpret checked).canonical.selected]
  have upper := (Russell.compositionInput (interpretedBox interpret checked) checked.allowed).strictComposeCode_onSide
    sub present
  change russellUniverse.restrict (universeKan.compose (interpretedBox interpret checked) checked.allowed) sub =
    russellUniverse.restrict (interpret.apply (checked.box.side.value sub present)) (CubeSub.close true) at upper
  rw [checked.row_exact sub present row listed active] at upper
  rw [interpret.natural (source.denote row.line) sub.lift]
  exact upper

/-- The actual rows interpreted in the Russell universe. All rows are
tested at generalized cubes of their closed exterior faces, while the
composition dimension remains generic in the overlap tests. -/
def interpretedLine (interpret : Interpretation.{u} source) (row : Row source d) (sub : CubeSub d e) :
    russellUniverse.{u}.At (e+1) :=
  russellUniverse.restrict (interpret.apply (source.denote row.line)) sub.lift

structure InterpretedBoundary (interpret : Interpretation.{u} source) (raw : RawBox source terminalLanguage d) : Prop where
  lower : ∀ row ∈ raw.rows, ∀ {e} (sub : CubeSub d e), (Extent.formula row.guard).holds sub →
    russellUniverse.restrict (interpretedLine interpret row sub) (CubeSub.close false) =
      russellUniverse.restrict (interpret.apply (source.denote raw.cap)) sub
  overlap : raw.rows.Pairwise (fun first next => ∀ {e} (sub : CubeSub d e),
    (Extent.formula first.guard).holds sub → (Extent.formula next.guard).holds sub →
      interpretedLine interpret first sub = interpretedLine interpret next sub)

theorem interpretedBoundary_sound (interpret : Interpretation.{u} source) (over : CodedMap source terminalLanguage)
    (raw : RawBox source terminalLanguage d) (checked : raw.check over = true) :
    InterpretedBoundary interpret raw := by
  have semantic := (raw.check_iff over).mp checked
  constructor
  · intro row listed e sub active
    simpa only [interpretedLine, interpret.natural] using
      congrArg interpret.apply (semantic.lower row listed sub active)
  · refine semantic.agrees.imp ?_
    intro first next equal e sub left right
    have rawEq : source.family.restrict (source.denote first.line) sub.lift =
        source.family.restrict (source.denote next.line) sub.lift := equal sub left right
    simpa only [interpretedLine, interpret.natural] using congrArg interpret.apply rawEq

/-- If the interpretation reflects equality, the written check also
characterizes matching of the interpreted semantic boundaries. -/
theorem check_iff_interpretedBoundary (interpret : Interpretation.{u} source) (over : CodedMap source terminalLanguage)
    (raw : RawBox source terminalLanguage d)
    (reflects : ∀ {e} {left right : source.family.At e}, interpret.apply left = interpret.apply right → left = right) :
    raw.check over = true ↔ InterpretedBoundary interpret raw := by
  refine ⟨interpretedBoundary_sound interpret over raw, fun semantic => (raw.check_iff over).mpr ?_⟩
  constructor
  · exact Unit.ext _ _
  · intro row listed e sub active
    apply reflects
    simpa only [interpretedLine, interpret.natural] using semantic.lower row listed sub active
  · intro row listed e sub active
    exact Unit.ext _ _
  · refine semantic.overlap.imp ?_
    intro first next equal e sub left right
    change source.family.restrict (source.denote first.line) sub.lift =
      source.family.restrict (source.denote next.line) sub.lift
    apply reflects
    simpa only [interpretedLine, interpret.natural] using equal sub left right

namespace Example

open BoundSides (Dimension)
open NormalCodeComparison (Recipe View)
open RecipeJudgement (language overTerminal)
open ScheduledCircleMotive.Cofree.Example (circleProjection motiveProjection motiveKan)

private theorem fibreMember_congr {total context : Presheaf.{0}} (over : Map total context)
    {d : Nat} {first next : context.At d} {x : {val : total.At d // over.apply val = first}}
    {y : {val : total.At d // over.apply val = next}} (parameter : first = next)
    (value : x.val = y.val) : HEq x y := by
  subst parameter
  exact heq_of_eq (Subtype.ext value)

private def asDisplayed {total context : Presheaf.{0}} (over : Map total context) : Displayed.{0,0} context where
  fibre {d} parameter := {value : total.At d // over.apply value = parameter}
  restrict value sub := ⟨total.restrict value.val sub,
    (over.natural value.val sub).symm.trans (congrArg (fun site => context.restrict site sub) value.property)⟩
  identity value := fibreMember_congr over (context.identity _) (total.identity value.val)
  compose value first next := fibreMember_congr over (context.compose _ first next) (total.compose value.val first next)
  congruent := by
    intro d e parameter value first next same
    exact fibreMember_congr over (context.congruent parameter same) (total.congruent value.val same)

private def asFibrant {total context : Presheaf.{0}} {over : Map total context}
    (kan : Kan Cofibrations.original over) : Fibrant.{0,0} context where
  family := asDisplayed over
  kan := kan.transfer ⟨fun value => value.2.val, fun _ _ => rfl⟩
    ⟨fun value => ⟨over.apply value, ⟨value, rfl⟩⟩,
      fun value sub => Sigma.ext (over.natural value sub)
        (fibreMember_congr over (over.natural value sub) rfl)⟩
    (fun value => value.2.property) (fun _ => rfl)
    (fun value => Sigma.ext value.2.property (fibreMember_congr over value.2.property rfl))

private def flag : View 1 → Bool
  | .atom 1 => true
  | _ => false

private theorem observe_congruent (member : RecipeJudgement.presheaf.At d)
    {first next : CubeSub d 1} (same : CubeEquivalent first next) :
    RecipeJudgement.observe member first = RecipeJudgement.observe member next :=
  Quotient.inductionOn member fun recipe => RecipeJudgement.read_congruent recipe same

private abbrev targetOf {total context : Presheaf.{0}} (_over : Map total context) := context

private def recipeFlags : Map language.family (targetOf motiveProjection) :=
  { apply := fun value => Quot.lift (fun probe => flag (RecipeJudgement.observe value probe))
      (fun first next same => by rw [observe_congruent value same])
    natural := by
      intro d e value sub
      funext probe
      induction probe using Quot.ind with
      | mk query =>
        change flag (RecipeJudgement.observe value (sub.thenDo query)) =
          flag (RecipeJudgement.observe (RecipeJudgement.presheaf.restrict value sub) query)
        rw [RecipeJudgement.observe_restrict] }

private noncomputable def actualMotive := asFibrant motiveKan

private noncomputable def interpret : Interpretation.{0} language :=
  recipeFlags.thenMap actualMotive.classify

private def baseCode : Recipe d := .fixed (.atom 0)
private def secondCode : Recipe d := .fixed (.atom 1)
private def i : Dimension 2 := .literal 0 true
private def j : Dimension 2 := .literal 1 true
private def time : Dimension 3 := .literal 0 true
private def oldI : Dimension 3 := .literal 1 true

private def first : Row language 2 :=
  ⟨i.neg, .choose (.face time) secondCode baseCode⟩

private def next : Row language 2 :=
  ⟨j.neg, .choose (.face (.meet time oldI.neg)) secondCode baseCode⟩

private def incompatible : Row language 2 :=
  ⟨j.neg, .choose (.face (.meet time oldI)) secondCode baseCode⟩

private def accepted : RawBox language terminalLanguage 2 := ⟨(), baseCode, [first, next]⟩
private def rejected : RawBox language terminalLanguage 2 := ⟨(), baseCode, [first, incompatible]⟩
private def reverseI : CubeSub 2 2 :=
  Fin.cases (.literal 0 false) (fun _ => .literal 1 true)

private def hit : CubeSub 2 0 := Fin.cases .bottom (fun _ => .top)

#guard (accepted.checkBox overTerminal).isSome
#guard !(rejected.checkBox overTerminal).isSome
#guard ((accepted.reindex reverseI).checkBox overTerminal).isSome

private def certified : RawBox.Checked overTerminal accepted :=
  accepted.certify overTerminal (by decide +kernel)

#guard @decide (certified.box.extent.holds hit) (writtenExtentTest certified hit)
#guard !(@decide (certified.box.extent.holds CubeSub.identity) (writtenExtentTest certified CubeSub.identity))

private noncomputable def result := (compile interpret certified).canonical

/-- The lower code of the prescribed line has a singleton fibre.
Together with the upper calculation this checks genuine variation. -/
theorem lowerFibre_subsingleton :
    Subsingleton ((russellUniverse.restrict (russellUniverse.restrict
      (interpret.apply (language.denote first.line)) hit.lift) (CubeSub.close false)).family.fibre (genericCube 0)) := by
  change Subsingleton {member // motiveProjection.apply member = _}
  constructor
  intro left right
  apply Subtype.ext
  funext probe
  induction probe using Quot.ind with
  | mk query =>
    let probe : (representable 0).At 1 := Quot.mk _ query
    have l := congrFun left.property probe
    have r := congrFun right.property probe
    change (left.val probe).1 = false at l
    change (right.val probe).1 = false at r
    generalize leftPoint : left.val probe = leftValue at l ⊢
    generalize rightPoint : right.val probe = rightValue at r ⊢
    rcases leftValue with ⟨leftFlag, leftValue⟩
    rcases rightValue with ⟨rightFlag, rightValue⟩
    cases l
    cases r
    exact congrArg (fun mark : Fin 1 => (⟨false, mark⟩ : Sigma fun flag => Fin (if flag then 2 else 1)))
      (Fin.ext (by
        have l : leftValue.val < 1 := leftValue.isLt
        have r : rightValue.val < 1 := rightValue.isLt
        omega))

/-- On the proper face the actual composed and decoded type has the
moving method's upper fibre. Its two elements come from the chosen
cofree family, not from a cardinality assigned to a syntax tag. -/
theorem activeFibre_has_distinct_members :
    ∃ first next : (result.decoded.reindex (cubeMap hit)).family.fibre (genericCube 0),
      first ≠ next := by
  have side := compile_onRow interpret certified first (by simp [accepted]) hit rfl
  change result.decoded.reindex (cubeMap hit) = _ at side
  rw [side]
  change ∃ first next : {member // motiveProjection.apply member = _}, first ≠ next
  refine ⟨⟨fun _ => ⟨true, 0⟩, ?_⟩, ⟨fun _ => ⟨true, 1⟩, ?_⟩, ?_⟩
  · funext probe
    induction probe using Quot.ind with
    | mk q => rfl
  · funext probe
    induction probe using Quot.ind with
    | mk q => rfl
  · intro same
    have points := congrFun (congrArg Subtype.val same) (Quot.mk _ (Fin.elim0 : CubeSub 0 1))
    change (⟨true, 0⟩ : Sigma (fun flag => Fin (if flag then 2 else 1))) = ⟨true, 1⟩ at points
    cases points

end Example

end NatCubical.Glue.Sections.CheckedRussellComposition
