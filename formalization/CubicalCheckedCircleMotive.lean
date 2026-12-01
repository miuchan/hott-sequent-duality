import CubicalRecipeJudgement
import CubicalScheduledCircleMotive

namespace NatCubical.Glue.Sections.CheckedCircleMotive

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language CodedMap Row RawBox)
open ScheduledCircleMotive
  (Outcome LiftedBoundary motiveBox eliminateBox eliminateBox_at eliminateBox_onSide)
open JudgementCompiler (Value ValueAt WallAt)

variable {source target : Language} {coded : CodedMap source target}
variable {motive circle context : Presheaf.{0}}
variable {over : Map motive circle} {circleOver : Map circle context}

/-- Interpret finitely checked fields in the actual displayed family.
The two interpretations agree after both projections of the motive. -/
structure Interpretation (coded : CodedMap source target)
    (over : Map motive circle) (circleOver : Map circle context) where
  value : Map source.family motive
  parameter : Map target.family context
  projects : ∀ {d} (member : source.family.At d),
    circleOver.apply (over.apply (value.apply member)) = parameter.apply (coded.map.apply member)

def Interpretation.box (model : Interpretation coded over circleOver) (box : Box coded.map d) :
    Box (over.thenMap circleOver) d where
  parameter := model.parameter.apply box.parameter
  extent := box.extent
  cap := model.value.apply box.cap
  side := box.side.map model.value
  capAt := (model.projects box.cap).trans
    ((congrArg model.parameter.apply box.capAt).trans (model.parameter.natural _ _).symm)
  sideAt sub active := (model.projects (box.side.value sub active)).trans
    ((congrArg model.parameter.apply (box.sideAt sub active)).trans (model.parameter.natural _ _).symm)
  lower sub active := (model.value.natural _ _).trans
    ((congrArg model.value.apply (box.lower sub active)).trans (model.value.natural _ _).symm)

theorem Interpretation.box_pull (model : Interpretation coded over circleOver)
    (box : Box coded.map d) (sub : CubeSub d e) :
    (model.box box).pull sub = model.box (box.pull sub) := by
  apply Box.ext_components
  · exact model.parameter.natural box.parameter sub.lift
  · rfl
  · exact model.value.natural box.cap sub
  · intros
    rfl

private abbrev circleBox (box : Box (over.thenMap circleOver) d) : Box circleOver d :=
  box.map over (fun _ => rfl)

private abbrev liftedBoundary (box : Box (over.thenMap circleOver) d) :
    LiftedBoundary (over := over) (circleBox box) where
  cap := box.cap
  capAt := rfl
  side := box.side
  sideAt _ _ := rfl
  lower _ _ := box.lower _ _

/-- Compose the principal circle and then lift along its chosen filler. -/
def compute (box : Box (over.thenMap circleOver) d) (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent) :
    Outcome over d :=
  ⟨circleKan.compose (circleBox box) allowed,
    eliminateBox circleKan motiveKan allowed (liftedBoundary box),
    eliminateBox_at circleKan motiveKan allowed (liftedBoundary box)⟩

theorem compute_natural (box : Box (over.thenMap circleOver) d) (sub : CubeSub d e)
    (circleKan : Kan Cofibrations.original circleOver) (motiveKan : Kan Cofibrations.original over)
    (allowed : Cofibrations.original.allows box.extent) :
    motive.restrict (compute box circleKan motiveKan allowed).value sub =
      (compute (box.pull sub) circleKan motiveKan (Cofibrations.original.pull allowed sub)).value := by
  change motive.restrict (motiveKan.compose (motiveBox circleKan allowed (liftedBoundary box)) allowed) sub = _
  refine (motiveKan.natural (motiveBox circleKan allowed (liftedBoundary box)) allowed sub).trans ?_
  change motiveKan.compose _ _ = motiveKan.compose
    (motiveBox circleKan (Cofibrations.original.pull allowed sub) (liftedBoundary (box.pull sub))) _
  refine motiveKan.compose_equal ?_ _ _
  apply Box.ext_components
  · have first := circleKan.cchmFilling.natural (circleBox box) allowed sub
    change circle.restrict (circleKan.cchmFilling.fill (circleBox box) allowed) sub.lift =
      circleKan.cchmFilling.fill (circleBox (box.pull sub)) (Cofibrations.original.pull allowed sub)
    rw [first]
    have boxes : (circleBox box).pull sub = circleBox (box.pull sub) :=
      Box.map_pull box over (fun _ => rfl) sub
    have fills {left right : Box circleOver e} (same : left = right)
        (leftAllowed : Cofibrations.original.allows left.extent)
        (rightAllowed : Cofibrations.original.allows right.extent) :
        circleKan.cchmFilling.fill left leftAllowed = circleKan.cchmFilling.fill right rightAllowed := by
      subst right
      rfl
    exact fills boxes _ _
  · rfl
  · rfl
  · intros
    rfl

def checkedOutcome (model : Interpretation coded over circleOver) {raw : RawBox source target d}
    (checked : RawBox.Checked coded raw) (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) : Outcome over d :=
  compute (model.box checked.box) circleKan motiveKan checked.allowed

theorem checkedOutcome_onRow (model : Interpretation coded over circleOver) {raw : RawBox source target d}
    (checked : RawBox.Checked coded raw) (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) (row : Row source d) (written : row ∈ raw.rows)
    (sub : CubeSub d e) (active : (Extent.formula row.guard).holds sub) :
    motive.restrict (checkedOutcome model checked circleKan motiveKan).value sub =
      motive.restrict (motive.restrict (model.value.apply (source.denote row.line)) sub.lift)
        (CubeSub.close true) := by
  have present := (checked.extent_exact sub).mpr ⟨row, written, active⟩
  have upper := eliminateBox_onSide circleKan motiveKan checked.allowed
    (liftedBoundary (model.box checked.box)) sub present
  change motive.restrict (checkedOutcome model checked circleKan motiveKan).value sub =
    motive.restrict (model.value.apply (checked.box.side.value sub present)) (CubeSub.close true) at upper
  rw [checked.row_exact sub present row written active] at upper
  rw [model.value.natural (source.denote row.line) sub.lift]
  exact upper

private theorem compute_congr {first next : Box (over.thenMap circleOver) d}
    (same : first = next) (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over)
    (a : Cofibrations.original.allows first.extent) (b : Cofibrations.original.allows next.extent) :
    compute first circleKan motiveKan a = compute next circleKan motiveKan b := by
  subst next
  rfl

/-- Rechecking the written table under a signed substitution computes
exactly the reindexed output in the actual dependent motive. -/
theorem checkedOutcome_natural (model : Interpretation coded over circleOver) {raw : RawBox source target d}
    (checked : RawBox.Checked coded raw) (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub))
    (circleKan : Kan Cofibrations.original circleOver) (motiveKan : Kan Cofibrations.original over) :
    motive.restrict (checkedOutcome model checked circleKan motiveKan).value sub =
      (checkedOutcome model pulled circleKan motiveKan).value := by
  apply (compute_natural (model.box checked.box) sub circleKan motiveKan checked.allowed).trans
  have same : (model.box checked.box).pull sub = model.box pulled.box :=
    (model.box_pull checked.box sub).trans (congrArg model.box (checked.reindex_box sub pulled).symm)
  exact congrArg Outcome.value (compute_congr same circleKan motiveKan _ _)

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

/-- Compile the cap and every line field before running the principal
and dependent composition operations on the selected inputs. -/
def derive (model : Interpretation coded over circleOver) {raw : RawBox source target d}
    (checked : RawBox.Checked coded raw) (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) :
    Value motive (checkedOutcome model checked circleKan motiveKan).value :=
  .ready (checked.cap.compile.map₂ checked.sides.compile fun cap wall =>
    ⟨(compute (model.box (install cap wall)) circleKan motiveKan checked.allowed).value,
      congrArg Outcome.value
        (compute_congr (congrArg model.box (install_exact cap wall)) circleKan motiveKan _ _)⟩)

/-- Total on the accepted finite tables, with the result available to
subsequent rules as a typed derivation. -/
def checkAndDerive (model : Interpretation coded over circleOver)
    (raw : RawBox source target d) (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) :
    Option ((result : Outcome over d) × Value motive result.value) :=
  (raw.checkBox coded).map fun checked =>
    ⟨checkedOutcome model checked circleKan motiveKan, derive model checked circleKan motiveKan⟩

theorem checkAndDerive_accepted (model : Interpretation coded over circleOver)
    (raw : RawBox source target d) (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) :
    (checkAndDerive model raw circleKan motiveKan).isSome = true ↔ RawBox.Valid coded raw := by
  rw [checkAndDerive, Option.isSome_map, RawBox.checkBox_accepted, RawBox.check_iff]

namespace Example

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

/-- Observe a guarded finite code at one-dimensional probes of the
genuinely dependent cofree example. The second fibre has two elements;
the first has only one. -/
private def model : Interpretation overTerminal motiveProjection circleProjection where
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
  parameter := {
    apply := fun _ _ => PUnit.unit
    natural := fun _ _ => rfl }
  projects _ := rfl

private def baseCode : Recipe d := .fixed (.atom 0)
private def secondValue : Recipe d := .fixed (.atom 1)
private def i : Dimension 2 := .literal 0 true
private def j : Dimension 2 := .literal 1 true
private def motion : Dimension 3 := .literal 0 true
private def iLine : Dimension 3 := .literal 1 true

private def rowI : Row language 2 :=
  ⟨i.neg, .choose (.face motion) secondValue baseCode⟩

private def rowJ : Row language 2 :=
  ⟨j.neg, .choose (.face (.meet motion iLine.neg)) secondValue baseCode⟩

private def disagree : Row language 2 :=
  ⟨j.neg, .choose (.face (.meet motion iLine)) secondValue baseCode⟩

private def accepted : RawBox language terminalLanguage 2 := ⟨(), baseCode, [rowI, rowJ]⟩

private def rejected : RawBox language terminalLanguage 2 := ⟨(), baseCode, [rowI, disagree]⟩

private def activeProbe : CubeSub 2 1 :=
  Fin.cases .bottom (fun _ => .literal 0 true)

private def reverseI : CubeSub 2 2 :=
  Fin.cases (.literal 0 false) (fun _ => .literal 1 true)

#guard (accepted.checkBox overTerminal).isSome
#guard !(rejected.checkBox overTerminal).isSome
#guard ((accepted.reindex reverseI).checkBox overTerminal).isSome

private def certified : RawBox.Checked overTerminal accepted :=
  accepted.certify overTerminal (by decide +kernel)

private noncomputable def outcome := checkedOutcome model certified circleKan motiveKan

/-- The chosen dependent composition uses the actual upper value in
the two-element fibre and preserves its nonzero data. -/
theorem selectedMethod : outcome.value (Quot.mk _ activeProbe) = ⟨true, 1⟩ := by
  have onRow := checkedOutcome_onRow model certified circleKan motiveKan rowI
    (by simp [accepted]) activeProbe (by rfl)
  have sampled := congrFun onRow (Quot.mk _ (CubeSub.identity : CubeSub 1 1))
  change outcome.value (Quot.mk _ (activeProbe.thenDo CubeSub.identity)) = _ at sampled
  rw [cube_right_identity] at sampled
  exact sampled

theorem terminalMethod
    {state : ReadyCuts.State (derive model certified circleKan motiveKan).compile.program}
    (reached : ReadyCuts.Reaches
      (ReadyCuts.initial (derive model certified circleKan motiveKan).compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := (derive model certified circleKan motiveKan).compile
    ((state.values graph.root).map (cast graph.resultType)).map Subtype.val = some outcome.value :=
  JudgementCompiler.Value.terminal _ reached terminal

end Example

end NatCubical.Glue.Sections.CheckedCircleMotive
