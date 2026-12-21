import CubicalScheduledCircleMotive
import CubicalOpenNamedComposition
import CubicalFaithfulOpenQuotient

namespace NatCubical.Glue.Sections.NativeCircleFilling

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)
open ComposedKanInference (Family Term Rows)
open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr Environment certify_code)
open RecursiveKanJudgements (Codes)
open OpenDependentResult (Motive)
open ReadyCuts (Process Rooted)
open JudgementCompiler (ValueAt)
open OpenNamedComposition (Input Output)
open ComposedKanInference.NestedSystems (Expr)
open NatCubical.DependentVectors (CircleAtom)

namespace WrittenBox

variable {source target : Language} {over : CodedMap source target}
  {raw : RawBox source target d} {box : Box over.map d}

/-- An actual box represented by a finite cap and guarded lines. -/
structure Represents (raw : RawBox source target d) (box : Box over.map d) : Prop where
  parameter : target.denote raw.parameter = box.parameter
  cap : source.denote raw.cap = box.cap
  extent : ∀ {e} (sub : CubeSub d e),
    box.extent.holds sub ↔ ∃ row ∈ raw.rows, (Extent.formula row.guard).holds sub
  line : ∀ row ∈ raw.rows, ∀ {e} (sub : CubeSub d e) (_active : (Extent.formula row.guard).holds sub)
    (present : box.extent.holds sub),
    source.family.restrict (source.denote row.line) sub.lift = box.side.value sub present

theorem Represents.valid (fit : Represents raw box) : RawBox.Valid over raw where
  capAt := (congrArg over.map.apply fit.cap).trans (box.capAt.trans
    (congrArg (fun param => target.family.restrict param (CubeSub.close false)) fit.parameter.symm))
  lower row listed := by
    intro e sub active
    let present := (fit.extent sub).mpr ⟨row, listed, active⟩
    exact (congrArg (fun line => source.family.restrict line (CubeSub.close false))
      (fit.line row listed sub active present)).trans ((box.lower sub present).trans
      (congrArg (fun value => source.family.restrict value sub) fit.cap.symm))
  overLine row listed := by
    intro e sub active
    let present := (fit.extent sub).mpr ⟨row, listed, active⟩
    exact (congrArg over.map.apply (fit.line row listed sub active present)).trans
      ((box.sideAt sub present).trans
        (congrArg (fun param => target.family.restrict param sub.lift) fit.parameter.symm))
  agrees := by
    apply List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall (fun _ _ => True.intro))
    intro first next inFirst inNext _ e sub onFirst onNext
    let present := (fit.extent sub).mpr ⟨first, inFirst, onFirst⟩
    exact (fit.line first inFirst sub onFirst present).trans (fit.line next inNext sub onNext present).symm

theorem Represents.exact (fit : Represents raw box) (checked : RawBox.Checked over raw) : checked.box = box := by
  apply Box.ext_components
  · exact checked.parameter_exact.trans fit.parameter
  · apply Extent.ext_holds
    intro e sub
    exact (checked.extent_exact sub).trans (fit.extent sub).symm
  · exact checked.cap_exact.trans fit.cap
  · intro e sub written active
    obtain ⟨row, listed, onRow⟩ := (checked.extent_exact sub).mp written
    exact (checked.row_exact sub written row listed onRow).trans (fit.line row listed sub onRow active)

private abbrev zeroGuard (d : Nat) : Dimension (d+1) := .literal 0 false

private def zeroRow (raw : RawBox source target d) : Row source (d+1) :=
  ⟨zeroGuard d, source.rename raw.cap
    ((CubeSub.weaken : CubeSub d (d+1)).thenDo CubeSub.weaken)⟩

private def connectedRow (row : Row source d) : Row source (d+1) :=
  ⟨row.guard.subst CubeSub.weaken, source.rename row.line (Connection.diagonal d)⟩

/-- The CCHM connection filler reduced to one registered composition
on its finite written box. No quote of a semantic composite is assumed. -/
def fillingRaw (raw : RawBox source target d) :
    RawBox source target (d+1) :=
  ⟨target.rename raw.parameter (Connection.diagonal d), source.rename raw.cap CubeSub.weaken,
    zeroRow raw :: raw.rows.map connectedRow⟩

private theorem zero_exact (sub : CubeSub (d+1) e) :
    (Extent.formula (zeroGuard d)).holds sub ↔ (Extent.newest d false).holds sub :=
  (Extent.formula_holds _ _).trans (Extent.newest_holds _ _).symm

private theorem outer_exact (row : Row source d) (sub : CubeSub (d+1) e) :
    (Extent.formula (connectedRow row).guard).holds sub ↔
      (Extent.formula row.guard).holds (exteriorMap sub) := by
  change (Extent.formula (row.guard.subst CubeSub.weaken)).holds sub ↔ _
  rw [← Extent.formula_pull]

theorem fillingRepresents (raw : RawBox source target d)
    (checked : RawBox.Checked over raw) :
    Represents (fillingRaw raw) checked.box.fillingBox where
  parameter := (target.rename_denote _ _).trans
    (congrArg (fun value => target.family.restrict value (Connection.diagonal d)) checked.parameter_exact.symm)
  cap := (source.rename_denote _ _).trans
    (congrArg (fun value => source.family.restrict value CubeSub.weaken) checked.cap_exact.symm)
  extent sub := by
    change ((Extent.newest d false).holds sub ∨ checked.box.extent.holds (exteriorMap sub)) ↔
      ∃ row ∈ zeroRow raw :: raw.rows.map connectedRow, (Extent.formula row.guard).holds sub
    rw [checked.extent_exact]
    constructor
    · rintro (zero | ⟨row, mem, active⟩)
      · exact ⟨zeroRow raw, List.mem_cons_self, (zero_exact sub).mpr zero⟩
      · exact ⟨connectedRow row, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨row, mem, rfl⟩),
          (outer_exact row sub).mpr active⟩
    · rintro ⟨row, mem, active⟩
      rcases List.mem_cons.mp mem with rfl | listed
      · exact Or.inl ((zero_exact sub).mp active)
      · obtain ⟨old, contained, rfl⟩ := List.mem_map.mp listed
        exact Or.inr ⟨old, contained, (outer_exact old sub).mp active⟩
  line row listed := by
    intro e sub active present
    let box := checked.box
    rcases List.mem_cons.mp listed with rfl | listed
    · have onZero := (zero_exact sub).mp active
      change source.family.restrict (source.denote (source.rename raw.cap
        ((CubeSub.weaken : CubeSub d (d+1)).thenDo CubeSub.weaken))) sub.lift =
        box.fillingWall.value sub (.inl onZero)
      rw [source.rename_denote, source.family.compose,
        cube_compose, weaken_lift, ← cube_compose, box.fillingWall_on_cap sub onZero]
      exact (source.family.compose _ _ _).symm.trans
        (congrArg (fun value => source.family.restrict
          (source.family.restrict value (exteriorMap sub)) CubeSub.weaken) checked.cap_exact.symm)
    · obtain ⟨old, contained, rfl⟩ := List.mem_map.mp listed
      have onOld := (outer_exact old sub).mp active
      have onBox := (checked.extent_exact (exteriorMap sub)).mpr ⟨old, contained, onOld⟩
      change source.family.restrict (source.denote (source.rename old.line
        (Connection.diagonal d))) sub.lift = box.fillingWall.value sub (.inr onBox)
      rw [source.rename_denote, source.family.compose, Connection.diagonal_at,
        ← source.family.compose, box.fillingWall_on_exterior sub onBox]
      exact congrArg (fun value => source.family.restrict value (Connection.meetAt (sub 0)))
        (checked.row_exact (exteriorMap sub) onBox old contained onOld).symm

end WrittenBox

variable {family : Family}

abbrev fillingRaw (raw : RawBox family.codes.language family.context d) :
    RawBox family.codes.language family.context (d+1) :=
  WrittenBox.fillingRaw raw

theorem fillingRepresents (raw : RawBox family.codes.language family.context d)
    (checked : RawBox.Checked family.codes.projection raw) :
    WrittenBox.Represents (fillingRaw raw) checked.box.fillingBox :=
  WrittenBox.fillingRepresents raw checked

abbrev checkedRaw (raw : RawBox family.codes.language family.context d)
    (valid : RawBox.Valid family.codes.projection raw) :=
  raw.certify family.codes.projection ((raw.check_iff _).mpr valid)

def fillCode (raw : RawBox family.codes.language family.context d)
    (valid : RawBox.Valid family.codes.projection raw) : family.Code (d+1) :=
  let sealed := checkedRaw raw valid
  family.kernel.result (fillingRaw raw) (fillingRepresents raw sealed).valid

theorem fillCode_exact (raw : RawBox family.codes.language family.context d)
    (valid : RawBox.Valid family.codes.projection raw) :
    family.codes.denote (fillCode raw valid) =
      family.type.kan.cchmFilling.fill (checkedRaw raw valid).box (checkedRaw raw valid).allowed := by
  let box := checkedRaw raw valid
  let rep := fillingRepresents raw box
  let filled := checkedRaw (fillingRaw raw) rep.valid
  exact (family.kernel.result_exact _ rep.valid).trans
    (family.type.kan.compose_equal (rep.exact filled) _ _)

private def asRows : List (Row family.codes.language d) → Rows family d
  | [] => .nil
  | row :: rest => .cons row.guard (.given row.line) (asRows rest)

private theorem asRows_infer : (rows : List (Row family.codes.language d)) →
    (asRows rows).inferCode = some rows
  | [] => rfl
  | row :: rest => by
    simp only [asRows, Rows.inferCode, Term.inferCode, asRows_infer rest]
    rfl

def term (raw : RawBox family.codes.language family.context d) : Term family d :=
  .compose raw.parameter (.given raw.cap) (asRows raw.rows)

theorem term_infer (raw : RawBox family.codes.language family.context d)
    (valid : RawBox.Valid family.codes.projection raw) :
    (term raw).inferCode = some (family.kernel.result raw valid) := by
  have passed := (raw.check_iff _).mpr valid
  unfold term Term.inferCode
  rw [asRows_infer]
  change (if h : raw.check family.codes.projection = true then _ else _) = _
  rw [dite_eq_left passed]

def fillGraph (raw : RawBox family.codes.language family.context d)
    (valid : RawBox.Valid family.codes.projection raw) :
    Rooted (ValueAt (family.codes.denote (fillCode raw valid))) :=
  let proof := (fillingRepresents raw (checkedRaw raw valid)).valid
  let filled := checkedRaw (fillingRaw raw) proof
  ((family.kernel.result_exact _ proof).symm ▸ filled.compose family.type.kan :
    JudgementCompiler.Value family.type.family.total _).compile

variable {circle : Family} {motive : Motive circle}

/-- The actual lifted Circle boundary has a finite table of projections
and side reads. Its principal box is a checked Circle box. -/
structure Hcomp (motive : Motive circle) (raw : RawBox circle.codes.language circle.context d)
    (valid : RawBox.Valid circle.codes.projection raw) where
  semantic : ScheduledCircleMotive.LiftedBoundary (over := motive.type.family.projection) (checkedRaw raw valid).box
  boundary : Input motive d
  cap : motive.codes.denote boundary.cap = semantic.cap
  extent : ∀ {e} (sub : CubeSub d e),
    (checkedRaw raw valid).box.extent.holds sub ↔
      ∃ row ∈ boundary.rows, (Extent.formula row.guard).holds sub
  line : ∀ row ∈ boundary.rows, ∀ {e} (sub : CubeSub d e) (_h : (Extent.formula row.guard).holds sub)
    (present : (checkedRaw raw valid).box.extent.holds sub),
      motive.type.family.total.restrict (motive.codes.denote row.line) sub.lift = semantic.side.value sub present

namespace Hcomp

variable {raw : RawBox circle.codes.language circle.context d}
  {valid : RawBox.Valid circle.codes.projection raw} (step : Hcomp motive raw valid)

def selectedRaw : RawBox motive.codes.language circle.codes.language d :=
  step.boundary.raw (fillCode raw valid)

theorem represented : WrittenBox.Represents (over := motive.codes.projection) step.selectedRaw
    (ScheduledCircleMotive.motiveBox (over := motive.type.family.projection) circle.type.kan (checkedRaw raw valid).allowed step.semantic) where
  parameter := fillCode_exact raw valid
  cap := step.cap
  extent := step.extent
  line := step.line

theorem check : step.boundary.Valid (fillCode raw valid) := ⟨step.represented.valid⟩

/-- The native hcomp also lowers to the common checked grammar and can
be translated by the ordinary faithful quotation. -/
def openTerm (Γ : List Family) : OpenExpr Γ motive.family d :=
  .closed (.ordinary (term step.selectedRaw))

def code : motive.family.Code d := motive.kernel.result step.selectedRaw step.represented.valid

theorem code_exact : motive.codes.denote step.code =
    ScheduledCircleMotive.eliminateBox circle.type.kan motive.type.kan
      (checkedRaw raw valid).allowed step.semantic :=
  (motive.kernel.result_exact _ step.represented.valid).trans
    (motive.type.kan.compose_equal (step.represented.exact
      (OpenNamedComposition.checkedRaw step.boundary step.check)) _ _)

theorem openTerm_infer :
    (term (family := motive.family) step.selectedRaw).inferCode = some step.code := term_infer _ step.represented.valid

theorem faithful_infer :
    (FaithfulCodeQuotient.quoteTerm (term (family := motive.family) step.selectedRaw)).inferCode =
      some (FaithfulCodeQuotient.quote motive.codes.language step.code) := by
  rw [FaithfulCodeQuotient.quoteTerm_infer, step.openTerm_infer]
  rfl

def atCircle (_step : Hcomp motive raw valid) : circle.At d :=
  circle.type.kan.compose (checkedRaw raw valid).box (checkedRaw raw valid).allowed

theorem code_at : motive.type.family.projection.apply (motive.codes.denote step.code) = step.atCircle :=
  (congrArg motive.type.family.projection.apply step.code_exact).trans
    (ScheduledCircleMotive.eliminateBox_at circle.type.kan motive.type.kan
      (checkedRaw raw valid).allowed step.semantic)

/-- Read the actual Circle filler before selecting the dependent
motive box. Both chosen Kan operations use their registered kernels. -/
def execute : Process.{0,0} (Output motive d) :=
  .visit (fillGraph raw valid) fun line =>
    .visit (OpenNamedComposition.compile line step.boundary step.check) fun actual =>
      .done ⟨fillCode raw valid, line, OpenNamedComposition.selectedCode line step.boundary step.check,
        actual, OpenNamedComposition.compile_upper line step.boundary step.check actual⟩

private theorem principal_exact : OpenNamedComposition.principal step.boundary step.check =
  ScheduledCircleMotive.eliminateBox circle.type.kan motive.type.kan
    (checkedRaw raw valid).allowed step.semantic :=
  motive.type.kan.compose_equal (step.represented.exact
    (OpenNamedComposition.checkedRaw step.boundary step.check)) _ _


theorem execute_beta : step.execute.run.project =
    ScheduledCircleMotive.eliminateBox circle.type.kan motive.type.kan
      (checkedRaw raw valid).allowed step.semantic := by
  rw [Process.run_exact]
  let line := (fillGraph raw valid).canonical
  change (motive.type.family.reindexFamilyMap (nameMap line.val)).value.apply
    (OpenNamedComposition.compile line step.boundary step.check).canonical.val = _
  exact (congrArg (motive.type.family.reindexFamilyMap (nameMap line.val)).value.apply
    (OpenNamedComposition.compile_read line step.boundary step.check)).trans
    ((OpenNamedComposition.project_chosen line step.boundary step.check).trans step.principal_exact)
theorem execute_at : motive.type.family.projection.apply step.execute.run.project = step.atCircle := by
  rw [step.execute_beta]
  exact ScheduledCircleMotive.eliminateBox_at circle.type.kan motive.type.kan
    (checkedRaw raw valid).allowed step.semantic

theorem execute_on_row (row : Row motive.codes.language d) (listed : row ∈ step.boundary.rows)
    (sub : CubeSub d e) (active : (Extent.formula row.guard).holds sub) :
    motive.family.restrict step.execute.run.project sub =
      motive.family.restrict (motive.family.restrict (motive.codes.denote row.line) sub.lift)
        (CubeSub.close true) := by
  have onCircle := (step.extent sub).mpr ⟨row, listed, active⟩
  rw [step.execute_beta]
  exact (ScheduledCircleMotive.eliminateBox_onSide circle.type.kan motive.type.kan
    (checkedRaw raw valid).allowed step.semantic sub onCircle).trans
    (congrArg (fun value => motive.family.restrict value (CubeSub.close true))
      (step.line row listed sub active onCircle).symm)

private def recastWall {family : Presheaf.{0}} {left right : Extent d} (same : left = right)
    (wall : Wall family right) : Wall family left :=
  same.symm ▸ wall

private theorem recastWall_at {family : Presheaf.{0}} {left right : Extent d} (same : left = right)
    (wall : Wall family right) (sub : CubeSub d e) (before : left.holds sub) (after : right.holds sub) :
    (recastWall same wall).value sub before = wall.value sub after := by
  subst right
  rfl

/-- Recover the genuine lifted Circle boundary from two independently
checked written boxes and equality of their guards. -/
def fromChecked (raw : RawBox circle.codes.language circle.context d)
    (valid : RawBox.Valid circle.codes.projection raw) (boundary : Input motive d)
    (typed : boundary.Valid (fillCode raw valid))
    (sameExtent : ∀ {e} (sub : CubeSub d e), (checkedRaw raw valid).box.extent.holds sub ↔
      ∃ row ∈ boundary.rows, (Extent.formula row.guard).holds sub) : Hcomp motive raw valid := by
  let principal := checkedRaw raw valid
  let lifted := OpenNamedComposition.checkedRaw boundary typed
  let filling := circle.type.kan.cchmFilling
  have extent : principal.box.extent = lifted.box.extent :=
    Extent.ext_holds (fun sub => (sameExtent sub).trans (lifted.extent_exact sub).symm)
  have names : lifted.box.parameter = filling.fill principal.box principal.allowed :=
    lifted.parameter_exact.trans (fillCode_exact raw valid)
  let side := recastWall extent lifted.box.side
  have sideAt {e} (sub : CubeSub d e) (h : principal.box.extent.holds sub) :
      motive.type.family.projection.apply (side.value sub h) = principal.box.side.value sub h := by
    let cover := (extent ▸ h : lifted.box.extent.holds sub)
    rw [recastWall_at extent lifted.box.side sub h cover]
    exact (lifted.box.sideAt sub cover).trans
      ((congrArg (fun value => circle.type.family.total.restrict value sub.lift) names).trans
        (filling.onSide principal.box principal.allowed sub h))
  have lower {e} (sub : CubeSub d e) (h : principal.box.extent.holds sub) :
      (side.endpoint false).value sub h = motive.type.family.total.restrict lifted.box.cap sub := by
    let cover := (extent ▸ h : lifted.box.extent.holds sub)
    exact (congrArg (fun value => motive.type.family.total.restrict value (CubeSub.close false))
      (recastWall_at extent lifted.box.side sub h cover)).trans (lifted.box.lower sub cover)
  refine ⟨⟨lifted.box.cap, ?_, side, @sideAt, @lower⟩, boundary, lifted.cap_exact.symm, @sameExtent, ?_⟩
  · exact lifted.box.capAt.trans ((congrArg (fun value => circle.type.family.total.restrict value
      (CubeSub.close false)) names).trans (filling.lower principal.box principal.allowed))
  · intro row listed e sub active present
    let cover := (extent ▸ present : lifted.box.extent.holds sub)
    exact (lifted.row_exact sub cover row listed active).symm.trans
      (recastWall_at extent lifted.box.side sub present cover).symm

theorem fill_reindex (sub : CubeSub d e) :
    circle.codes.denote (fillCode (raw.reindex sub) (valid.reindex sub)) =
      circle.type.family.total.restrict (circle.codes.denote (fillCode raw valid)) sub.lift := by
  let old := checkedRaw raw valid
  let fresh := checkedRaw (raw.reindex sub) (valid.reindex sub)
  let model := circle.type.kan.cchmFilling
  have boxEq : fresh.box = old.box.pull sub := old.reindex_box sub fresh
  have fillEq (a b : Box circle.type.family.projection e) (same : a = b)
      (first : Cofibrations.original.allows a.extent) (next : Cofibrations.original.allows b.extent) :
      model.fill a first = model.fill b next := by
    subst b
    rfl
  exact (fillCode_exact _ _).trans ((fillEq _ _ boxEq _ _).trans
    ((model.natural old.box old.allowed sub).symm.trans
      (congrArg (fun value => circle.type.family.total.restrict value sub.lift) (fillCode_exact raw valid).symm)))

def reindex (sub : CubeSub d e) : Hcomp motive (raw.reindex sub) (valid.reindex sub) := by
  let fresh := checkedRaw (raw.reindex sub) (valid.reindex sub)
  let previous := checkedRaw raw valid
  let boundary := step.boundary.reindex sub
  have codeMeaning := fill_reindex (circle := circle) (valid := valid) sub
  let typed := (step.check.reindex sub).changeParameter
    (codeMeaning.trans (circle.codes.rename_denote (fillCode raw valid) sub.lift).symm)
  refine fromChecked (raw.reindex sub) (valid.reindex sub) boundary typed ?_
  intro f probe
  have same := previous.reindex_box sub fresh
  change fresh.box.extent.holds probe ↔ _
  rw [same]
  change previous.box.extent.holds (sub.thenDo probe) ↔
    ∃ row ∈ step.boundary.rows.map (·.reindex sub), (Extent.formula row.guard).holds probe
  rw [step.extent (sub.thenDo probe)]
  have guardAction (row : Row motive.codes.language d) :
      (Extent.formula (row.reindex sub).guard).holds probe ↔
        (Extent.formula row.guard).holds (sub.thenDo probe) := by
    change (Extent.formula (row.guard.subst sub)).holds probe ↔ _
    rw [← Extent.formula_pull]
  constructor
  · rintro ⟨row, listed, active⟩
    exact ⟨row.reindex sub, List.mem_map.mpr ⟨row, listed, rfl⟩, (guardAction row).mpr active⟩
  · rintro ⟨row, listed, active⟩
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp listed
    exact ⟨old, mem, (guardAction old).mp active⟩

theorem execute_recheck (sub : CubeSub d e) :
    (step.reindex sub).execute.run.project = motive.family.restrict step.execute.run.project sub ∧
    (step.reindex sub).execute.run.upperType = step.execute.run.upperType.reindex (cubeMap sub) := by
  have filler := fill_reindex (circle := circle) (valid := valid) sub
  have semantic := OpenNamedComposition.principal_reindex step.boundary step.check sub filler
  constructor
  · exact ((step.reindex sub).execute_beta.trans (step.reindex sub).principal_exact.symm).trans
      (semantic.trans (congrArg (fun value => motive.family.restrict value sub)
        (step.principal_exact.trans step.execute_beta.symm)))
  · have stored (term : Hcomp motive raw valid) :
        term.execute.run.line.val = circle.codes.denote (fillCode raw valid) :=
      term.execute.run.line.property
    let old := step.execute.run.line
    let fresh := (step.reindex sub).execute.run.line
    have line : fresh.val = circle.type.family.total.restrict old.val sub.lift :=
      fresh.property.trans (filler.trans
        (congrArg (fun value => circle.type.family.total.restrict value sub.lift) (stored step).symm))
    have atEndpoint := (congrArg (fun value => circle.type.family.total.restrict value (CubeSub.close true)) line).trans
      (Box.end_restrict old.val sub true).symm
    exact (congrArg motive.type.classify.apply atEndpoint).trans
      (motive.type.classify.natural _ sub).symm

private theorem commonExecution {mode : Family} (native : Term mode d) {code : mode.Code d}
    (accepted : native.inferCode = some code) (env : Environment Γ d) (sub : CubeSub d e) :
    ((OpenExpr.closed (.ordinary native) : OpenExpr Γ mode d).execution env sub).run =
      some (mode.restrict (mode.codes.denote code) sub) := by
  obtain ⟨new, checked, meaning⟩ := ComposedKanInference.RecursiveMasks.inferAt_preserves native sub accepted
  rw [Process.run_exact, OpenExpr.execution_exact]
  change ((ComposedKanInference.NestedSystems.certify
    (ComposedKanInference.RecursiveMasks.lower native sub)).map _).map mode.codes.denote = _
  rw [certify_code checked]
  exact congrArg some meaning

theorem openExecution (env : Environment Γ d) (sub : CubeSub d e) :
    ((step.openTerm Γ).execution env sub).run = some (step.reindex sub).execute.run.project := by
  have projected := step.execute_beta.trans step.code_exact.symm
  exact (commonExecution _ step.openTerm_infer env sub).trans (congrArg some
    ((congrArg (fun value => motive.family.restrict value sub) projected).symm.trans
      (step.execute_recheck sub).1.symm))

theorem faithfulExecution (env : Environment (Γ.map FaithfulCodeQuotient.family) d) (sub : CubeSub d e) :
    ((FaithfulCodeQuotient.quoteOpen (step.openTerm Γ)).execution env sub).run =
      some (step.reindex sub).execute.run.project := by
  have projected := step.execute_beta.trans step.code_exact.symm
  exact (commonExecution _ step.faithful_infer env sub).trans (congrArg some
    ((congrArg (fun value => motive.family.restrict value sub) projected).symm.trans
      (step.execute_recheck sub).1.symm))

end Hcomp

/-- Reified point and loop methods for a registered Circle
interpretation. These four codes are supplied only at constructors. -/
structure Atoms {motive : Motive circle} (methods : ScheduledCircleMotive.Methods motive.type.family.projection) where
  point : circle.Code 0
  loop : circle.Code 1
  baseMethod : motive.family.Code 0
  loopMethod : motive.family.Code 1
  point_exact : circle.codes.denote point = methods.point
  loop_exact : circle.codes.denote loop = methods.loop
  base_exact : motive.codes.denote baseMethod = methods.baseMethod
  method_exact : motive.codes.denote loopMethod = methods.loopMethod

namespace Atoms

variable {methods : ScheduledCircleMotive.Methods motive.type.family.projection} (atoms : Atoms methods)

def scrutinee : CircleAtom d → circle.Code d
  | .base => circle.codes.rename atoms.point Fin.elim0
  | .loop name => circle.codes.rename atoms.loop (fun _ => name)

def branch : CircleAtom d → motive.family.Code d
  | .base => motive.codes.rename atoms.baseMethod Fin.elim0
  | .loop name => motive.codes.rename atoms.loopMethod (fun _ => name)

theorem scrutinee_exact (atom : CircleAtom d) :
    circle.codes.denote (atoms.scrutinee atom) = methods.atomBase atom := by
  cases atom
  · exact (circle.codes.rename_denote _ _).trans
      (congrArg (fun value => circle.type.family.total.restrict value Fin.elim0) atoms.point_exact)
  · rename_i name
    exact (circle.codes.rename_denote _ _).trans
      (congrArg (fun value => circle.type.family.total.restrict value (fun _ => name)) atoms.loop_exact)

theorem branch_exact (atom : CircleAtom d) :
    motive.codes.denote (atoms.branch atom) = methods.atomValue atom := by
  cases atom
  · exact (motive.codes.rename_denote _ _).trans
      (congrArg (fun value => motive.type.family.total.restrict value Fin.elim0) atoms.base_exact)
  · rename_i name
    exact (motive.codes.rename_denote _ _).trans
      (congrArg (fun value => motive.type.family.total.restrict value (fun _ => name)) atoms.method_exact)

def source (atom : CircleAtom d) (Γ : List Family) : OpenDependentResult.Source motive Γ d :=
  ⟨.closed (.ordinary (.given (atoms.scrutinee atom))), .closed (.ordinary (.given (atoms.branch atom)))⟩

/-- Signed probes of both point and loop methods execute through the
same checked open dependent-cut evaluator as ordinary source. -/
theorem execute_beta (atom : CircleAtom d) (env : Environment Γ d) (sub : CubeSub d e) :
    (OpenDependentResult.execute motive (atoms.source atom Γ) env sub).run.map
      (OpenDependentResult.Result.read motive) =
      some (methods.atomBase (atom.reindex sub), methods.atomValue (atom.reindex sub)) := by
  rw [OpenDependentResult.beta]
  let chosen := atoms.source atom Γ
  let first := circle.codes.rename (atoms.scrutinee atom) sub
  let next := motive.codes.rename (atoms.branch atom) sub
  have sourceMeaning : circle.codes.denote first = methods.atomBase (atom.reindex sub) := by
    rw [← methods.atomAt (atom.reindex sub), ← methods.atomNatural atom sub,
      ← motive.type.family.projection.natural, methods.atomAt]
    exact (circle.codes.rename_denote _ _).trans
      (congrArg (fun value => circle.type.family.total.restrict value sub) (atoms.scrutinee_exact atom))
  have motiveMeaning : motive.codes.denote next = methods.atomValue (atom.reindex sub) :=
    (motive.codes.rename_denote _ _).trans ((congrArg
      (fun value => motive.type.family.total.restrict value sub) (atoms.branch_exact atom)).trans
        (methods.atomNatural atom sub))
  apply (OpenDependentResult.principal_some motive chosen env sub _).mpr
  exact ⟨first, next, rfl, rfl, (congrArg motive.type.family.projection.apply motiveMeaning).trans
    ((methods.atomAt _).trans sourceMeaning.symm), Prod.ext sourceMeaning.symm motiveMeaning.symm⟩

theorem loop_endpoint (side : Bool) :
    motive.codes.denote (atoms.branch (.loop (NatCubical.DependentVectors.endpointArgument side) : CircleAtom 0)) =
      motive.codes.denote (atoms.branch (.base : CircleAtom 0)) :=
  (atoms.branch_exact _).trans ((methods.literalEndpoint side).trans (atoms.branch_exact _).symm)

end Atoms

namespace MovingRealization

open MovingFaceGlueInference (glueFamily glueCodes TableCode)
open OpenNamedComposition.MovingGlue (selectedMotive)

private def point : TableCode 0 := (.bottom, fun _ => false)
private def loop : TableCode 1 := (.meet (.literal 0 true) (.literal 0 false), fun _ => false)

private noncomputable def pointM : selectedMotive.family.Code 0 := ⟨point, point, rfl⟩
private noncomputable def loopM : selectedMotive.family.Code 1 := ⟨loop, loop, rfl⟩

private noncomputable def methods : ScheduledCircleMotive.Methods selectedMotive.type.family.projection where
  point := glueCodes.denote point
  loop := glueCodes.denote loop
  baseMethod := selectedMotive.codes.denote pointM
  loopMethod := selectedMotive.codes.denote loopM
  baseAt := NamedKernelPullback.denotesSite glueCodes.projection glueCodes pointM
  loopAt := NamedKernelPullback.denotesSite glueCodes.projection glueCodes loopM
  endpoints side := by
    refine (selectedMotive.codes.rename_denote loopM (CubeSub.close side)).symm.trans ?_
    apply (selectedMotive.codes.equal_iff _ _).mp
    cases side <;> rfl

private noncomputable def atoms : Atoms methods :=
  ⟨point, loop, pointM, loopM, rfl, rfl, rfl, rfl⟩

private def empty : Environment [] 1 := fun {_} name => nomatch name

private def genericLoop : CircleAtom 1 := .loop (.literal 0 true)

theorem nondegenerate :
    methods.atomBase genericLoop ≠ methods.atomBase (.base : CircleAtom 1) := by
  rw [← atoms.scrutinee_exact, ← atoms.scrutinee_exact]
  intro same
  have distinct : glueCodes.equal (atoms.scrutinee genericLoop) (atoms.scrutinee (.base : CircleAtom 1)) = false := rfl
  exact Bool.noConfusion (distinct.symm.trans ((glueCodes.equal_iff _ _).mpr same))

theorem loop_endpoints (side : Bool) :
    (OpenDependentResult.execute selectedMotive (atoms.source genericLoop []) empty (CubeSub.close side)).run.map
      (OpenDependentResult.Result.read selectedMotive) =
        some (methods.atomBase (.base : CircleAtom 0), methods.atomValue (.base : CircleAtom 0)) := by
  rw [atoms.execute_beta]
  have finish := methods.literalEndpoint (d := 0) side
  have value : methods.atomValue (genericLoop.reindex (CubeSub.close side)) =
      methods.atomValue (.base : CircleAtom 0) := by
    cases side <;> exact finish
  apply congrArg some
  exact Prod.ext ((methods.atomAt _).symm.trans
    ((congrArg selectedMotive.type.family.projection.apply value).trans (methods.atomAt _))) value

private def shape : Dimension 2 := .literal 0 true
private def cap : TableCode 1 := (.bottom, fun _ => false)
private def wall : TableCode 2 := (shape, fun vertex => vertex 0)
private def guard : Dimension 1 := .literal 0 true

private def written : RawBox glueCodes.language glueFamily.context 1 :=
  ⟨shape, cap, [⟨guard, wall⟩]⟩

private theorem written_typed : RawBox.Valid glueCodes.projection written :=
  (written.check_iff _).mp (by rfl)

private noncomputable def lifted : Input selectedMotive 1 :=
  ⟨⟨cap, cap, rfl⟩, [⟨guard, ⟨wall, wall, rfl⟩⟩]⟩

private theorem lifted_typed : lifted.Valid (fillCode (family := glueFamily) written written_typed) :=
  (lifted.check_iff _).mp (by rfl)

private noncomputable def program : Hcomp selectedMotive written written_typed :=
  Hcomp.fromChecked (circle := glueFamily) written written_typed lifted lifted_typed (fun sub => by
    rw [(checkedRaw (family := glueFamily) written written_typed).extent_exact sub]
    simp [written, lifted])

theorem hcomp_labels :
    program.code.source.2 (fun _ => false) = false ∧ program.code.source.2 (fun _ => true) = true :=
  ⟨rfl, rfl⟩

theorem hcomp_signed :
    let reversal : CubeSub 1 1 := fun i => .literal i false
    (program.reindex reversal).execute.run.project =
      selectedMotive.family.restrict program.execute.run.project reversal ∧
    (program.reindex reversal).execute.run.upperType = program.execute.run.upperType.reindex (cubeMap reversal) :=
  program.execute_recheck _

end MovingRealization

end NatCubical.Glue.Sections.NativeCircleFilling
