import CubicalFreeChosenCircleFormation
import CubicalOpenSystemCuts

namespace NatCubical.Glue.Sections.FreeChosenCircleFamily

open BoundSides (CubeSub Dimension Profile profileDimension)
open NatCubical.DependentVectors (CircleAtom)
open NatCubical.DependentVectors.RecursiveCircle (systemTyped_atom)
open FreeChosenCircle (Checked Syntax Rows ValidRows Cube quote space)
open FreeCircleInterpretation (forget Compatible node)
open FreeCircleAnnotatedBoundary (baseLanguage)
open AnnotatedJudgementCheck (RawBox Row)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledCircleMotive (Outcome)
open ScheduledCircleSystems (WholeRow systemExtent systemExtent_iff systemExtent_allowed gluedWall_onRow)

/-- Use the actual initial Circle as the constant displayed fibre over
the terminal context. -/
abbrev display : Displayed baseLanguage.family where
  fibre {d} _ := Cube d
  restrict value sub := FreeChosenCircle.substitute value sub
  identity value := heq_of_eq (space.identity value)
  compose value first next := heq_of_eq (space.compose value first next)
  congruent := by
    intro d e parameter value first next same
    exact heq_of_eq (space.congruent value same)

def pack : Map space display.total :=
  ⟨fun cube => ⟨PUnit.unit, cube⟩, fun _ _ => rfl⟩

def unpack : Map display.total space :=
  ⟨fun pair => pair.2, fun _ _ => rfl⟩

theorem unpack_pack (cube : Cube d) : unpack.apply (pack.apply cube) = cube := rfl

theorem pack_unpack (value : display.total.At d) : pack.apply (unpack.apply value) = value := by
  cases value with
  | mk parameter _ => cases parameter; rfl

def unpackBox (box : Box display.projection d) : Box (forget.{0,0} space) d :=
  box.map unpack (fun _ => Subsingleton.elim _ _)

theorem unpackBox_pull (box : Box display.projection d) (sub : CubeSub d e) :
    (unpackBox box).pull sub = unpackBox (box.pull sub) :=
  Box.map_pull box unpack (fun _ => Subsingleton.elim _ _) sub

private noncomputable def chosen : Kan Cofibrations.original display.projection where
  compose box allowed := pack.apply (FreeChosenCircle.kan.compose (unpackBox box) allowed)
  atUpper _ _ := Subsingleton.elim _ _
  natural box allowed sub := by
    have mapped := FreeChosenCircle.kan.natural (unpackBox box) allowed sub
    exact congrArg pack.apply (mapped.trans (FreeChosenCircle.kan.compose_equal (unpackBox_pull box sub) _ _))
  full box allowed whole := by
    have rule := FreeChosenCircle.kan.full (unpackBox box) allowed whole
    change _ = unpack.apply ((box.side.endpoint true).value CubeSub.identity whole) at rule
    exact (congrArg pack.apply rule).trans (pack_unpack _)

noncomputable abbrev type : ScheduledRussellProducts.Small baseLanguage.family := ⟨display, chosen⟩

theorem unpack_compose (box : Box display.projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    unpack.apply (type.kan.compose box allowed) = FreeChosenCircle.kan.compose (unpackBox box) allowed := rfl

abbrev codes : Codes baseLanguage type where
  Code := Checked
  denote term := pack.apply (quote term.property)
  rename term sub := ⟨.pull sub term.val, .pull sub term.property⟩
  rename_denote _ _ := rfl
  equal left right := FreeChosenCircleNormalization.compareCube (quote left.property) (quote right.property)
  equal_iff _left _right :=
    (FreeChosenCircleNormalization.compareCube_exact _ _).trans
      ⟨congrArg pack.apply, congrArg unpack.apply⟩
  encode _ := ()
  sound _ := rfl

abbrev Input (d : Nat) := RawBox codes.language baseLanguage d

def atom (written : CircleAtom d) : Checked d :=
  ⟨.seed (.atom written) (systemTyped_atom written), .seed _ _⟩

private abbrev RawRow (d : Nat) := Dimension d × Checked (d+1)
private abbrev Entry (d : Nat) := Profile d × Checked (d+1)
private abbrev NativeBox (d : Nat) := Box (forget.{0,0} space) d

private def expand (rows : List (RawRow d)) : List (Entry d) :=
  rows.flatMap fun row => (FaceCharts.canonical row.1).map fun chart => (chart, row.2)

private def emit : List (Entry d) → Rows d
  | [] => .nil
  | (chart, line) :: rest => .cons chart line.val (emit rest)

private theorem emit_typed : (rows : List (Entry d)) → ValidRows (emit rows)
  | [] => .nil
  | (_, line) :: rest => .cons line.property (emit_typed rest)

private def whole (entry : Entry d) : WholeRow space d :=
  ⟨profileDimension entry.1, quote entry.2.property⟩

private theorem emit_rows (rows : List (Entry d)) :
    FreeChosenCircle.quotientRows (emit rows) (emit_typed rows) = rows.map whole := by
  induction rows with
  | nil => rfl
  | cons row rest ih => exact congrArg (whole row :: ·) ih

/-- The finite raw rows and the actual box agree at the cap, on the
extent, and on all generalized points of each whole side. -/
private structure Presented (cap : Checked d) (rows : List (RawRow d)) (box : NativeBox d) : Prop where
  cap_exact : box.cap = quote cap.property
  extent_exact : ∀ {e} (sub : CubeSub d e),
    box.extent.holds sub ↔ ∃ row ∈ rows, (Extent.formula row.1).holds sub
  row_exact : ∀ {e} (sub : CubeSub d e) (active : box.extent.holds sub)
    (row : RawRow d), row ∈ rows → (Extent.formula row.1).holds sub →
    box.side.value sub active = space.restrict (quote row.2.property) sub.lift

private theorem expanded_cover (rows : List (RawRow d)) (sub : CubeSub d e) :
    (∃ row ∈ (expand rows).map whole, row.face.holds sub) ↔
      ∃ row ∈ rows, (Extent.formula row.1).holds sub := by
  constructor
  · rintro ⟨entry, listed, active⟩
    obtain ⟨pair, inPairs, rfl⟩ := List.mem_map.mp listed
    obtain ⟨original, present, matched⟩ := List.mem_flatMap.mp inPairs
    obtain ⟨chart, inCover, rfl⟩ := List.mem_map.mp matched
    exact ⟨original, present, (FaceCharts.covers_iff original.1 sub).mpr ⟨chart, inCover, active⟩⟩
  · rintro ⟨row, listed, active⟩
    obtain ⟨chart, member, visible⟩ := (FaceCharts.covers_iff row.1 sub).mp active
    let pair : Entry d := (chart, row.2)
    exact ⟨whole pair, List.mem_map.mpr ⟨pair, List.mem_flatMap.mpr
      ⟨row, listed, List.mem_map.mpr ⟨chart, member, rfl⟩⟩, rfl⟩, visible⟩

private theorem expanded_extent {cap : Checked d} {rows : List (RawRow d)} {box : NativeBox d}
    (written : Presented cap rows box) : systemExtent ((expand rows).map whole) = box.extent := by
  apply Extent.ext_holds
  intro e sub
  exact (systemExtent_iff _ sub).trans ((expanded_cover rows sub).trans (written.extent_exact sub).symm)

private theorem expanded_line {cap : Checked d} {rows : List (RawRow d)} {box : NativeBox d}
    (written : Presented cap rows box)
    {row : WholeRow space d} (member : row ∈ (expand rows).map whole) (sub : CubeSub d e)
    (onRow : row.face.holds sub) (active : box.extent.holds sub) :
    space.restrict row.line sub.lift = box.side.value sub active := by
  obtain ⟨pair, inPairs, rfl⟩ := List.mem_map.mp member
  obtain ⟨original, listed, matched⟩ := List.mem_flatMap.mp inPairs
  obtain ⟨chart, inCover, rfl⟩ := List.mem_map.mp matched
  have sourceFace := (FaceCharts.covers_iff original.1 sub).mpr ⟨chart, inCover, onRow⟩
  exact (written.row_exact sub active original listed sourceFace).symm

private def value (family : Presheaf.{0}) (member : family.At d) :
    Outcome (Map.identityMap family) d :=
  ⟨member, member, rfl⟩

private theorem expanded_compatible {cap : Checked d} {rows : List (RawRow d)} {box : NativeBox d}
    (written : Presented cap rows box) :
    Compatible (value space (quote cap.property)) ((expand rows).map whole) := by
  constructor
  · intro first firstIn next nextIn e sub firstActive nextActive
    have active : box.extent.holds sub := (written.extent_exact sub).mpr
      ((expanded_cover rows sub).mp ⟨first, firstIn, firstActive⟩)
    exact (expanded_line written firstIn sub firstActive active).trans
      (expanded_line written nextIn sub nextActive active).symm
  · intro row listed e sub onRow
    have active : box.extent.holds sub := (written.extent_exact sub).mpr
      ((expanded_cover rows sub).mp ⟨row, listed, onRow⟩)
    exact (congrArg (fun (line : Cube (e+1)) => space.restrict line (CubeSub.close false))
      (expanded_line written listed sub onRow active)).trans
      ((box.lower sub active).trans (congrArg (fun (cap : Cube d) => space.restrict cap sub) written.cap_exact))

private theorem emitted_compatible {cap : Checked d} {rows : List (RawRow d)} {box : NativeBox d}
    (written : Presented cap rows box) (alg : FreeChosenCircle.Algebra) :
    Compatible (value alg.space (cap.val.read alg)) ((emit (expand rows)).read alg) := by
  have fit : Compatible (value space (quote cap.property))
      (FreeChosenCircle.quotientRows (emit (expand rows)) (emit_typed (expand rows))) := by
    rw [emit_rows]
    exact expanded_compatible written
  have mapped := FreeChosenCircle.map_compatible (FreeChosenCircle.interpretation alg) fit
  rw [FreeChosenCircle.observeRows] at mapped
  exact mapped

private def resultCore (cap : Checked d) (rows : List (RawRow d))
    (valid : ∀ alg : FreeChosenCircle.Algebra,
      Compatible (value alg.space (cap.val.read alg)) ((emit (expand rows)).read alg)) : Checked d :=
  ⟨.hcomp cap.val (emit (expand rows)),
    .hcomp cap.property (emit_typed (expand rows)) valid⟩

private theorem writtenBox_exact {cap : Checked d} {rows : List (RawRow d)} {box : NativeBox d}
    (written : Presented cap rows box) :
    (node (FreeChosenCircle.quotientRows_compatible cap.property (emit_typed (expand rows))
      (emitted_compatible written))).baseBox = box := by
  apply Box.ext_components
  · exact Subsingleton.elim _ _
  · change systemExtent (FreeChosenCircle.quotientRows (emit (expand rows)) (emit_typed (expand rows))) = _
    rw [emit_rows]
    exact expanded_extent written
  · exact written.cap_exact.symm
  · intro e sub before after
    let compatible := FreeChosenCircle.quotientRows_compatible cap.property (emit_typed (expand rows))
      (emitted_compatible written)
    obtain ⟨row, inWritten, active⟩ := (systemExtent_iff _ sub).mp before
    have member : row ∈ (expand rows).map whole := (emit_rows _ ▸ inWritten)
    exact (gluedWall_onRow compatible.overlap inWritten sub active before).trans
      (expanded_line written member sub active after)

private theorem resultCore_exact {cap : Checked d} {rows : List (RawRow d)} {box : NativeBox d}
    (written : Presented cap rows box) (allowed : Cofibrations.original.allows box.extent) :
    quote (resultCore cap rows (emitted_compatible written)).property = FreeChosenCircle.kan.compose box allowed :=
  (FreeChosenCircle.written_hcomp cap.property (emit_typed (expand rows)) (emitted_compatible written)).trans
    (FreeChosenCircle.kan.compose_equal (writtenBox_exact written) _ _)

abbrev FreeInput (d : Nat) := RawBox FreeChosenCircleFormation.comparison.language baseLanguage d

private def freeRows (raw : FreeInput d) : List (RawRow d) :=
  raw.rows.map fun row => (row.guard, row.line)

private def rowsOf (raw : Input d) : List (RawRow d) :=
  raw.rows.map fun row => (row.guard, row.line)

private abbrev certifiedFree {raw : FreeInput d}
    (valid : RawBox.Valid FreeChosenCircleFormation.comparison.over raw) :
    RawBox.Checked FreeChosenCircleFormation.comparison.over raw :=
  raw.certify FreeChosenCircleFormation.comparison.over
    ((raw.check_iff FreeChosenCircleFormation.comparison.over).mpr valid)

private noncomputable abbrev certified {raw : Input d} (valid : RawBox.Valid codes.projection raw) :
    RawBox.Checked codes.projection raw := raw.certify codes.projection ((raw.check_iff codes.projection).mpr valid)

private theorem freePresented {raw : FreeInput d} (valid : RawBox.Valid FreeChosenCircleFormation.comparison.over raw) :
    Presented raw.cap (freeRows raw) (certifiedFree valid).box where
  cap_exact := (certifiedFree valid).cap_exact
  extent_exact sub := (certifiedFree valid).extent_exact sub |>.trans (by
    constructor
    · rintro ⟨row, found, onRow⟩
      exact ⟨(row.guard, row.line), List.mem_map_of_mem found, onRow⟩
    · rintro ⟨row, found, onRow⟩
      obtain ⟨source, member, rfl⟩ := List.mem_map.mp found
      exact ⟨source, member, onRow⟩)
  row_exact sub active _ found onRow := by
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp found
    exact (certifiedFree valid).row_exact sub active source member onRow

private theorem displayedPresented {raw : Input d} (valid : RawBox.Valid codes.projection raw) :
    Presented raw.cap (rowsOf raw) (unpackBox (certified valid).box) where
  cap_exact := congrArg unpack.apply (certified valid).cap_exact
  extent_exact sub := (certified valid).extent_exact sub |>.trans (by
    constructor
    · rintro ⟨row, found, onRow⟩
      exact ⟨(row.guard, row.line), List.mem_map_of_mem found, onRow⟩
    · rintro ⟨row, found, onRow⟩
      obtain ⟨source, member, rfl⟩ := List.mem_map.mp found
      exact ⟨source, member, onRow⟩)
  row_exact sub active _ found onRow := by
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp found
    exact congrArg unpack.apply ((certified valid).row_exact sub active source member onRow)

/-- Executable reification on the actual free Circle, for any accepted
finite raw box with arbitrary original CCHM guards. -/
def freeResult (raw : FreeInput d) (valid : RawBox.Valid FreeChosenCircleFormation.comparison.over raw) : Checked d :=
  resultCore raw.cap (freeRows raw) (emitted_compatible (freePresented valid))

theorem freeResult_exact (raw : FreeInput d) (valid : RawBox.Valid FreeChosenCircleFormation.comparison.over raw) :
    quote (freeResult raw valid).property = FreeChosenCircle.kan.compose (certifiedFree valid).box
      (certifiedFree valid).allowed :=
  resultCore_exact (freePresented valid) _

/-- Check a finite raw box and return the native written result. This
entry point can run without constructing a semantic family value. -/
def freeInfer (raw : FreeInput d) : Option (Checked d) :=
  if check : raw.check FreeChosenCircleFormation.comparison.over = true then
    some (freeResult raw ((raw.check_iff FreeChosenCircleFormation.comparison.over).mp check))
  else none

theorem freeInfer_accepted (raw : FreeInput d) :
    (freeInfer raw).isSome = true ↔ RawBox.Valid FreeChosenCircleFormation.comparison.over raw := by
  unfold freeInfer
  split
  · rename_i accepted
    exact ⟨fun _ => (raw.check_iff FreeChosenCircleFormation.comparison.over).mp accepted, fun _ => rfl⟩
  · rename_i rejected
    exact ⟨fun impossible => Bool.noConfusion impossible,
      fun valid => (rejected ((raw.check_iff FreeChosenCircleFormation.comparison.over).mpr valid)).elim⟩

theorem freeInfer_exact (raw : FreeInput d)
    (valid : RawBox.Valid FreeChosenCircleFormation.comparison.over raw) :
    (freeInfer raw).map (fun code => quote code.property) =
      some (FreeChosenCircle.kan.compose (certifiedFree valid).box (certifiedFree valid).allowed) := by
  unfold freeInfer
  rw [dite_eq_left ((raw.check_iff FreeChosenCircleFormation.comparison.over).mpr valid)]
  exact congrArg some (freeResult_exact raw valid)

/-- Executable reflection of native chosen composition in the checked
display, retaining the supplied cap and whole original side lines. -/
def result (raw : Input d) (valid : RawBox.Valid codes.projection raw) : Checked d :=
  resultCore raw.cap (rowsOf raw) (emitted_compatible (displayedPresented valid))

theorem result_exact (raw : Input d) (valid : RawBox.Valid codes.projection raw) :
    codes.denote (result raw valid) = type.kan.compose (certified valid).box (certified valid).allowed :=
  congrArg pack.apply (resultCore_exact (displayedPresented valid) _)

def kernel : Kernel codes where
  result := result
  result_exact := result_exact

noncomputable abbrev family : ComposedKanInference.Family where
  context := baseLanguage
  type := type
  formation := .given type
  codes := codes
  kernel := kernel

private def compoundWall : FreeInput 2 :=
  ⟨(), atom .base, [⟨.join (.literal 0 true) (.literal 1 false), atom (.loop (.literal 0 true))⟩]⟩

private def compoundProbe (first next : Bool) : CubeSub 2 0 :=
  fun name => if (if name.val = 0 then first else next) then .top else .bottom

private def compoundDepth (first next : Bool) : Option Nat :=
  (freeInfer compoundWall).map fun result => FreeChosenCirclePoints.code
    (FreeChosenCircle.substitute (quote result.property) (compoundProbe first next))

#guard compoundDepth true true == some 0
#guard compoundDepth false false == some 0
#guard compoundDepth false true == some 1

namespace MixedExample

open ComposedKanInference.NestedSystems (Expr)
open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr Environment)

private noncomputable def source : OpenExpr [family] family 1 :=
  .compose () (.cut (.var .here) (.var .here)) (.cons (.literal 0 true) (.var .here) .nil)

private noncomputable def rejected : OpenExpr [family] family 1 :=
  .compose () (.cut (.var .here) (.var .here))
    (.cons .top (.closed (.ordinary (.given (atom (.loop (.literal 1 true)))))) .nil)

private noncomputable def environment : Environment [family] 1 :=
  Environment.extend (Γ := []) (fun {_} name => nomatch name)
    (.ordinary (.given (atom (.base : CircleAtom 1))) : Expr family 1)

private def reverse : CubeSub 1 1 := fun name => .literal name false

private noncomputable def readDepth (sub : CubeSub 1 0) : Option Nat :=
  (source.inferAt environment sub).map (fun code => FreeChosenCirclePoints.code (quote code.property))

theorem on_guard : readDepth (CubeSub.close true) = some 0 := by cbv
theorem off_guard : readDepth (CubeSub.close false) = some 1 := by cbv
theorem reversed_guard : readDepth (reverse.thenDo (CubeSub.close false)) = some 0 := by cbv
theorem reversed_off_guard : readDepth (reverse.thenDo (CubeSub.close true)) = some 1 := by cbv
theorem rejects_wrong_lower : rejected.inferAt environment CubeSub.identity = none := by rfl

/-- The open source shares checking, compilation, and the principal cut
relation over the native chosen Circle. -/
theorem normalizes_after_sign_change {code : family.Code 1}
    (accepted : source.inferAt environment reverse = some code) :
    source.normalAt environment reverse = some (.given code) ∧
      ∃ checked, (source.instantiate environment).elaborate reverse = some checked ∧
        checked.program.CutSteps (.given code) :=
  source.normalAt_exact environment reverse accepted

end MixedExample

end NatCubical.Glue.Sections.FreeChosenCircleFamily
