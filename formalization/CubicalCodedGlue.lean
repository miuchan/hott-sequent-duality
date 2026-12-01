import CubicalLineEquivalence

namespace NatCubical.Glue

/-- The partial types belong to the selected inner face at each
    position. Only a whole-line witness may expose them at every position. -/
structure CodedLine (ends : Endpoints I) where
  base : I → Type u
  face : I → Bool
  code : (i : I) → GlueCode ends (base i) (face i)
  whole : Bool
  exposed : whole = true → ∀ i, face i = true

def CodedLine.partFamily {ends : Endpoints I} (line : CodedLine ends) (whole : line.whole = true) :
    I → Type u :=
  fun i => (line.code i).part (line.exposed whole i)

structure CodedBox {ends : Endpoints I} (line : CodedLine ends) (exterior : Bool) where
  cap : (line.code ends.zero).readType
  side : exterior = true → (i : I) → (line.code i).readType
  lower : ∀ visible, side visible ends.zero = cap

namespace CodedBox

variable {I : Type w} {ends : Endpoints I} {line : CodedLine.{u, w} ends} {exterior : Bool}
variable (box : CodedBox line exterior)

def capValue : (line.code ends.zero).Value :=
  (line.code ends.zero).restore box.cap

def sideValue (visible : exterior = true) (i : I) : (line.code i).Value :=
  (line.code i).restore (box.side visible i)

theorem sideValue_lower (visible : exterior = true) : box.sideValue visible ends.zero = box.capValue :=
  congrArg (line.code ends.zero).restore (box.lower visible)

def baseWall (visible : exterior = true) : DependentSide ends line.base box.capValue.total :=
  ⟨fun i => (box.sideValue visible i).total, congrArg GlueCode.Value.total (box.sideValue_lower visible)⟩

def partCap (whole : line.whole = true) : line.partFamily whole ends.zero :=
  box.capValue.piece (line.exposed whole ends.zero)

def partWall (whole : line.whole = true) (visible : exterior = true) :
    DependentSide ends (line.partFamily whole) (box.partCap whole) :=
  ⟨fun i => (box.sideValue visible i).piece (line.exposed whole i),
    congrArg (fun value => value.piece (line.exposed whole ends.zero)) (box.sideValue_lower visible)⟩

def baseComposite (baseKan : DependentKan ends line.base) : line.base ends.one :=
  baseKan.compose exterior box.capValue.total box.baseWall

def partFill (whole : line.whole = true) (members : LineFilling ends (line.partFamily whole)) :
    (i : I) → line.partFamily whole i :=
  members.fill exterior (box.partCap whole) (box.partWall whole)

def preservationInput (whole : line.whole = true) (members : LineFilling ends (line.partFamily whole)) :
    PreservationInput ends line.base exterior where
  cap := box.capValue.total
  baseSide := box.baseWall
  image :=
    ⟨fun i => ((line.code i).equivalence (line.exposed whole i)).forward (box.partFill whole members i), by
      unfold partFill
      rw [members.lower]
      exact (box.capValue.boundary (line.exposed whole ends.zero)).symm⟩
  onSide visible i := by
    change (box.sideValue visible i).total =
      ((line.code i).equivalence (line.exposed whole i)).forward (box.partFill whole members i)
    unfold partFill
    rw [members.side _ _ _ visible i]
    exact (box.sideValue visible i).boundary (line.exposed whole i)

structure Operations (box : CodedBox line exterior) where
  base : DependentKan ends line.base
  members : (whole : line.whole = true) → LineFilling ends (line.partFamily whole)
  fibre : (upper : line.face ends.one = true) →
    HomogeneousKan ends (Fibre ends ((line.code ends.one).equivalence upper).forward (box.baseComposite base))
  correction : HomogeneousKan ends (line.base ends.one)

def exposedSide (upper : line.face ends.one = true) (visible : exterior = true) :
    Pair (line.base ends.one) ((line.code ends.one).part upper) true ((line.code ends.one).equivalence upper).forward :=
  ⟨(box.sideValue visible ends.one).total, fun _ => (box.sideValue visible ends.one).piece upper,
    fun _ => (box.sideValue visible ends.one).boundary upper⟩

def correctionInput [DecidableEq I] (ops : box.Operations) (distinct : ends.zero ≠ ends.one)
    (upper : line.face ends.one = true) :
    CorrectionInput ends (line.base ends.one) ((line.code ends.one).part upper)
      true line.whole exterior ((line.code ends.one).equivalence upper).forward where
  baseComposite := box.baseComposite ops.base
  upperSide := box.exposedSide upper
  baseOnSide visible := ops.base.full _ _ _ visible
  wholeToUpper _ := rfl
  partialComposite whole := box.partFill whole (ops.members whole) ends.one
  preservation whole := (box.preservationInput whole (ops.members whole)).segment ops.base distinct
  partialOnSide whole visible := (ops.members whole).side _ _ _ visible ends.one
  preservationOnSide whole visible j := (box.preservationInput whole (ops.members whole)).value_on_exterior ops.base visible j
  equivalent _ := ((line.code ends.one).equivalence upper).fibres

def correctionWall (baseKan : DependentKan ends line.base) (visible : exterior = true) :
    Side ends (box.baseComposite baseKan) :=
  (Segment.constant (baseKan.full _ _ _ visible)).toSide

def output [DecidableEq I] (ops : box.Operations) (distinct : ends.zero ≠ ends.one) :
    (line.code ends.one).Value :=
  if upper : line.face ends.one = true then
    let result := (box.correctionInput ops distinct upper).run (fun _ => ops.fibre upper) ops.correction
    ⟨result.base, fun _ => result.part rfl, fun _ => result.agrees rfl⟩
  else
    ⟨ops.correction.compose exterior (box.baseComposite ops.base) (box.correctionWall ops.base),
      fun impossible => (upper impossible).elim, fun impossible => (upper impossible).elim⟩

private theorem value_eq {code : GlueCode ends base face} {left right : code.Value}
    (total : left.total = right.total) (pieces : ∀ h, left.piece h = right.piece h) : left = right := by
  cases left
  cases right
  rw [GlueCode.Value.mk.injEq]
  exact ⟨total, funext pieces⟩

theorem output_full_exterior [DecidableEq I] (ops : box.Operations) (distinct : ends.zero ≠ ends.one)
    (visible : exterior = true) : box.output ops distinct = box.sideValue visible ends.one := by
  apply value_eq
  · by_cases upper : line.face ends.one = true
    · simp only [output, dite_eq_left upper]
      exact congrArg Pair.base
        ((box.correctionInput ops distinct upper).run_full_exterior (fun _ => ops.fibre upper) ops.correction visible)
    · simp only [output, dite_eq_right upper]
      exact (ops.correction.full exterior _ _ visible).trans (ops.base.full exterior _ _ visible)
  · intro upper
    simp only [output, dite_eq_left upper]
    exact congrArg (fun pair => pair.part rfl)
      ((box.correctionInput ops distinct upper).run_full_exterior (fun _ => ops.fibre upper) ops.correction visible)

theorem output_full_whole_line [DecidableEq I] (ops : box.Operations) (distinct : ends.zero ≠ ends.one)
    (whole : line.whole = true) :
    (box.output ops distinct).piece (line.exposed whole ends.one) = box.partFill whole (ops.members whole) ends.one := by
  have upper := line.exposed whole ends.one
  simp only [output, dite_eq_left upper]
  exact (box.correctionInput ops distinct upper).run_full_whole_line (fun _ => ops.fibre upper) ops.correction whole

/-- Compute in the decoded family of the actual upper code. -/
def compose [DecidableEq I] (ops : box.Operations) (distinct : ends.zero ≠ ends.one) :
    (line.code ends.one).readType :=
  (box.output ops distinct).readback

theorem compose_full_exterior [DecidableEq I] (ops : box.Operations) (distinct : ends.zero ≠ ends.one)
    (visible : exterior = true) : box.compose ops distinct = box.side visible ends.one := by
  unfold compose
  rw [box.output_full_exterior ops distinct visible]
  exact (line.code ends.one).readback_restore (box.side visible ends.one)

end CodedBox

open BoundSides (Profile Covers coversB coversB_iff signed)

/-- An individual side supplies an actual code line at every chart
    forcing its face, at the base code appropriate to that chart. -/
structure UniverseRow (ends : Endpoints I) (base : Profile d → Type u) where
  face : Profile d
  line : (chart : Profile d) → Covers chart face → PresentedCodeLine ends (base chart)

structure UniverseSystem (ends : Endpoints I) (base : Profile d → Type u) where
  rows : List (UniverseRow ends base)
  agrees : ∀ chart, CCHMGeometry.Consistent (signed chart) →
    ∀ left ∈ rows, ∀ right ∈ rows, ∀ (hl : Covers chart left.face) (hr : Covers chart right.face),
      left.line chart hl = right.line chart hr

namespace UniverseSystem

variable {I : Type w} {ends : Endpoints I} {base : Profile d → Type u}
variable (system : UniverseSystem ends base)

def choose (chart : Profile d) : Option (UniverseRow ends base) :=
  system.rows.find? (fun row => coversB chart row.face)

def extent (chart : Profile d) : Bool :=
  (system.choose chart).isSome

theorem extent_iff (chart : Profile d) :
    system.extent chart = true ↔ ∃ row ∈ system.rows, Covers chart row.face := by
  simp only [extent, choose, ← coversB_iff, ← List.find?_isSome]

private theorem get_choice (chart : Profile d) (active : system.extent chart = true) :
    system.choose chart = some ((system.choose chart).get active) :=
  (Option.some_get active).symm

private theorem chosen_visible (chart : Profile d) (active : system.extent chart = true) :
    Covers chart ((system.choose chart).get active).face := by
  apply (coversB_iff _ _).mp
  exact List.find?_some (p := fun row : UniverseRow ends base => coversB chart row.face)
    (system.get_choice chart active)

def selectedLine (chart : Profile d) (active : system.extent chart = true) : PresentedCodeLine ends (base chart) :=
  ((system.choose chart).get active).line chart (system.chosen_visible chart active)

theorem selectedLine_agrees (chart : Profile d) (valid : CCHMGeometry.Consistent (signed chart))
    (active : system.extent chart = true) (row : UniverseRow ends base) (member : row ∈ system.rows)
    (visible : Covers chart row.face) : system.selectedLine chart active = row.line chart visible :=
  system.agrees chart valid _ (List.mem_of_find?_eq_some (system.get_choice chart active)) row member
    (system.chosen_visible chart active) visible

def compose [DecidableEq I] (chart : Profile d) (connection : Connection ends.reverse) (reverse : Reversal ends) :
    GlueCode ends (base chart) (system.extent chart) :=
  composeUniverse ends (base chart) (system.extent chart) (system.selectedLine chart) connection reverse

theorem compose_full_row [DecidableEq I] (chart : Profile d) (valid : CCHMGeometry.Consistent (signed chart))
    (connection : Connection ends.reverse) (reverse : Reversal ends)
    (row : UniverseRow ends base) (member : row ∈ system.rows) (visible : Covers chart row.face) :
    (system.compose chart connection reverse).readType = (row.line chart visible).family ends.one := by
  have active := (system.extent_iff chart).mpr ⟨row, member, visible⟩
  exact (composeUniverse_full ends _ _ connection reverse active).trans
    (congrArg (fun side : PresentedCodeLine ends (base chart) => side.family ends.one)
      (system.selectedLine_agrees chart valid active row member visible))

end UniverseSystem

namespace Examples

private def ends : Endpoints Bool := ⟨false, true⟩

private theorem distinct : ends.zero ≠ ends.one := by decide

private def join : Connection ends.reverse where
  meet := (· || ·)
  distinct := by decide
  zero_left i := by cases i <;> rfl
  zero_right i := by cases i <;> rfl
  one_left i := by cases i <;> rfl
  one_right i := by cases i <;> rfl

private def reversal : Reversal ends :=
  ⟨Bool.not, rfl, rfl, fun i => by cases i <;> rfl⟩

private def memberLine : PresentedCodeLine ends Bool :=
  ⟨fun _ => Bool,
    ⟨LineFilling.twoEndpoints ends distinct Bool.not, LineFilling.twoEndpoints ends.reverse (by decide) Bool.not⟩,
    rfl⟩

private def universeRow : UniverseRow ends (fun _ : Profile 1 => Bool) :=
  ⟨[(0, true)], fun _ _ => memberLine⟩

private def universeSides : UniverseSystem ends (fun _ : Profile 1 => Bool) :=
  ⟨[universeRow], by
    intro chart valid left first right second visibleLeft visibleRight
    simp only [List.mem_singleton] at first second
    subst left
    subst right
    rfl⟩

private def upperOnly : CodedLine ends where
  base := fun _ => Bool
  face i := universeSides.extent [(0, i)]
  code i := universeSides.compose [(0, i)] join reversal
  whole := false
  exposed impossible := by cases impossible

private def packedCap : (upperOnly.code false).readType :=
  ⟨false, (fun impossible => by cases impossible), (fun impossible => by cases impossible)⟩

private def exteriorBox : CodedBox upperOnly true where
  cap := packedCap
  side _ i := by
    cases i
    · exact packedCap
    · exact true
  lower _ := rfl

private def operations : exteriorBox.Operations where
  base := (LineFilling.twoEndpoints ends distinct id).kan
  members impossible := by cases impossible
  fibre _ := (LineFilling.twoEndpoints ends distinct id).kan.homogeneous
  correction := (LineFilling.twoEndpoints ends distinct id).kan.homogeneous

-- Run the Glue rule using the actual equivalence generated by the
-- universe compiler on the upper face.
#guard (exteriorBox.compose operations distinct : Bool)
#guard !((exteriorBox.output operations distinct).total)

private def wholeLine : CodedLine ends where
  base := fun _ => Bool
  face := fun _ => true
  code _ := composeUniverse ends Bool true (fun _ => memberLine) join reversal
  whole := true
  exposed _ _ := rfl

private def uniformBox : CodedBox wholeLine false where
  cap := true
  side impossible := by cases impossible
  lower impossible := by cases impossible

private def uniformOperations : uniformBox.Operations where
  base := (LineFilling.twoEndpoints ends distinct id).kan
  members _ := LineFilling.twoEndpoints ends distinct id
  fibre _ := (LineFilling.twoEndpoints ends distinct id).kan.homogeneous
  correction := (LineFilling.twoEndpoints ends distinct id).kan.homogeneous

#guard (uniformBox.compose uniformOperations distinct : Bool)
#guard !((uniformBox.output uniformOperations distinct).total)

private def properLine : CodedLine ends where
  base := fun _ => Bool
  face := fun _ => false
  code _ := composeUniverse ends Bool false (fun impossible => by cases impossible) join reversal
  whole := false
  exposed impossible := by cases impossible

private def properBox : CodedBox properLine false where
  cap := ⟨true, (fun impossible => by cases impossible), (fun impossible => by cases impossible)⟩
  side impossible := by cases impossible
  lower impossible := by cases impossible

private def properOperations : properBox.Operations where
  base := (LineFilling.twoEndpoints ends distinct id).kan
  members impossible := by cases impossible
  fibre impossible := by cases impossible
  correction := (LineFilling.twoEndpoints ends distinct Bool.not).kan.homogeneous

-- With both faces absent the final, empty-side correction still runs.
#guard !(properBox.compose properOperations distinct).total

end Examples

end NatCubical.Glue
