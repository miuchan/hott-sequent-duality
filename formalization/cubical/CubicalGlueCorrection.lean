import NatBoundCheck

namespace NatCubical.Glue

structure Endpoints (I : Type u) where
  zero : I
  one : I

structure Segment (ends : Endpoints I) {A : Type u} (start finish : A) where
  value : I → A
  lower : value ends.zero = start
  upper : value ends.one = finish

def Segment.constant {ends : Endpoints I} {A : Type u} {start finish : A}
    (same : start = finish) : Segment ends start finish :=
  ⟨fun _ => start, rfl, same⟩

theorem Segment.eq_of_values {ends : Endpoints I} {A : Type u} {start finish : A}
    {left right : Segment ends start finish} (same : ∀ i, left.value i = right.value i) :
    left = right := by
  cases left
  cases right
  simp only [Segment.mk.injEq]
  exact funext same

structure Side (ends : Endpoints I) {A : Type u} (cap : A) where
  value : I → A
  lower : value ends.zero = cap

def Segment.toSide {ends : Endpoints I} {A : Type u} {cap finish : A}
    (path : Segment ends cap finish) : Side ends cap :=
  ⟨path.value, path.lower⟩

/-- A checked homogeneous composition operation at the given chart.
    In the Glue correction it is used at the base and at an actual fibre. -/
structure HomogeneousKan (ends : Endpoints I) (A : Type u) where
  compose : (extent : Bool) → (cap : A) → (extent = true → Side ends cap) → A
  full : ∀ extent cap wall (holds : extent = true), compose extent cap wall = (wall holds).value ends.one

structure Contraction (ends : Endpoints I) (A : Type u) where
  centre : A
  toPoint : (value : A) → Segment ends centre value

structure Pair (A : Type u) (T : Type v) (face : Bool) (forward : T → A) where
  base : A
  part : face = true → T
  agrees : ∀ holds, base = forward (part holds)

theorem Pair.eq_of_components {A : Type u} {T : Type v} {face : Bool} {forward : T → A}
    {left right : Pair A T face forward} (bases : left.base = right.base)
    (parts : ∀ holds, left.part holds = right.part holds) : left = right := by
  cases left
  cases right
  simp only [Pair.mk.injEq]
  exact ⟨bases, funext parts⟩

abbrev Fibre (ends : Endpoints I) {A : Type u} {T : Type v} (forward : T → A) (base : A) :=
  Σ part : T, Segment ends base (forward part)

theorem Fibre.eq_of_fields {ends : Endpoints I} {A : Type u} {T : Type v}
    {forward : T → A} {base : A} {left right : Fibre ends forward base}
    (parts : left.1 = right.1) (paths : ∀ i, left.2.value i = right.2.value i) : left = right := by
  cases left
  cases right
  cases parts
  congr 1
  exact Segment.eq_of_values paths

private theorem leftGuard {left right : Bool} (active : left = true) : left || right = true := by
  simp [active]

private theorem rightGuard {left right : Bool} (active : right = true) : left || right = true := by
  simp [active]

private theorem otherGuard {left right : Bool} (combined : left || right = true) (off : left ≠ true) :
    right = true := by cases left <;> cases right <;> simp_all

/-- Upper data of the CCHM Glue formula. The preservation segment compares
    the base composition to the image of the part composition on the
    face on which the glued type is exposed throughout the line. -/
structure CorrectionInput (ends : Endpoints I) (A : Type u) (T : Type v)
    (upperFace wholeLine exterior : Bool) (forward : T → A) where
  baseComposite : A
  upperSide : exterior = true → Pair A T upperFace forward
  baseOnSide : ∀ holds, baseComposite = (upperSide holds).base
  wholeToUpper : wholeLine = true → upperFace = true
  partialComposite : wholeLine = true → T
  preservation : (whole : wholeLine = true) → Segment ends baseComposite (forward (partialComposite whole))
  partialOnSide : ∀ whole exterior, partialComposite whole = (upperSide exterior).part (wholeToUpper whole)
  preservationOnSide : ∀ whole (_ : exterior = true) i, (preservation whole).value i = baseComposite
  equivalent : upperFace = true → (value : A) → Contraction ends (Fibre ends forward value)

namespace CorrectionInput

variable {I : Type w} {ends : Endpoints I} {A : Type u} {T : Type v}
variable {upperFace wholeLine exterior : Bool} {forward : T → A}
variable (input : CorrectionInput ends A T upperFace wholeLine exterior forward)

def uniformPiece (whole : wholeLine = true) : Fibre ends forward input.baseComposite :=
  ⟨input.partialComposite whole, input.preservation whole⟩

def exteriorPiece (visible : exterior = true) (upper : upperFace = true) :
    Fibre ends forward input.baseComposite :=
  ⟨(input.upperSide visible).part upper, Segment.constant
    ((input.baseOnSide visible).trans ((input.upperSide visible).agrees upper))⟩

theorem pieces_agree (whole : wholeLine = true) (visible : exterior = true) (upper : upperFace = true) :
    input.uniformPiece whole = input.exteriorPiece visible upper := by
  apply Fibre.eq_of_fields
  · exact input.partialOnSide whole visible
  · exact input.preservationOnSide whole visible

def piece (upper : upperFace = true) (holds : wholeLine || exterior = true) : Fibre ends forward input.baseComposite :=
  if whole : wholeLine = true then input.uniformPiece whole
  else input.exteriorPiece (otherGuard holds whole) upper

theorem piece_uniform (upper : upperFace = true) (whole : wholeLine = true) :
    input.piece upper (leftGuard (right := exterior) whole) = input.uniformPiece whole := by
  simp [piece, whole]

theorem piece_exterior (upper : upperFace = true) (visible : exterior = true) :
    input.piece upper (rightGuard (left := wholeLine) visible) = input.exteriorPiece visible upper := by
  by_cases whole : wholeLine = true
  · simpa [piece, whole] using input.pieces_agree whole visible upper
  · simp [piece, whole]

def fibreWall (upper : upperFace = true) (holds : wholeLine || exterior = true) :
    Side ends (input.equivalent upper input.baseComposite).centre :=
  ((input.equivalent upper input.baseComposite).toPoint (input.piece upper holds)).toSide

/-- Run the fibre composition from the centre of the actual contraction. -/
def extendFibre (kan : upperFace = true → HomogeneousKan ends (Fibre ends forward input.baseComposite))
    (upper : upperFace = true) : Fibre ends forward input.baseComposite :=
  (kan upper).compose (wholeLine || exterior) (input.equivalent upper input.baseComposite).centre
    (input.fibreWall upper)

theorem extendFibre_uniform (kan : upperFace = true → HomogeneousKan ends (Fibre ends forward input.baseComposite))
    (upper : upperFace = true) (whole : wholeLine = true) :
    input.extendFibre kan upper = input.uniformPiece whole := by
  let holds : wholeLine || exterior = true := leftGuard whole
  exact ((kan upper).full _ _ _ holds).trans
    (((input.equivalent upper input.baseComposite).toPoint (input.piece upper holds)).upper.trans
      (input.piece_uniform upper whole))

theorem extendFibre_exterior (kan : upperFace = true → HomogeneousKan ends (Fibre ends forward input.baseComposite))
    (upper : upperFace = true) (visible : exterior = true) :
    input.extendFibre kan upper = input.exteriorPiece visible upper := by
  let holds : wholeLine || exterior = true := rightGuard visible
  exact ((kan upper).full _ _ _ holds).trans
    (((input.equivalent upper input.baseComposite).toPoint (input.piece upper holds)).upper.trans
      (input.piece_exterior upper visible))

def correctionWall (kan : upperFace = true → HomogeneousKan ends (Fibre ends forward input.baseComposite))
    (holds : upperFace || exterior = true) : Side ends input.baseComposite :=
  if upper : upperFace = true then (input.extendFibre kan upper).2.toSide
  else (Segment.constant (ends := ends) (input.baseOnSide (otherGuard holds upper))).toSide

def correctBase (fibreKan : upperFace = true → HomogeneousKan ends (Fibre ends forward input.baseComposite))
    (baseKan : HomogeneousKan ends A) : A :=
  baseKan.compose (upperFace || exterior) input.baseComposite (input.correctionWall fibreKan)

theorem correctBase_on_upper (fibreKan : upperFace = true → HomogeneousKan ends (Fibre ends forward input.baseComposite))
    (baseKan : HomogeneousKan ends A) (upper : upperFace = true) :
    input.correctBase fibreKan baseKan = forward (input.extendFibre fibreKan upper).1 := by
  let holds : upperFace || exterior = true := leftGuard upper
  have computed := baseKan.full _ _ (input.correctionWall fibreKan) holds
  unfold correctBase
  refine computed.trans ?_
  simp only [correctionWall, dite_eq_left upper, Segment.toSide]
  exact (input.extendFibre fibreKan upper).2.upper

theorem correctBase_on_exterior (fibreKan : upperFace = true → HomogeneousKan ends (Fibre ends forward input.baseComposite))
    (baseKan : HomogeneousKan ends A) (visible : exterior = true) :
    input.correctBase fibreKan baseKan = (input.upperSide visible).base := by
  let holds : upperFace || exterior = true := rightGuard visible
  refine (baseKan.full _ _ (input.correctionWall fibreKan) holds).trans ?_
  by_cases upper : upperFace = true
  · simp only [correctionWall, dite_eq_left upper, Segment.toSide]
    exact (congrArg (fun value : Fibre ends forward input.baseComposite => value.2.value ends.one)
      (input.extendFibre_exterior fibreKan upper visible)).trans (input.baseOnSide visible)
  · simp only [correctionWall, dite_eq_right upper, Segment.toSide, Segment.constant]
    exact input.baseOnSide visible

def run (fibreKan : upperFace = true → HomogeneousKan ends (Fibre ends forward input.baseComposite))
    (baseKan : HomogeneousKan ends A) : Pair A T upperFace forward :=
  ⟨input.correctBase fibreKan baseKan, fun upper => (input.extendFibre fibreKan upper).1,
    fun upper => input.correctBase_on_upper fibreKan baseKan upper⟩

theorem run_full_exterior (fibreKan : upperFace = true → HomogeneousKan ends (Fibre ends forward input.baseComposite))
    (baseKan : HomogeneousKan ends A) (visible : exterior = true) :
    input.run fibreKan baseKan = input.upperSide visible := by
  apply Pair.eq_of_components (input.correctBase_on_exterior fibreKan baseKan visible)
  intro upper
  exact congrArg Sigma.fst (input.extendFibre_exterior fibreKan upper visible)

theorem run_full_whole_line (fibreKan : upperFace = true → HomogeneousKan ends (Fibre ends forward input.baseComposite))
    (baseKan : HomogeneousKan ends A) (whole : wholeLine = true) :
    (input.run fibreKan baseKan).part (input.wholeToUpper whole) = input.partialComposite whole :=
  congrArg Sigma.fst (input.extendFibre_uniform fibreKan (input.wholeToUpper whole) whole)

end CorrectionInput

structure DependentSide (ends : Endpoints I) (A : I → Type u) (cap : A ends.zero) where
  value : (i : I) → A i
  lower : value ends.zero = cap

structure DependentKan (ends : Endpoints I) (A : I → Type u) where
  compose : (extent : Bool) → (cap : A ends.zero) → (extent = true → DependentSide ends A cap) → A ends.one
  full : ∀ extent cap wall (holds : extent = true), compose extent cap wall = (wall holds).value ends.one

def DependentKan.homogeneous {ends : Endpoints I} {A : Type u} (kan : DependentKan ends (fun _ => A)) :
    HomogeneousKan ends A where
  compose extent cap wall :=
    kan.compose extent cap (fun active => ⟨(wall active).value, (wall active).lower⟩)
  full extent cap wall active :=
    kan.full extent cap (fun shown => ⟨(wall shown).value, (wall shown).lower⟩) active

private theorem DependentKan.sameExtent {ends : Endpoints I} {A : I → Type u} (kan : DependentKan ends A)
    {first second : Bool} (same : first = second) (cap : A ends.zero)
    (old : first = true → DependentSide ends A cap) (next : second = true → DependentSide ends A cap)
    (agrees : ∀ active, old active = next (same ▸ active)) :
    kan.compose first cap old = kan.compose second cap next := by
  cases same
  exact congrArg (kan.compose first cap) (funext agrees)

/-- The image of the partial fill, with its lower and exterior equations
    in the actual base family. -/
structure PreservationInput (ends : Endpoints I) (A : I → Type u) (exterior : Bool) where
  cap : A ends.zero
  baseSide : exterior = true → DependentSide ends A cap
  image : DependentSide ends A cap
  onSide : ∀ visible i, (baseSide visible).value i = image.value i

namespace PreservationInput

variable {I : Type w} {ends : Endpoints I} {A : I → Type u} {exterior : Bool}
variable (input : PreservationInput ends A exterior) [DecidableEq I]

private def wall (j : I) (_active : exterior || decide (j = ends.one) = true) : DependentSide ends A input.cap :=
  if visible : exterior = true then input.baseSide visible else input.image

def value (kan : DependentKan ends A) (j : I) : A ends.one :=
  kan.compose (exterior || decide (j = ends.one)) input.cap (input.wall j)

def segment (kan : DependentKan ends A) (distinct : ends.zero ≠ ends.one) :
    Segment ends (kan.compose exterior input.cap input.baseSide) (input.image.value ends.one) where
  value := input.value kan
  lower := by
    unfold value
    have guards : (exterior || decide (ends.zero = ends.one)) = exterior := by simp [distinct]
    apply kan.sameExtent guards
    intro visible
    simp [wall, (guards ▸ visible : exterior = true)]
  upper := by
    unfold value
    have active : exterior || decide (ends.one = ends.one) = true := by simp
    refine (kan.full _ _ _ active).trans ?_
    by_cases visible : exterior = true
    · simp only [wall, dite_eq_left visible]
      exact input.onSide visible ends.one
    · simp [wall, visible]

theorem value_on_exterior (kan : DependentKan ends A) (visible : exterior = true) (j : I) :
    input.value kan j = kan.compose exterior input.cap input.baseSide := by
  unfold value
  refine (kan.full _ _ _ (leftGuard visible)).trans ?_
  simp only [wall, dite_eq_left visible]
  exact (kan.full _ _ _ visible).symm

end PreservationInput

/-- Inputs to the preservation stage. The fill of the partial side is
    used only when its type is exposed along the whole line. -/
structure LineInput (ends : Endpoints I) (A : I → Type u) (T : I → Type v)
    (upperFace wholeLine exterior : Bool) (forward : ∀ i, T i → A i) where
  baseCap : A ends.zero
  baseSide : exterior = true → DependentSide ends A baseCap
  upperSide : exterior = true → Pair (A ends.one) (T ends.one) upperFace (forward ends.one)
  upperSideBase : ∀ visible, (baseSide visible).value ends.one = (upperSide visible).base
  wholeToUpper : wholeLine = true → upperFace = true
  partialFill : wholeLine = true → (i : I) → T i
  fillLower : ∀ whole, forward ends.zero (partialFill whole ends.zero) = baseCap
  fillOnSide : ∀ whole visible i, (baseSide visible).value i = forward i (partialFill whole i)
  fillUpperOnSide : ∀ whole visible, partialFill whole ends.one = (upperSide visible).part (wholeToUpper whole)
  equivalent : upperFace = true → (value : A ends.one) → Contraction ends (Fibre ends (forward ends.one) value)

namespace LineInput

variable {I : Type w} {ends : Endpoints I} {A : I → Type u} {T : I → Type v}
variable {upperFace wholeLine exterior : Bool} {forward : ∀ i, T i → A i}
variable (input : LineInput ends A T upperFace wholeLine exterior forward)
variable [DecidableEq I]

private def preservationData (whole : wholeLine = true) : PreservationInput ends A exterior :=
  ⟨input.baseCap, input.baseSide, ⟨fun i => forward i (input.partialFill whole i), input.fillLower whole⟩,
    input.fillOnSide whole⟩

private def preservedValue (kan : DependentKan ends A) (whole : wholeLine = true) (j : I) : A ends.one :=
  (input.preservationData whole).value kan j

def preservationSegment (kan : DependentKan ends A) (distinct : ends.zero ≠ ends.one) (whole : wholeLine = true) :
    Segment ends (kan.compose exterior input.baseCap input.baseSide)
      (forward ends.one (input.partialFill whole ends.one)) :=
  (input.preservationData whole).segment kan distinct

theorem preservation_on_exterior (kan : DependentKan ends A) (whole : wholeLine = true) (visible : exterior = true)
    (j : I) : input.preservedValue kan whole j = kan.compose exterior input.baseCap input.baseSide :=
  (input.preservationData whole).value_on_exterior kan visible j

/-- Run the base composition and form the preservation path by composing
    with the outer walls and the additional wall at the upper path endpoint. -/
def correctionInput (kan : DependentKan ends A) (distinct : ends.zero ≠ ends.one) :
    CorrectionInput ends (A ends.one) (T ends.one) upperFace wholeLine exterior (forward ends.one) where
  baseComposite := kan.compose exterior input.baseCap input.baseSide
  upperSide := input.upperSide
  baseOnSide visible := (kan.full _ _ _ visible).trans (input.upperSideBase visible)
  wholeToUpper := input.wholeToUpper
  partialComposite whole := input.partialFill whole ends.one
  preservation := input.preservationSegment kan distinct
  partialOnSide := input.fillUpperOnSide
  preservationOnSide whole visible i := input.preservation_on_exterior kan whole visible i
  equivalent := input.equivalent

/-- Assemble the base composition, preservation segment, fibre extension
    and final correction using the supplied component operations. -/
def composeGlue (kan : DependentKan ends A) (distinct : ends.zero ≠ ends.one)
    (fibreKan : upperFace = true → HomogeneousKan ends
      (Fibre ends (forward ends.one) (kan.compose exterior input.baseCap input.baseSide)))
    (correctionKan : HomogeneousKan ends (A ends.one)) :
    Pair (A ends.one) (T ends.one) upperFace (forward ends.one) :=
  (input.correctionInput kan distinct).run fibreKan correctionKan

theorem composeGlue_full_exterior (kan : DependentKan ends A) (distinct : ends.zero ≠ ends.one)
    (fibreKan : upperFace = true → HomogeneousKan ends
      (Fibre ends (forward ends.one) (kan.compose exterior input.baseCap input.baseSide)))
    (correctionKan : HomogeneousKan ends (A ends.one)) (visible : exterior = true) :
    input.composeGlue kan distinct fibreKan correctionKan = input.upperSide visible :=
  (input.correctionInput kan distinct).run_full_exterior fibreKan correctionKan visible

theorem composeGlue_full_whole_line (kan : DependentKan ends A) (distinct : ends.zero ≠ ends.one)
    (fibreKan : upperFace = true → HomogeneousKan ends
      (Fibre ends (forward ends.one) (kan.compose exterior input.baseCap input.baseSide)))
    (correctionKan : HomogeneousKan ends (A ends.one)) (whole : wholeLine = true) :
    (input.composeGlue kan distinct fibreKan correctionKan).part (input.wholeToUpper whole) =
      input.partialFill whole ends.one :=
  (input.correctionInput kan distinct).run_full_whole_line fibreKan correctionKan whole

end LineInput

/-- A full exposed type reads directly as its selected part. -/
def Readback (A T : Type u) (face : Bool) (forward : T → A) : Type u :=
  if face then T else Pair A T face forward

def Pair.readback {A T : Type u} {face : Bool} {forward : T → A} (value : Pair A T face forward) :
    Readback A T face forward := by
  cases face
  · exact value
  · exact value.part rfl

def restore {A T : Type u} (face : Bool) (forward : T → A)
    (value : Readback A T face forward) : Pair A T face forward := by
  cases face
  · exact value
  · exact ⟨forward value, fun _ => value, fun _ => rfl⟩

theorem restore_readback {A T : Type u} {face : Bool} {forward : T → A}
    (value : Pair A T face forward) : restore face forward value.readback = value := by
  cases face
  · rfl
  · exact Pair.eq_of_components (value.agrees rfl).symm (fun _ => rfl)

theorem readback_restore {A T : Type u} (face : Bool) (forward : T → A)
    (value : Readback A T face forward) : (restore face forward value).readback = value := by
  cases face <;> rfl

def unglue {A T : Type u} (face : Bool) (forward : T → A)
    (value : Readback A T face forward) : A :=
  (restore face forward value).base

theorem unglue_readback {A T : Type u} {face : Bool} {forward : T → A}
    (value : Pair A T face forward) : unglue face forward value.readback = value.base := by
  unfold unglue
  rw [restore_readback]

open BoundSides (Profile CubeSub Covers liftProfile signed coversB coversB_iff pullCube)

def faceHolds (face : List (Profile d)) (chart : Profile d) : Bool :=
  face.any (fun clause => coversB chart clause)

theorem faceHolds_iff (face : List (Profile d)) (chart : Profile d) :
    faceHolds face chart = true ↔ ∃ clause ∈ face, Covers chart clause := by
  simp [faceHolds, coversB_iff]

/-- Test the inner face at the upper endpoint and at the generic line
    separately, using the actual De Morgan face clauses. -/
def upperGuard (face : List (Profile (d+1))) (chart : Profile d) : Bool :=
  faceHolds (face.flatMap (pullCube (CubeSub.close true))) chart

def uniformGuard (face : List (Profile (d+1))) (chart : Profile d) : Bool :=
  faceHolds face (liftProfile chart)

private theorem signed_mem_iff (chart : Profile d) (literal : Fin d × Bool) :
    (literal.1.val, literal.2) ∈ signed chart ↔ literal ∈ chart := by
  unfold signed
  constructor
  · intro member
    obtain ⟨other, found, same⟩ := List.mem_map.mp member
    have equal : other = literal :=
      Prod.ext (Fin.ext (congrArg Prod.fst same)) (congrArg (fun value : Nat × Bool => value.2) same)
    exact equal ▸ found
  · intro member
    exact List.mem_map.mpr ⟨literal, member, rfl⟩

theorem faceHolds_formula (face : List (Profile d)) (chart : Profile d) :
    faceHolds face chart = true ↔ (CCHMGeometry.fromClauses (face.map signed)).holds (signed chart) = true := by
  rw [faceHolds_iff, CCHMGeometry.Formula.holds, CCHMGeometry.eval_fromClauses]
  simp only [List.contains_iff_mem]
  constructor
  · rintro ⟨row, found, visible⟩
    refine ⟨signed row, List.mem_map_of_mem found, ?_⟩
    intro literal member
    obtain ⟨original, belongs, rfl⟩ := List.mem_map.mp member
    exact (signed_mem_iff chart original).mpr (visible original belongs)
  · rintro ⟨row, found, visible⟩
    obtain ⟨original, belongs, rfl⟩ := List.mem_map.mp found
    refine ⟨original, belongs, ?_⟩
    intro literal member
    exact (signed_mem_iff chart literal).mp (visible _ ((signed_mem_iff original literal).mpr member))

theorem uniformGuard_quantified (face : List (Profile (d+1))) (chart : Profile d) :
    uniformGuard face chart = true ↔
      (CCHMGeometry.faceForall 0 (CCHMGeometry.fromClauses (face.map signed))).holds (signed (liftProfile chart)) = true := by
  rw [CCHMGeometry.faceForall_iff]
  have keeps : (signed (liftProfile chart)).filter (fun literal => literal.1 != 0) = signed (liftProfile chart) := by
    induction chart with
    | nil => rfl
    | cons literal rest ih =>
      simp [signed, liftProfile] at ih ⊢
      exact ih
  rw [keeps]
  exact faceHolds_formula face (liftProfile chart)

theorem uniformGuard_le_upperGuard {face : List (Profile (d+1))} {chart : Profile d}
    (held : uniformGuard face chart = true) : upperGuard face chart = true := by
  obtain ⟨clause, member, covered⟩ := (faceHolds_iff face (liftProfile chart)).mp held
  have original : pullCube (CubeSub.close true) (liftProfile chart) = [chart] := by
    rw [← CubeSub.close_fromBasic, BoundSides.pullCube_basic, BoundSides.pull_close_liftProfile]
    rfl
  obtain ⟨pulled, pulledFromClause, visible⟩ := BoundSides.pullCube_restrict (CubeSub.close true)
    covered ⟨chart, by rw [original]; exact List.mem_cons_self, fun _ member => member⟩
  exact (faceHolds_iff _ _).mpr ⟨pulled, List.mem_flatMap.mpr ⟨clause, member, pulledFromClause⟩, visible⟩

namespace Examples

-- Exposure at the top does not justify component dispatch on the whole line.
#guard upperGuard ([[(0, true)]] : List (Profile 1)) []
#guard !(uniformGuard ([[(0, true)]] : List (Profile 1)) [])
#guard uniformGuard ([[]] : List (Profile 1)) []

private def exposedPair : Pair Bool Bool true Bool.not :=
  ⟨false, fun _ => true, fun _ => rfl⟩

#guard (exposedPair.readback : Bool)
#guard !(unglue true Bool.not exposedPair.readback)

private def ends : Endpoints Bool := ⟨false, true⟩

private def visibleComposition (A : Type u) : HomogeneousKan ends A where
  compose extent cap wall := if visible : extent = true then (wall visible).value ends.one else cap
  full extent _ _ visible := by simp [visible]

private def lineData : LineInput ends (fun _ => Bool) (fun _ => Bool) true false true (fun _ => Bool.not) where
  baseCap := false
  baseSide _ := ⟨fun _ => false, rfl⟩
  upperSide _ := exposedPair
  upperSideBase _ := rfl
  wholeToUpper _ := rfl
  partialFill never := by cases never
  fillLower never := by cases never
  fillOnSide never := by cases never
  fillUpperOnSide never := by cases never
  equivalent _ value :=
    let centre : Fibre ends Bool.not value :=
      ⟨!value, Segment.constant (by cases value <;> rfl)⟩
    ⟨centre, fun point => ⟨fun i => if i then point else centre, rfl, rfl⟩⟩

private def baseExample : DependentKan ends (fun _ => Bool) where
  compose extent cap wall := if visible : extent = true then (wall visible).value ends.one else cap
  full extent _ _ visible := by simp [visible]

private def composed : Readback Bool Bool true Bool.not :=
  (lineData.composeGlue baseExample (by decide) (fun _ => visibleComposition _) (visibleComposition _)).readback

#guard (composed : Bool)
#guard !(unglue true Bool.not composed)

end Examples

end NatCubical.Glue
