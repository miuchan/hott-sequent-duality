import CubicalGlueCorrection

namespace NatCubical.Glue

def Endpoints.reverse (ends : Endpoints I) : Endpoints I := ⟨ends.one, ends.zero⟩

structure Connection (ends : Endpoints I) where
  meet : I → I → I
  distinct : ends.zero ≠ ends.one
  zero_left : ∀ i, meet ends.zero i = ends.zero
  zero_right : ∀ i, meet i ends.zero = ends.zero
  one_left : ∀ i, meet ends.one i = i
  one_right : ∀ i, meet i ends.one = i

/-- A fill in the supplied family, with its chosen component composition. -/
structure LineFilling (ends : Endpoints I) (A : I → Type u) where
  kan : DependentKan ends A
  fill : (extent : Bool) → (cap : A ends.zero) → (extent = true → DependentSide ends A cap) → ((i : I) → A i)
  lower : ∀ extent cap wall, fill extent cap wall ends.zero = cap
  upper : ∀ extent cap wall, fill extent cap wall ends.one = kan.compose extent cap wall
  side : ∀ extent cap wall (visible : extent = true) i, fill extent cap wall i = (wall visible).value i

structure LineOperations (ends : Endpoints I) (A : I → Type u) where
  forward : LineFilling ends A
  backward : LineFilling ends.reverse A

structure LineWalls (ends : Endpoints I) (A : I → Type u) (cap : A ends.zero) where
  extent : Bool
  side : extent = true → DependentSide ends A cap

private theorem activeLeft {left right : Bool} (active : left = true) : (left || right) = true := by simp [active]

private theorem activeRight {left right : Bool} (active : right = true) : (left || right) = true := by simp [active]

private theorem inferRight {left right : Bool} (combined : (left || right) = true) (off : left ≠ true) :
    right = true := by cases left <;> cases right <;> simp_all

def LineWalls.empty (ends : Endpoints I) (cap : A ends.zero) : LineWalls ends A cap :=
  ⟨false, fun impossible => by cases impossible⟩

def LineWalls.endpoints {ends : Endpoints I} {A : I → Type u} {cap : A ends.zero}
    [DecidableEq I] (j : I) (lower : j = ends.zero → DependentSide ends A cap)
    (upper : j = ends.one → DependentSide ends A cap) : LineWalls ends A cap where
  extent := decide (j = ends.zero) || decide (j = ends.one)
  side active :=
    if atZero : j = ends.zero then lower atZero
    else upper (of_decide_eq_true (inferRight active (by simpa using atZero)))

private theorem LineWalls.activeZero {ends : Endpoints I} {A : I → Type u} {cap : A ends.zero}
    [DecidableEq I] {j : I} (lower : j = ends.zero → DependentSide ends A cap)
    (upper : j = ends.one → DependentSide ends A cap) (same : j = ends.zero) :
    (endpoints j lower upper).extent = true := activeLeft (by simp [same])

private theorem LineWalls.activeOne {ends : Endpoints I} {A : I → Type u} {cap : A ends.zero}
    [DecidableEq I] {j : I} (lower : j = ends.zero → DependentSide ends A cap)
    (upper : j = ends.one → DependentSide ends A cap) (same : j = ends.one) :
    (endpoints j lower upper).extent = true := activeRight (by simp [same])

private theorem LineWalls.sideZero {ends : Endpoints I} {A : I → Type u} {cap : A ends.zero}
    [DecidableEq I] {j : I} (lower : j = ends.zero → DependentSide ends A cap)
    (upper : j = ends.one → DependentSide ends A cap) (same : j = ends.zero) :
    (endpoints j lower upper).side (activeZero lower upper same) = lower same := by
  simp only [endpoints, dite_eq_left same]

private theorem LineWalls.sideOne {ends : Endpoints I} {A : I → Type u} {cap : A ends.zero}
    [DecidableEq I] {j : I} (lower : j = ends.zero → DependentSide ends A cap)
    (upper : j = ends.one → DependentSide ends A cap) (distinct : ends.zero ≠ ends.one) (same : j = ends.one) :
    (endpoints j lower upper).side (activeOne lower upper same) = upper same := by
  have off : j ≠ ends.zero := fun equal => distinct (equal.symm.trans same)
  simp only [endpoints, dite_eq_right off]

private def LineWalls.join {ends : Endpoints I} {A : I → Type u} {cap : A ends.zero}
    (left right : LineWalls ends A cap) : LineWalls ends A cap where
  extent := left.extent || right.extent
  side visible :=
    if active : left.extent = true then left.side active else right.side (inferRight visible active)

private theorem LineWalls.join_left {ends : Endpoints I} {A : I → Type u} {cap : A ends.zero}
    (left right : LineWalls ends A cap) (active : left.extent = true) :
    (left.join right).side (activeLeft active) = left.side active := by
  simp only [join, dite_eq_left active]

private theorem LineWalls.join_right {ends : Endpoints I} {A : I → Type u} {cap : A ends.zero}
    (left right : LineWalls ends A cap) (active : right.extent = true)
    (overlap : ∀ visible : left.extent = true, left.side visible = right.side active) :
    (left.join right).side (activeRight active) = right.side active := by
  by_cases visible : left.extent = true
  · exact (left.join_left right visible).trans (overlap visible)
  · simp only [join, dite_eq_right visible]

private def LineFilling.run {ends : Endpoints I} {A : I → Type u} (ops : LineFilling ends A)
    {cap : A ends.zero} (walls : LineWalls ends A cap) : (i : I) → A i :=
  ops.fill walls.extent cap walls.side

private theorem DependentSide.eq_of_values {ends : Endpoints I} {A : I → Type u} {cap : A ends.zero}
    {left right : DependentSide ends A cap} (same : ∀ i, left.value i = right.value i) : left = right := by
  cases left
  cases right
  simp only [DependentSide.mk.injEq]
  exact funext same

namespace LineOperations

variable {ends : Endpoints I} {A : I → Type u}
variable (ops : LineOperations ends A)

def transport (x : A ends.zero) : A ends.one :=
  ops.forward.kan.compose false x (LineWalls.empty ends x).side

def transportBack (y : A ends.one) : A ends.zero :=
  ops.backward.kan.compose false y (LineWalls.empty ends.reverse y).side

def forwardLine (x : A ends.zero) : (i : I) → A i :=
  ops.forward.run (LineWalls.empty ends x)

def backwardLine (y : A ends.one) : (i : I) → A i :=
  ops.backward.run (LineWalls.empty ends.reverse y)

theorem forwardLine_zero (x : A ends.zero) : ops.forwardLine x ends.zero = x :=
  ops.forward.lower _ _ _

theorem forwardLine_one (x : A ends.zero) : ops.forwardLine x ends.one = ops.transport x :=
  ops.forward.upper _ _ _

theorem backwardLine_zero (y : A ends.one) : ops.backwardLine y ends.zero = ops.transportBack y :=
  ops.backward.upper _ _ _

theorem backwardLine_one (y : A ends.one) : ops.backwardLine y ends.one = y :=
  ops.backward.lower _ _ _

variable [DecidableEq I]

private def centreWalls (y : A ends.one) (j : I) : LineWalls ends A (ops.transportBack y) :=
  .endpoints j (fun _ => ⟨ops.backwardLine y, ops.backwardLine_zero y⟩)
    (fun _ => ⟨ops.forwardLine (ops.transportBack y), ops.forwardLine_zero _⟩)

def centreFill (y : A ends.one) (j : I) : (i : I) → A i :=
  ops.forward.run (ops.centreWalls y j)

theorem centreFill_lower (y : A ends.one) (j : I) :
    ops.centreFill y j ends.zero = ops.transportBack y :=
  ops.forward.lower _ _ _

theorem centreFill_zero (y : A ends.one) (i : I) :
    ops.centreFill y ends.zero i = ops.backwardLine y i := by
  unfold centreFill LineFilling.run centreWalls
  refine (ops.forward.side _ _ _ (LineWalls.activeZero _ _ rfl) i).trans ?_
  rw [LineWalls.sideZero _ _ rfl]

theorem centreFill_one (connection : Connection ends) (y : A ends.one) (i : I) :
    ops.centreFill y ends.one i = ops.forwardLine (ops.transportBack y) i := by
  unfold centreFill LineFilling.run centreWalls
  refine (ops.forward.side _ _ _ (LineWalls.activeOne _ _ rfl) i).trans ?_
  rw [LineWalls.sideOne _ _ connection.distinct rfl]

def fibreCentre (connection : Connection ends) (y : A ends.one) : Fibre ends ops.transport y :=
  ⟨ops.transportBack y, ⟨fun j => ops.centreFill y j ends.one,
    (ops.centreFill_zero y _).trans (ops.backwardLine_one y),
    (ops.centreFill_one connection y _).trans (ops.forwardLine_one _)⟩⟩

-- The binder of the side selection is the original path coordinate, while
-- the fill travels backwards in the composition dimension.
private def reverseWalls (y : A ends.one) (point : Fibre ends ops.transport y)
    (j : I) : LineWalls ends.reverse A (point.2.value j) where
  extent := decide (j = ends.zero) || decide (j = ends.one)
  side visible :=
    if same : j = ends.zero then
      ⟨ops.backwardLine y, (ops.backwardLine_one y).trans
        (by simpa only [same] using point.2.lower.symm)⟩
    else
      let upper := of_decide_eq_true (inferRight visible (by simpa using same))
      ⟨ops.forwardLine point.1, (ops.forwardLine_one _).trans
        (by simpa only [upper] using point.2.upper.symm)⟩

def reverseFill (y : A ends.one) (point : Fibre ends ops.transport y) (j : I) : (i : I) → A i :=
  ops.backward.run (ops.reverseWalls y point j)

theorem reverseFill_upper (y : A ends.one) (point : Fibre ends ops.transport y) (j : I) :
    ops.reverseFill y point j ends.one = point.2.value j :=
  ops.backward.lower _ _ _

theorem reverseFill_zero (y : A ends.one) (point : Fibre ends ops.transport y) (i : I) :
    ops.reverseFill y point ends.zero i = ops.backwardLine y i := by
  unfold reverseFill LineFilling.run
  refine (ops.backward.side _ _ _ (by simp [reverseWalls]) i).trans ?_
  simp [reverseWalls]

theorem reverseFill_one (connection : Connection ends) (y : A ends.one) (point : Fibre ends ops.transport y)
    (i : I) : ops.reverseFill y point ends.one i = ops.forwardLine point.1 i := by
  have off := Ne.symm connection.distinct
  unfold reverseFill LineFilling.run
  refine (ops.backward.side _ _ _ (by simp [reverseWalls]) i).trans ?_
  simp [reverseWalls, off]

def lowerLine (y : A ends.one) (point : Fibre ends ops.transport y) (j : I) : A ends.zero :=
  ops.reverseFill y point j ends.zero

theorem lowerLine_zero (y : A ends.one) (point : Fibre ends ops.transport y) :
    ops.lowerLine y point ends.zero = ops.transportBack y :=
  (ops.reverseFill_zero y point _).trans (ops.backwardLine_zero y)

theorem lowerLine_one (connection : Connection ends) (y : A ends.one) (point : Fibre ends ops.transport y) :
    ops.lowerLine y point ends.one = point.1 :=
  (ops.reverseFill_one connection y point _).trans (ops.forwardLine_zero _)

variable (connection : Connection ends)
variable (y : A ends.one) (point : Fibre ends ops.transport y)

private def squareCap (j k : I) : A ends.zero :=
  ops.lowerLine y point (connection.meet j k)

private def kWalls (j k : I) : LineWalls ends A (ops.squareCap connection y point j k) :=
  .endpoints k
    (fun isZero => ⟨ops.centreFill y j, by
      unfold squareCap
      rw [isZero, connection.zero_right, ops.lowerLine_zero]
      exact ops.centreFill_lower y j⟩)
    (fun isOne => ⟨ops.reverseFill y point j, by
      unfold squareCap
      rw [isOne, connection.one_right]
      rfl⟩)

private def jWalls (j k : I) : LineWalls ends A (ops.squareCap connection y point j k) :=
  .endpoints j
    (fun isZero => ⟨ops.backwardLine y, by
      unfold squareCap
      rw [isZero, connection.zero_left, ops.lowerLine_zero]
      exact ops.backwardLine_zero y⟩)
    (fun isOne => ⟨ops.forwardLine (ops.lowerLine y point k), by
      unfold squareCap
      rw [isOne, connection.one_left]
      exact ops.forwardLine_zero _⟩)

private theorem atAnEndpoint (j : I) (visible : (decide (j = ends.zero) || decide (j = ends.one)) = true) :
    j = ends.zero ∨ j = ends.one := by
  by_cases zero : j = ends.zero
  · exact .inl zero
  · exact .inr (by simpa [zero] using visible)

private theorem squareOverlap (j k : I)
    (kSide : (ops.kWalls connection y point j k).extent = true)
    (jSide : (ops.jWalls connection y point j k).extent = true) :
    (ops.kWalls connection y point j k).side kSide = (ops.jWalls connection y point j k).side jSide := by
  have atK := atAnEndpoint k kSide
  have atJ := atAnEndpoint j jSide
  have off := Ne.symm connection.distinct
  apply DependentSide.eq_of_values
  intro i
  rcases atK with equal | equal <;> subst k
  · rcases atJ with equal | equal <;> subst j
    · simpa [kWalls, jWalls, LineWalls.endpoints] using ops.centreFill_zero y i
    · simpa [kWalls, jWalls, LineWalls.endpoints, off, ops.lowerLine_zero] using
        ops.centreFill_one connection y i
  · rcases atJ with equal | equal <;> subst j
    · simpa [kWalls, jWalls, LineWalls.endpoints, off] using ops.reverseFill_zero y point i
    · simpa [kWalls, jWalls, LineWalls.endpoints, off, ops.lowerLine_one connection] using
        ops.reverseFill_one connection y point i

def contractionSquare (j k : I) : A ends.one :=
  let walls := (ops.kWalls connection y point j k).join (ops.jWalls connection y point j k)
  ops.forward.kan.compose walls.extent (ops.squareCap connection y point j k) walls.side

private theorem contractionSquare_fromK (j k : I) (visible : (ops.kWalls connection y point j k).extent = true) :
    ops.contractionSquare connection y point j k = ((ops.kWalls connection y point j k).side visible).value ends.one := by
  unfold contractionSquare
  refine (ops.forward.kan.full _ _ _ (activeLeft visible)).trans ?_
  rw [LineWalls.join_left _ _ visible]

private theorem contractionSquare_fromJ (j k : I) (visible : (ops.jWalls connection y point j k).extent = true) :
    ops.contractionSquare connection y point j k = ((ops.jWalls connection y point j k).side visible).value ends.one := by
  unfold contractionSquare
  refine (ops.forward.kan.full _ _ _ (activeRight visible)).trans ?_
  rw [LineWalls.join_right _ _ visible (fun active => ops.squareOverlap connection y point j k active visible)]

theorem contractionSquare_kZero (j : I) :
    ops.contractionSquare connection y point j ends.zero = ops.centreFill y j ends.one := by
  have result := ops.contractionSquare_fromK connection y point j ends.zero
    (by simp [kWalls, LineWalls.endpoints])
  simpa [kWalls, LineWalls.endpoints] using result

theorem contractionSquare_kOne (j : I) :
    ops.contractionSquare connection y point j ends.one = point.2.value j := by
  have off := Ne.symm connection.distinct
  have result := ops.contractionSquare_fromK connection y point j ends.one
    (by simp [kWalls, LineWalls.endpoints])
  exact (by simpa [kWalls, LineWalls.endpoints, off] using result :
    ops.contractionSquare connection y point j ends.one = ops.reverseFill y point j ends.one).trans
    (ops.reverseFill_upper y point j)

theorem contractionSquare_jZero (k : I) :
    ops.contractionSquare connection y point ends.zero k = y := by
  have result := ops.contractionSquare_fromJ connection y point ends.zero k
    (by simp [jWalls, LineWalls.endpoints])
  exact (by simpa [jWalls, LineWalls.endpoints] using result :
    ops.contractionSquare connection y point ends.zero k = ops.backwardLine y ends.one).trans
    (ops.backwardLine_one y)

theorem contractionSquare_jOne (k : I) :
    ops.contractionSquare connection y point ends.one k = ops.transport (ops.lowerLine y point k) := by
  have off := Ne.symm connection.distinct
  have result := ops.contractionSquare_fromJ connection y point ends.one k
    (by simp [jWalls, LineWalls.endpoints])
  exact (by simpa [jWalls, LineWalls.endpoints, off] using result :
    ops.contractionSquare connection y point ends.one k = ops.forwardLine (ops.lowerLine y point k) ends.one).trans
    (ops.forwardLine_one _)

private def contractionAt (k : I) : Fibre ends ops.transport y :=
  ⟨ops.lowerLine y point k, ⟨fun j => ops.contractionSquare connection y point j k,
    ops.contractionSquare_jZero connection y point k, ops.contractionSquare_jOne connection y point k⟩⟩

/-- The CCHM line equivalence: the chosen backward transport is the
    centre of the fibre and the four-wall square contracts it. -/
def lineEquivalence (y : A ends.one) : Contraction ends (Fibre ends ops.transport y) where
  centre := ops.fibreCentre connection y
  toPoint point :=
    ⟨ops.contractionAt connection y point,
      Fibre.eq_of_fields (ops.lowerLine_zero y point) (ops.contractionSquare_kZero connection y point),
      Fibre.eq_of_fields (ops.lowerLine_one connection y point) (ops.contractionSquare_kOne connection y point)⟩

end LineOperations

def LineOperations.reverse {ends : Endpoints I} {A : I → Type u}
    (ops : LineOperations ends A) : LineOperations ends.reverse A :=
  ⟨ops.backward, ops.forward⟩

structure Reversal (ends : Endpoints I) where
  flip : I → I
  atZero : flip ends.zero = ends.one
  atOne : flip ends.one = ends.zero
  involutive : ∀ i, flip (flip i) = i

def Reversal.reverse {ends : Endpoints I} (reverse : Reversal ends) : Reversal ends.reverse :=
  ⟨reverse.flip, reverse.atOne, reverse.atZero, reverse.involutive⟩

def Reversal.segment {ends : Endpoints I} {A : Type u} {start finish : A}
    (reverse : Reversal ends) (path : Segment ends.reverse start finish) : Segment ends start finish :=
  ⟨fun i => path.value (reverse.flip i),
    (congrArg path.value reverse.atZero).trans path.lower,
    (congrArg path.value reverse.atOne).trans path.upper⟩

def Reversal.fibre {ends : Endpoints I} {A : Type u} {T : Type v} {forward : T → A} {base : A}
    (reverse : Reversal ends) (point : Fibre ends.reverse forward base) : Fibre ends forward base :=
  ⟨point.1, reverse.segment point.2⟩

theorem Reversal.fibre_roundtrip {ends : Endpoints I} {A : Type u} {T : Type v} {forward : T → A} {base : A}
    (reverse : Reversal ends) (point : Fibre ends forward base) :
    reverse.fibre (reverse.reverse.fibre point) = point :=
  Fibre.eq_of_fields rfl (fun i => congrArg point.2.value (reverse.involutive i))

def Reversal.contraction {ends : Endpoints I} {A : Type u} {T : Type v} {forward : T → A} {base : A}
    (reverse : Reversal ends) (chosen : Contraction ends.reverse (Fibre ends.reverse forward base)) :
    Contraction ends (Fibre ends forward base) where
  centre := reverse.fibre chosen.centre
  toPoint point :=
    let backwards := chosen.toPoint (reverse.reverse.fibre point)
    let oriented := reverse.segment backwards
    ⟨fun i => reverse.fibre (oriented.value i), congrArg reverse.fibre oriented.lower,
      (congrArg reverse.fibre oriented.upper).trans (reverse.fibre_roundtrip point)⟩

/-- The actual map and its chosen fibre contractions. -/
structure CertifiedEquivalence (ends : Endpoints I) (T : Type u) (A : Type v) where
  forward : T → A
  fibres : (base : A) → Contraction ends (Fibre ends forward base)

def LineOperations.backwardEquivalence {ends : Endpoints I} {A : I → Type u}
    (ops : LineOperations ends A) [DecidableEq I] (reverseConnection : Connection ends.reverse)
    (reverse : Reversal ends) : CertifiedEquivalence ends (A ends.one) (A ends.zero) where
  forward := ops.transportBack
  fibres base := reverse.contraction (ops.reverse.lineEquivalence reverseConnection base)

theorem LineOperations.backwardEquivalence_centre {ends : Endpoints I} {A : I → Type u}
    (ops : LineOperations ends A) [DecidableEq I] (reverseConnection : Connection ends.reverse)
    (reverse : Reversal ends) (base : A ends.zero) :
    ((ops.backwardEquivalence reverseConnection reverse).fibres base).centre.1 = ops.transport base := rfl

/-- The side of a presented universe box, with the actual decoded family
    and the chosen filling operations in its members. -/
structure PresentedCodeLine (ends : Endpoints I) (base : Type u) where
  family : I → Type u
  operations : LineOperations ends family
  atStart : family ends.zero = base

def CertifiedEquivalence.castTarget {ends : Endpoints I} {T : Type u} {A B : Type v}
    (equiv : CertifiedEquivalence ends T A) (same : A = B) : CertifiedEquivalence ends T B :=
  same ▸ equiv

theorem CertifiedEquivalence.castTarget_forward {ends : Endpoints I} {T : Type u} {A B : Type v}
    (equiv : CertifiedEquivalence ends T A) (same : A = B) (value : T) :
    (equiv.castTarget same).forward value = cast same (equiv.forward value) := by
  cases same
  rfl

structure GlueCode (ends : Endpoints I) (base : Type u) (face : Bool) where
  part : face = true → Type u
  equivalence : (active : face = true) → CertifiedEquivalence ends (part active) base

structure GlueCode.Value {ends : Endpoints I} {base : Type u} {face : Bool}
    (code : GlueCode ends base face) where
  total : base
  piece : (active : face = true) → code.part active
  boundary : ∀ active, total = (code.equivalence active).forward (piece active)

def GlueCode.readType {ends : Endpoints I} {base : Type u} {face : Bool}
    (code : GlueCode ends base face) : Type u :=
  if active : face = true then code.part active else code.Value

def GlueCode.Value.readback {ends : Endpoints I} {base : Type u} {face : Bool}
    {code : GlueCode ends base face} (value : code.Value) : code.readType := by
  cases face
  · exact value
  · exact value.piece rfl

def GlueCode.restore {ends : Endpoints I} {base : Type u} {face : Bool}
    (code : GlueCode ends base face) (value : code.readType) : code.Value := by
  cases face
  · exact value
  · exact ⟨(code.equivalence rfl).forward value, fun _ => value, fun _ => rfl⟩

theorem GlueCode.restore_readback {ends : Endpoints I} {base : Type u} {face : Bool}
    {code : GlueCode ends base face} (value : code.Value) : code.restore value.readback = value := by
  cases face
  · rfl
  · cases value with
    | mk total piece boundary =>
      cases boundary rfl
      rfl

theorem GlueCode.readback_restore {ends : Endpoints I} {base : Type u} {face : Bool}
    (code : GlueCode ends base face) (value : code.readType) : (code.restore value).readback = value := by
  cases face <;> rfl

/-- Universe composition of presented codes. Its Glue equivalence is
    built from the reversed member line, including its actual contractions. -/
def composeUniverse (ends : Endpoints I) [DecidableEq I] (base : Type u) (face : Bool)
    (side : face = true → PresentedCodeLine ends base)
    (reverseConnection : Connection ends.reverse) (reverse : Reversal ends) :
    GlueCode ends base face where
  part active := (side active).family ends.one
  equivalence active :=
    ((side active).operations.backwardEquivalence reverseConnection reverse).castTarget (side active).atStart

theorem composeUniverse_full (ends : Endpoints I) [DecidableEq I] (base : Type u) {face : Bool}
    (side : face = true → PresentedCodeLine ends base)
    (reverseConnection : Connection ends.reverse) (reverse : Reversal ends) (active : face = true) :
    (composeUniverse ends base face side reverseConnection reverse).readType = (side active).family ends.one := by
  simp [GlueCode.readType, composeUniverse, active]

theorem composeUniverse_forward (ends : Endpoints I) [DecidableEq I] (base : Type u) {face : Bool}
    (side : face = true → PresentedCodeLine ends base)
    (reverseConnection : Connection ends.reverse) (reverse : Reversal ends) (active : face = true)
    (value : (side active).family ends.one) :
    ((composeUniverse ends base face side reverseConnection reverse).equivalence active).forward value =
      cast (side active).atStart ((side active).operations.transportBack value) :=
  CertifiedEquivalence.castTarget_forward _ _ _

/-- The full-side operation on a test interval with just two endpoints. -/
def LineFilling.twoEndpoints {A : Type u} (ends : Endpoints Bool) (distinct : ends.zero ≠ ends.one)
    (outside : A → A) :
    LineFilling ends (fun _ => A) where
  kan :=
    { compose extent cap wall := if active : extent = true then (wall active).value ends.one else outside cap
      full _ _ _ active := by simp [active] }
  fill extent cap wall i :=
    if active : extent = true then (wall active).value i
    else if i = ends.zero then cap else outside cap
  lower extent cap wall := by
    by_cases active : extent = true
    · simpa [active] using (wall active).lower
    · simp [active]
  upper extent cap wall := by
    simp [Ne.symm distinct]
  side extent cap wall active i := by simp [active]

namespace Examples

private def ends : Endpoints Bool := ⟨false, true⟩

private def ops : LineOperations ends (fun _ => Bool) :=
  ⟨LineFilling.twoEndpoints ends (by decide) Bool.not,
    LineFilling.twoEndpoints ends.reverse (by decide) Bool.not⟩

private def meet : Connection ends where
  meet := (· && ·)
  distinct := by decide
  zero_left i := by cases i <;> rfl
  zero_right i := by cases i <;> rfl
  one_left i := by cases i <;> rfl
  one_right i := by cases i <;> rfl

private def join : Connection ends.reverse where
  meet := (· || ·)
  distinct := by decide
  zero_left i := by cases i <;> rfl
  zero_right i := by cases i <;> rfl
  one_left i := by cases i <;> rfl
  one_right i := by cases i <;> rfl

private def reverse : Reversal ends :=
  ⟨Bool.not, rfl, rfl, fun i => by cases i <;> rfl⟩

-- A finite check of the typed formula, with non-identity empty-side
-- transport in each orientation.
#guard !ops.transport true
#guard (ops.lineEquivalence meet false).centre.1
#guard !((ops.lineEquivalence meet false).centre.2.value true)

private def point : Fibre ends ops.transport false :=
  ⟨false, ⟨id, rfl, rfl⟩⟩

private def contraction := (ops.lineEquivalence meet false).toPoint point

#guard (contraction.value false).1
#guard !((contraction.value true).1)
#guard (contraction.value true).2.value true

private def code : GlueCode ends Bool true :=
  composeUniverse ends Bool true (fun _ => ⟨fun _ => Bool, ops, rfl⟩) join reverse

example : code.readType = Bool := rfl

#guard !(code.equivalence rfl).forward true
#guard (code.equivalence rfl).forward false
#guard (code.restore (true : Bool)).total == false

end Examples

end NatCubical.Glue
