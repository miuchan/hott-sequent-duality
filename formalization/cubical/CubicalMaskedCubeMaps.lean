import CubicalDimensionDescent
import CubicalGeneratedGuardComparison

namespace NatCubical.Glue.Sections.MaskedCubeMaps

open BoundSides (CubeSub Dimension)
open DimensionDescent (EqualOn)

/-- A signed substitution with the face-factor judgment in its actual source. -/
structure Raw (source : Dimension e) (target : Dimension d) where
  cube : CubeSub d e
  factors : ∀ {f} (next : CubeSub e f), (Extent.formula source).holds next →
    (Extent.formula target).holds (cube.thenDo next)

namespace Raw

variable {source : Dimension e} {target : Dimension d}

theorem ext {first next : Raw source target} (same : first.cube = next.cube) : first = next := by
  cases first
  cases next
  cases same
  rfl

def checkFace (source : Dimension e) (target : Dimension d) (cube : CubeSub d e) : Bool :=
  GeneratedGuard.checkInclusion (.face source) (.face (target.subst cube))

theorem checkFace_iff (source : Dimension e) (target : Dimension d) (cube : CubeSub d e) :
    checkFace source target cube = true ↔
      ∀ {f} (next : CubeSub e f), (Extent.formula source).holds next →
        (Extent.formula target).holds (cube.thenDo next) := by
  rw [checkFace, GeneratedGuard.checkInclusion_iff]
  unfold GeneratedGuard.includedIn GeneratedGuard.extent
  rw [← Extent.formula_pull]

/-- Check the actual target face before manufacturing a masked substitution. -/
def check (source : Dimension e) (target : Dimension d) (cube : CubeSub d e) : Option (Raw source target) :=
  if h : checkFace source target cube then some ⟨cube, (checkFace_iff _ _ _).mp h⟩ else none

theorem check_iff (source : Dimension e) (target : Dimension d) (cube : CubeSub d e) :
    (check source target cube).isSome = true ↔
      ∀ {f} (next : CubeSub e f), (Extent.formula source).holds next →
        (Extent.formula target).holds (cube.thenDo next) := by
  rw [← checkFace_iff]
  unfold check
  split <;> simp [*]

def identity (mask : Dimension d) : Raw mask mask where
  cube := CubeSub.identity
  factors next active := by rw [cube_left_identity]; exact active

def thenDo {middle : Dimension f} (first : Raw middle target) (next : Raw source middle) :
    Raw source target where
  cube := first.cube.thenDo next.cube
  factors later active := by
    rw [cube_compose]
    exact first.factors _ (next.factors later active)

theorem identity_thenDo (arrow : Raw source target) : (identity target).thenDo arrow = arrow :=
  ext (cube_left_identity arrow.cube)

theorem thenDo_identity (arrow : Raw source target) : arrow.thenDo (identity source) = arrow :=
  ext (cube_right_identity arrow.cube)

theorem thenDo_assoc {firstMask : Dimension a} {nextMask : Dimension b}
    (first : Raw firstMask target) (next : Raw nextMask firstMask) (last : Raw source nextMask) :
    (first.thenDo next).thenDo last = first.thenDo (next.thenDo last) :=
  ext (cube_compose first.cube next.cube last.cube)

/-- The two substitutions agree at every cube in the source face. -/
def Equivalent (first next : Raw source target) : Prop :=
  ∀ {f} (sub : CubeSub e f), (Extent.formula source).holds sub →
    CubeEquivalent (first.cube.thenDo sub) (next.cube.thenDo sub)

theorem Equivalent.refl (arrow : Raw source target) : Equivalent arrow arrow :=
  fun _ _ _ _ => rfl

theorem Equivalent.symm {first next : Raw source target} (same : Equivalent first next) :
    Equivalent next first :=
  fun sub active name value => (same sub active name value).symm

theorem Equivalent.trans {first middle last : Raw source target}
    (left : Equivalent first middle) (right : Equivalent middle last) : Equivalent first last :=
  fun sub active name value => (left sub active name value).trans (right sub active name value)

theorem equivalent_iff_components (first next : Raw source target) :
    Equivalent first next ↔ ∀ name, EqualOn source (first.cube name) (next.cube name) :=
  ⟨fun same name _ sub active value => same sub active name value,
    fun same _ sub active name value => same name sub active value⟩

def checkEquivalent (first next : Raw source target) : Bool :=
  (List.finRange d).all fun name => DimensionDescent.checkEqual source (first.cube name) (next.cube name)

theorem checkEquivalent_iff (first next : Raw source target) :
    checkEquivalent first next = true ↔ Equivalent first next := by
  rw [equivalent_iff_components]
  simp only [checkEquivalent, List.all_eq_true, List.mem_finRange, true_implies,
    DimensionDescent.checkEqual_iff]

theorem Equivalent.thenDo {middle : Dimension f} {first firstNext : Raw middle target}
    {next nextNext : Raw source middle}
    (sameFirst : Equivalent first firstNext) (sameNext : Equivalent next nextNext) :
    Equivalent (first.thenDo next) (firstNext.thenDo nextNext) := by
  intro g later active
  change CubeEquivalent ((first.cube.thenDo next.cube).thenDo later)
    ((firstNext.cube.thenDo nextNext.cube).thenDo later)
  rw [cube_compose, cube_compose]
  intro name value
  exact (sameFirst (next.cube.thenDo later) (next.factors later active) name value).trans
    ((sameNext later active).before firstNext.cube name value)

def normalize (arrow : Raw source target) : Raw source target where
  cube name := DimensionDescent.normalize source (arrow.cube name)
  factors next active :=
    (Extent.formula target).congruent (first := arrow.cube.thenDo next)
      (next := (show CubeSub d e from fun name => DimensionDescent.normalize source (arrow.cube name)).thenDo next)
      (fun name value => (DimensionDescent.normalize_sound source (arrow.cube name) next active value).symm)
      |>.mp (arrow.factors next active)

theorem normalize_sound (arrow : Raw source target) : Equivalent arrow.normalize arrow :=
  (equivalent_iff_components _ _).mpr (fun name => DimensionDescent.normalize_sound source (arrow.cube name))

theorem normalize_eq_iff (first next : Raw source target) :
    first.normalize = next.normalize ↔ Equivalent first next := by
  constructor
  · intro equal f sub active name value
    have same := congrArg (fun arrow : Raw source target =>
      ((arrow.cube name).subst sub).erase.eval value) equal
    exact (first.normalize_sound sub active name value).symm.trans
      (same.trans (next.normalize_sound sub active name value))
  · intro same
    apply ext
    funext name
    exact DimensionDescent.normalize_congruent ((equivalent_iff_components _ _).mp same name)

theorem normalize_idempotent (arrow : Raw source target) : arrow.normalize.normalize = arrow.normalize :=
  (normalize_eq_iff _ _).mpr arrow.normalize_sound

end Raw

/-- Normalized maps retain only the literal canonical geometric components. -/
abbrev Canonical (source : Dimension e) (target : Dimension d) :=
  {arrow : Raw source target // arrow.normalize = arrow}

namespace Canonical

variable {source : Dimension e} {target : Dimension d}

def ofRaw (arrow : Raw source target) : Canonical source target :=
  ⟨arrow.normalize, arrow.normalize_idempotent⟩

theorem ofRaw_eq_iff (first next : Raw source target) :
    ofRaw first = ofRaw next ↔ Raw.Equivalent first next := by
  exact ⟨fun same => (Raw.normalize_eq_iff _ _).mp (congrArg Subtype.val same),
    fun same => Subtype.ext ((Raw.normalize_eq_iff _ _).mpr same)⟩

def identity (mask : Dimension d) : Canonical mask mask :=
  ofRaw (Raw.identity mask)

def thenDo {middle : Dimension f} (first : Canonical middle target) (next : Canonical source middle) :
    Canonical source target :=
  ofRaw (first.val.thenDo next.val)

theorem identity_thenDo (arrow : Canonical source target) : (identity target).thenDo arrow = arrow := by
  apply Subtype.ext
  change (((Raw.identity target).normalize).thenDo arrow.val).normalize = arrow.val
  apply Eq.trans _ arrow.property
  apply (Raw.normalize_eq_iff _ _).mpr
  have same : Raw.Equivalent ((Raw.identity target).normalize.thenDo arrow.val)
      ((Raw.identity target).thenDo arrow.val) := by
    apply Raw.Equivalent.thenDo
    · exact (Raw.identity target).normalize_sound
    · exact Raw.Equivalent.refl arrow.val
  rw [Raw.identity_thenDo] at same
  intro f sub active
  exact same sub active

theorem thenDo_identity (arrow : Canonical source target) : arrow.thenDo (identity source) = arrow := by
  apply Subtype.ext
  change (arrow.val.thenDo ((Raw.identity source).normalize)).normalize = arrow.val
  apply Eq.trans _ arrow.property
  apply (Raw.normalize_eq_iff _ _).mpr
  have same : Raw.Equivalent (arrow.val.thenDo (Raw.identity source).normalize)
      (arrow.val.thenDo (Raw.identity source)) := by
    apply Raw.Equivalent.thenDo
    · exact Raw.Equivalent.refl arrow.val
    · exact (Raw.identity source).normalize_sound
  rw [Raw.thenDo_identity] at same
  intro f sub active
  exact same sub active

theorem thenDo_assoc {firstMask : Dimension a} {nextMask : Dimension b}
    (first : Canonical firstMask target) (next : Canonical nextMask firstMask)
    (last : Canonical source nextMask) :
    (first.thenDo next).thenDo last = first.thenDo (next.thenDo last) := by
  apply (ofRaw_eq_iff _ _).mpr
  have left : Raw.Equivalent ((first.val.thenDo next.val).normalize.thenDo last.val)
      ((first.val.thenDo next.val).thenDo last.val) := by
    apply Raw.Equivalent.thenDo
    · exact (first.val.thenDo next.val).normalize_sound
    · exact Raw.Equivalent.refl last.val
  have right : Raw.Equivalent (first.val.thenDo (next.val.thenDo last.val).normalize)
      (first.val.thenDo (next.val.thenDo last.val)) := by
    apply Raw.Equivalent.thenDo
    · exact Raw.Equivalent.refl first.val
    · exact (next.val.thenDo last.val).normalize_sound
  rw [Raw.thenDo_assoc] at left
  intro f sub active name value
  exact (left sub active name value).trans (right sub active name value).symm

end Canonical

section Examples

private def coordinate : Dimension 1 := .literal 0 true

-- The constant map at 1 respects the target face, but the same raw
-- coordinate map fails on the opposite source face.
#guard (Raw.check coordinate.neg coordinate (fun _ => .top)).isSome
#guard !(Raw.check coordinate.neg coordinate CubeSub.identity).isSome

end Examples

end NatCubical.Glue.Sections.MaskedCubeMaps
