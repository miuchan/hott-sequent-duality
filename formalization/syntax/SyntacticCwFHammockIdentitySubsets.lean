import SyntacticCwFHammockLengthFiltration
import SyntacticCwFHammockFixedShapeWordInjection

namespace SyntacticCwF.Hammock

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open FixedShapes (wordSigns)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialBoundaryProduct (Subobject)

universe u w

variable {C : SortCategory.{u,u}} {M : Marking C}

namespace IdentitySubsets

/-- A true entry inserts a literal identity of the given direction. A false
    entry retains the corresponding original column at this position. -/
abbrev Layout := List (Direction × Bool)

def Layout.signs (layout : Layout) : List Direction := layout.map Prod.fst

def Layout.retained (layout : Layout) : List Direction :=
  layout.filterMap fun entry => if entry.2 then none else some entry.1

/-- The original word and its extension by identities, with no normalization
    or composition at the retained coordinates. -/
inductive Padding : (layout : Layout) → {X Y : C.Obj} → Word M X Y → Word M X Y → Prop where
  | nil (X : C.Obj) : Padding [] (.nil X) (.nil X)
  | keep {layout : Layout} {X Y Z : C.Obj} (direction : Direction) (arrow : Edge M direction X Y)
      {small whole : Word M Y Z} : Padding layout small whole →
      Padding ((direction, false) :: layout) (.cons direction arrow small) (.cons direction arrow whole)
  | unit {layout : Layout} {X Y : C.Obj} (direction : Direction)
      {small whole : Word M X Y} : Padding layout small whole →
      Padding ((direction, true) :: layout) small (.cons direction (Edge.identity M direction X) whole)

variable {X Y : C.Obj}

namespace Padding

theorem original_signs {layout : Layout} {small whole : Word M X Y} (p : Padding layout small whole) :
    wordSigns whole = layout.signs := by
  induction p with
  | nil => rfl
  | keep direction arrow p ih => exact congrArg (List.cons direction) ih
  | unit direction p ih => exact congrArg (List.cons direction) ih

theorem retained_signs {layout : Layout} {small whole : Word M X Y} (p : Padding layout small whole) :
    wordSigns small = layout.retained := by
  induction p with
  | nil => rfl
  | keep direction arrow p ih => exact congrArg (List.cons direction) ih
  | unit direction p ih => exact ih

/-- Reading a padded face removes only its specified identities, so it
    has the same image under the actual hammock normalization. -/
theorem removal {layout : Layout} {small whole : Word M X Y} (p : Padding layout small whole) :
    Word.Steps whole small := by
  induction p with
  | nil => exact .refl _
  | keep direction arrow _ ih =>
    exact ih.lift (Word.cons direction arrow) (fun step => .single (.inside arrow step))
  | unit direction _ ih =>
    exact (NatCubical.SimpleFunctions.ReductionPath.single (Word.Step.drop direction _)).trans ih

theorem normalization_reads {layout : Layout} {small whole : Word M X Y} (p : Padding layout small whole) :
    Word.reduce whole = Word.reduce small :=
  Word.reduce_eq_of_steps p.removal

theorem unique_whole {layout : Layout} {small first next : Word M X Y}
    (p : Padding layout small first) (q : Padding layout small next) :
    first = next := by
  induction p with
  | nil => cases q; rfl
  | keep direction arrow p ih =>
    cases q with
    | keep _ _ q => exact congrArg (Word.cons direction arrow) (ih q)
  | unit direction p ih =>
    cases q with
    | unit _ q => exact congrArg (Word.cons direction (Edge.identity M direction _)) (ih q)

theorem unique_small {layout : Layout} {first next whole : Word M X Y}
    (p : Padding layout first whole) (q : Padding layout next whole) :
    first = next := by
  induction p with
  | nil => cases q; rfl
  | keep direction arrow p ih =>
    cases q with
    | keep _ _ q => exact congrArg (Word.cons direction arrow) (ih q)
  | unit direction p ih =>
    cases q with
    | unit _ q => exact ih q

theorem exists_whole (layout : Layout) {small : Word M X Y} (signs : wordSigns small = layout.retained) :
    ∃ whole, Padding layout small whole := by
  induction layout generalizing X Y with
  | nil =>
    cases small with
    | nil X => exact ⟨.nil X, .nil X⟩
    | cons => contradiction
  | cons entry rest ih =>
    rcases entry with ⟨direction, flag⟩
    cases flag with
    | false =>
      cases small with
      | nil => contradiction
      | cons other arrow tail =>
        change other :: wordSigns tail = direction :: Layout.retained rest at signs
        obtain ⟨same, remainder⟩ := List.cons.inj signs
        cases same
        obtain ⟨whole, padding⟩ := ih remainder
        exact ⟨_, padding.keep direction arrow⟩
    | true =>
      obtain ⟨whole, padding⟩ := ih signs
      exact ⟨_, padding.unit direction⟩

section Functor

variable {D : SortCategory.{w,w}} (N : Marking D) (F : Functor C D)
  (preserves : ∀ {A B} (f : C.Hom A B), M.weak f → N.weak (F.map f))

/-- Every ordinal restriction is an instance of this map. It leaves the
    insertion positions fixed, even when other columns become identities. -/
theorem map {layout : Layout} {small whole : Word M X Y} (p : Padding layout small whole) :
    Padding layout (small.map N F preserves) (whole.map N F preserves) := by
  induction p with
  | nil X => exact .nil (F.obj X)
  | keep direction arrow p ih =>
    exact .keep direction (Edge.map M N F preserves arrow) ih
  | unit direction p ih =>
    change Padding _ _ (.cons _ (Edge.map M N F preserves (Edge.identity M direction _)) _)
    rw [Edge.map_identity]
    exact ih.unit direction

end Functor

end Padding

/-- Test a signed mask on an original word. The mask only prescribes
identities at selected coordinates. Other coordinates may also be units. -/
def Fits : Layout → {X Y : C.Obj} → Word M X Y → Prop
  | [], _, _, .nil _ => True
  | (sign, drop) :: layout, _, _, .cons direction arrow rest =>
    direction = sign ∧ (drop = true → arrow.IsUnit) ∧ Fits layout rest
  | _, _, _, _ => False

theorem fits_iff {layout : Layout} {whole : Word M X Y} :
    Fits layout whole ↔ ∃ small, Padding layout small whole := by
  constructor
  · induction layout generalizing X Y with
    | nil =>
      intro fits
      cases whole with
      | nil X => exact ⟨.nil X, .nil X⟩
      | cons => exact False.elim fits
    | cons entry layout ih =>
      intro fits
      rcases entry with ⟨sign, drop⟩
      cases whole with
      | nil => exact False.elim fits
      | cons direction arrow rest =>
        obtain ⟨same, isUnit, reads⟩ := fits
        cases same
        obtain ⟨small, padding⟩ := ih reads
        cases drop with
        | false => exact ⟨_, padding.keep sign arrow⟩
        | true =>
          obtain ⟨equal, unit⟩ := isUnit rfl
          cases equal
          have exactUnit := eq_of_heq unit
          cases exactUnit
          exact ⟨_, padding.unit sign⟩
  · rintro ⟨small, padding⟩
    induction padding with
    | nil => trivial
    | keep direction arrow p ih => exact ⟨rfl, nofun, ih⟩
    | unit direction p ih => exact ⟨rfl, fun _ => ⟨rfl, HEq.rfl⟩, ih⟩

/-- Two injections into the same signed layout intersect by inserting
    identities at the union of their omitted positions. -/
def Layout.union (first next : Layout) : Layout :=
  first.zipWith (fun left right => (left.1, left.2 || right.2)) next

theorem fits_union {first next : Layout} (common : first.signs = next.signs) {whole : Word M X Y} :
    Fits (first.union next) whole ↔ Fits first whole ∧ Fits next whole := by
  induction first generalizing next X Y with
  | nil =>
    cases next with
    | nil => simp [Layout.union]
    | cons => contradiction
  | cons left first ih =>
    cases next with
    | nil => contradiction
    | cons right next =>
      obtain ⟨sign, a⟩ := left
      obtain ⟨other, b⟩ := right
      change sign :: Layout.signs first = other :: Layout.signs next at common
      obtain ⟨signs, tails⟩ := List.cons.inj common
      cases signs
      cases whole with
      | nil => simp [Layout.union, Fits]
      | cons direction arrow rest =>
        change
          (direction = sign ∧ ((a || b) = true → arrow.IsUnit) ∧ Fits (Layout.union first next) rest) ↔
          ((direction = sign ∧ (a = true → arrow.IsUnit) ∧ Fits first rest) ∧
            (direction = sign ∧ (b = true → arrow.IsUnit) ∧ Fits next rest))
        rw [ih tails]
        constructor
        · rintro ⟨directionRead, units, left, right⟩
          exact ⟨⟨directionRead, fun present => units (by simp [present]), left⟩,
            ⟨directionRead, fun present => units (by simp [present]), right⟩⟩
        · rintro ⟨⟨directionRead, leftUnits, left⟩, ⟨_, rightUnits, right⟩⟩
          refine ⟨directionRead, ?_, left, right⟩
          intro either
          cases a with
          | false => exact rightUnits either
          | true => exact leftUnits rfl

/-- The intersection of the two actual insertion images is exactly the
    insertion image of the common retained coordinates. -/
theorem image_intersection {first next : Layout} (common : first.signs = next.signs) {whole : Word M X Y} :
    (∃ small, Padding (first.union next) small whole) ↔
      (∃ small, Padding first small whole) ∧ (∃ small, Padding next small whole) :=
  fits_iff.symm.trans ((fits_union common).trans (and_congr fits_iff fits_iff))

/-- The layout omitting nothing leaves every original column in place. -/
def preserveAll (signs : List Direction) : Layout :=
  signs.map fun sign => (sign, false)

theorem fits_preserveAll (whole : Word M X Y) : Fits (preserveAll (wordSigns whole)) whole := by
  induction whole with
  | nil => trivial
  | cons direction arrow rest ih => exact ⟨rfl, nofun, ih⟩

/-- The usual reduced-length attaching boundary is the union of the
single-omission faces on each alternating chart. -/
theorem hasUnit_iff_single {whole : Word M X Y} :
    whole.HasUnit ↔ ∃ layout : Layout, (layout.filter Prod.snd).length = 1 ∧ Fits layout whole := by
  constructor
  · intro unit
    induction whole with
    | nil => exact False.elim unit
    | cons direction arrow rest ih =>
      cases unit with
      | inl head =>
        refine ⟨(direction, true) :: preserveAll (wordSigns rest), ?_, rfl, fun _ => head, fits_preserveAll rest⟩
        have empty : (preserveAll (wordSigns rest)).filter Prod.snd = [] := by
          generalize wordSigns rest = signs
          induction signs with
          | nil => rfl
          | cons d signs ih => simpa only [preserveAll, List.map_cons, List.filter_cons, Bool.false_eq_true, ite_false] using ih
        simp [empty]
      | inr tail =>
        obtain ⟨layout, count, fits⟩ := ih tail
        exact ⟨(direction, false) :: layout, count, rfl, nofun, fits⟩
  · rintro ⟨layout, count, fits⟩
    induction layout generalizing X Y with
    | nil => contradiction
    | cons entry layout ih =>
      obtain ⟨sign, remove⟩ := entry
      cases whole with
      | nil => exact False.elim fits
      | cons direction arrow rest =>
        cases remove with
        | false => exact Or.inr (ih count fits.2.2)
        | true => exact Or.inl (fits.2.1 rfl)

theorem signs_map {D : SortCategory.{w,w}} (N : Marking D) (F : Functor C D)
    (preserves : ∀ {A B} (f : C.Hom A B), M.weak f → N.weak (F.map f)) (whole : Word M X Y) :
    wordSigns (whole.map N F preserves) = wordSigns whole := by
  induction whole with
  | nil => rfl
  | cons direction arrow tail ih => exact congrArg (List.cons direction) ih

section Simplicial

variable (M X Y)

private abbrev Raw (n : Nat) := LengthFiltration.Raw M X Y n

private def restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) (whole : Raw M X Y n) :
    Raw M X Y m :=
  whole.map (Column.marking M m) (Column.restrictFunctor M shape) (fun _ marked => Column.restrict_marked shape marked)

/-- One original sign chart, retaining all marked vertical rows. -/
def chart (signs : List Direction) : Simplicial.{u} where
  grade n := {whole : Raw M X Y n // wordSigns whole = signs}
  restrict shape whole := ⟨restrict M X Y shape whole.val, (signs_map _ _ _ _).trans whole.property⟩
  ident whole := Subtype.ext (Word.map_identity whole.val)
  comp first next whole := Subtype.ext (Word.map_comp (Column.marking M _) (Column.marking M _)
    (Column.restrictFunctor M next) (Column.restrictFunctor M first)
    (fun _ marked => Column.restrict_marked next marked) (fun _ marked => Column.restrict_marked first marked) whole.val)

/-- The image of an arbitrary identity insertion inside its original chart. -/
def face (layout : Layout) : Subobject (chart M X Y layout.signs) where
  holds whole := Fits layout whole.val
  restrict shape whole fits := by
    obtain ⟨small, p⟩ := fits_iff.mp fits
    exact fits_iff.mpr ⟨_, p.map (Column.marking M _) (Column.restrictFunctor M shape)
      (fun _ marked => Column.restrict_marked shape marked)⟩

private noncomputable def extend {layout : Layout} {n : Nat}
    (small : (chart M X Y layout.retained).grade n) : Raw M X Y n :=
  Classical.choose (Padding.exists_whole layout small.property)

private theorem extend_reads {layout : Layout} {n : Nat}
    (small : (chart M X Y layout.retained).grade n) :
    Padding layout small.val (extend M X Y small) :=
  Classical.choose_spec (Padding.exists_whole layout small.property)

/-- The genuine degreewise insertion of marked identity columns. The
    diagrams in its source have exactly the retained signs. -/
noncomputable def insertion (layout : Layout) :
    Simplicial.Map (chart M X Y layout.retained) (chart M X Y layout.signs) where
  apply small := ⟨extend M X Y small, (extend_reads M X Y small).original_signs⟩
  natural shape small := Subtype.ext (Padding.unique_whole (extend_reads M X Y
    ((chart M X Y layout.retained).restrict shape small)) ((extend_reads M X Y small).map _ _ _))

/-- Read the exact padding relation of the actual simplicial insertion. -/
theorem insertion_reads (layout : Layout) {n : Nat} (small : (chart M X Y layout.retained).grade n) :
    Padding layout small.val ((insertion M X Y layout).apply small).val :=
  extend_reads M X Y small

theorem insertion_injective (layout : Layout) (n : Nat) :
    Function.Injective ((insertion M X Y layout).apply (n := n)) := by
  intro first next equality
  apply Subtype.ext
  have same := congrArg Subtype.val equality
  change extend M X Y first = extend M X Y next at same
  exact (extend_reads M X Y first).unique_small
    (show Padding layout next.val (extend M X Y first) from same.symm ▸ extend_reads M X Y next)

/-- The selected literal identities are both necessary and sufficient for
    exact membership in the image of the actual simplicial insertion. -/
theorem insertion_image (layout : Layout) {n : Nat} (whole : (chart M X Y layout.signs).grade n) :
    (∃ small, (insertion M X Y layout).apply small = whole) ↔ (face M X Y layout).holds whole := by
  constructor
  · rintro ⟨small, rfl⟩
    exact fits_iff.mpr ⟨small.val, extend_reads M X Y small⟩
  · intro inside
    obtain ⟨small, padding⟩ := fits_iff.mp inside
    let source : (chart M X Y layout.retained).grade n := ⟨small, padding.retained_signs⟩
    exact ⟨source, Subtype.ext ((extend_reads M X Y source).unique_whole padding)⟩

/-- The shorter chart maps into the actual face by inserting exactly
    the selected identities. -/
noncomputable def insertIntoFace (layout : Layout) :
    Simplicial.Map (chart M X Y layout.retained) (face M X Y layout).domain :=
  ⟨fun small => ⟨(insertion M X Y layout).apply small, fits_iff.mpr ⟨small.val, extend_reads M X Y small⟩⟩,
    fun shape small => Subtype.ext ((insertion M X Y layout).natural shape small)⟩

/-- Each padded face is strictly isomorphic to the chart of its retained
    signs. Reading it removes the selected identities in all degrees. -/
noncomputable def faceInverse (layout : Layout) :
    Inverse (E := Simplicial.category) (insertIntoFace M X Y layout) := by
  let insert := insertIntoFace M X Y layout
  have injective {n} : Function.Injective (insert.apply (n := n)) :=
    fun {_ _} same => insertion_injective M X Y layout n (congrArg Subtype.val same)
  let recover {n} (point : (face M X Y layout).domain.grade n) :=
    Classical.choose ((insertion_image M X Y layout point.val).mpr point.property)
  have reads {n} (point : (face M X Y layout).domain.grade n) : insert.apply (recover point) = point :=
    Subtype.ext (Classical.choose_spec ((insertion_image M X Y layout point.val).mpr point.property))
  let back : Simplicial.Map (face M X Y layout).domain (chart M X Y layout.retained) :=
    ⟨recover, fun shape point => injective ((reads _).trans
      (((insert.natural shape (recover point)).trans (congrArg _ (reads point))).symm))⟩
  exact ⟨back, Simplicial.Map.ext (fun point => injective (reads (insert.apply point))), Simplicial.Map.ext reads⟩

/-- The actual successor attachment has exactly the union of the
    single-omission images on its alternating generating charts. -/
theorem alternatingBoundary_iff {length n : Nat}
    (whole : (LengthFiltration.alternatingChart M X Y length).domain.grade n) :
    (LengthFiltration.alternatingBoundary M X Y length).holds whole ↔
      ∃ layout : Layout, (layout.filter Prod.snd).length = 1 ∧
        ∃ small, Padding layout small whole.val.val :=
  hasUnit_iff_single.trans (exists_congr (fun _ => and_congr_right fun _ => fits_iff))

section Numbered

variable {k : Nat} (sign : Fin k → Direction)

/-- Serialize the literal fixed-shape nerve into its signed chart. -/
def numbered : Simplicial.Map (Simplicial.nerve (FixedShapes.category M sign X Y))
    (chart M X Y (List.ofFn sign)) where
  apply simplex := ⟨FixedShapes.nerveWord simplex, FixedShapes.nerveWord_signs simplex⟩
  natural shape simplex := Subtype.ext (FixedShapes.nerveWord_restrict simplex shape).symm

private theorem numbered_injective (n : Nat) :
    Function.Injective ((numbered M X Y sign).apply (n := n)) := by
  intro first next equality
  have raw : FixedShapes.toWord (FixedShapes.transpose first) =
      FixedShapes.toWord (FixedShapes.transpose next) := congrArg Subtype.val equality
  have same := FixedShapes.toWord_injective raw
  exact (FixedShapes.read_transpose first).symm.trans
    ((congrArg FixedShapes.read same).trans (FixedShapes.read_transpose next))

private theorem recoverNumbered {n : Nat} (whole : Raw M X Y n)
    {k : Nat} {sign : Fin k → Direction} (signs : wordSigns whole = List.ofFn sign) :
    ∃ diagram : FixedShapes.Diagram (Column.marking M n) sign
      (Column.constant M n X) (Column.constant M n Y), FixedShapes.toWord diagram = whole := by
  have length : k = whole.length := List.length_ofFn.symm.trans
    ((congrArg List.length signs.symm).trans (FixedShapes.wordSigns_length whole))
  subst k
  have signed := signs.symm.trans (FixedShapes.wordSigns_numbered whole)
  have signRead : sign = FixedShapes.wordDirection whole := by
    funext i
    have values := congrArg (fun directions : List Direction => directions[i.val]?) signed
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left i.isLt, dite_eq_left i.isLt] at values
    exact Option.some.inj values
  subst sign
  exact ⟨FixedShapes.ofWord whole, FixedShapes.toWord_ofWord whole⟩

/-- The masked word charts are the original fixed-shape nerves in every
    degree, via serialization and recovery of every marked ladder. -/
noncomputable def numberedInverse : Inverse (E := Simplicial.category) (numbered M X Y sign) := by
  have onto (n : Nat) : Function.Surjective ((numbered M X Y sign).apply (n := n)) := by
    intro whole
    obtain ⟨diagram, reads⟩ := recoverNumbered M X Y whole.val whole.property
    refine ⟨FixedShapes.read diagram, Subtype.ext ?_⟩
    exact (congrArg FixedShapes.toWord (FixedShapes.transpose_read diagram)).trans reads
  let recover {n : Nat} (whole : (chart M X Y (List.ofFn sign)).grade n) := Classical.choose (onto n whole)
  have reads {n : Nat} (whole : (chart M X Y (List.ofFn sign)).grade n) :
      (numbered M X Y sign).apply (recover whole) = whole := Classical.choose_spec (onto n whole)
  let reverse : Simplicial.Map (chart M X Y (List.ofFn sign)) (Simplicial.nerve (FixedShapes.category M sign X Y)) :=
    { apply := recover
      natural := fun shape whole => numbered_injective M X Y sign _
        ((reads _).trans (((numbered M X Y sign).natural shape (recover whole)).trans
          (congrArg _ (reads whole))).symm) }
  exact ⟨reverse, Simplicial.Map.ext fun simplex => numbered_injective M X Y sign _ (reads _),
    Simplicial.Map.ext reads⟩

end Numbered

end Simplicial

end IdentitySubsets
end SyntacticCwF.Hammock
