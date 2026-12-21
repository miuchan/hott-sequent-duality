import CubicalNormalCodeComparison
import CubicalAnnotatedJudgementCheck

namespace NatCubical.Glue.Sections.RecipeJudgement

open BoundSides (CubeSub Dimension)
open NormalCodeComparison (Recipe Template View)
open NeutralSpines (DimensionCode)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row terminalLanguage)

private theorem template_congruent (template : Template d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) : template.read first = template.read next := by
  induction template generalizing e with
  | atom _ => rfl
  | dimension value =>
    apply congrArg View.dimension
    rw [← DimensionCode.ofExpression_pull, ← DimensionCode.ofExpression_pull]
    exact (DimensionCode.ofExpression value).pull_congruent same
  | face face =>
    apply congrArg View.face
    apply (FaceCharts.canonical_eq_iff _ _).mpr
    simp only [← Extent.formula_pull]
    exact Extent.ext_holds (fun later => (Extent.formula face).congruent (same.after later))
  | pair left right leftIH rightIH =>
    simp only [Template.read, leftIH same, rightIH same]
  | bind body ih =>
    exact congrArg View.bind (ih same.lift)

theorem read_congruent (recipe : Recipe d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) : recipe.read first = recipe.read next := by
  induction recipe generalizing e with
  | fixed template => exact template_congruent template same
  | choose guard yes no yesIH noIH =>
    simp only [Recipe.read, guard.check_congruent same, yesIH same, noIH same]
  | pair left right leftIH rightIH =>
    simp only [Recipe.read, leftIH same, rightIH same]
  | bind body ih => exact congrArg View.bind (ih same.lift)

/-- Equality of guarded observations includes all subsequent restrictions. -/
def Same (left right : Recipe d) : Prop :=
  ∀ {e} (sub : CubeSub d e), left.read sub = right.read sub

private def recipeSetoid (d : Nat) : Setoid (Recipe d) where
  r := Same
  iseqv := ⟨fun _ _ _ => rfl, fun equal _ sub => (equal sub).symm,
    fun first next _ sub => (first sub).trans (next sub)⟩

/-- Future branch activation belongs to a cubical member. Quotienting by
the view at the identity alone would make restriction ill defined. -/
def presheaf : Presheaf.{0} where
  At d := Quotient (recipeSetoid d)
  restrict member sub :=
    Quotient.lift (fun recipe => Quotient.mk _ (recipe.reindex sub))
      (fun left right same => Quotient.sound (show Same (left.reindex sub) (right.reindex sub) from by
        intro f later
        rw [Recipe.read_reindex, Recipe.read_reindex]
        exact (show Same left right from same) (sub.thenDo later))) member
  identity member := by
    refine Quotient.inductionOn member fun recipe => Quotient.sound (show Same (recipe.reindex _) recipe from ?_)
    intro e sub
    rw [Recipe.read_reindex, cube_left_identity]
  compose member first next := by
    refine Quotient.inductionOn member fun recipe => Quotient.sound
      (show Same ((recipe.reindex first).reindex next) (recipe.reindex (first.thenDo next)) from ?_)
    intro g later
    rw [Recipe.read_reindex, Recipe.read_reindex, Recipe.read_reindex, cube_compose]
  congruent := by
    intro d e member first next same
    refine Quotient.inductionOn member fun recipe => Quotient.sound
      (show Same (recipe.reindex first) (recipe.reindex next) from ?_)
    intro g later
    rw [Recipe.read_reindex, Recipe.read_reindex]
    exact read_congruent recipe (same.after later)

def denote (recipe : Recipe d) : presheaf.At d :=
  Quotient.mk (recipeSetoid d) recipe

theorem denote_eq_iff (left right : Recipe d) : denote left = denote right ↔ Same left right :=
  ⟨fun same => Quotient.exact same, fun same => Quotient.sound same⟩

theorem restrict_denote (recipe : Recipe d) (sub : CubeSub d e) :
    presheaf.restrict (denote recipe) sub = denote (recipe.reindex sub) := rfl

def observe (member : presheaf.At d) (sub : CubeSub d e) : View e :=
  @Quotient.lift (Recipe d) (View e) (recipeSetoid d) (fun recipe => recipe.read sub) (fun first next equal =>
    (show Same first next from equal) sub) member

theorem observe_restrict (member : presheaf.At d) (first : CubeSub d e) (next : CubeSub e f) :
    observe (presheaf.restrict member first) next = observe member (first.thenDo next) :=
  Quotient.inductionOn member (fun recipe => recipe.read_reindex first next)

theorem ext {left right : presheaf.At d}
    (same : ∀ {e} (sub : CubeSub d e), observe left sub = observe right sub) : left = right := by
  revert same
  refine Quotient.inductionOn₂ left right ?_
  intro first next observations
  exact (denote_eq_iff first next).mpr (fun sub => observations sub)

/-- The finite comparator supplies judgment checking with reflected
equality on a presheaf, even for nested priority branches. -/
abbrev language : Language where
  family := presheaf
  Code := Recipe
  denote := denote
  rename recipe sub := recipe.reindex sub
  rename_denote recipe sub := (restrict_denote recipe sub).symm
  equal := Recipe.checkEquality .top
  equal_iff left right := by
    rw [denote_eq_iff, Recipe.checkEquality_iff]
    exact ⟨fun tested _ sub => tested sub rfl, fun same _ sub _ => same sub⟩
  derivation recipe := .given (family := presheaf) (denote recipe)

/-- The general chart-based boundary check and direct guarded recipe
comparison accept exactly the same pairs. -/
theorem equalOn_eq (left right : Recipe d) (guard : Dimension d) :
    language.equalOn left right guard = Recipe.checkEquality guard left right := by
  apply Bool.eq_iff_iff.mpr
  rw [language.equalOn_iff, Recipe.checkEquality_iff]
  constructor
  · intro checked e sub active
    have same := checked sub active
    rw [restrict_denote, restrict_denote, denote_eq_iff] at same
    simpa only [Recipe.read_reindex, cube_right_identity] using same CubeSub.identity
  · intro same e sub active
    rw [restrict_denote, restrict_denote, denote_eq_iff]
    intro f later
    rw [Recipe.read_reindex, Recipe.read_reindex]
    exact same (sub.thenDo later) ((Extent.formula guard).stable active later)

/-- Guarded overlaps of whole lines compare at a generic fresh name,
including every later substitution into that name. -/
theorem linesEqualOn_iff (left right : Recipe (d+1)) (guard : Dimension d) :
    language.linesEqualOn left right guard = true ↔
      ∀ {e} (sub : CubeSub d e), (Extent.formula guard).holds sub →
        ∀ {f} (later : CubeSub (e+1) f),
          left.read (sub.lift.thenDo later) = right.read (sub.lift.thenDo later) := by
  rw [language.linesEqualOn_iff]
  constructor
  · intro equal e sub active f later
    have compared := equal sub active
    rw [restrict_denote, restrict_denote, denote_eq_iff] at compared
    simpa only [Recipe.read_reindex] using compared later
  · intro observed e sub active
    rw [restrict_denote, restrict_denote, denote_eq_iff]
    intro f later
    rw [Recipe.read_reindex, Recipe.read_reindex]
    exact observed sub active later

/-- Comparing the whole wall by chart factorization is equivalent to one
recipe comparison with the exterior face weakened into the line. -/
theorem linesEqualOn_eq (left right : Recipe (d+1)) (guard : Dimension d) :
    language.linesEqualOn left right guard =
      Recipe.checkEquality (guard.subst CubeSub.weaken) left right := by
  apply Bool.eq_iff_iff.mpr
  rw [linesEqualOn_iff, Recipe.checkEquality_iff]
  constructor
  · intro same e line active
    rw [← Extent.formula_pull] at active
    have compared := same (exteriorMap line) active (FibreAxes.specialize (line 0))
    rwa [FibreAxes.lift_specialize_exterior] at compared
  · intro same e sub active f later
    apply same (sub.lift.thenDo later)
    rw [← Extent.formula_pull]
    change (Extent.formula guard).holds (CubeSub.weaken.thenDo (sub.lift.thenDo later))
    rw [← cube_compose, weaken_lift, cube_compose]
    exact (Extent.formula guard).stable active (CubeSub.weaken.thenDo later)

def overTerminal : CodedMap language terminalLanguage where
  map := {
    apply := fun _ => ()
    natural := fun _ _ => rfl }
  encode _ := ()
  sound _ := rfl

theorem checkedBox_reindex (raw : RawBox language terminalLanguage d)
    (checked : raw.check overTerminal = true) (sub : CubeSub d e) :
    ((raw.reindex sub).certify overTerminal (RawBox.check_reindex checked sub)).box =
      (raw.certify overTerminal checked).box.pull sub :=
  RawBox.Checked.reindex_box _ sub _

namespace Examples

private def i : Dimension 2 := .literal 0 true
private def j : Dimension 2 := .literal 1 true
private def time : Dimension 3 := .literal 0 true
private def iLine : Dimension 3 := .literal 1 true

private def fields (tag : Nat) : Recipe d :=
  .pair (.fixed (.atom tag)) (.bind (.fixed (.atom 17)))

private def first : Row language 2 :=
  ⟨i.neg, .choose (.face (.meet time iLine)) (fields 9) (fields 4)⟩

private def next : Row language 2 := ⟨j.neg, fields 4⟩

private def bad : Row language 2 :=
  ⟨j.neg, .choose (.face time) (fields 7) (fields 4)⟩

private def goodBox : RawBox language terminalLanguage 2 :=
  ⟨(), fields 4, [first, next]⟩

private def badBox : RawBox language terminalLanguage 2 :=
  ⟨(), fields 4, [first, bad]⟩

private def singleBadRow : RawBox language terminalLanguage 2 :=
  ⟨(), fields 4, [bad]⟩

private def reverseI : CubeSub 2 2 :=
  fun name => Fin.cases (.literal 0 false) (fun _ => .literal 1 true) name

/-- Both dormant lines give the same code at the generic identity,
but their observational classes differ at the active endpoint. -/
theorem identity_reading_misses_conflict :
    first.line.read CubeSub.identity = bad.line.read CubeSub.identity ∧
    language.denote first.line ≠ language.denote bad.line :=
  ⟨rfl, fun same => by
    let endpoint : CubeSub 3 0 := fun name => Fin.cases .top (fun _ => .bottom) name
    have observed := ((denote_eq_iff _ _).mp same) endpoint
    change View.pair (View.atom 4) _ = View.pair (View.atom 7) _ at observed
    exact (by decide : 4 ≠ 7) (View.atom.inj (View.pair.inj observed).1)⟩

#guard (singleBadRow.checkBox overTerminal).isSome
#guard language.linesEqualOn first.line next.line (.meet i.neg j.neg)
#guard !(language.linesEqualOn first.line bad.line (.meet i.neg j.neg))
#guard (goodBox.checkBox overTerminal).isSome
#guard !(badBox.checkBox overTerminal).isSome
#guard ((goodBox.reindex reverseI).checkBox overTerminal).isSome

end Examples

end NatCubical.Glue.Sections.RecipeJudgement
