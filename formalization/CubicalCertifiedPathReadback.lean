import CubicalRecipeJudgement
import CubicalGuardedPathReadback

namespace NatCubical.Glue.Sections.CertifiedPathReadback

open BoundSides (CubeSub Dimension)
open NormalCodeComparison (Recipe Template View)
open RecipeJudgement (Same)
open GuardedReadback (endpointGuard)
open FibreAxes (specialize)

private theorem same_iff_checked (first next : Recipe d) :
    Recipe.checkEquality .top first next = true ↔ Same first next := by
  rw [Recipe.checkEquality_iff]
  exact ⟨fun check _ sub => check sub rfl, fun same _ sub _ => same sub⟩

/-- A line in the fresh dimension and two written boundary codes. -/
structure RawPath (d : Nat) where
  body : Recipe (d+1)
  endpoint : Bool → Recipe d

namespace RawPath

def boundary (path : RawPath d) : Prop :=
  ∀ side, Same (path.body.reindex (CubeSub.close side)) (path.endpoint side)

def check (path : RawPath d) : Bool :=
  Recipe.checkEquality .top (path.body.reindex (CubeSub.close false)) (path.endpoint false) &&
  Recipe.checkEquality .top (path.body.reindex (CubeSub.close true)) (path.endpoint true)

theorem check_iff (path : RawPath d) : path.check = true ↔ path.boundary := by
  rw [check, Bool.and_eq_true, same_iff_checked, same_iff_checked]
  exact ⟨fun ⟨lower, upper⟩ side => Bool.casesOn side lower upper, fun both => ⟨both false, both true⟩⟩

def reindex (path : RawPath d) (sub : CubeSub d e) : RawPath e :=
  ⟨path.body.reindex sub.lift, fun side => (path.endpoint side).reindex sub⟩

theorem boundary_reindex {path : RawPath d} (valid : path.boundary) (sub : CubeSub d e) :
    (path.reindex sub).boundary := by
  intro side f next
  change (((path.body.reindex sub.lift).reindex (CubeSub.close side)).read next) =
    ((path.endpoint side).reindex sub).read next
  rw [Recipe.read_reindex, Recipe.read_reindex, Recipe.read_reindex, ← cube_compose,
    CubeSub.lift_close, cube_compose]
  exact ((path.body.read_reindex (CubeSub.close side) (sub.thenDo next)).symm).trans
    (valid side (sub.thenDo next))

def beta (path : RawPath d) (position : Dimension d) : Recipe d :=
  path.body.reindex (specialize position)

/-- The executable order may select a written endpoint before touching
the line body. The boundary certificate will justify removing that order. -/
def priority (path : RawPath d) (position : Dimension d) : Recipe d :=
  .choose (endpointGuard position false) (path.endpoint false)
    (.choose (endpointGuard position true) (path.endpoint true) (path.beta position))

theorem beta_reindex (path : RawPath d) (position : Dimension d) (sub : CubeSub d e) :
    Same ((path.reindex sub).beta (position.subst sub)) ((path.beta position).reindex sub) := by
  intro f next
  simp only [reindex, beta, Recipe.read_reindex]
  rw [← cube_compose, ← cube_compose, PathLine.Member.specialize_restrict]

private theorem endpoint_cube (position : Dimension d) (sub : CubeSub d e) (side : Bool)
    (forced : (endpointGuard position side).extent.holds sub) :
    CubeEquivalent ((specialize position).thenDo sub) ((CubeSub.close side).thenDo sub) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  cases side
  · exact forced valuation
  · exact forced valuation

theorem beta_onEndpoint {path : RawPath d} (valid : path.boundary) (position : Dimension d)
    (sub : CubeSub d e) (side : Bool) (forced : (endpointGuard position side).extent.holds sub) :
    (path.beta position).read sub = (path.endpoint side).read sub := by
  unfold beta
  rw [Recipe.read_reindex]
  exact (RecipeJudgement.read_congruent path.body (endpoint_cube position sub side forced)).trans
    (((path.body.read_reindex (CubeSub.close side) sub).symm).trans (valid side sub))

/-- Endpoint selection and body substitution agree at all generalized
cubes. The equation applies even when an endpoint appears only after pullback. -/
theorem priority_agrees_beta {path : RawPath d} (valid : path.boundary) (position : Dimension d) :
    Same (path.priority position) (path.beta position) := by
  intro e sub
  cases lower : (endpointGuard position false).check sub with
  | true =>
    simp only [priority, Recipe.read, lower, ite_true]
    exact (beta_onEndpoint valid position sub false (((endpointGuard position false).check_iff sub).mp lower)).symm
  | false =>
    cases upper : (endpointGuard position true).check sub with
    | true =>
      simp only [priority, Recipe.read, lower, upper, Bool.false_eq_true, ite_false, ite_true]
      exact (beta_onEndpoint valid position sub true (((endpointGuard position true).check_iff sub).mp upper)).symm
    | false => simp [priority, Recipe.read, lower, upper]

theorem priority_reindex {path : RawPath d} (valid : path.boundary) (position : Dimension d)
    (sub : CubeSub d e) :
    Same ((path.reindex sub).priority (position.subst sub)) ((path.priority position).reindex sub) := by
  intro f next
  refine (priority_agrees_beta (boundary_reindex valid sub) (position.subst sub) next).trans ?_
  refine (beta_reindex path position sub next).trans ?_
  rw [Recipe.read_reindex, Recipe.read_reindex]
  exact (priority_agrees_beta valid position (sub.thenDo next)).symm

end RawPath

abbrev CheckedPath (d : Nat) := {path : RawPath d // path.boundary}

def checkPath (path : RawPath d) : Option (CheckedPath d) :=
  if accepted : path.check = true then some ⟨path, path.check_iff.mp accepted⟩ else none

theorem checkPath_accepted (path : RawPath d) : (checkPath path).isSome = true ↔ path.boundary := by
  by_cases accepted : path.check = true <;> simp [checkPath, accepted, ← path.check_iff]

theorem checkPath_result (path : RawPath d) {checked : CheckedPath d} (same : checkPath path = some checked) :
    checked.val = path := by
  unfold checkPath at same
  split at same
  · exact congrArg Subtype.val (Option.some.inj same).symm
  · cases same

namespace CheckedPath

def reindex (path : CheckedPath d) (sub : CubeSub d e) : CheckedPath e :=
  ⟨path.val.reindex sub, RawPath.boundary_reindex path.property sub⟩

def apply (path : CheckedPath d) (position : Dimension d) : Recipe d :=
  path.val.priority position

theorem apply_beta (path : CheckedPath d) (position : Dimension d) :
    Same (path.apply position) (path.val.beta position) :=
  RawPath.priority_agrees_beta path.property position

theorem apply_onEndpoint (path : CheckedPath d) (position : Dimension d) (sub : CubeSub d e) (side : Bool)
    (forced : (endpointGuard position side).extent.holds sub) :
    (path.apply position).read sub = (path.val.endpoint side).read sub :=
  (path.apply_beta position sub).trans (RawPath.beta_onEndpoint path.property position sub side forced)

theorem apply_reindex (path : CheckedPath d) (position : Dimension d) (sub : CubeSub d e) :
    Same ((path.reindex sub).apply (position.subst sub)) ((path.apply position).reindex sub) :=
  RawPath.priority_reindex path.property position sub

theorem apply_true (path : CheckedPath d) :
    Same (path.apply .top) (path.val.endpoint true) :=
  fun sub => path.apply_onEndpoint .top sub true (fun _ => rfl)

theorem apply_false (path : CheckedPath d) :
    Same (path.apply .bottom) (path.val.endpoint false) :=
  fun sub => path.apply_onEndpoint .bottom sub false (fun _ => rfl)

private theorem lineAt (path : CheckedPath d) (sub : CubeSub (d+1) e) :
    ((path.reindex (exteriorMap sub)).apply (sub 0)).read CubeSub.identity = path.val.body.read sub := by
  rw [apply_beta (path.reindex (exteriorMap sub)) (sub 0) CubeSub.identity]
  simp only [reindex, RawPath.reindex, RawPath.beta, Recipe.read_reindex]
  rw [cube_right_identity, FibreAxes.lift_specialize_exterior]

/-- Applying a weakened path to the generic fresh dimension observes
its entire binder body, also under future refinements. -/
theorem eta (path : CheckedPath d) :
    Same ((path.reindex (CubeSub.weaken : CubeSub d (d+1))).apply (.literal 0 true)) path.val.body := by
  intro e sub
  rw [apply_beta (path.reindex CubeSub.weaken) (.literal 0 true)]
  simp only [reindex, RawPath.reindex, RawPath.beta, Recipe.read_reindex]
  rw [← cube_compose]
  have generic : (CubeSub.weaken : CubeSub d (d+1)).lift.thenDo (specialize (.literal 0 true)) =
      (CubeSub.identity : CubeSub (d+1) (d+1)) :=
    FibreAxes.lift_specialize_exterior CubeSub.identity
  rw [generic, cube_left_identity]

def checkExtensional (first next : CheckedPath d) : Bool :=
  Recipe.checkEquality .top first.val.body next.val.body

theorem checkExtensional_iff (first next : CheckedPath d) :
    checkExtensional first next = true ↔
      ∀ {e} (sub : CubeSub d e) (position : Dimension e),
        Same ((first.reindex sub).apply position) ((next.reindex sub).apply position) := by
  rw [checkExtensional, same_iff_checked]
  constructor
  · intro line e sub position f further
    rw [apply_beta (first.reindex sub) position, apply_beta (next.reindex sub) position]
    simp only [reindex, RawPath.reindex, RawPath.beta, Recipe.read_reindex]
    exact line _
  · intro applications e sub
    have agreement := applications (exteriorMap sub) (sub 0) CubeSub.identity
    rwa [lineAt first sub, lineAt next sub] at agreement

theorem checkExtensional_reindex {first next : CheckedPath d} (same : first.checkExtensional next = true)
    (sub : CubeSub d e) : (first.reindex sub).checkExtensional (next.reindex sub) = true := by
  apply (same_iff_checked _ _).mpr
  intro f later
  simp only [reindex, RawPath.reindex, Recipe.read_reindex]
  exact (same_iff_checked _ _).mp same (sub.lift.thenDo later)

end CheckedPath

namespace Semantics

open RecipeJudgement (presheaf denote)

def endpointPairs : Presheaf.{0} where
  At d := presheaf.At d × presheaf.At d
  restrict ends sub := (presheaf.restrict ends.1 sub, presheaf.restrict ends.2 sub)
  identity ends := Prod.ext (presheaf.identity ends.1) (presheaf.identity ends.2)
  compose ends first next := Prod.ext (presheaf.compose ends.1 first next) (presheaf.compose ends.2 first next)
  congruent := by
    intro d e ends _ _ same
    exact Prod.ext (presheaf.congruent ends.1 same) (presheaf.congruent ends.2 same)

private def overTerminal : Map presheaf Russell.terminalContext :=
  ⟨fun _ => (), fun _ _ => rfl⟩

/-- The two endpoint projections of the cubical observation presheaf. -/
def line : PathLine endpointPairs overTerminal where
  line _ := ()
  natural _ _ := rfl
  endpoint
    | false => ⟨fun ends => ends.1, fun _ _ => rfl⟩
    | true => ⟨fun ends => ends.2, fun _ _ => rfl⟩
  endpoint_at _ _ := rfl

def parameter (path : CheckedPath d) : endpointPairs.At d :=
  (denote (path.val.endpoint false), denote (path.val.endpoint true))

/-- An accepted finite code denotes an actual Path member in the
observation presheaf with the checked endpoint pair. -/
def member (path : CheckedPath d) : line.Member (parameter path) where
  value := denote path.val.body
  atLine := rfl
  endpoint side := by
    cases side with
    | false => exact (RecipeJudgement.denote_eq_iff _ _).mpr (path.property false)
    | true => exact (RecipeJudgement.denote_eq_iff _ _).mpr (path.property true)

theorem member_apply (path : CheckedPath d) (position : Dimension d) :
    denote (path.apply position) = (member path).evaluate position :=
  (RecipeJudgement.denote_eq_iff _ _).mpr (path.apply_beta position)

theorem member_reindex (path : CheckedPath d) (sub : CubeSub d e) :
    HEq ((member path).restrict sub) (member (path.reindex sub)) :=
  PathLine.Member.heq_value (data := line) rfl rfl

theorem checkExtensional_iff_member (first next : CheckedPath d) :
    first.checkExtensional next = true ↔ (member first).value = (member next).value :=
  (same_iff_checked _ _).trans (RecipeJudgement.denote_eq_iff _ _).symm

/-- Every path member of the observation presheaf is represented by a
finite certified body when its displayed endpoints are given by codes. -/
theorem member_represented (ends : Bool → Recipe d)
    (path : line.Member (d := d) (denote (ends false), denote (ends true))) :
    ∃ checked : CheckedPath d, checked.val.endpoint = ends ∧ (member checked).value = path.value := by
  obtain ⟨body, represents⟩ := Quotient.exists_rep path.value
  have valid : (RawPath.mk body ends).boundary := by
    intro side
    apply (RecipeJudgement.denote_eq_iff _ _).mp
    change denote (body.reindex (CubeSub.close side)) = denote (ends side)
    rw [← RecipeJudgement.restrict_denote]
    change presheaf.restrict (denote body) (CubeSub.close side) = _
    have selected := path.endpoint side
    change denote body = path.value at represents
    rw [represents]
    cases side <;> exact selected
  exact ⟨⟨⟨body, ends⟩, valid⟩, rfl, represents⟩

end Semantics

namespace Example

private def value (name : Nat) : Recipe d := .fixed (.atom name)

private def varyingBody : Recipe 1 :=
  .choose (endpointGuard (.literal 0 true) false) (value 5)
    (.choose (endpointGuard (.literal 0 true) true) (value 7)
      (.fixed (.pair (.atom 11) (.dimension (.literal 0 true)))))

private def varying : RawPath 0 :=
  ⟨varyingBody, fun side => if side then value 7 else value 5⟩

#guard (checkPath varying).isSome
#guard !(checkPath { varying with endpoint := fun _ => value 7 }).isSome

private def checked : CheckedPath 0 := ⟨varying, varying.check_iff.mp rfl⟩

#guard Recipe.checkEquality .top (checked.apply .top) (value 7)
private def raise : CubeSub 0 1 := fun name => Fin.elim0 name

#guard match ((checked.reindex raise).apply (.literal 0 true)).read (CubeSub.identity : CubeSub 1 1) with
  | .pair (.atom 11) (.dimension _) => true
  | _ => false

end Example
end NatCubical.Glue.Sections.CertifiedPathReadback
