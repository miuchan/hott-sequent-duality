import CubicalSignatureNativeRelativeKanBoxArity
import CubicalSignatureNativeRelativeKanSmallness
import CubicalSignatureNativePrefixRelativeMapSpaces
import CubicalSignatureBrownDenominatorComparison
import CubicalSignatureNativeGuardedCellFilling

namespace NatCubical.Glue.Sections.SignatureNativeLoggedKanCover

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanBoxArity (boxes)
open SignatureNativeRelativeKanSmallness (Small SmallAt Presentation)
open SignatureNativePrefixRelativeMapSpaces (Product fst snd)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open SignatureNativeGuardedCellFilling (faceContext inclusion partialAt partialAt_pull)

universe u

noncomputable section

variable (V : Nat → Type (u+1))

abbrev Probe (n d : Nat) := (representable d).At n

/-- Cofree observations at every finite probe dimension. -/
def Tables : Context.{u} where
  At d := ∀ n, Probe n d → V n
  restrict table sub n probe := table n ((cubeMap sub).apply probe)
  identity table := by
    funext n probe
    change table n ((cubeMap CubeSub.identity).apply probe) = table n probe
    rw [cubeMap_identity]
    rfl
  compose table first next := by
    funext n probe
    change table n ((cubeMap first).apply ((cubeMap next).apply probe)) = table n ((cubeMap (first.thenDo next)).apply probe)
    rw [cubeMap_compose]
    rfl
  congruent := by
    intro d e table first next same
    funext n probe
    change table n ((cubeMap first).apply probe) = table n ((cubeMap next).apply probe)
    rw [cubeMap_congruent same]

private theorem read_generic {d n : Nat} (table : (Tables V).At d) (sub : CubeSub d n) :
    (Tables V).restrict table sub n (genericCube n) = table n (Quot.mk _ sub) :=
  congrArg (fun q => table n (Quot.mk _ q)) (cube_right_identity sub)

/-- Any degreewise labelling of cubes extends uniquely to natural
    readings at all probes, by restricting into the labelled degree. -/
def labelled {S : Context.{u}} (mark : ∀ n, S.At n → V n) : Map S (Tables V) where
  apply point n probe := Quot.lift (fun q => mark n (S.restrict point q))
    (fun _ _ same => congrArg (mark n) (S.congruent point same)) probe
  natural point sub := by
    funext n probe
    induction probe using Quot.ind with
    | mk q => exact congrArg (mark n) (S.compose point sub q).symm

theorem labelled_generic_read {S : Context.{u}} (mark : ∀ n, S.At n → V n) {d : Nat} (point : S.At d) :
    (labelled V mark).apply point d (genericCube d) = mark d point :=
  congrArg (mark d) (S.identity point)

theorem tables_small (small : ∀ n, SmallAt.{u,u+1} (V n)) : Small.{u} (Tables V) := by
  intro d
  let presented (n : Nat) := Classical.choice (small n)
  refine ⟨⟨∀ n, Probe n d → (presented n).names,
    fun code n probe => (presented n).read (code n probe), ?_⟩⟩
  intro table
  exact ⟨fun n probe => (presented n).name (table n probe), funext fun n =>
    funext fun probe => (presented n).reads_name (table n probe)⟩

private def tabulate {d : Nat} {face : Extent d} (wall : Partial (Tables V) face)
    (fallback : (Tables V).At d) : (Tables V).At d := fun n probe => by
  classical
  refine Quot.lift (fun q => if active : face.holds q then wall.value q active n (genericCube n)
    else fallback n (Quot.mk _ q)) ?_ probe
  intro first next same
  by_cases active : face.holds first
  · have located := (face.congruent same).mp active
    rw [dite_eq_left active, dite_eq_left located]
    exact congrArg (fun table => table n (genericCube n)) (wall.congruent same active located)
  · have away : ¬ face.holds next := fun there => active ((face.congruent same).mpr there)
    rw [dite_eq_right active, dite_eq_right away]
    exact congrArg (fallback n) (Quot.sound same)

private theorem tabulate_natural {d e : Nat} {face : Extent d} (wall : Partial (Tables V) face)
    (fallback : (Tables V).At d) (sub : CubeSub d e) :
    (Tables V).restrict (tabulate V wall fallback) sub =
      tabulate V (wall.pull sub) ((Tables V).restrict fallback sub) := by
  funext n probe
  induction probe using Quot.ind with
  | mk q => rfl

private theorem tabulate_on {d e : Nat} {face : Extent d} (wall : Partial (Tables V) face)
    (fallback : (Tables V).At d) (sub : CubeSub d e) (active : face.holds sub) :
    (Tables V).restrict (tabulate V wall fallback) sub = wall.value sub active := by
  funext n probe
  induction probe using Quot.ind with
  | mk q =>
    classical
    have along : face.holds (sub.thenDo q) := face.stable active q
    change (if visible : face.holds (sub.thenDo q) then wall.value (sub.thenDo q) visible n (genericCube n)
      else fallback n (Quot.mk _ (sub.thenDo q))) = _
    rw [dite_eq_left along]
    exact (congrArg (fun value => value n (genericCube n)) (wall.natural sub q active along)).symm.trans
      (read_generic V _ q)

private theorem tabulate_at {d n : Nat} {face : Extent d} (wall : Partial (Tables V) face)
    (fallback : (Tables V).At d) (sub : CubeSub d n) (away : ¬ face.holds sub) :
    (tabulate V wall fallback) n (Quot.mk _ sub) = fallback n (Quot.mk _ sub) := by
  classical
  change (if active : face.holds sub then wall.value sub active n (genericCube n)
    else fallback n (Quot.mk _ sub)) = _
  rw [dite_eq_right away]

private theorem tabulate_equal {d : Nat} {first next : Extent d} {left : Partial (Tables V) first}
    {right : Partial (Tables V) next} (sameFace : first = next) (sameWall : HEq left right)
    {one two : (Tables V).At d} (sameFallback : one = two) : tabulate V left one = tabulate V right two := by
  cases sameFace
  cases sameWall
  cases sameFallback
  rfl

section Boundary

variable {D : Context.{u}} (face : CofibrantParameterFace Cofibrations.original D)
  (wall : Map (faceContext face) (Tables V)) (fallback : Map D (Tables V))

/-- Extend labels from an actual cofibrant face, using a natural
    independently prescribed label at every off-face probe. -/
def extendLabels : Map D (Tables V) where
  apply point := tabulate V (partialAt face wall point) (fallback.apply point)
  natural point sub := (tabulate_natural V (partialAt face wall point) (fallback.apply point) sub).trans
    (tabulate_equal V (face.pull point sub) (partialAt_pull face wall point sub) (fallback.natural point sub))

theorem extendLabels_reads : (inclusion face).thenMap (extendLabels V face wall fallback) = wall := by
  apply Map.equal_of_apply_eq
  intro d point
  have reads := tabulate_on V (partialAt face wall point.val) (fallback.apply point.val) CubeSub.identity point.property
  rw [(Tables V).identity] at reads
  exact reads.trans (congrArg wall.apply (Subtype.ext (D.identity point.val)))

theorem extendLabels_off {d : Nat} (point : D.At d) (away : ¬ face.Holds point) :
    (extendLabels V face wall fallback).apply point d (genericCube d) = fallback.apply point d (genericCube d) :=
  tabulate_at V (partialAt face wall point) (fallback.apply point) CubeSub.identity away

end Boundary

section Marked

variable {Q : Context.{u}} (X : Object Q)

abbrev cover := Product X.total (Tables V)
abbrev project : Map (cover V X) X.total := fst X.total (Tables V)
abbrev tag : Map (cover V X) (Tables V) := snd X.total (Tables V)
abbrev over := (project V X).thenMap X.project

def projection : FamilyMap (over V X) X.project (Map.identityMap Q) := ⟨project V X, fun _ => rfl⟩

abbrev coverObject : Object Q := ⟨cover V X, over V X⟩

theorem cover_small (original : Small.{u} X.total) (small : ∀ n, SmallAt.{u,u+1} (V n)) :
    Small.{u} (cover V X) := fun d => (original d).product (tables_small V small d)

private def observeWall {d : Nat} {face : Extent d} (wall : Partial (cover V X) face) : Partial (Tables V) face where
  value sub active := (wall.value sub active).2
  natural sub next before after := congrArg Prod.snd (wall.natural sub next before after)
  congruent same before after := congrArg Prod.snd (wall.congruent same before after)

/-- The old carrier is covered by a uniformly trivial projection. -/
def uniform (blank : ∀ n, V n) : UniformFillers (over := project V X) Cofibrations.original where
  lifts _ _ target wall overWall :=
    ⟨(target, tabulate V (observeWall V X wall) (fun n _ => blank n)), rfl,
      fun sub active => Prod.ext (overWall sub active).symm
        (tabulate_on V (observeWall V X wall) (fun n _ => blank n) sub active)⟩
  natural _ _ wall _ sub _ := by
    apply Prod.ext
    · rfl
    · exact tabulate_natural V (observeWall V X wall) (fun n _ => blank n) sub

variable (original : Kan Cofibrations.original X.project)
  (log : ∀ n, (boxes X).At n → V n)

def inheritedBox {d : Nat} (box : Box (over V X) d) (ok : Cofibrations.original.allows box.extent) :
    (boxes X).At d := ⟨(projection V X).mapBox box, ok⟩

/-- A cover's off-guard labels record the old request at the actual
    probe. On the guard they use the incoming upper wall. -/
def chosen : Kan Cofibrations.original (over V X) where
  compose box ok := (original.compose (projection V X |>.mapBox box) ok,
    tabulate V (observeWall V X (box.side.endpoint true)) (fun n probe =>
      (labelled V log).apply (inheritedBox V X box ok) n probe))
  atUpper box ok := original.atUpper ((projection V X).mapBox box) ok
  natural box ok sub := by
    have mapped := (projection V X).mapBox_pull box sub
    apply Prod.ext
    · exact (original.natural ((projection V X).mapBox box) ok sub).trans
        (original.compose_equal mapped _ _)
    · refine (tabulate_natural V (observeWall V X (box.side.endpoint true))
        ((labelled V log).apply (inheritedBox V X box ok)) sub).trans ?_
      have inheritedReads : (boxes X).restrict (inheritedBox V X box ok) sub =
          inheritedBox V X (box.pull sub) (Cofibrations.original.pull ok sub) := Subtype.ext mapped
      have labels := ((labelled V log).natural (inheritedBox V X box ok) sub).trans
        (congrArg (labelled V log).apply inheritedReads)
      exact congrArg (tabulate V (observeWall V X ((box.pull sub).side.endpoint true))) labels
  full box ok active := by
    apply Prod.ext
    · exact original.full ((projection V X).mapBox box) ok active
    · have read := tabulate_on V (observeWall V X (box.side.endpoint true))
        ((labelled V log).apply (inheritedBox V X box ok)) CubeSub.identity active
      rw [(Tables V).identity] at read
      exact read

/-- Projection back preserves the original chosen operation, even
    though the cofree coordinates record additional data. -/
theorem preserves : (projection V X).Preserves (chosen V X original log) original := fun _ _ => rfl

/-- At a generic probe off the guard, equality of output labels
    tests the literal original box used in the composition. -/
theorem read_off {d : Nat} (box : Box (over V X) d) (ok : Cofibrations.original.allows box.extent)
    (away : ¬ box.extent.holds CubeSub.identity) :
    ((chosen V X original log).compose box ok).2 d (genericCube d) = log d (inheritedBox V X box ok) :=
  (tabulate_at V (observeWall V X (box.side.endpoint true))
    ((labelled V log).apply (inheritedBox V X box ok)) CubeSub.identity away).trans
      (labelled_generic_read V log (inheritedBox V X box ok))


variable (mark : ∀ n, X.total.At n → V n)

/-- Lift the original named points with a label determined solely by
    their original cube. Its underlying raw map is a strict section. -/
def graph : FamilyMap X.project (over V X) (Map.identityMap Q) where
  value := ⟨fun p => (p, (labelled V mark).apply p), fun p sub => Prod.ext rfl ((labelled V mark).natural p sub)⟩
  over _ := rfl

/-- Form the actual chosen output of the graph-lifted request. -/
def run : Map (boxes X) (cover V X) where
  apply p := (chosen V X original log).compose ((graph V X mark).mapBox p.val) p.property
  natural p sub := ((chosen V X original log).natural ((graph V X mark).mapBox p.val) p.property sub).trans
    ((chosen V X original log).compose_equal ((graph V X mark).mapBox_pull p.val sub) _ _)

private theorem graph_box {d : Nat} (p : (boxes X).At d) :
    inheritedBox V X ((graph V X mark).mapBox p.val) p.property = p :=
  Subtype.ext (Box.ext_components rfl rfl rfl (fun _ _ _ => rfl))

theorem run_projects {d : Nat} (p : (boxes X).At d) :
    (project V X).apply ((run V X original log mark).apply p) = original.compose p.val p.property := by
  exact original.compose_equal (congrArg Subtype.val (graph_box V X mark p)) _ _

/-- On a visible request the logged choice returns the original
    labelled answer, because actual full walls govern composition. -/
theorem run_on {d : Nat} (p : (boxes X).At d) (active : p.val.extent.holds CubeSub.identity) :
    (run V X original log mark).apply p = (graph V X mark).value.apply (original.compose p.val p.property) :=
  ((chosen V X original log).full ((graph V X mark).mapBox p.val) p.property active).trans
    (((graph V X mark).value.natural (p.val.side.value CubeSub.identity active) (CubeSub.close true)).trans
      ((congrArg (graph V X mark).value.apply (original.full p.val p.property active)).symm))

/-- On the complement of the actual guard, the generic output
    stores the exact request in an observable coordinate. -/
theorem run_off {d : Nat} (p : (boxes X).At d) (away : ¬ p.val.extent.holds CubeSub.identity) :
    ((run V X original log mark).apply p).2 d (genericCube d) = log d p :=
  (read_off V X original log ((graph V X mark).mapBox p.val) p.property away).trans
    (congrArg (log d) (graph_box V X mark p))

/-- An injective off-guard log makes the underlying request
    recoverable from its entire labelled output. -/
theorem recover_off {d : Nat} (injective : Function.Injective (log d)) (p q : (boxes X).At d)
    (awayP : ¬ p.val.extent.holds CubeSub.identity) (awayQ : ¬ q.val.extent.holds CubeSub.identity)
    (same : (run V X original log mark).apply p = (run V X original log mark).apply q) : p = q :=
  injective ((run_off V X original log mark p awayP).symm.trans
    ((congrArg (fun point => point.2 d (genericCube d)) same).trans (run_off V X original log mark q awayQ)))

end Marked
end
end NatCubical.Glue.Sections.SignatureNativeLoggedKanCover
