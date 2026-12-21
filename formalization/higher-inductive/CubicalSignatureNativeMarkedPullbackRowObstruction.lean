import CubicalSignatureNativeRoofRefinementUnmarked
import SyntacticCwFHammockRoofCompositionHomotopy
import SyntacticCwFTelescopePullbacks
import CubicalSignatureNativeJointSpanMatching

namespace SyntacticCwF.Hammock.MarkedPullbackRows

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open RoofLocalization (Inverse)
open RoofComposition (Row)

universe u
variable {C : SortCategory.{u,u}} (M : Marking C) {A B : C.Obj}
  (w : C.Hom B A) (s : C.Hom A B) (marked : M.weak w) (splits : C.thenDo s w = C.id A)

local infixr:70 " ≫ " => C.thenDo

/-- The first row uses the actual section as its central forward leg. -/
def firstRow : Row M A B :=
  ⟨A, B, B, C.id A, M.identity A, s, C.id B, M.identity B, C.id B⟩

/-- The second row uses the actual cover as its central backward leg. -/
def nextRow : Row M A B :=
  ⟨A, A, B, C.id A, M.identity A, C.id A, w, marked, C.id B⟩

/-- All three internal vertical legs of the original four-column
    ladder are marked. Its two central squares are strictly commuting. -/
def ladder : Row.Move M (firstRow M s) (nextRow M w marked) where
  firstMap := C.id A
  firstMarked := M.identity A
  middleMap := w
  middleMarked := marked
  lastMap := C.id B
  lastMarked := M.identity B
  left := C.id_then _
  across := (C.id_then _).trans splits.symm
  backward := rfl
  right := C.id_then _

def firstPullback : Pullback (D := C) s (C.id B) :=
  SyntacticCwF.identityPullback s

def nextPullback : Pullback (D := C) (C.id A) w :=
  SyntacticCwF.swapPullback (SyntacticCwF.identityPullback w)

variable {w s}

/-- Any strict comparison of the literal row pullbacks has the
    original unmarked section as its underlying arrow. -/
theorem literal_comparison (move : C.Hom (firstPullback s).apex (nextPullback w).apex)
    (right : move ≫ (nextPullback w).right = (firstPullback s).right ≫ C.id B) : move = s :=
  (C.then_id move).symm.trans (right.trans (C.then_id s))

/-- Up to strict comparison isomorphisms the forced map is always the
    same section, independently of the two chosen universal cones. -/
theorem comparison_through_isos
    (first : Pullback (D := C) s (C.id B)) (next : Pullback (D := C) (C.id A) w)
    (move : C.Hom first.apex next.apex) (right : move ≫ next.right = first.right ≫ C.id B) :
    (SyntacticCwF.comparePullbacks (firstPullback s) first).forward ≫ move ≫
      (SyntacticCwF.comparePullbacks next (nextPullback w)).forward = s := by
  let into := SyntacticCwF.comparePullbacks (firstPullback s) first
  let out := SyntacticCwF.comparePullbacks next (nextPullback w)
  have outReads : out.forward = next.right :=
    (C.then_id out.forward).symm.trans out.readsRight
  exact (congrArg (fun h => into.forward ≫ move ≫ h) outReads).trans
    ((congrArg (fun h => into.forward ≫ h) right).trans
      ((congrArg (fun h => into.forward ≫ h) (C.then_id first.right)).trans into.readsRight))

/-- The obstruction survives arbitrary changes of pullback choices
    whenever comparison isomorphisms carry the original mark. -/
theorem no_marked_comparison
    (marksIso : ∀ {P Q : C.Obj} (f : C.Hom P Q), Inverse f → M.weak f)
    (unmarked : ¬ M.weak s)
    (first : Pullback (D := C) s (C.id B)) (next : Pullback (D := C) (C.id A) w)
    (move : C.Hom first.apex next.apex) (right : move ≫ next.right = first.right ≫ C.id B) :
    ¬ M.weak move := by
  intro hasMark
  let into := SyntacticCwF.comparePullbacks (firstPullback s) first
  let out := SyntacticCwF.comparePullbacks next (nextPullback w)
  exact unmarked (comparison_through_isos first next move right ▸
    M.compose (marksIso into.forward into.inverse) (M.compose hasMark (marksIso out.forward out.inverse)))

end SyntacticCwF.Hammock.MarkedPullbackRows

namespace NatCubical.Glue.Sections.SignatureNativeMarkedPullbackRowObstruction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeRoofRefinementUnmarked (point labelsAt labelsRoof refinement narrowMarks refinement_not_marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open SyntacticCwF.Hammock
open SyntacticCwF.Hammock.MarkedPullbackRows

noncomputable section

variable {K : Context.{0}} (P : Prefix K) (old : P.models.Obj)

private abbrev markedCategory {D : PrincipalMatching.SortCategory.{1,1}} (_ : Marking D) := D
private abbrev C := markedCategory (narrowMarks P)
private abbrev w := (labelsRoof P old).left
private abbrev s := (refinement P old).value
private abbrev M := narrowMarks P

/-- A strict ladder of original native span arrows with the same
    earlier model and signed endpoints throughout. All relevant
    vertical and horizontal backward arrows are originally marked. -/
def originalLadder : RoofComposition.Row.Move (M P)
    (firstRow (M P) (s P old)) (nextRow (M P) (w P old) (labelsRoof P old).cover) :=
  ladder (M P) (w P old) (s P old) (labelsRoof P old).cover (refinement P old).left

/-- Rowwise literal pullback normalization cannot assemble this actual
    native ladder into a marked apex column. -/
theorem no_literal_marked_comparison
    (move : (C P).Hom (firstPullback (s P old)).apex (nextPullback (w P old)).apex)
    (right : (C P).thenDo move (nextPullback (w P old)).right =
      (C P).thenDo (firstPullback (s P old)).right ((C P).id (labelsAt P old))) :
    ¬ (M P).weak move :=
  fun mark => refinement_not_marked P old
    (Eq.mp (congrArg (fun f => (M P).weak f) (literal_comparison move right)) mark)

/-- The genuine two-row hammock word before compressing the middle
    forward–backward pair. -/
def originalWord :
    Word (Column.marking (M P) 1) (Column.constant (M P) 1 (point P old))
      (Column.constant (M P) 1 (labelsAt P old)) :=
  let R := RoofComposition.Row.category (M P) (point P old) (labelsAt P old)
  let all : Marking R := ⟨fun _ => True, fun _ => trivial, fun _ _ => trivial⟩
  RoofComposition.Row.word (markedArrowColumn all (originalLadder P old) trivial).diagram

/-- The same obstruction holds for every pair of chosen actual native
    pullbacks and every map reading the original right-hand square. -/
theorem no_chosen_marked_comparison
    (first : Pullback (D := C P) (s P old) ((C P).id (labelsAt P old)))
    (next : Pullback (D := C P) ((C P).id (point P old)) (w P old))
    (move : (C P).Hom first.apex next.apex)
    (right : (C P).thenDo move next.right = (C P).thenDo first.right ((C P).id (labelsAt P old))) :
    ¬ (M P).weak move :=
  no_marked_comparison (M P) (fun f iso => (SignatureNativeJointSpanMatching.isoMarked f iso).1)
    (refinement_not_marked P old) first next move right

end
end NatCubical.Glue.Sections.SignatureNativeMarkedPullbackRowObstruction
