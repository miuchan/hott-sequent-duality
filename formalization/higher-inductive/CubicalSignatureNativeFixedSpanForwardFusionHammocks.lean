import CubicalSignatureNativeFixedSpanForwardFusion
import SyntacticCwFHammockRoofCompositionHomotopy

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFusionHammocks

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeFixedSpanHammockEntrance (originalMarks)
open SignatureNativeFixedSpanMovingRoofReplacement (Arrows selected exit cover exit_marked)
open SignatureNativeFixedSpanForwardFusion (apex middle source target single single_marked firstLeg first_marked secondLeg)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofNerves
open SyntacticCwF.Hammock
open SyntacticCwF.Hammock.RoofComposition (Row constantRoofWord)

universe u
noncomputable section

variable {K : Context.{u}} {ends : Bool → Model K} {X Y Z : ReedySpan ends}
  (f : (category ends).Hom X Y) (g : (category ends).Hom Y Z)

private abbrev C := category ends
private abbrev M := originalMarks ends
local infixr:70 " ≫ " => C.thenDo

private abbrev named {A B : ReedySpan ends} (h : C.Hom A B) : (Arrows ends).Obj :=
  ⟨A, B, h, trivial⟩

/-- The original forward replacement roof has its original marked
    return on the left, and its original marked output on the right. -/
def roof {A B : ReedySpan ends} (h : C.Hom A B) : Cocycle M.weak A B :=
  ⟨selected (named h), exit (named h), cover (named h), exit_marked (named h)⟩

/-- A common originally marked roof with precisely the old outer legs. -/
def common : Cocycle M.weak X Z :=
  ⟨apex f g, firstLeg f g ≫ (roof f).left, secondLeg f g ≫ (roof g).right,
    M.compose (first_marked f g) (roof f).cover⟩

private def commonRow : Row M X Z :=
  ⟨(common f g).apex, (roof g).apex, (roof g).apex, (common f g).left, (common f g).cover,
    secondLeg f g, C.id _, M.identity _, (roof g).right⟩

private def composedRow : Row M X Z :=
  ⟨(roof f).apex, Y, (roof g).apex, (roof f).left, (roof f).cover,
    (roof f).right, (roof g).left, (roof g).cover, (roof g).right⟩

private def towardPair : Row.Move M (commonRow f g) (composedRow f g) where
  firstMap := firstLeg f g
  firstMarked := first_marked f g
  middleMap := (roof g).left
  middleMarked := (roof g).cover
  lastMap := C.id _
  lastMarked := M.identity _
  left := rfl
  across := middle f g
  backward := rfl
  right := C.id_then _

private def pivotRow : Row M X Z :=
  ⟨(common f g).apex, (roof (f ≫ g)).apex, (roof (f ≫ g)).apex, (common f g).left, (common f g).cover,
    single f g, C.id _, M.identity _, (roof (f ≫ g)).right⟩

private def fusedRow : Row M X Z :=
  ⟨(roof (f ≫ g)).apex, (roof (f ≫ g)).apex, (roof (f ≫ g)).apex,
    (roof (f ≫ g)).left, (roof (f ≫ g)).cover, C.id _, C.id _, M.identity _, (roof (f ≫ g)).right⟩

private def towardSingle : Row.Move M (pivotRow f g) (fusedRow f g) where
  firstMap := single f g
  firstMarked := single_marked f g
  middleMap := C.id _
  middleMarked := M.identity _
  lastMap := C.id _
  lastMarked := M.identity _
  left := source f g
  across := rfl
  backward := rfl
  right := C.id_then _

private abbrev diagram {a b : Row M X Z} (move : Row.Move M a b) :
    Nerve.Simplex (Row.category M X Z) 1 :=
  let all : Marking (Row.category M X Z) := ⟨fun _ => True, fun _ => trivial, fun _ _ => trivial⟩
  (markedArrowColumn all move trivial).diagram

/-- An actual original marked hammock edge from the common roof to
    the concatenation of the two chosen forward replacements. -/
def pairEdge : Grade M 1 X Z := Word.reduce (Row.word (diagram (towardPair f g)))

/-- An actual original marked hammock edge from the same common
    roof to the chosen forward replacement of the composite. -/
def singleEdge : Grade M 1 X Z := Word.reduce (Row.word (diagram (towardSingle f g)))

private abbrev vertex (row : Cocycle M.weak X Z) : Grade M 0 X Z :=
  Word.reduce (constantRoofWord M (fun _ h => h) 0 row)

theorem pair_zero :
    (restriction M (Nerve.constantTime 0 false)).map (pairEdge f g) = vertex (common f g) := by
  let head : Edge (Column.marking M 0) .backward (Column.constant M 0 X) (Column.constant M 0 (apex f g)) :=
    ⟨Column.constantHom M 0 (common f g).left, Column.constant_marked M 0 (common f g).cover⟩
  let across : Edge (Column.marking M 0) .forward (Column.constant M 0 (apex f g)) (Column.constant M 0 (roof g).apex) :=
    Column.constantHom M 0 (secondLeg f g)
  let close : Edge (Column.marking M 0) .forward (Column.constant M 0 (roof g).apex) (Column.constant M 0 Z) :=
    Column.constantHom M 0 (roof g).right
  exact (restrict_word M (Nerve.constantTime 0 false) (Row.word (diagram (towardPair f g)))).trans
    ((Word.reduce_eq_of_steps (.single (.inside head (.inside across (.drop .backward (.cons .forward close (.nil _))))))).trans
      (Word.reduce_eq_of_steps (.single (.inside head (.fuse across close (.nil _))))))

theorem pair_one :
    (restriction M (Nerve.constantTime 0 true)).map (pairEdge f g) =
      (degree M 0).thenDo (vertex (roof f)) (vertex (roof g)) :=
  (restrict_word M (Nerve.constantTime 0 true) (Row.word (diagram (towardPair f g)))).trans
    (Word.reduce_append (constantRoofWord M (fun _ h => h) 0 (roof f))
      (constantRoofWord M (fun _ h => h) 0 (roof g))).symm

theorem single_zero :
    (restriction M (Nerve.constantTime 0 false)).map (singleEdge f g) = vertex (common f g) := by
  let head : Edge (Column.marking M 0) .backward (Column.constant M 0 X) (Column.constant M 0 (apex f g)) :=
    ⟨Column.constantHom M 0 (common f g).left, Column.constant_marked M 0 (common f g).cover⟩
  let across : Edge (Column.marking M 0) .forward (Column.constant M 0 (apex f g)) (Column.constant M 0 (roof (f ≫ g)).apex) :=
    Column.constantHom M 0 (single f g)
  let close : Edge (Column.marking M 0) .forward (Column.constant M 0 (roof (f ≫ g)).apex) (Column.constant M 0 Z) :=
    Column.constantHom M 0 (roof (f ≫ g)).right
  have source := (restrict_word M (Nerve.constantTime 0 false) (Row.word (diagram (towardSingle f g)))).trans
    ((Word.reduce_eq_of_steps (.single (.inside head (.inside across (.drop .backward (.cons .forward close (.nil _))))))).trans
      (Word.reduce_eq_of_steps (.single (.inside head (.fuse across close (.nil _))))))
  exact source.trans (congrArg Word.reduce (congrArg (fun arrow =>
    Word.cons .backward head (Word.cons .forward (Column.constantHom M 0 arrow)
      (Word.nil (M := Column.marking M 0) (Column.constant M 0 Z)))) (target f g)))

theorem single_one :
    (restriction M (Nerve.constantTime 0 true)).map (singleEdge f g) = vertex (roof (f ≫ g)) := by
  let head : Edge (Column.marking M 0) .backward (Column.constant M 0 X) (Column.constant M 0 (roof (f ≫ g)).apex) :=
    ⟨Column.constantHom M 0 (roof (f ≫ g)).left, Column.constant_marked M 0 (roof (f ≫ g)).cover⟩
  let last : Edge (Column.marking M 0) .forward (Column.constant M 0 (roof (f ≫ g)).apex) (Column.constant M 0 Z) :=
    Column.constantHom M 0 (roof (f ≫ g)).right
  exact (restrict_word M (Nerve.constantTime 0 true) (Row.word (diagram (towardSingle f g)))).trans
    (Word.reduce_eq_of_steps (.more (.inside head (.drop .forward _))
      (.single (.inside head (.drop .backward (.cons .forward last (.nil _)))))))

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFusionHammocks
