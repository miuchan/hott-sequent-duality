import CubicalSignatureNativeVaryingArrowReplacement
import CubicalSignatureNativeVaryingTableMarkAction
import CubicalSignatureNativeVerticalSignedPathMarkAction
import SyntacticCwFHammockMarkedRowsCofinality
import SyntacticCwFHammockMarkedClassificationReplacement

namespace NatCubical.Glue.Sections.SignatureNativeVaryingLineRowCofinality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category)
open SignatureNativeCodeLineFixedFibre (fixedEnds read readMove installMove installMove_marked_iff)
open SignatureNativeFixedCodeLineTransport (Move)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills lineMarks)
open SignatureNativeVaryingArrowReplacement
  (replacement back advance graph back_marked advance_marked graph_back graph_advance graph_old
    replacement_old replacement_map_old reindexed toReindexed toReindexed_earlier toTarget chosenPath replacement_path_natural)
open SignatureNativeMixedCodeLineExtension (Marked)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open SyntacticCwF.Hammock
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u j

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev C := category ends
private abbrev V := lineMarks ends
private abbrev M := SignatureNativeVaryingMarkedTransportRows.lineMarks ends
private abbrev inputs := MovingRoofs.arrows (M ends)

private def arrows : Transformation (UnrestrictedArrowSquares.source (M ends))
    (UnrestrictedArrowSquares.target (M ends)) where
  component f := f.value
  natural sq := sq.commutes.symm

private theorem coarse (f : (inputs ends).Obj) : P.Marked f.value.native.old := f.weak

variable (fills : RelativeEndpointFills ends)

/-- The globally chosen original replacement acts even along
unrestricted horizontal squares of the classification row. -/
def moving : MovingRoofs.Replacement (V ends) (M ends) where
  selected := replacement (arrows ends) (coarse ends) fills
  cover := advance (arrows ends) (coarse ends) fills
  exit := back (arrows ends) (coarse ends) fills
  graph := graph (arrows ends) (coarse ends) fills
  coverMarked := advance_marked (arrows ends) (coarse ends) fills
  exitMarked := back_marked (arrows ends) (coarse ends) fills
  graph_cover := graph_advance (arrows ends) (coarse ends) fills
  graph_exit := graph_back (arrows ends) (coarse ends) fills

private theorem mark_over_identity {A D : P.models.Obj} {p : P.models.Hom A D}
    (same : D = A) (reads : HEq p (P.models.id A)) : P.Marked p := by
  cases same
  exact (eq_of_heq reads).symm ▸ P.identityMarked A

private theorem old_identity_heq {A D : P.models.Obj} (same : A = D) : HEq (P.models.id A) (P.models.id D) := by
  cases same
  rfl

theorem graphMarked (f : (inputs ends).Obj) : (M ends).weak ((moving ends fills).graph.component f) :=
  mark_over_identity (replacement_old (arrows ends) (coarse ends) fills f) (graph_old (arrows ends) (coarse ends) fills f)

section IdentitySource

variable {X Y Z : Model ends} (f : Arrow X Y) (g : Arrow X Z)
  (fMark : P.Marked f.native.old) (gMark : P.Marked g.native.old)
  (v : Arrow Y Z) (triangle : f.thenMap v = g)

private abbrev input₀ : (inputs ends).Obj := ⟨X, Y, f, fMark⟩
private abbrev input₁ : (inputs ends).Obj := ⟨X, Z, g, gMark⟩

private abbrev receivingSquare : (inputs ends).Hom (input₀ ends f fMark) (input₁ ends g gMark) :=
  ⟨Arrow.id X, v, triangle.trans ((C ends).id_then g).symm⟩

private abbrev reindex := reindexed (arrows ends) (coarse ends) fills
private abbrev compare := toReindexed (arrows ends) (coarse ends) fills
private abbrev toOld := toTarget (arrows ends) (coarse ends) fills
private abbrev move := (reindex ends fills).map (receivingSquare ends f g fMark gMark v triangle)

private theorem move_base : (move ends fills f g fMark gMark v triangle).native.old = P.models.id X.old :=
  rfl

include triangle in
private theorem move_marked (targetMarked : Marked P ends v) :
    Marked P ends (move ends fills f g fMark gMark v triangle) :=
  SignatureNativeVaryingTableMarkAction.comparedMarked v f.native.old (fills _ fMark)
    (congrArg (fun arrow => arrow.native.old) triangle).symm (fills _ gMark)
    (move ends fills f g fMark gMark v triangle) (move_base ends fills f g fMark gMark v triangle)
    ((toOld ends fills).natural (receivingSquare ends f g fMark gMark v triangle)) targetMarked

private abbrev one : Move (fixedEnds ends X.old) (read ends X)
    (read ends ((reindex ends fills).obj (input₀ ends f fMark))) :=
  readMove ⟨(compare ends fills).component (input₀ ends f fMark), rfl⟩

private abbrev two : Move (fixedEnds ends X.old) (read ends X)
    (read ends ((reindex ends fills).obj (input₁ ends g gMark))) :=
  readMove ⟨(compare ends fills).component (input₁ ends g gMark), rfl⟩

private abbrev change : Move (fixedEnds ends X.old)
    (read ends ((reindex ends fills).obj (input₀ ends f fMark)))
    (read ends ((reindex ends fills).obj (input₁ ends g gMark))) :=
  readMove ⟨move ends fills f g fMark gMark v triangle, move_base ends fills f g fMark gMark v triangle⟩

private abbrev lineCat := SignatureNativeFixedCodeLineTransport.category (fixedEnds ends X.old)

private theorem fixed_square :
    (lineCat (ends := ends) (X := X)).thenDo ((lineCat (ends := ends) (X := X)).id (read ends X))
      (two ends fills g gMark) =
    (lineCat (ends := ends) (X := X)).thenDo (one ends fills f fMark) (change ends fills f g fMark gMark v triangle) :=
  Move.ext _ (FamilyMap.equal_of_value_eq fun p => congrArg (fun m => m.native.value.value.apply p)
    ((compare ends fills).natural (receivingSquare ends f g fMark gMark v triangle)))

set_option maxHeartbeats 1000000 in
include triangle in
private theorem action_same_source (targetMarked : Marked P ends v) :
    Marked P ends ((moving ends fills).selected.map (receivingSquare ends f g fMark gMark v triangle)) := by
  let sq := receivingSquare ends f g fMark gMark v triangle
  let selected := (moving ends fills).selected.map sq
  let v₀ := one ends fills f fMark
  let v₁ := two ends fills g gMark
  let t := change ends fills f g fMark gMark v triangle
  let I := (lineCat (ends := ends) (X := X)).id (read ends X)
  have first : (installMove v₀).val = (compare ends fills).component (input₀ ends f fMark) := rfl
  have next : (installMove v₁).val = (compare ends fills).component (input₁ ends g gMark) := rfl
  have tRead : (installMove t).val = move ends fills f g fMark gMark v triangle := rfl
  have sameLeft := (back (arrows ends) (coarse ends) fills).natural sq
  have sameRight := replacement_path_natural (arrows ends) (coarse ends) fills sq
  have selectedBase := replacement_map_old (arrows ends) (coarse ends) fills sq
  have oldEq := replacement_old (arrows ends) (coarse ends) fills (input₀ ends f fMark)
  have targetUniform : SignatureNativeUniverseRoofs.Marked t.whole :=
    (installMove_marked_iff t).mp (tRead.symm ▸ move_marked ends fills f g fMark gMark v triangle targetMarked)
  exact SignatureNativeVerticalSignedPathMarkAction.marked (f := v₀) (g := v₁) I t
    (fixed_square ends fills f g fMark gMark v triangle) selected sameLeft sameRight
    (BrownDenominators.UniformFillers.identity _ Cofibrations.original) (Classical.choice targetUniform).kan
    (selectedBase.trans (old_identity_heq oldEq.symm))

end IdentitySource

/-- With the source fixed, the globally chosen replacement action
keeps an original mark on the actual middle line across arbitrary
original marked target changes. -/
theorem actionAlongTarget : MarkedRowsCofinality.ActionAlongTarget (V ends) (M ends) (moving ends fills) := by
  intro a b sq same fixes marked
  rcases a with ⟨X, Y, f, fm⟩
  rcases b with ⟨X', Z, g, gm⟩
  change X = X' at same
  subst X'
  rcases sq with ⟨left, right, square⟩
  change HEq left (Arrow.id X) at fixes
  cases eq_of_heq fixes
  have equality : f.thenMap right = g := square.trans ((C ends).id_then g)
  exact action_same_source ends fills f g fm gm right equality marked

theorem keeps {X Y : Model ends} (f : Arrow X Y) (mark : (V ends).weak f) : (M ends).weak f := mark.1

/-- Widening the original relative marks to the earlier marks gives
an equivalence on the realized classification row for every actual
horizontal category, including every finite ordinal. -/
def rowInverse (J : SortCategory.{j,j}) :
    Inverse (nativeRealization.nerveFunctor.map
      (SignatureMarkedDiagramRows.map J (V ends) (M ends) (Nerve.identity (C ends)) (keeps ends))) :=
  MarkedRowsCofinality.realizedInverse (V ends) (M ends) (keeps ends) (moving ends fills)
    (graphMarked ends fills) (actionAlongTarget ends fills) J

/-- The ordinal rows form a single strict comparison of the literal
    varying line classification diagrams. -/
abbrev comparison := MarkedClassificationReplacement.comparison (M ends) (V ends) (keeps ends)

def diagonalInverse : Inverse (nativeRealization.functor.map (comparison ends).diagonal) :=
  MarkedClassificationReplacement.diagonalInverse (M ends) (V ends) (keeps ends)
    (moving ends fills) (graphMarked ends fills) (actionAlongTarget ends fills)

end
end NatCubical.Glue.Sections.SignatureNativeVaryingLineRowCofinality
