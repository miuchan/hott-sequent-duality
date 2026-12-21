import CubicalSignatureNativeTorusProtectedPasting

namespace NatCubical.Glue.Sections.SignatureNativeTorusSuccessiveEndpoints

open BoundSides (CubeSub)
open SquareAxes (swapFresh)
open SignatureIdentityCompiler (Context)
open SignatureNativeTorusCells (BasedSquare)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusJComposition (Site Arrow Filled pushedFirst pushedFirst_line pushedFirst_join compare successive upper)
open SignatureNativeTorusProtectedFillers (postFiller)
open SignatureNativeTorusProtectedFreeFace (square pastedSquare pastingComparison pastingComparison_zero
  pastingComparison_one pastingComparison_at pastingComparison_k pastingComparison_j pastingComparison_natural)

universe u

noncomputable section

variable {S : Context.{u}} {A B C : Site S} (f : Arrow A B) (g : Arrow B C)

private theorem upper_postcompose {d : Nat} (cube : (Filled B).At d) :
    upper C ((postFiller (data B.reader).over g.value).apply cube) = g.value.value.apply (upper B cube) := rfl

/-- The first of the successive comparison squares is exactly the
    image of the original first square under the second family map. -/
theorem first_free_face (order : Bool) {d : Nat} (point : S.At d) :
    (square C order (pushedFirst f g order) point).value =
      g.value.value.apply (square B order (compare f order) point).value := by
  let moved := (pushedFirst f g order).line point
  let original := (compare f order).line point
  have exactUpper : upper C moved = g.value.value.apply (upper B original) :=
    (congrArg (upper C) (pushedFirst_line f g order point)).trans (upper_postcompose g original)
  change (data C.reader).total.restrict (upper C moved) (swapFresh d) =
    g.value.value.apply ((data B.reader).total.restrict (upper B original) (swapFresh d))
  exact (congrArg (fun cube => (data C.reader).total.restrict cube (swapFresh d)) exactUpper).trans
    (g.value.value.natural (upper B original) (swapFresh d))

abbrev endpointPaste (order : Bool) {d : Nat} (point : S.At d) :=
  pastedSquare C order (pushedFirst f g order) (compare g order) (pushedFirst_join f g order) point

/-- The successive whole protected comparison and the chosen paste
    of the two mapped endpoint squares agree by one based cube. -/
abbrev comparison (order : Bool) {d : Nat} (point : S.At d) :=
  pastingComparison C order (pushedFirst f g order) (compare g order) (pushedFirst_join f g order) point

abbrev comparison_zero (order : Bool) {d : Nat} (point : S.At d) :=
  pastingComparison_zero C order (pushedFirst f g order) (compare g order) (pushedFirst_join f g order) point

theorem comparison_one (order : Bool) {d : Nat} (point : S.At d) :
    (data C.reader).total.restrict (comparison f g order point) (CubeSub.close true) =
      (square C order (successive f g order) point).value :=
  pastingComparison_one C order (pushedFirst f g order) (compare g order) (pushedFirst_join f g order) point

abbrev comparison_at (order : Bool) {d : Nat} (point : S.At d) :=
  pastingComparison_at C order (pushedFirst f g order) (compare g order) (pushedFirst_join f g order) point

abbrev comparison_end (order side : Bool) {d : Nat} (point : S.At d) :=
  pastingComparison_k C order (pushedFirst f g order) (compare g order) (pushedFirst_join f g order) point side

abbrev comparison_side (order side : Bool) {d : Nat} (point : S.At d) :=
  pastingComparison_j C order (pushedFirst f g order) (compare g order) (pushedFirst_join f g order) point side

abbrev comparison_natural (order : Bool) {d e : Nat} (point : S.At d) (sub : CubeSub d e) :=
  pastingComparison_natural C order (pushedFirst f g order) (compare g order) (pushedFirst_join f g order) point sub

end
end NatCubical.Glue.Sections.SignatureNativeTorusSuccessiveEndpoints
