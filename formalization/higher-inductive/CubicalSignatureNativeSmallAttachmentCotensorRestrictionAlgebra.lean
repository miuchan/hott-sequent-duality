import CubicalSignatureNativeSmallAttachmentCotensorDiagonal
import CubicalSignatureNativeSmallAttachmentCotensorKan

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow)
open SignatureNativeUniverseCotensors (cotensor action action_element action_value_congr
  diagonalFamily diagonal_element element cotensor_value_ext)

universe u

noncomputable section

section Families

variable {A B : Context.{u}} {X : Fibrant.{u+1,u} A} {Y : Fibrant.{u+1,u} B} {base : Map A B}
  (arrow : FamilyMap X.family.projection Y.family.projection base) {rank degree : Nat} (sub : CubeSub rank degree)

/-- Restriction commutes with postcomposition over every earlier-prefix arrow. -/
theorem restrict_action : (action arrow rank).value.thenMap (restrictFamily Y sub).value =
    (restrictFamily X sub).value.thenMap (action arrow degree).value := by
  apply cotensor_value_ext Y degree
  intro d point ticks
  change element Y degree ((restrictFamily Y sub).value.apply ((action arrow rank).value.apply point)) ticks =
    element Y degree ((action arrow degree).value.apply ((restrictFamily X sub).value.apply point)) ticks
  rw [element_restrict, action_element, action_element, element_restrict]

/-- Substituting the same cube name on each block is compatible with
    replacing the two whole blocks by their diagonal. -/
theorem diagonal_restrict (Y : Fibrant.{u+1,u} B) :
    (diagonalFamily Y rank).value.thenMap (restrictFamily Y sub).value =
      (restrictFamily (cotensor Y rank) sub).value.thenMap
        ((action (restrictFamily Y sub) degree).value.thenMap (diagonalFamily Y degree).value) := by
  apply cotensor_value_ext Y degree
  intro d point ticks
  change element Y degree ((restrictFamily Y sub).value.apply ((diagonalFamily Y rank).value.apply point)) ticks =
    element Y degree ((diagonalFamily Y degree).value.apply
      ((action (restrictFamily Y sub) degree).value.apply ((restrictFamily (cotensor Y rank) sub).value.apply point))) ticks
  rw [element_restrict, diagonal_element, diagonal_element, action_element, element_restrict, element_restrict]

end Families

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
  (attached : Attachment arity) {X Y : Model attached} {rank degree : Nat} (sub : CubeSub rank degree)

theorem restriction_constant (X : Model attached) :
    (constant attached X rank).thenDo (restrict attached X sub) = constant attached X degree :=
  Arrow.ext (P.models.id_then _) (restrict_constant X.family sub)

theorem restriction_natural (arrow : Arrow X Y) :
    (mapArrow attached rank arrow).thenDo (restrict attached Y sub) =
      (restrict attached X sub).thenDo (mapArrow attached degree arrow) :=
  Arrow.ext ((P.models.then_id arrow.old).trans (P.models.id_then arrow.old).symm)
    (restrict_action arrow.display.value sub)

theorem restriction_diagonal (X : Model attached) :
    (diagonal attached rank X).thenDo (restrict attached X sub) =
      (restrict attached (model attached X rank) sub).thenDo
        ((mapArrow attached degree (restrict attached X sub)).thenDo (diagonal attached degree X)) := by
  refine Arrow.ext ?_ ?_
  · exact (P.models.id_then _).symm
  · refine (diagonal_restrict sub X.family).trans ?_
    exact congrArg (fun move => (restrict attached (model attached X rank) sub).value.thenMap
      (move.thenMap (diagonal attached degree X).value))
      (action_value_congr (model attached X degree).family degree
        (first := restrictFamily X.family sub) (next := (restrict attached X sub).display.value) rfl)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor
