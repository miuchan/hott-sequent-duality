import CubicalSignatureNativeSmallAttachmentCotensorAction
import CubicalSignatureNativeUniverseCotensorDiagonal
import CubicalSignatureRankedArrowCalculus

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category)
open SignatureNativeUniverseCotensors (diagonalFamily diagonal_preserves diagonal_natural diagonal_outer_unit
  diagonal_inner_unit diagonal_assoc action_value_congr constantFamily)
open SignatureRankedArrowCalculus (Cotensor)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
  (attached : Attachment arity) (rank : Nat) (X : Model attached)

private abbrev once := model attached X rank
private abbrev twice := model attached (once attached rank X) rank

/-- Diagonal evaluation fixes the entire name of the attachment. -/
def diagonal : Arrow (twice attached rank X) (once attached rank X) where
  display := ⟨P.models.id X.old, ⟨(diagonalFamily X.family rank).value, fun point =>
    ((diagonalFamily X.family rank).over point).trans
      (congrArg (fun move => move.apply ((twice attached rank X).project.apply point)) (arity.change_id X.old).symm)⟩⟩
  reads := (Map.equal_of_apply_eq fun probe =>
    congrArg (fun move => move.apply ((once attached rank X).name.value.apply probe))
      (diagonal_outer_unit X.family rank)).trans
        ((congrArg (fun move => move.thenMap (once attached rank X).name.value) (attached.map_id X.old)).symm)

theorem diagonal_kan : (diagonal attached rank X).display.value.Preserves
    (twice attached rank X).family.kan (once attached rank X).family.kan := by
  intro d box allowed
  have boxes : (diagonalFamily X.family rank).mapBox box = (diagonal attached rank X).display.value.mapBox box :=
    Box.ext_components (congrArg (fun move => move.apply box.parameter) (arity.change_id X.old)).symm
      rfl rfl (fun _ _ _ => rfl)
  exact (diagonal_preserves X.family rank box allowed).trans
    ((once attached rank X).family.kan.compose_equal boxes _ _)

/-- The geometric cotensor accepts the strict diagonal and both strict
    unit laws on fully named arrows. -/
def cotensorAlgebra : Cotensor (category attached) where
  power := cotensorFunctor attached rank
  constant X := constant attached X rank
  diagonal := diagonal attached rank
  constant_natural := constant_natural attached rank
  diagonal_natural {X Y} f :=
    Arrow.ext ((P.models.id_then f.old).trans (P.models.then_id f.old).symm)
      (diagonal_natural Y.family rank X.family f.display.value)
  outer_unit X := Arrow.ext (P.models.id_then _) (diagonal_outer_unit X.family rank)
  inner_unit X := Arrow.ext (P.models.id_then _)
    ((congrArg (fun move => move.thenMap (diagonal attached rank X).value)
      (action_value_congr (once attached rank X).family rank (first := (constant attached X rank).display.value)
        (next := constantFamily X.family rank) rfl)).trans (diagonal_inner_unit X.family rank))
  diagonal_assoc X := Arrow.ext rfl
    ((congrArg (fun move => move.thenMap (diagonal attached rank X).value)
      (action_value_congr (once attached rank X).family rank (first := (diagonal attached rank X).display.value)
        (next := diagonalFamily X.family rank) rfl)).trans (diagonal_assoc X.family rank))

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor
