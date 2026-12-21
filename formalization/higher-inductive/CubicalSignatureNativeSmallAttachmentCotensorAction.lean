import CubicalSignatureNativeSmallAttachmentCotensor
import CubicalSignatureNativeUniverseCotensorMatching
import CubicalSignatureNativeUniverseCotensorChosenAction

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeUniverseCotensors (cotensor action action_block action_constant asCube_injective matchingUniform action_preserves)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
  (attached : Attachment arity) {X Y Z : Model attached} (rank : Nat)

/-- Postcompose a whole named cotensor with a strict arrow over its
    original earlier-prefix map. -/
def mapArrow (arrow : Arrow X Y) : Arrow (model attached X rank) (model attached Y rank) where
  display := ⟨arrow.old, action arrow.display.value rank⟩
  reads := Map.equal_of_apply_eq fun point =>
    (congrArg (fun move => move.apply (X.name.value.apply point)) (action_constant arrow.display.value rank)).trans
      (congrArg (fun value => (SignatureNativeUniverseCotensors.constantFamily Y.family rank).value.apply value)
        (congrArg (fun move => move.apply point) arrow.reads))

theorem mapArrow_id (X : Model attached) : mapArrow attached rank (Arrow.id X) = Arrow.id (model attached X rank) := by
  refine Arrow.ext ?_ ?_
  · rfl
  · apply Map.equal_of_apply_eq
    intro d point
    exact asCube_injective X.family rank (action_block (Arrow.id X).display.value rank point)

theorem mapArrow_comp (left : Arrow X Y) (right : Arrow Y Z) :
    mapArrow attached rank (left.thenDo right) = (mapArrow attached rank left).thenDo (mapArrow attached rank right) := by
  refine Arrow.ext ?_ ?_
  · rfl
  · apply Map.equal_of_apply_eq
    intro d point
    apply asCube_injective Z.family rank
    exact (action_block (left.thenDo right).display.value rank point).trans
      (((action_block right.display.value rank ((action left.display.value rank).value.apply point)).trans
        (congrArg right.value.apply (action_block left.display.value rank point))).symm)

/-- Taking an arrow constantly commutes with cotensorizing an arbitrary strict arrow. -/
theorem constant_natural (arrow : Arrow X Y) :
    arrow.thenDo (constant attached Y rank) =
      (constant attached X rank).thenDo (mapArrow attached rank arrow) :=
  Arrow.ext ((P.models.then_id arrow.old).trans (P.models.id_then arrow.old).symm)
    (action_constant arrow.display.value rank).symm

/-- The literal finite cotensor acts functorially on all named models. -/
def cotensorFunctor : Functor (category attached) (category attached) where
  obj X := model attached X rank
  map := mapArrow attached rank
  map_id := mapArrow_id attached rank
  map_comp := mapArrow_comp attached rank

theorem mapArrow_preserves (arrow : Arrow X Y) (keeps : arrow.display.value.Preserves X.family.kan Y.family.kan) :
    (mapArrow attached rank arrow).display.value.Preserves
      (model attached X rank).family.kan (model attached Y rank).family.kan :=
  action_preserves arrow.display.value rank keeps

/-- The relative matching part of an original mark still has uniform
    fillers after cotensoring, and the earlier mark is unchanged. -/
theorem mapArrow_marked (arrow : Arrow X Y) (marked : Marked attached arrow) :
    Marked attached (mapArrow attached rank arrow) :=
  ⟨marked.1, marked.2.elim fun uniform => ⟨matchingUniform arrow.display.value rank uniform⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor
