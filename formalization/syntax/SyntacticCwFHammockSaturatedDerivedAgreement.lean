import SyntacticCwFHammockDerivedRoofEntrance
import SyntacticCwFHammockSaturatedRoofs
import SyntacticCwFHammockRoofPostNaturality

namespace SyntacticCwF.Hammock.SaturatedDerivedAgreement

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open OperationalHypercovers (Cocycle)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram tensor mapping parametrize pre atPoint transformation_ext)
open SignatureRoofLocalizedRepresentable (roofs graph)
open SignatureSimplicialKanHomotopyCategory renaming unit → completionUnit
open SignatureSimplicialFunctorialHornCompletion (completeStrict completeStrict_reads)
open SignatureSimplicialHomotopyCategory (Zigzag)
open DerivedRoofEntrance (completed hammockAction roofAction graphTarget Entrance)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (source : C.Obj)

private def withPoint {D : Diagram.{u,u} C} : Transformation (tensor D Simplicial.Point) D :=
  ⟨fun _ => ⟨Prod.fst, fun _ _ => rfl⟩, fun _ => rfl⟩

section Literal

variable (marked : ∀ {Y : C.Obj} {a b : Cocycle (D := C) M.weak source Y},
  (move : Cocycle.Refinement M.weak a b) → M.weak move.value)

private abbrev edge (Y : C.Obj) := RoofWords.toHammock M M.weak (X := source) (Y := Y) marked (fun _ good => good)

private def literal : Transformation (roofs M source) (completed M source) where
  component Y := (edge M source marked Y).thenMap (completionUnit (mappingSpace M source Y))
  natural {Y Z} f := by
    have reads := RoofWords.toHammock_post M M.weak marked marked (fun _ mark => mark) f
    exact (congrArg (·.thenMap (completionUnit (mappingSpace M source Z))) reads).trans
      (congrArg (edge M source marked Y).thenMap (completeStrict_reads (postPoint M source (forward M f))))

private theorem literal_graph :
    compose (graph M source) (literal M source marked) = graphTarget M source := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n arrow
  apply congrArg (completionUnit (mappingSpace M source Y)).apply
  change Word.reduce (Word.cons .backward (Edge.identity (Column.marking M n) .backward (Column.constant M n source))
      (forwardWord M n arrow)) = (forward M arrow).apply PUnit.unit
  exact Word.reduce_eq_of_steps (.single (Word.Step.drop .backward (forwardWord M n arrow)))

private theorem point_graph (natural : Transformation (roofs M source) (completed M source)) :
    (parametrize (compose withPoint natural)).thenMap (pre (graph M source)) =
      parametrize (compose withPoint (compose (graph M source) natural)) :=
  Simplicial.Map.ext fun _ => transformation_ext (fun _ => Simplicial.Map.ext (fun _ => rfl))

/-- When all original refinements are marked, the literal two-column
    entrance to the completed hammock is one of the coherent entrances. -/
def literalEntrance : Entrance M source where
  point := parametrize (compose withPoint (literal M source marked))
  agrees := (point_graph M source (literal M source marked)).symm ▸
    ((congrArg (fun t => parametrize (compose withPoint t)) (literal_graph M source marked)).symm ▸ .refl _)

theorem literalEntrance_reads (Y : C.Obj) :
    ((literalEntrance M source marked).maps M source).component Y =
      (edge M source marked Y).thenMap (completionUnit (mappingSpace M source Y)) :=
  rfl

end Literal

private abbrev Sat := SaturatedRoofs.marking M

private theorem saturated_refinement {Y : C.Obj} {a b : Cocycle (D := C) (Sat M).weak source Y}
    (move : Cocycle.Refinement (Sat M).weak a b) : (Sat M).weak move.value :=
  SaturatedRoofs.cancel_right M b.cover (move.left.symm ▸ a.cover)

private abbrev includeMark := @SaturatedRoofs.includesOriginal C M

abbrev saturationMap (Y : C.Obj) :=
  mapMappingSpace (Sat M) (Nerve.identity C) (includeMark M) source Y

/-- The original coherent entrance followed by completion of saturation
    agrees with the literal entrance of the original full roof nerve into
    the saturated reduced hammock, with its actual two legs. -/
theorem agrees (d : Entrance M source) (Y : C.Obj) :
    Nonempty (Simplicial.Homotopy
      (((d.maps M source).component Y).thenMap (completeStrict (saturationMap M source Y)))
      ((SaturatedRoofs.entrance M source Y).thenMap (completionUnit (mappingSpace (Sat M) source Y)))) := by
  obtain ⟨motion⟩ := DerivedRoofEntrance.maps_natural M source (Sat M) (Nerve.identity C) (includeMark M)
    d (literalEntrance (Sat M) source (saturated_refinement M source)) Y
  exact ⟨motion⟩

end
end SyntacticCwF.Hammock.SaturatedDerivedAgreement
