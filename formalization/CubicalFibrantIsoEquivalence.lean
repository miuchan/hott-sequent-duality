import CubicalRussellCompositionIso
import CubicalNaturalLineEquivalence

namespace NatCubical.Glue.Sections.FibrantIso

open BoundSides (CubeSub)

universe u w

variable {context : Presheaf.{w}} {source target : Fibrant.{w,u} context}
variable (comparison : FibrantIso source target)

private def projectBoundary {d : Nat} {base : target.family.total.At d} {extent : Extent d}
    (boundary : Data.FibreBoundary (data := Data.fullFibreData comparison.forward) base extent) :
    Data.FibreBoundary (data := Data.identityFibreData target.family.projection) base extent where
  piece :=
    { value := fun sub active => comparison.forward.value.apply (boundary.piece.value sub active)
      natural := fun sub next before after => (comparison.forward.value.natural _ next).trans
        (congrArg comparison.forward.value.apply (boundary.piece.natural sub next before after))
      congruent := fun same before after => congrArg comparison.forward.value.apply
        (boundary.piece.congruent same before after) }
  path := boundary.path
  pathAt := boundary.pathAt
  lower := boundary.lower
  upper := boundary.upper

private theorem projectBoundary_pull {d e : Nat} {base : target.family.total.At d} {extent : Extent d}
    (boundary : Data.FibreBoundary (data := Data.fullFibreData comparison.forward) base extent)
    (sub : CubeSub d e) :
    HEq ((comparison.projectBoundary boundary).pull sub) (comparison.projectBoundary (boundary.pull sub)) := by
  apply Data.FibreBoundary.heq_fields rfl rfl
  · intros
    rfl
  · intros
    rfl

private abbrev identityExtension := Data.identityFibreExtension target.kan.cchmFilling

private def liftPoint {d : Nat} {base : target.family.total.At d}
    (point : Data.FibrePoint (data := Data.identityFibreData target.family.projection) base) :
    Data.FibrePoint (data := Data.fullFibreData comparison.forward) base where
  piece := comparison.backward.value.apply point.piece
  path := point.path
  pathAt := point.pathAt
  lower := point.lower
  upper := point.upper.trans (comparison.forward_backward point.piece).symm

/-- Fill the prescribed paths in the target, then use the exact inverse
    to recover the resulting source term. -/
def fibreExtension : Data.FibreExtension (data := Data.fullFibreData comparison.forward)
    (cof := Cofibrations.original) where
  extend base extent _ allowed boundary :=
    comparison.liftPoint (identityExtension.extend base extent True.intro allowed (comparison.projectBoundary boundary))
  pieceBoundary base extent _ allowed boundary sub visible := by
    let filled := identityExtension.extend base extent True.intro allowed (comparison.projectBoundary boundary)
    exact (comparison.backward.value.natural filled.piece sub).trans
      ((congrArg comparison.backward.value.apply (identityExtension.pieceBoundary base extent True.intro allowed
        (comparison.projectBoundary boundary) sub visible)).trans (comparison.backward_forward (boundary.piece.value sub visible)))
  pathBoundary base extent _ allowed boundary sub visible :=
    identityExtension.pathBoundary base extent True.intro allowed (comparison.projectBoundary boundary) sub visible
  pieceNatural base extent _ allowed boundary sub _ := by
    let filled := identityExtension.extend base extent True.intro allowed (comparison.projectBoundary boundary)
    let moved := Cofibrations.original.pull allowed sub
    exact (comparison.backward.value.natural filled.piece sub).trans
      (congrArg comparison.backward.value.apply
        ((identityExtension.pieceNatural base extent True.intro allowed (comparison.projectBoundary boundary) sub True.intro).trans
          (identityExtension.piece_congr rfl rfl (comparison.projectBoundary_pull boundary sub)
            True.intro True.intro moved moved)))
  pathNatural base extent _ allowed boundary sub _ :=
    let moved := Cofibrations.original.pull allowed sub
    (identityExtension.pathNatural base extent True.intro allowed (comparison.projectBoundary boundary) sub True.intro).trans
      (identityExtension.path_congr rfl rfl (comparison.projectBoundary_pull boundary sub)
        True.intro True.intro moved moved)

/-- The forward field is exactly the specified natural isomorphism,
    with a uniformly chosen extension of every relative homotopy fibre. -/
def asRelativeEquivalence : RelativeEquivalence source target :=
  ⟨comparison.forward, comparison.fibreExtension⟩

end NatCubical.Glue.Sections.FibrantIso
