import SyntacticCwFHammockReversalData
import CubicalSignatureMarkedComma

namespace SyntacticCwF.Hammock.FunctionalReplacementComma

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open GuardedCarrierReflection
open RoofNerves
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (Contraction constant)
open Reversals (WeakArrow Reversal fibre)

universe u

noncomputable section

variable {C : SortCategory.{u,u}} (keep : C.Obj → Prop)

/-- The object test leaves every original arrow between retained objects. -/
def full : SortCategory.{u,u} where
  Obj := {obj : C.Obj // keep obj}
  Hom A B := C.Hom A.val B.val
  id A := C.id A.val
  thenDo := C.thenDo
  id_then := C.id_then
  then_id := C.then_id
  assoc := C.assoc

def inclusion : Functor (full keep) C where
  obj := Subtype.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable (replace : Functor C (full keep))
  (unit : Transformation (Nerve.identity C) (replace.comp (inclusion keep))) (seed : C.Obj)

private abbrev comma := MarkedComma.category (inclusion keep) seed

private def centre : (comma keep seed).Obj :=
  ⟨replace.obj seed, unit.component seed⟩

private def middle : Functor (comma keep seed) (comma keep seed) :=
  let change : Transformation (inclusion keep) (((inclusion keep).comp replace).comp (inclusion keep)) :=
    ⟨fun d => unit.component d.val, fun f => unit.natural f⟩
  MarkedComma.replace (inclusion keep) seed ((inclusion keep).comp replace) change

private def fromOriginal : Transformation (Nerve.identity (comma keep seed)) (middle keep replace unit seed) where
  component roof := ⟨unit.component roof.model.val, rfl⟩
  natural move := Subtype.ext (unit.natural move.val)

private def fromCentre : Transformation (constant (comma keep seed) (comma keep seed) (centre keep replace unit seed))
    (middle keep replace unit seed) where
  component roof := ⟨replace.map roof.route, (unit.natural roof.route).symm⟩
  natural {first next} move := Subtype.ext
    ((C.id_then (replace.map next.route)).trans
      ((congrArg replace.map move.property.symm).trans (replace.map_comp first.route move.val)))

/-- A functorial admission replacement and its actual unit contract the
    strict under-comma at every seed, preserving each original route. -/
def contraction : Contraction (comma keep seed) :=
  ⟨centre keep replace unit seed,
    .trans (.step (Nerve.transformationHomotopy (fromOriginal keep replace unit seed)))
      (.reverse (.step (Nerve.transformationHomotopy (fromCentre keep replace unit seed))))⟩

section ReversalFibres

variable {D : SortCategory.{u,u}} (M V : Marking D)
  (good : ∀ {A X Y}, D.Hom A X → D.Hom A Y → Prop)
  (narrow : ∀ {A B} (f : D.Hom A B), V.weak f → M.weak f)

private abbrev WeakRoofs (X Y : D.Obj) := Cocycle.category M.weak X Y

/-- To be retained, a weak roof supplies an original cover and its
    actual joint comparison. The original strict refinements stay arbitrary. -/
abbrev functional {X Y : D.Obj} (root : (WeakRoofs (D := D) M X Y).Obj) : Prop :=
  V.weak root.left ∧ good root.left root.right

variable (arrow : WeakArrow M)

abbrev sourceRoof : (WeakRoofs M arrow.target arrow.source).Obj :=
  ⟨arrow.source, arrow.value, D.id arrow.source, arrow.weak⟩

private abbrev targetComma :=
  MarkedComma.category (inclusion (functional M V good (X := arrow.target) (Y := arrow.source))) (sourceRoof M arrow)

private def toComma : Functor (fibre V.weak good arrow) (targetComma M V good arrow) where
  obj point := ⟨⟨⟨point.apex, point.cover, point.exit, narrow point.cover point.coverIn⟩,
    point.coverIn, point.functional⟩, ⟨point.unit, point.coverRead, point.exitRead⟩⟩
  map move := ⟨⟨move.apex, move.cover, move.exit⟩, Cocycle.Refinement.ext M.weak move.unit⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (right : ∀ {A B T} {f : D.Hom A B} {g : D.Hom B T}, M.weak g → M.weak (D.thenDo f g) → M.weak f)

private def fromComma : Functor (targetComma M V good arrow) (fibre V.weak good arrow) where
  obj point := ⟨point.model.val.apex, point.model.val.left, point.model.property.1, point.model.val.right,
    point.model.property.2, point.route.value,
    right point.model.val.cover (point.route.left.symm ▸ arrow.weak), point.route.left, point.route.right⟩
  map move := ⟨move.val.value, move.val.left, move.val.right,
    congrArg Cocycle.Refinement.value move.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A functorial functional replacement of the actual weak roofs
    contracts the actual Low reversal fibre, keeping both unit triangles. -/
def reversalContraction (replace : Functor (WeakRoofs M arrow.target arrow.source)
    (full (functional M V good)))
    (unit : Transformation (Nerve.identity _) (replace.comp (inclusion (functional M V good)))) :
    Contraction (fibre V.weak good arrow) :=
  (contraction (functional M V good) replace unit (sourceRoof M arrow)).retractAlong
    (toComma M V good narrow arrow) (fromComma M V good arrow right) (.refl _)

end ReversalFibres
end
end SyntacticCwF.Hammock.FunctionalReplacementComma
