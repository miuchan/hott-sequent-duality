import CubicalSignatureMarkedRoofOverComma
import SyntacticCwFHammockWords

namespace NatCubical.Glue.Sections.SignatureMarkedRoofReplacement

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Inverse Transformation)
open RoofNerves
open SignatureCocycleNerveInitiality (constant)
open SignatureSimplicialRealization (Simplicial Realization)
open SyntacticCwF.Hammock (Marking)

universe u v w
noncomputable section

variable {C : SortCategory.{u,u}} (W V : Marking C) (X : C.Obj)
local infixr:70 " ≫ " => C.thenDo

private abbrev Denominators := SignatureMarkedRoofOverComma.category V.weak X
private abbrev apex := SignatureMarkedRoofOverComma.forget V.weak X

/-- A coherent replacement of each coarsely marked denominator by
    an originally marked one. Its forward section is a strict
    refinement. The back projection is used on the old right leg
    and need not commute with the old denominator. -/
structure Replacement where
  selected : Functor (Denominators V X) C
  back : Transformation selected (apex V X)
  graph : Transformation (apex V X) selected
  to : Transformation selected (constant (Denominators V X) C X)
  back_marked : ∀ f, W.weak (back.component f)
  to_marked : ∀ f, W.weak (to.component f)
  section_back : ∀ f, graph.component f ≫ back.component f = C.id f.apex
  section_to : ∀ f, graph.component f ≫ to.component f = f.name

variable {W V X} (Y : C.Obj)

private abbrev Roofs (M : Marking C) := Cocycle.category M.weak X Y

private def denominator : Functor (Roofs (X := X) Y V) (Denominators V X) where
  obj r := ⟨r.apex, r.left, r.cover⟩
  map f := ⟨f.value, f.left⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (data : Replacement W V X)

/-- Keep a coarsely marked roof's right leg by precomposition with
    the original marked back projection, and take the selected
    original marked left leg. -/
def replace : Functor (Roofs (X := X) Y V) (Roofs (X := X) Y W) where
  obj r :=
    let f := (denominator Y).obj r
    ⟨data.selected.obj f, data.to.component f, data.back.component f ≫ r.right, data.to_marked f⟩
  map {r s} h := ⟨data.selected.map ((denominator Y).map h),
    (data.to.natural ((denominator Y).map h)).trans (C.then_id _),
    (C.assoc _ _ _).symm.trans
      ((congrArg (· ≫ s.right) (data.back.natural ((denominator Y).map h))).trans
        ((C.assoc _ _ _).trans (congrArg (C.thenDo (data.back.component ((denominator Y).obj r))) h.right)))⟩
  map_id r := Cocycle.Refinement.ext W.weak (data.selected.map_id ((denominator Y).obj r))
  map_comp f g := Cocycle.Refinement.ext W.weak (data.selected.map_comp ((denominator Y).map f) ((denominator Y).map g))

theorem replace_left (r : (Roofs (X := X) Y V).Obj) :
    ((replace Y data).obj r).left = data.to.component ((denominator Y).obj r) := rfl

theorem replace_right (r : (Roofs (X := X) Y V).Obj) :
    ((replace Y data).obj r).right = data.back.component ((denominator Y).obj r) ≫ r.right := rfl

theorem replace_right_marked (r : (Roofs (X := X) Y V).Obj) (marked : W.weak r.right) :
    W.weak ((replace Y data).obj r).right :=
  W.compose (data.back_marked ((denominator Y).obj r)) marked

variable (widen : ∀ {A B} (f : C.Hom A B), W.weak f → V.weak f)

/-- The original strict roof inclusion changes only the mark of the
    denominator. -/
def includeOriginal : Functor (Roofs (X := X) Y W) (Roofs (X := X) Y V) where
  obj r := ⟨r.apex, r.left, r.right, widen r.left r.cover⟩
  map h := ⟨h.value, h.left, h.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem right_section (r : (Roofs (X := X) Y V).Obj) :
    data.graph.component ((denominator Y).obj r) ≫ ((replace Y data).obj r).right = r.right :=
  (C.assoc _ _ _).symm.trans
    ((congrArg (· ≫ r.right) (data.section_back ((denominator Y).obj r))).trans (C.id_then _))

/-- The forward sections are actual strict refinements from each old
    coarse roof to its replacement. -/
def coarseUnit :
    Transformation (Nerve.identity (Roofs (X := X) Y V)) ((replace Y data).comp (includeOriginal Y widen)) where
  component r := ⟨data.graph.component ((denominator Y).obj r),
    data.section_to ((denominator Y).obj r), right_section Y data r⟩
  natural h := Cocycle.Refinement.ext V.weak (data.graph.natural ((denominator Y).map h))

/-- The same forward sections refine the original roofs after the
    include-and-replace round trip. No markedness of the sections
    is required for these original strict refinements. -/
def originalUnit :
    Transformation (Nerve.identity (Roofs (X := X) Y W)) ((includeOriginal Y widen).comp (replace Y data)) where
  component r :=
    let old := (includeOriginal Y widen).obj r
    ⟨data.graph.component ((denominator Y).obj old), data.section_to ((denominator Y).obj old), right_section Y data old⟩
  natural h := Cocycle.Refinement.ext W.weak
    (data.graph.natural ((denominator Y).map ((includeOriginal Y widen).map h)))

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

/-- Functorial denominator replacement gives the inverse on realized
    original and coarse roof nerves. Both natural homotopies use the
    forward section of the original marked factor. -/
def realizedInverse :
    Inverse (eval.nerveFunctor.map (includeOriginal (X := X) Y widen)) := by
  let r := eval.nerveFunctor
  let first := includeOriginal (X := X) Y widen
  let next := replace Y data
  exact ⟨r.map next,
    (r.map_comp first next).symm.trans ((eval.nerveZigzag
      (.step (Nerve.transformationHomotopy (originalUnit Y data widen)))).symm.trans (r.map_id _)),
    (r.map_comp next first).symm.trans ((eval.nerveZigzag
      (.step (Nerve.transformationHomotopy (coarseUnit Y data widen)))).symm.trans (r.map_id _))⟩

end
end NatCubical.Glue.Sections.SignatureMarkedRoofReplacement
