import CubicalSignatureGraphRoofPostcomparison
import CubicalSignatureGuardedDerivedInitiality
import CubicalSignatureGuardedHomotopyZigzags

namespace NatCubical.Glue.Sections.SignatureCocycleNerveInitiality

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open OperationalHypercovers (Cocycle HypercoverSystem)
open GuardedDerivedInitiality (Initial centerCocycle nerveContraction)
open GuardedHomotopyZigzags (SimplicialZigzag)
open SignatureGraphRoofPostcomparison (render)
open RoofNerves

universe u v w x

noncomputable section

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,x}}

def constant (C : SortCategory.{u,v}) (D : SortCategory.{w,x}) (point : D.Obj) : Functor C D where
  obj _ := point
  map _ := D.id point
  map_id _ := rfl
  map_comp _ _ := (D.id_then _).symm

/-- The genuine nerve contracts by a zigzag of homotopies, each of
    which is defined on every simplex and commutes with restriction. -/
structure Contraction (C : SortCategory.{u,v}) where
  center : C.Obj
  homotopy : SimplicialZigzag (Nerve.identity C) (constant C C center)

namespace Contraction

/-- A comparison of the composite with the identity transports the
    full nerve contraction through actual functors. -/
def retractAlong (small : Contraction C) (restrict : Functor D C) (extend : Functor C D)
    (compare : SimplicialZigzag (restrict.comp extend) (Nerve.identity D)) : Contraction D := by
  let point := extend.obj small.center
  refine ⟨point, ?_⟩
  have constantMap : ((restrict.comp (constant C C small.center)).comp extend) = constant D D point := by
    apply Functor.ext (first := (restrict.comp (constant C C small.center)).comp extend)
      (next := constant D D point) rfl
    apply heq_of_eq
    funext _ _ _
    exact extend.map_id small.center
  have along := (small.homotopy.whiskerBefore restrict).whiskerAfter extend
  exact .trans (.reverse compare) (constantMap ▸ along)

def retract (small : Contraction C) (restrict : Functor D C) (extend : Functor C D)
    (compare : Transformation (restrict.comp extend) (Nerve.identity D)) : Contraction D :=
  small.retractAlong restrict extend (.step (Nerve.transformationHomotopy compare))

end Contraction

variable (old : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)

def ofStrict {start : C.Obj} (initial : Initial (D := C) start) (identity : old (C.id start))
    (target : C.Obj) : Contraction (Cocycle.category old start target) :=
  ⟨centerCocycle initial old identity target, .reverse (.step (nerveContraction initial old identity target))⟩

/-- An initial object in the hypercover mapping-space presentation has
    a contraction of each literal outgoing cocycle nerve. -/
abbrev InitialAt (start : C.Obj) := ∀ target : C.Obj, Contraction (Cocycle.category old start target)

section Map

variable (next : ∀ {X Y : D.Obj}, D.Hom X Y → Prop) (covers : HypercoverSystem next)
  (F : Functor C D) (preserves : ∀ {X Y} (f : C.Hom X Y), old f → next (F.map f))
  {X Y : C.Obj} {X' Y' : D.Obj} (left : D.Hom (F.obj X) X') (right : D.Hom (F.obj Y) Y')
  (leftCovered : next left)

/-- A relative functor maps the whole cocycle, followed by specified
    endpoint maps. The source endpoint map must be marked. -/
def mapEndpoints : Functor (Cocycle.category old X Y) (Cocycle.category next X' Y') where
  obj roof := ⟨F.obj roof.apex, D.thenDo (F.map roof.left) left, D.thenDo (F.map roof.right) right,
    covers.composition (preserves roof.left roof.cover) leftCovered⟩
  map move := ⟨F.map move.value,
    (D.assoc _ _ _).symm.trans (congrArg (fun f => D.thenDo f left)
      ((F.map_comp _ _).symm.trans (congrArg F.map move.left))),
    (D.assoc _ _ _).symm.trans (congrArg (fun f => D.thenDo f right)
      ((F.map_comp _ _).symm.trans (congrArg F.map move.right)))⟩
  map_id roof := Cocycle.Refinement.ext next (F.map_id roof.apex)
  map_comp first later := Cocycle.Refinement.ext next (F.map_comp first.value later.value)

end Map

section Transfer

variable (next : ∀ {X Y : D.Obj}, D.Hom X Y → Prop) (covers : HypercoverSystem next)
  (F : Functor C D) (G : Functor D C)
  (forward : ∀ {X Y} (f : C.Hom X Y), old f → next (F.map f))
  (backward : ∀ {X Y} (f : D.Hom X Y), next f → old (G.map f))
  (compare : Transformation (G.comp F) (Nerve.identity D))
  (start target : D.Obj) (covered : next (compare.component start))

private abbrev restrict := render G next old backward start target
private abbrev extend := mapEndpoints old next covers F forward (compare.component start) (compare.component target) covered

/-- A marked source component of an ordinary comparison induces a
    comparison of strict cocycles, with both original triangles. -/
def comparison : Transformation
    ((restrict old next G backward start target).comp (extend old next covers F G forward compare start target covered))
    (Nerve.identity (Cocycle.category next start target)) where
  component roof := ⟨compare.component roof.apex, (compare.natural roof.left).symm, (compare.natural roof.right).symm⟩
  natural move := Cocycle.Refinement.ext next (compare.natural move.value)

/-- Transfer all-degree initiality along a relative comparison. In
    particular marked equivalences supply these data with their counit. -/
def transfer (raw : Contraction (Cocycle.category old (G.obj start) (G.obj target))) :
    Contraction (Cocycle.category next start target) :=
  raw.retract (restrict old next G backward start target) (extend old next covers F G forward compare start target covered)
    (comparison old next covers F G forward backward compare start target covered)

end Transfer
end
end NatCubical.Glue.Sections.SignatureCocycleNerveInitiality
