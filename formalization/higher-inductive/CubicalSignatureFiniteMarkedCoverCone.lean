import CubicalSignatureCocycleHypercovers
import CubicalSignatureHypercoverSpanComposition

namespace NatCubical.Glue.Sections.SignatureFiniteMarkedCoverCone

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem Pullback)
open SignatureHypercoverSpanComposition (detect)

universe u v

noncomputable section

variable {D : SortCategory.{u,v}} (W : ∀ {A B : D.Obj}, D.Hom A B → Prop)
  (system : HypercoverSystem (D := D) W)

section Pullback

variable {A B C : D.Obj} {f : D.Hom A C} {g : D.Hom B C}

private def swap (first : Pullback f g) (second : Pullback g f) : D.Hom first.apex second.apex :=
  second.lift first.right first.left first.square.symm

private theorem swap_left (first : Pullback f g) (second : Pullback g f) :
    D.thenDo (swap first second) second.left = first.right :=
  second.lift_left first.right first.left first.square.symm

private theorem swap_right (first : Pullback f g) (second : Pullback g f) :
    D.thenDo (swap first second) second.right = first.left :=
  second.lift_right first.right first.left first.square.symm

private theorem swap_cancel (first : Pullback f g) (second : Pullback g f) :
    D.thenDo (swap first second) (swap second first) = D.id first.apex := by
  apply detect first
  · exact (D.assoc _ _ _).trans ((congrArg (D.thenDo (swap first second)) (swap_left second first)).trans
      ((swap_right first second).trans (D.id_then _).symm))
  · exact (D.assoc _ _ _).trans ((congrArg (D.thenDo (swap first second)) (swap_right second first)).trans
      ((swap_left first second).trans (D.id_then _).symm))

/-- Both pullback projections are marked when both original legs are marked. -/
theorem right_marked (leftMark : W f) (rightMark : W g) :
    W (system.baseChange f g rightMark).val.right := by
  let first := (system.baseChange f g rightMark).val
  let second := (system.baseChange g f leftMark).val
  have comparison : W (swap first second) :=
    system.isomorphisms ⟨⟨swap second first, swap_cancel first second, swap_cancel second first⟩⟩
  have composite := system.composition comparison (system.baseChange g f leftMark).property
  exact (swap_left first second) ▸ composite

end Pullback

/-- A single actual object refines a finite family of covers over the
    same boundary object. Every comparison to the boundary is strict. -/
structure Cone (boundary : D.Obj) {length : Nat} (models : Fin length → D.Obj)
    (arrows : ∀ i, D.Hom (models i) boundary) where
  apex : D.Obj
  boundaryMap : D.Hom apex boundary
  boundary_marked : W boundaryMap
  legs : ∀ i, D.Hom apex (models i)
  legs_marked : ∀ i, W (legs i)
  triangles : ∀ i, D.thenDo (legs i) (arrows i) = boundaryMap

/-- Form the common marked refinement by exact pullback in the original
    category. This construction also handles an empty family. -/
def common (boundary : D.Obj) : {length : Nat} → (models : Fin length → D.Obj) →
    (arrows : ∀ i, D.Hom (models i) boundary) → (∀ i, W (arrows i)) → Cone W boundary models arrows
  | 0, _, _, _ => ⟨boundary, D.id boundary, system.identities boundary,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | length+1, models, arrows, marks => by
    let prior := common boundary (fun i : Fin length => models i.succ) (fun i => arrows i.succ) (fun i => marks i.succ)
    let pair := system.baseChange prior.boundaryMap (arrows 0) (marks 0)
    let cone := pair.val
    refine ⟨cone.apex, D.thenDo cone.left prior.boundaryMap, system.composition pair.property prior.boundary_marked,
      Fin.cases cone.right (fun i => D.thenDo cone.left (prior.legs i)), ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact right_marked W system prior.boundary_marked (marks 0)
      · exact system.composition pair.property (prior.legs_marked j)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact cone.square.symm
      · exact (D.assoc _ _ _).trans (congrArg (D.thenDo cone.left) (prior.triangles j))

/-- A finite family of marked refinements of a fixed roof admits a
    common marked refinement with both original roof legs retained. -/
abbrev commonRoof {X Y : D.Obj} (boundary : Cocycle W X Y) {length : Nat}
    (roofs : Fin length → Cocycle W X Y) (arrows : ∀ i, Cocycle.Refinement W (roofs i) boundary)
    (marks : ∀ i, SignatureCocycleHypercovers.marked W (arrows i)) :=
  @common (Cocycle.category W X Y) (SignatureCocycleHypercovers.marked W)
    (SignatureCocycleHypercovers.hypercovers W system X Y) boundary length roofs arrows marks

end
end NatCubical.Glue.Sections.SignatureFiniteMarkedCoverCone
