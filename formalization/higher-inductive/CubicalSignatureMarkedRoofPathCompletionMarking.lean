import CubicalSignatureMarkedRoofPathCompletion

namespace NatCubical.Glue.Sections.SignatureMarkedRoofPathCompletionMarking

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback Cocycle HypercoverSystem)
open RoofLocalization (Inverse)
open SignatureMarkedRoofTargetChange (pull pullback pull_left pull_right)
open SignatureMarkedRoofPathCompletion (complete)

universe u v

noncomputable section

variable {C : SortCategory.{u,v}}

theorem pullback_ext {A B T : C.Obj} {a : C.Hom A T} {b : C.Hom B T} (cone : Pullback a b)
    {E : C.Obj} {f g : C.Hom E cone.apex}
    (left : C.thenDo f cone.left = C.thenDo g cone.left)
    (right : C.thenDo f cone.right = C.thenDo g cone.right) : f = g := by
  have square : C.thenDo (C.thenDo g cone.left) a = C.thenDo (C.thenDo g cone.right) b :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo g) cone.square).trans (C.assoc _ _ _).symm)
  exact (cone.unique _ _ square f left right).trans (cone.unique _ _ square g rfl rfl).symm

private def permute {A B T : C.Obj} {a : C.Hom A T} {b : C.Hom B T} (before after : Pullback a b) :
    C.Hom before.apex after.apex := after.lift before.left before.right before.square

private def permuteInverse {A B T : C.Obj} {a : C.Hom A T} {b : C.Hom B T} (before after : Pullback a b) :
    Inverse (permute before after) where
  inv := permute after before
  forward_inv := pullback_ext before
    ((C.assoc _ _ _).trans ((congrArg (C.thenDo (permute before after)) (before.lift_left _ _ after.square)).trans
      ((after.lift_left _ _ before.square).trans (C.id_then _).symm)))
    ((C.assoc _ _ _).trans ((congrArg (C.thenDo (permute before after)) (before.lift_right _ _ after.square)).trans
      ((after.lift_right _ _ before.square).trans (C.id_then _).symm)))
  inv_forward := pullback_ext after
    ((C.assoc _ _ _).trans ((congrArg (C.thenDo (permute after before)) (after.lift_left _ _ before.square)).trans
      ((before.lift_left _ _ after.square).trans (C.id_then _).symm)))
    ((C.assoc _ _ _).trans ((congrArg (C.thenDo (permute after before)) (after.lift_right _ _ before.square)).trans
      ((before.lift_right _ _ after.square).trans (C.id_then _).symm)))

variable (marks : ∀ {X Y}, C.Hom X Y → Prop) (system : HypercoverSystem (D := C) marks)

include system in
/-- The left projection of an exact pullback of an original mark is
    marked independently of the chosen representative of the cone. -/
theorem actual_left_marked {A B T : C.Obj} {a : C.Hom A T} {b : C.Hom B T} (mark : marks b)
    (cone : Pullback a b) : marks cone.left := by
  let chosen := system.baseChange a b mark
  exact (chosen.val.lift_left _ _ cone.square) ▸
    system.composition (system.isomorphisms ⟨permuteInverse cone chosen.val⟩) chosen.property

include system in
/-- The same base-change statement for the other projection. -/
theorem actual_right_marked {A B T : C.Obj} {a : C.Hom A T} {b : C.Hom B T} (mark : marks a)
    (cone : Pullback a b) : marks cone.right :=
  actual_left_marked marks system mark (show Pullback b a from
    { apex := cone.apex
      left := cone.right
      right := cone.left
      square := cone.square.symm
      lift p q same := cone.lift q p same.symm
      lift_left p q same := cone.lift_right q p same.symm
      lift_right p q same := cone.lift_left q p same.symm
      unique p q same candidate first next := cone.unique q p same.symm candidate next first })

variable {source target path : C.Obj} (lower : C.Hom path target) (covered : marks lower)
  {before after : Cocycle marks source target} (move : Cocycle.Refinement marks before after)

private abbrev P := pullback marks system lower covered before
private abbrev Q := pullback marks system lower covered after
private abbrev M := ((pull marks system lower covered source).map move).value

private theorem compatible {E : C.Obj} (a : C.Hom E (Q marks system lower covered (after := after)).apex)
    (b : C.Hom E before.apex) (square : C.thenDo a (Q marks system lower covered (after := after)).left = C.thenDo b move.value) :
    C.thenDo b before.right = C.thenDo (C.thenDo a (Q marks system lower covered (after := after)).right) lower :=
  let q := Q marks system lower covered (after := after)
  (congrArg (C.thenDo b) move.right.symm).trans
    ((C.assoc b move.value after.right).symm.trans
      ((congrArg (fun f => C.thenDo f after.right) square.symm).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo a) q.square).trans (C.assoc _ _ _).symm))))

/-- The induced comparison of the two actual right pullbacks is itself
    an actual pullback of the original apex refinement. -/
def refinementPullback : Pullback (D := C) (Q marks system lower covered (after := after)).left move.value where
  apex := (P marks system lower covered (before := before)).apex
  left := M marks system lower covered move
  right := (P marks system lower covered (before := before)).left
  square := pull_left marks system lower covered move
  lift a b same := (P marks system lower covered (before := before)).lift b (C.thenDo a (Q marks system lower covered (after := after)).right)
    (compatible marks system lower covered move a b same)
  lift_left a b same := by
    let p := P marks system lower covered (before := before)
    let q := Q marks system lower covered (after := after)
    let m := M marks system lower covered move
    let lift := p.lift b (C.thenDo a q.right) (compatible marks system lower covered move a b same)
    apply pullback_ext q
    · exact (C.assoc lift m q.left).trans ((congrArg (C.thenDo lift) (pull_left marks system lower covered move)).trans
        ((C.assoc _ _ _).symm.trans ((congrArg (fun f => C.thenDo f move.value) (p.lift_left _ _ _)).trans same.symm)))
    · exact (C.assoc lift m q.right).trans ((congrArg (C.thenDo lift) (pull_right marks system lower covered move)).trans
        (p.lift_right _ _ _))
  lift_right a b same := (P marks system lower covered (before := before)).lift_left _ _ (compatible marks system lower covered move a b same)
  unique a b same candidate left right := by
    let p := P marks system lower covered (before := before)
    let q := Q marks system lower covered (after := after)
    exact p.unique b (C.thenDo a q.right) (compatible marks system lower covered move a b same) candidate right
      ((congrArg (C.thenDo candidate) (pull_right marks system lower covered move).symm).trans
        ((C.assoc _ _ _).symm.trans (congrArg (fun f => C.thenDo f q.right) left)))

/-- Stationary completion preserves every originally marked strict
    refinement, by base change and the actual pullback comparison. -/
theorem map_marked (upper : C.Hom path target) (marked : marks move.value) :
    marks (((complete marks system lower upper covered source).map move).value) :=
  actual_left_marked marks system marked (refinementPullback marks system lower covered move)

end
end NatCubical.Glue.Sections.SignatureMarkedRoofPathCompletionMarking
