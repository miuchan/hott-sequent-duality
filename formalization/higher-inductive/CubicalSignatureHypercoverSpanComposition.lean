import CubicalSignatureOperationalHypercovers
import CubicalSignatureAdaptiveRoofPathComparison

namespace NatCubical.Glue.Sections.SignatureHypercoverSpanComposition

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open OperationalHypercovers (Cocycle HypercoverSystem Pullback)
open RoofLocalization (Functor Inverse)
open RoofNerves

universe u v

variable {D : SortCategory.{u,v}} {W : ∀ {A B : D.Obj}, D.Hom A B → Prop} (system : HypercoverSystem W)

local infixr:70 " ≫ " => D.thenDo

variable {A B C E : D.Obj}

def graph (f : D.Hom A B) : Cocycle W A B := ⟨A, D.id A, f, system.identities A⟩

def pair (a : Cocycle W A B) (b : Cocycle W B C) : Pullback a.right b.left :=
  (system.baseChange a.right b.left b.cover).val

def compose (a : Cocycle W A B) (b : Cocycle W B C) : Cocycle W A C :=
  let p := pair system a b
  ⟨p.apex, p.left ≫ a.left, p.right ≫ b.right,
    system.composition (system.baseChange a.right b.left b.cover).property a.cover⟩

theorem detect {X Y Q : D.Obj} {f : D.Hom X Q} {g : D.Hom Y Q} (p : Pullback f g)
    {T : D.Obj} {one two : D.Hom T p.apex} (left : one ≫ p.left = two ≫ p.left)
    (right : one ≫ p.right = two ≫ p.right) : one = two := by
  let check := (D.assoc two p.left f).trans ((congrArg (D.thenDo two) p.square).trans (D.assoc two p.right g).symm)
  exact (p.unique _ _ check one left right).trans (p.unique _ _ check two rfl rfl).symm

section Refinements

variable {a a' a'' : Cocycle W A B} {b b' b'' : Cocycle W B C}
  (first : Cocycle.Refinement W a a') (next : Cocycle.Refinement W b b')

private theorem refineSquare :
    ((pair system a b).left ≫ first.value) ≫ a'.right = ((pair system a b).right ≫ next.value) ≫ b'.left :=
  (D.assoc _ _ _).trans ((congrArg (D.thenDo (pair system a b).left) first.right).trans
    ((pair system a b).square.trans ((congrArg (D.thenDo (pair system a b).right) next.left.symm).trans
      (D.assoc _ _ _).symm)))

def refine : Cocycle.Refinement W (compose system a b) (compose system a' b') := by
  let p := pair system a b
  let q := pair system a' b'
  let left := p.left ≫ first.value
  let right := p.right ≫ next.value
  let check := refineSquare system first next
  let into := q.lift left right check
  refine ⟨into, ?_, ?_⟩
  · exact (D.assoc into q.left a'.left).symm.trans ((congrArg (fun map => map ≫ a'.left) (q.lift_left _ _ check)).trans
      ((D.assoc _ _ _).trans (congrArg (D.thenDo p.left) first.left)))
  · exact (D.assoc into q.right b'.right).symm.trans ((congrArg (fun map => map ≫ b'.right) (q.lift_right _ _ check)).trans
      ((D.assoc _ _ _).trans (congrArg (D.thenDo p.right) next.right)))

theorem refine_left : (refine system first next).value ≫ (pair system a' b').left = (pair system a b).left ≫ first.value :=
  (pair system a' b').lift_left _ _ (refineSquare system first next)

theorem refine_right : (refine system first next).value ≫ (pair system a' b').right = (pair system a b).right ≫ next.value :=
  (pair system a' b').lift_right _ _ (refineSquare system first next)

theorem refine_id (a : Cocycle W A B) (b : Cocycle W B C) :
    refine system (Cocycle.Refinement.identity W a) (Cocycle.Refinement.identity W b) =
      Cocycle.Refinement.identity W (compose system a b) := by
  apply Cocycle.Refinement.ext W
  exact detect (pair system a b) ((refine_left system _ _).trans ((D.then_id _).trans (D.id_then _).symm))
    ((refine_right system _ _).trans ((D.then_id _).trans (D.id_then _).symm))

theorem refine_compose (f : Cocycle.Refinement W a' a'') (g : Cocycle.Refinement W b' b'') :
    refine system (Cocycle.Refinement.compose W first f) (Cocycle.Refinement.compose W next g) =
      Cocycle.Refinement.compose W (refine system first next) (refine system f g) := by
  apply Cocycle.Refinement.ext W
  apply detect (pair system a'' b'')
  · have combined := (D.assoc (refine system first next).value (refine system f g).value (pair system a'' b'').left).trans
      ((congrArg (D.thenDo (refine system first next).value) (refine_left system f g)).trans
        ((D.assoc _ _ _).symm.trans ((congrArg (fun map => map ≫ f.value) (refine_left system first next)).trans (D.assoc _ _ _))))
    exact (refine_left system _ _).trans combined.symm
  · have combined := (D.assoc (refine system first next).value (refine system f g).value (pair system a'' b'').right).trans
      ((congrArg (D.thenDo (refine system first next).value) (refine_right system f g)).trans
        ((D.assoc _ _ _).symm.trans ((congrArg (fun map => map ≫ g.value) (refine_right system first next)).trans (D.assoc _ _ _))))
    exact (refine_right system _ _).trans combined.symm

end Refinements

def leftUnit (a : Cocycle W A B) : Cocycle.Refinement W (compose system (graph system (D.id A)) a) a :=
  let p := pair system (graph system (D.id A)) a
  ⟨p.right, p.square.symm, rfl⟩

def rightUnit (a : Cocycle W A B) : Cocycle.Refinement W (compose system a (graph system (D.id B))) a :=
  let p := pair system a (graph system (D.id B))
  ⟨p.left, rfl, p.square⟩

section Associativity

variable (a : Cocycle W A B) (b : Cocycle W B C) (c : Cocycle W C E)

structure Tripod (X : D.Obj) where
  first : D.Hom X a.apex
  middle : D.Hom X b.apex
  last : D.Hom X c.apex
  atFirst : first ≫ a.right = middle ≫ b.left
  atLast : middle ≫ b.right = last ≫ c.left

def leftTripod : Tripod a b c (compose system (compose system a b) c).apex :=
  let p := pair system a b
  let q := pair system (compose system a b) c
  ⟨q.left ≫ p.left, q.left ≫ p.right, q.right,
    (D.assoc _ _ _).trans ((congrArg (D.thenDo q.left) p.square).trans (D.assoc _ _ _).symm),
    (D.assoc _ _ _).trans q.square⟩

def rightTripod : Tripod a b c (compose system a (compose system b c)).apex :=
  let q := pair system b c
  let p := pair system a (compose system b c)
  ⟨p.left, p.right ≫ q.left, p.right ≫ q.right,
    p.square.trans (D.assoc _ _ _).symm,
    (D.assoc _ _ _).trans ((congrArg (D.thenDo p.right) q.square).trans (D.assoc _ _ _).symm)⟩

variable {a b c} {X : D.Obj} (cone : Tripod a b c X)

def liftRight : D.Hom X (compose system a (compose system b c)).apex := by
  let q := pair system b c
  let p := pair system a (compose system b c)
  let inner := q.lift cone.middle cone.last cone.atLast
  have aligns : cone.first ≫ a.right = inner ≫ (compose system b c).left :=
    cone.atFirst.trans ((congrArg (fun map => map ≫ b.left) (q.lift_left _ _ cone.atLast).symm).trans (D.assoc _ _ _))
  exact p.lift cone.first inner aligns

theorem liftRight_first : liftRight system cone ≫ (rightTripod system a b c).first = cone.first :=
  (pair system a (compose system b c)).lift_left _ _ _

theorem liftRight_last : liftRight system cone ≫ (rightTripod system a b c).last = cone.last := by
  let q := pair system b c
  let p := pair system a (compose system b c)
  change liftRight system cone ≫ (p.right ≫ q.right) = _
  exact (D.assoc _ _ _).symm.trans ((congrArg (fun map => map ≫ q.right) (p.lift_right _ _ _)).trans
    (q.lift_right _ _ cone.atLast))

variable (a b c) in
/-- The actual associativity comparison keeps all three apex projections, and hence both
    exterior triangles of the original composite span. -/
def reassociate : Cocycle.Refinement W (compose system (compose system a b) c) (compose system a (compose system b c)) := by
  let cone := leftTripod system a b c
  let into := liftRight system cone
  refine ⟨into, ?_, ?_⟩
  · exact (D.assoc _ _ _).symm.trans ((congrArg (fun map => map ≫ a.left) (liftRight_first system cone)).trans
      (D.assoc _ _ _))
  · let outer := pair system a (compose system b c)
    let inner := pair system b c
    exact (congrArg (D.thenDo into) (D.assoc outer.right inner.right c.right).symm).trans
      ((D.assoc _ _ _).symm.trans (congrArg (fun map => map ≫ c.right) (liftRight_last system cone)))

end Associativity

end NatCubical.Glue.Sections.SignatureHypercoverSpanComposition
