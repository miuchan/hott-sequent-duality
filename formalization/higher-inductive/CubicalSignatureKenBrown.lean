import CubicalSignatureGuardedCarrierReflection

namespace NatCubical.Glue.Sections.SignatureKenBrown

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection (composeInverse)

universe u v w x

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,x}}

/-- The factorization of the map out of the coproduct `[f,id]` as a
    cofibration followed by a trivial fibration gives this common target. -/
structure DoubleFactorization (cof weak : ∀ {A B : C.Obj}, C.Hom A B → Prop)
    {A B : C.Obj} (f : C.Hom A B) where
  apex : C.Obj
  left : C.Hom A apex
  right : C.Hom B apex
  projection : C.Hom apex B
  leftCof : cof left
  rightCof : cof right
  projectedWeak : weak projection
  leftRead : C.thenDo left projection = f
  rightRead : C.thenDo right projection = C.id B

variable (F : Functor C D) {cof weak : ∀ {A B : C.Obj}, C.Hom A B → Prop}

/-- Ken Brown's argument on cofibrant objects. Only the two actual
    cofibrations into the common factor need to be inverted by the
    functor. The image of the projection is forced by the split pair. -/
def invert {A B : C.Obj} {f : C.Hom A B} (factor : DoubleFactorization cof weak f)
    (identities : ∀ A, weak (C.id A))
    (cancelWeak : ∀ {X Y Z : C.Obj} {a : C.Hom X Y} {b : C.Hom Y Z}, weak b → weak (C.thenDo a b) → weak a)
    (trivial : ∀ {X Y : C.Obj} (a : C.Hom X Y), cof a → weak a → Inverse (F.map a))
    (weakF : weak f) : Inverse (F.map f) := by
  have leftWeak := cancelWeak factor.projectedWeak (factor.leftRead.symm ▸ weakF)
  have rightWeak := cancelWeak factor.projectedWeak (factor.rightRead.symm ▸ identities B)
  let left := trivial factor.left factor.leftCof leftWeak
  let right := trivial factor.right factor.rightCof rightWeak
  have split : D.thenDo (F.map factor.right) (F.map factor.projection) = D.id (F.obj B) :=
    (F.map_comp _ _).symm.trans ((congrArg F.map factor.rightRead).trans (F.map_id B))
  have projectionReads : F.map factor.projection = right.inv :=
    Inverse.cancel_left right (split.trans right.forward_inv.symm)
  have projectionInverse : Inverse (F.map factor.projection) :=
    projectionReads.symm ▸ ⟨F.map factor.right, right.inv_forward, right.forward_inv⟩
  have reads : D.thenDo (F.map factor.left) (F.map factor.projection) = F.map f :=
    (F.map_comp _ _).symm.trans (congrArg F.map factor.leftRead)
  exact reads ▸ composeInverse left projectionInverse

end NatCubical.Glue.Sections.SignatureKenBrown
