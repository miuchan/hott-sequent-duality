import CubicalSignatureGuardedCarrierReflection

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRealizationComparison

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection (composeInverse)

universe u v

section Inverses

variable {E : SortCategory.{u,v}} {A S D B J : E.Obj}
  {g : E.Hom A S} {h : E.Hom S D} {p : E.Hom D B}

/-- Two adjacent invertible composites give an actual inverse to the
    common comparison. Its two one-sided inverse candidates agree. -/
def middleInverse (first : Inverse (E := E) (E.thenDo g h))
    (next : Inverse (E := E) (E.thenDo h p)) : Inverse h := by
  let back := E.thenDo first.inv g
  let forth := E.thenDo p next.inv
  have backReads : E.thenDo back h = E.id D :=
    (E.assoc first.inv g h).trans first.inv_forward
  have forthReads : E.thenDo h forth = E.id S :=
    (E.assoc h p next.inv).symm.trans next.forward_inv
  have same : back = forth := calc
    back = E.thenDo back (E.id S) := (E.then_id back).symm
    _ = E.thenDo back (E.thenDo h forth) := congrArg (E.thenDo back) forthReads.symm
    _ = E.thenDo (E.thenDo back h) forth := (E.assoc back h forth).symm
    _ = E.thenDo (E.id D) forth := congrArg (E.thenDo · forth) backReads
    _ = forth := E.id_then forth
  exact ⟨back, (congrArg (E.thenDo h) same).trans forthReads, backReads⟩

/-- Retain the concrete inverse of the final projection, going back
    through the adjacent invertible composite and then reading it. -/
def finalInverse (first : Inverse (E := E) (E.thenDo g h))
    (next : Inverse (E := E) (E.thenDo h p)) : Inverse p where
  inv := E.thenDo next.inv h
  forward_inv := by
    apply Inverse.cancel_left (middleInverse first next)
    calc
      E.thenDo h (E.thenDo p (E.thenDo next.inv h)) = E.thenDo (E.thenDo h p) (E.thenDo next.inv h) :=
        (E.assoc h p (E.thenDo next.inv h)).symm
      _ = E.thenDo (E.thenDo (E.thenDo h p) next.inv) h :=
        (E.assoc (E.thenDo h p) next.inv h).symm
      _ = E.thenDo (E.id S) h := congrArg (E.thenDo · h) next.forward_inv
      _ = h := E.id_then h
      _ = E.thenDo h (E.id D) := (E.then_id h).symm
  inv_forward := (E.assoc next.inv h p).trans next.inv_forward

variable {i : E.Hom A D} {j : E.Hom J B} {q : E.Hom S J}

private def throughBase (oldRead : E.thenDo h p = E.thenDo q j)
    (old : Inverse j) (completed : Inverse q) : Inverse (E.thenDo h p) where
  inv := E.thenDo old.inv completed.inv
  forward_inv := (congrArg (E.thenDo · (E.thenDo old.inv completed.inv)) oldRead).trans
    (composeInverse completed old).forward_inv
  inv_forward := (congrArg (E.thenDo (E.thenDo old.inv completed.inv)) oldRead).trans
    (composeInverse completed old).inv_forward

/-- The stationary comparison of the marked roofs determines an
    inverse for the full projection after the three original
    comparison maps become invertible. -/
def bridgeInverse (liftRead : E.thenDo g h = i) (oldRead : E.thenDo h p = E.thenDo q j)
    (includeGuarded : Inverse i) (includeOld : Inverse j) (completed : Inverse q) : Inverse p :=
  finalInverse (liftRead.symm ▸ includeGuarded) (throughBase oldRead includeOld completed)

theorem bridgeInverse_value (liftRead : E.thenDo g h = i) (oldRead : E.thenDo h p = E.thenDo q j)
    (includeGuarded : Inverse i) (includeOld : Inverse j) (completed : Inverse q) :
    (bridgeInverse liftRead oldRead includeGuarded includeOld completed).inv =
      E.thenDo (E.thenDo includeOld.inv completed.inv) h := rfl

/-- On the original marked earlier comparison, the inverse reads
    exactly the synchronized chosen lift over the same earlier input. -/
theorem bridgeInverse_over_marked (liftRead : E.thenDo g h = i) (oldRead : E.thenDo h p = E.thenDo q j)
    (includeGuarded : Inverse i) (includeOld : Inverse j) (completed : Inverse q) :
    E.thenDo j (bridgeInverse liftRead oldRead includeGuarded includeOld completed).inv = E.thenDo completed.inv h := by
  rw [bridgeInverse_value]
  exact (E.assoc j (E.thenDo includeOld.inv completed.inv) h).symm.trans
    ((congrArg (E.thenDo · h) ((E.assoc j includeOld.inv completed.inv).symm.trans
      ((congrArg (E.thenDo · completed.inv) includeOld.forward_inv).trans (E.id_then completed.inv)))))

end Inverses

end NatCubical.Glue.Sections.SignatureNativeGuardedRealizationComparison
