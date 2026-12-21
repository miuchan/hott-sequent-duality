import SyntacticCwFHoTTPathExtension
import SyntacticCwFHoTTNestedPathInduction

namespace SyntacticCwF.HoTTComprehension.PathExtension

open HoTTJudgments (HasTerm TypeEquality TypedSubstitution identityHypothesis weaken substitute_projection substitute_identityType)
open HoTTRaw (Sub Term)
open RawBinders (Expr Substitution)
open NestedPathInduction (Suffix)

variable {X : TelescopeContext} (P : ContextPath contexts X) (B : TypeAt X)

/-- The first displayed family becomes the original type along the
    chosen reflexivity of the old contextual path. -/
theorem firstRead : (LeftDomain P B).val.substitute P.refl.val = B.val :=
  congrArg Subtype.val ((pullType_comp B P.source P.refl).trans
    ((congrArg (pullType B) P.refl_source).trans (pullType_identity B)))

def firstRestriction : Hom (extend B) (extend (LeftDomain P B)) := by
  let lifted := P.refl.property.lift X.formed (LeftDomain P B).property
  exact ⟨P.refl.val.lift, Eq.mp
    (congrArg (fun A => TypedSubstitution (extend (LeftDomain P B)).written (X.written.snoc A) P.refl.val.lift)
      (firstRead P B)) lifted⟩

private theorem firstRestriction_base :
    thenDo (firstRestriction P B) (project (LeftDomain P B)) = thenDo (project B) P.refl := by
  apply Subtype.ext
  funext address
  exact (substitute_projection (P.refl.val address)).symm

/-- The second displayed family along the lifted older reflexivity is
    the same type weakened across its first generic member. -/
theorem secondRead : (RightDomain P B).val.substitute P.refl.val.lift = weaken B.val := by
  have endpoint : thenDo (thenDo (project B) P.refl) P.target = project B :=
    (contexts.assoc _ _ _).trans ((congrArg (thenDo (project B)) P.refl_target).trans (contexts.then_id _))
  have equal : pullType (RightDomain P B) (firstRestriction P B) = pullType B (project B) :=
    (pullType_comp (pullType B P.target) (project (LeftDomain P B)) (firstRestriction P B)).trans
      ((congrArg (pullType (pullType B P.target)) (firstRestriction_base P B)).trans
        ((pullType_comp B P.target (thenDo (project B) P.refl)).trans (congrArg (pullType B) endpoint)))
  exact (congrArg Subtype.val equal).trans (substitute_projection B.val)

def secondRestriction : Hom (endpoints B) (BeforeProof P B) := by
  let lifted := (firstRestriction P B).property.lift (extend B).formed (RightDomain P B).property
  exact ⟨P.refl.val.under 2, Eq.mp
    (congrArg (fun A => TypedSubstitution (BeforeProof P B).written ((extend B).written.snoc A) (P.refl.val.under 2))
      (secondRead P B)) lifted⟩

private theorem secondRestriction_base :
    thenDo (secondRestriction P B) (project (RightDomain P B)) =
      thenDo (project (endpointType B)) (firstRestriction P B) := by
  apply Subtype.ext
  funext address
  exact (substitute_projection (P.refl.val.lift address)).symm

abbrev oldBase : Hom (endpoints B) X := thenDo (project (endpointType B)) (project B)

theorem previous_reads :
    thenDo (secondRestriction P B) (oldPath P B) = thenDo (oldBase B) P.refl :=
  (contexts.assoc _ _ _).symm.trans
    ((congrArg (fun g => thenDo g (project (LeftDomain P B))) (secondRestriction_base P B)).trans
      ((contexts.assoc _ _ _).trans
        ((congrArg (thenDo (project (endpointType B))) (firstRestriction_base P B)).trans
          (contexts.assoc _ _ _).symm)))

private theorem target_reads : thenDo (secondRestriction P B) (rightBase P B) = oldBase B :=
  (contexts.assoc _ _ _).symm.trans
    ((congrArg (fun g => thenDo g P.target) (previous_reads P B)).trans
      ((contexts.assoc _ _ _).trans
        ((congrArg (thenDo (oldBase B)) P.refl_target).trans (contexts.then_id _))))

private theorem old_type_reads : (pullType B (oldBase B)).val = weaken (weaken B.val) := by
  change B.val.substitute ((Substitution.projection X.size).thenDo (Substitution.projection (X.size+1))) = _
  rw [← Expr.substitute_comp, substitute_projection, substitute_projection]

private abbrev oldLower : Term (X.size+2) := .var (0 : Fin (X.size+1)).succ
private abbrev oldUpper : Term (X.size+2) := .var 0

private theorem lower_reads :
    (lowerMember P B).val.substitute (secondRestriction P B).val = (oldLower : Term (X.size+2)) := rfl

private theorem upper_reads :
    (upperMember P B).val.substitute (secondRestriction P B).val = (oldUpper : Term (X.size+2)) := rfl

variable (elimination : PathElimination P)

private abbrev represented := transportFromElimination P B elimination

/-- On the older reflexivity restriction the actual last declaration
    retains both distinct member variables and the entire transport. -/
theorem last_reads :
    (proofType P B (represented P B elimination)).val.substitute (P.refl.val.under 2) =
      HoTTRaw.identity (pullType B (oldBase B)).val
        (ContextTransport.term P elimination B (thenDo (oldBase B) P.refl) oldLower)
        oldUpper := by
  have typeRead : (pullType B (rightBase P B)).val.substitute (secondRestriction P B).val =
      (pullType B (oldBase B)).val :=
    congrArg Subtype.val ((pullType_comp B (rightBase P B) (secondRestriction P B)).trans
      (congrArg (pullType B) (target_reads P B)))
  change (HoTTRaw.identity (pullType B (rightBase P B)).val
      (ContextTransport.term P elimination B (oldPath P B) (lowerMember P B).val) (upperMember P B).val).substitute
      (secondRestriction P B).val = _
  rw [substitute_identityType, typeRead, ContextTransport.term_pull, previous_reads, lower_reads, upper_reads]

/-- The original typed transport β supplies the precise conversion to
    the single-family J hypothesis, with the upper member fixed. -/
theorem lastRead :
    TypeEquality (endpoints B).written
      ((proofType P B (represented P B elimination)).val.substitute (P.refl.val.under 2))
      (identityHypothesis B.val) := by
  have lower : HasTerm (endpoints B).written (oldLower : Term (X.size+2)) (pullType B (oldBase B)).val := by
    rw [old_type_reads]
    exact .var _ (endpoints B).formed
  have upper : HasTerm (endpoints B).written (oldUpper : Term (X.size+2)) (pullType B (oldBase B)).val := by
    rw [old_type_reads]
    exact .var _ (endpoints B).formed
  have conversion := TypeEquality.identityLeft (pullType B (oldBase B)).property
    (ContextTransport.beta_over P elimination B (oldBase B) lower) upper
  rw [last_reads]
  have goal : HoTTRaw.identity (pullType B (oldBase B)).val (oldLower : Term (X.size+2)) oldUpper =
      identityHypothesis B.val := by
    rw [old_type_reads]
    rfl
  exact goal ▸ conversion

def suffix : Suffix P B where
  first := LeftDomain P B
  second := RightDomain P B
  last := proofType P B (represented P B elimination)
  firstRead := firstRead P B
  secondRead := secondRead P B
  lastRead := lastRead P B elimination

private theorem lifted_diagonal_coordinate (term : Term X.size) :
    (weaken (weaken (weaken term))).substitute (HoTTRaw.identityDiagonal B.val) =
      term.substitute (Substitution.projection X.size) := by
  change (weaken (weaken (weaken term))).substitute
    ((((Substitution.projection X.size).snoc (HoTTJudgments.newest X.size)).snoc (HoTTJudgments.newest X.size)).snoc
      (HoTTRaw.refl (weaken B.val) (HoTTJudgments.newest X.size))) = _
  rw [HoTTJudgments.weaken_snoc, HoTTJudgments.weaken_snoc, HoTTJudgments.weaken_snoc]

/-- The diagonal obtained by nesting the two eliminators uses exactly
    the original typed reflexivity substitution of the extended path. -/
theorem reflexivity_eq : (extendPath P B elimination).refl = (suffix P B elimination).diagonal := by
  apply Subtype.ext
  funext address
  have checkLast : (pullType B (project B)).val = weaken B.val := substitute_projection B.val
  refine Fin.cases ?_ ?_ address
  · change HoTTRaw.refl (pullType B (project B)).val (HoTTJudgments.newest X.size) =
      HoTTRaw.refl (weaken B.val) (HoTTJudgments.newest X.size)
    rw [checkLast]
  · intro previous
    refine Fin.cases rfl ?_ previous
    intro earlier
    refine Fin.cases rfl ?_ earlier
    intro coordinate
    change (P.refl.val coordinate).substitute (Substitution.projection X.size) =
      (weaken (weaken (weaken (P.refl.val coordinate)))).substitute (HoTTRaw.identityDiagonal B.val)
    exact (lifted_diagonal_coordinate B (P.refl.val coordinate)).symm

private def methodToSuffix (D : TypeAt (extendPath P B elimination).total)
    (method : TermAt (pullType D (extendPath P B elimination).refl)) :
    TermAt (pullType D (suffix P B elimination).diagonal) :=
  ⟨method.val, congrArg (fun map => (pullType D map).val) (reflexivity_eq P B elimination) ▸ method.property⟩

/-- Adjoin one displayed field to an actual contextual path
    eliminator, including its written computation at reflexivity. -/
def extendElimination : PathElimination (extendPath P B elimination) where
  fill D method := (suffix P B elimination).fill elimination D (methodToSuffix P B elimination D method)
  computes D method := by
    let named := methodToSuffix P B elimination D method
    let term := ((suffix P B elimination).fill elimination D named).val
    let methodTerm := method.val
    let computationAt : Hom (extend B) (extendPath P B elimination).total → Prop :=
      fun arrow => HoTTJudgments.TermEquality (extend B).written
        (term.substitute arrow.val) methodTerm (pullType D arrow).val
    change computationAt (extendPath P B elimination).refl
    have proof : computationAt (suffix P B elimination).diagonal :=
      (suffix P B elimination).computes elimination D named
    exact Eq.mpr (congrArg computationAt (reflexivity_eq P B elimination)) proof

end SyntacticCwF.HoTTComprehension.PathExtension
