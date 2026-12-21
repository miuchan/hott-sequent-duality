import SyntacticCwFHoTTJudgmentalSigmaSplit
import SyntacticCwFHoTTJudgmentalContractibleDisplay

namespace SyntacticCwF.HoTTComprehension.Judgmental.SigmaSplit

open HoTTJudgments (HasTerm TermEquality substitute_identityType sumBranchMap)
open HoTTSequent (sigmaHead)
open RawBinders (Expr)

variable {Γ : TelescopeContext} (A : TypeAt Γ) (B : TypeAt (extend A))

def rebuild : Hom (extend (sumType A B)) (extend (sumType A B)) := thenDo (unpack A B) (pack A B)

theorem rebuild_over : thenDo (rebuild A B) (project (sumType A B)) = project (sumType A B) := by
  change thenDo (thenDo (unpack A B) (pack A B)) (project (sumType A B)) = _
  exact (contexts.assoc _ _ _).trans
    ((congrArg (thenDo (unpack A B)) (pack_over A B)).trans (unpack_over A B))

private theorem overEndpoints : thenDo (rebuild A B) (project (sumType A B)) =
    thenDo (identity (extend (sumType A B))) (project (sumType A B)) :=
  (rebuild_over A B).trans (contexts.id_then _).symm

private def both : Hom (extend (sumType A B)) (endpoints (sumType A B)) :=
  endpointPair (sumType A B) (rebuild A B) (identity (extend (sumType A B))) (overEndpoints A B)

private def motive : TypeAt (extend (sumType A B)) := pullType (pathType (sumType A B)) (both A B)

private theorem rebuild_atPair : CoordinatesEqual (thenDo (pack A B) (rebuild A B)) (pack A B) := by
  apply class_eq_iff.mp
  change comp (classOf (pack A B)) (comp (classOf (unpack A B)) (classOf (pack A B))) = classOf (pack A B)
  exact (category.assoc (classOf (pack A B)) (classOf (unpack A B)) (classOf (pack A B))).symm.trans
    ((congrArg (fun arrow => comp arrow (classOf (pack A B))) (split A B)).trans (category.id_then (classOf (pack A B))))

private theorem branchRead :
    HasTerm (extend B).written
      (HoTTRaw.refl (pullType (sumType A B) (oldBase A B)).val (member (sumType A B) (pack A B)).val)
      ((motive A B).val.substitute (sumBranchMap A.val B.val)) := by
  let S := sumType A B
  let original := member S (pack A B)
  have equality := (rebuild_atPair A B).member_congr S
  have baseRead : thenDo (thenDo (pack A B) (rebuild A B)) (project S) = oldBase A B :=
    (contexts.assoc _ _ _).trans ((congrArg (thenDo (pack A B)) (rebuild_over A B)).trans (pack_over A B))
  have compare : TermEquality (extend B).written
      ((rebuild A B).val (0 : Fin (Γ.size+1)) |>.substitute (pack A B).val) original.val (pullType S (oldBase A B)).val :=
    Eq.mp (congrArg (fun arrow => TermEquality (extend B).written
      (((rebuild A B).val (0 : Fin (Γ.size+1))).substitute (pack A B).val) original.val (pullType S arrow).val) baseRead) equality
  have baseType : ((pullType S (thenDo (rebuild A B) (project S))).val).substitute (pack A B).val =
      (pullType S (oldBase A B)).val :=
    (Expr.substitute_comp (thenDo (rebuild A B) (project S)).val (pack A B).val S.val).trans
      (congrArg (fun arrow => (pullType S arrow).val) ((contexts.assoc _ _ _).symm.trans baseRead))
  have typeRead : (motive A B).val.substitute (sumBranchMap A.val B.val) =
      HoTTRaw.identity (pullType S (oldBase A B)).val
        (((rebuild A B).val (0 : Fin (Γ.size+1))).substitute (pack A B).val) original.val := by
    rw [← pack_raw A B]
    change ((pullType (pathType S) (endpointPair S (rebuild A B) (identity (extend S)) (overEndpoints A B))).val).substitute
      (pack A B).val = _
    rw [pathType_paired, substitute_identityType]
    change HoTTRaw.identity (((pullType S (thenDo (rebuild A B) (project S))).val).substitute (pack A B).val) _ _ = _
    rw [baseType]
    rfl
  rw [typeRead]
  have originalAt : HasTerm (extend B).written original.val (pullType S (oldBase A B)).val := original.property
  exact (HasTerm.refl (pullType S (oldBase A B)).property originalAt).convert
    (.identityLeft (pullType S (oldBase A B)).property compare.symm originalAt)

/-- The dependent sum η path is an actual written relative path. Its
    branch is typed by the two projection computations at a pair. -/
def etaPath : Hom (extend (sumType A B)) (relativePath (sumType A B)).total :=
  let S := sumType A B
  let method := sigmaHead Γ.formed A.property B.property (motive A B).property (branchRead A B)
  pair (pathType S) (both A B) ⟨method.term, method.checked⟩

private theorem etaPath_prefix : thenDo (etaPath A B) (project (pathType (sumType A B))) = both A B := rfl

theorem etaPath_source : thenDo (etaPath A B) (relativePath (sumType A B)).source = rebuild A B :=
  (contexts.assoc _ _ _).symm.trans
    ((congrArg (fun arrow => thenDo arrow (leftEndpoint (sumType A B))) (etaPath_prefix A B)).trans
      (endpointPair_left _ _ _ _))

theorem etaPath_target : thenDo (etaPath A B) (relativePath (sumType A B)).target = identity (extend (sumType A B)) :=
  (contexts.assoc _ _ _).symm.trans
    ((congrArg (fun arrow => thenDo arrow (rightEndpoint (sumType A B))) (etaPath_prefix A B)).trans
      (endpointPair_right _ _ _ _))

/-- Packing the two written declarations into their dependent sum is a
    weak equivalence, with the actual unpacking as homotopy inverse. -/
theorem pack_weak : Weak (classOf (pack A B)) := by
  have relative : (mapContextPath (relativePath (sumType A B))).Rel
      (comp (classOf (unpack A B)) (classOf (pack A B))) (category.id (extend (sumType A B))) :=
    ⟨classOf (etaPath A B), congrArg classOf (etaPath_source A B), congrArg classOf (etaPath_target A B)⟩
  exact ⟨classOf (unpack A B), SigmaSplit.split A B ▸ (contextualPath (extend B)).reflexive (category.id (extend B)),
    absolute_of_relative (relativeElimination (sumType A B)) relative⟩

end SyntacticCwF.HoTTComprehension.Judgmental.SigmaSplit
