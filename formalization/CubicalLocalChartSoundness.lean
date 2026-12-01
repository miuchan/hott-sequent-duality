import CubicalLocalSemantics
import CubicalLocalChartReplication

namespace NatCubical.DependentVectors

open BoundSides (Profile)
open SimpleFunctions (RelatedValuationsWith SimpleEq SymbolicValuation singleChart)

def ConvertedLocalTerm.eval {chart : Profile d} {ctx : LocalContext Γ d} {expected : Family Γ d}
    (checked : ConvertedLocalTerm chart ctx expected) (valid : CCHMGeometry.Consistent (BoundSides.signed chart))
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx)
    (stable : RelatedValuationsWith (singleChart d) chart ordinary ordinary) : expected.eval numbers ordinary :=
  cast (checked.conversion.eval_eq valid numbers stable) (checked.term.eval numbers ordinary locals)

/-- Chart-guided replication preserves the actual vector value in the
    original requested family, even when its element uses local hypotheses. -/
theorem LocalChartReplica.eval_eq {chart : Profile d} {ctx : LocalContext Γ d} {length : NatIndex Γ d}
    {value : LocalTerm Γ d ctx (.base .nat)} (replica : LocalChartReplica chart length value)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx)
    (stable : RelatedValuationsWith (singleChart d) chart ordinary ordinary) :
    replica.checked.eval valid numbers ordinary locals stable = (LocalTerm.replicate length value).eval numbers ordinary locals := by
  have beforeAfter := localContextSteps_eval_eq replica.computed.reached numbers ordinary locals
  have native := replica.converts.evalSymbolic_soundWith (fun _ member => member) stable
  have lengths : indexValue numbers ordinary length = indexValue numbers ordinary replica.presented :=
    native.readNat valid numbers
  apply eq_of_heq
  exact (cast_heq _ _).trans ((heq_of_eq beforeAfter.symm).trans
    (finConst_heq lengths.symm (show value.eval numbers ordinary locals = value.eval numbers ordinary locals from rfl)))

theorem LocalChartProjections.checkedTail_eval {chart : Profile d} {ctx : LocalContext Γ d}
    {exposed requested : NatIndex Γ d} {vector : LocalTerm Γ d ctx (.vec (natSucc exposed))}
    (projections : LocalChartProjections chart requested vector)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx)
    (stable : RelatedValuationsWith (singleChart d) chart ordinary ordinary) :
    projections.checkedTail.eval valid numbers ordinary locals stable =
      cast ((FamilyEq.vec projections.predecessor).eval_eq valid numbers stable)
        ((LocalTerm.tail vector).eval numbers ordinary locals) := by
  change cast ((FamilyEq.vec projections.predecessor).eval_eq valid numbers stable)
      (projections.tail.result.eval numbers ordinary locals) = _
  rw [← localContextSteps_eval_eq projections.tail.reached numbers ordinary locals]

theorem LocalSuccessorIndex.projectReplica_eval_head {chart : Profile d} {ctx : LocalContext Γ d}
    {length requested : NatIndex Γ d} (exposure : LocalSuccessorIndex chart length)
    (value : LocalTerm Γ d ctx (.base .nat)) (expected : SimpleEq chart length (natSucc requested))
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    (exposure.projectReplica value expected).head.result.eval numbers ordinary locals = value.eval numbers ordinary locals := by
  rw [exposure.projectReplica_head value expected]
  exact (localContextSteps_eval_eq (normalizeLocalContext value).reached numbers ordinary locals).symm

theorem LocalSuccessorIndex.projectReplica_eval_tail {chart : Profile d} {ctx : LocalContext Γ d}
    {length requested : NatIndex Γ d} (exposure : LocalSuccessorIndex chart length)
    (value : LocalTerm Γ d ctx (.base .nat)) (expected : SimpleEq chart length (natSucc requested))
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx)
    (stable : RelatedValuationsWith (singleChart d) chart ordinary ordinary) :
    (exposure.projectReplica value expected).checkedTail.eval valid numbers ordinary locals stable =
      (LocalTerm.replicate requested value).eval numbers ordinary locals := by
  rw [exposure.projectReplica_checkedTail value expected]
  exact (normalizeLocalReplicaWith (simpleEq_natSucc_cancel (expected.symm.trans exposure.converts)) value).eval_eq
    valid numbers ordinary locals stable

end NatCubical.DependentVectors
