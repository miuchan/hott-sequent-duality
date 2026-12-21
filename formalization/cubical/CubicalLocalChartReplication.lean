import CubicalChartReplication
import CubicalLocalConfluence

namespace NatCubical.DependentVectors

open BoundSides (Expr Profile Typed)
open SimpleFunctions (OpenNativeCode SimpleEq)

/-- A local term paired with its original requested family by chart conversion. -/
structure ConvertedLocalTerm {Γ : List SimpleFunctions.Ty} {d : Nat} (chart : Profile d)
    (ctx : LocalContext Γ d) (expected : Family Γ d) where
  inferred : Family Γ d
  term : LocalTerm Γ d ctx inferred
  conversion : FamilyEq chart inferred expected

structure LocalChartReplica (chart : Profile d) (length : NatIndex Γ d) (value : LocalTerm Γ d ctx (.base .nat)) where
  presented : NatIndex Γ d
  converts : SimpleEq chart length presented
  computed : LocalContextNormalization (LocalTerm.replicate presented value)

def LocalChartReplica.checked {chart : Profile d} {length : NatIndex Γ d}
    {value : LocalTerm Γ d ctx (.base .nat)} (replica : LocalChartReplica chart length value) :
    ConvertedLocalTerm chart ctx (.vec length) :=
  ⟨.vec replica.presented, replica.computed.result, .vec replica.converts.symm⟩

/-- A certified presentation can be used in any ordinary index context. -/
def normalizeLocalReplicaWith {chart : Profile d} {length presented : NatIndex Γ d}
    (conversion : SimpleEq chart length presented) (value : LocalTerm Γ d ctx (.base .nat)) :
    LocalChartReplica chart length value :=
  ⟨presented, conversion, normalizeLocalContext (.replicate presented value)⟩

/-- Observe and expose the Nat constructor prefix on a chart, then
    normalize replication of the actual local value at that family. -/
def normalizeLocalReplicaOn (chart : Profile d) (length : NatIndex (List.replicate v .nat) d)
    (value : LocalTerm (List.replicate v .nat) d ctx (.base .nat)) : LocalChartReplica chart length value :=
  let observed := observeIndex chart length
  let exposed := exposeIndex chart observed.result.code observed.result.typed
  normalizeLocalReplicaWith (observed.converted.trans exposed.converts) value

private def natPred (index : NatIndex Γ d) : NatIndex Γ d :=
  .natOp (.pred (.var (0 : Fin 1))) (.pred (.var 0)) (fun _ => index)

private theorem natPred_succ (chart : Profile d) (index : NatIndex Γ d) :
    SimpleEq chart (natPred (natSucc index)) index := by
  let outer : OpenNativeCode 1 d := ⟨.pred (.var 0), .pred (.var 0)⟩
  let inner : OpenNativeCode 1 d := ⟨.succ (.var 0), .succ (.var 0)⟩
  have fused := SimpleEq.fusion (chart := chart) outer (fun _ => inner) (fun _ => index)
  exact fused.trans ((SimpleEq.payload (.predSucc (.var 0)) (fun _ => index)).trans (.input 0 _))

/-- Source successor cancellation holds on the chart by applying native
    predecessor and using its constructor equation. -/
theorem simpleEq_natSucc_cancel {chart : Profile d} {left right : NatIndex Γ d}
    (same : SimpleEq chart (natSucc left) (natSucc right)) : SimpleEq chart left right := by
  have applied : SimpleEq chart (natPred (natSucc left)) (natPred (natSucc right)) :=
    .natArgs _ _ (fun _ => same)
  exact (natPred_succ chart left).symm.trans (applied.trans (natPred_succ chart right))

structure LocalSuccessorIndex (chart : Profile d) (length : NatIndex Γ d) where
  previous : NatIndex Γ d
  converts : SimpleEq chart length (natSucc previous)

/-- Expose a successor representative together with its actual predecessor. -/
def observeLocalSuccessor (chart : Profile d) (length : NatIndex (List.replicate v .nat) d) :
    Option (LocalSuccessorIndex chart length) := by
  let observed := observeIndex chart length
  match head : observed.result.code with
  | .succ child =>
    let typed : Typed (.succ child) := head ▸ observed.result.typed
    let childPresentation := exposeIndex chart child typed.unSucc
    let exposed := exposeIndex chart (.succ child) typed
    have same : observed.result = ⟨.succ child, typed⟩ := OpenNativeCode.ext_code head
    have conversion : SimpleEq chart length
        ((⟨.succ child, typed⟩ : OpenNativeCode v d).term) := by
      rw [← same]
      exact observed.converted
    exact some ⟨childPresentation.index, conversion.trans exposed.converts⟩
  | _ => exact none

theorem observeLocalSuccessor_isSome_iff (chart : Profile d) (length : NatIndex (List.replicate v .nat) d)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) :
    (observeLocalSuccessor chart length).isSome = true ↔ ∃ previous, SimpleEq chart length (natSucc previous) := by
  rw [← (observeIndex chart length).succ_iff valid]
  unfold observeLocalSuccessor
  dsimp only
  split <;> simp_all

/-- The two projections keep their reduction paths at the presented
    successor family. The tail also carries the requested predecessor. -/
structure LocalChartProjections (chart : Profile d) (requested : NatIndex Γ d)
    {exposed : NatIndex Γ d} (vector : LocalTerm Γ d ctx (.vec (natSucc exposed))) where
  predecessor : SimpleEq chart exposed requested
  head : LocalContextNormalization (LocalTerm.head vector)
  tail : LocalContextNormalization (LocalTerm.tail vector)

def LocalChartProjections.checkedTail {chart : Profile d} {requested exposed : NatIndex Γ d}
    {vector : LocalTerm Γ d ctx (.vec (natSucc exposed))}
    (projections : LocalChartProjections chart requested vector) : ConvertedLocalTerm chart ctx (.vec requested) :=
  ⟨.vec exposed, projections.tail.result, .vec projections.predecessor⟩

def normalizeLocalProjectionsWith {chart : Profile d} {requested exposed : NatIndex Γ d}
    (vector : LocalTerm Γ d ctx (.vec (natSucc exposed)))
    (witness : SimpleEq chart (natSucc exposed) (natSucc requested)) :
    LocalChartProjections chart requested vector :=
  ⟨simpleEq_natSucc_cancel witness, normalizeLocalContext (.head vector), normalizeLocalContext (.tail vector)⟩

/-- Project a replica at its exposed successor. Convert the resulting
    tail to the predecessor requested for the original length. -/
def LocalSuccessorIndex.projectReplica {chart : Profile d} {length requested : NatIndex Γ d}
    (exposure : LocalSuccessorIndex chart length) (value : LocalTerm Γ d ctx (.base .nat))
    (expected : SimpleEq chart length (natSucc requested)) :
    LocalChartProjections chart requested (LocalTerm.replicate (natSucc exposure.previous) value) :=
  normalizeLocalProjectionsWith (.replicate _ value) (exposure.converts.symm.trans expected)

theorem LocalSuccessorIndex.projectReplica_head {chart : Profile d} {length requested : NatIndex Γ d}
    (exposure : LocalSuccessorIndex chart length) (value : LocalTerm Γ d ctx (.base .nat))
    (expected : SimpleEq chart length (natSucc requested)) :
    (exposure.projectReplica value expected).head.result = (normalizeLocalContext value).result :=
  localContextSteps_normalForms_eq
    (.more (.head (.replicateSucc exposure.previous value)) (.single (.headCons value _)))

theorem LocalSuccessorIndex.projectReplica_tail {chart : Profile d} {length requested : NatIndex Γ d}
    (exposure : LocalSuccessorIndex chart length) (value : LocalTerm Γ d ctx (.base .nat))
    (expected : SimpleEq chart length (natSucc requested)) :
    (exposure.projectReplica value expected).tail.result =
      (normalizeLocalContext (LocalTerm.replicate exposure.previous value)).result :=
  localContextSteps_normalForms_eq
    (.more (.tail (.replicateSucc exposure.previous value)) (.single (.tailCons value _)))

theorem LocalSuccessorIndex.projectReplica_checkedTail {chart : Profile d} {length requested : NatIndex Γ d}
    (exposure : LocalSuccessorIndex chart length) (value : LocalTerm Γ d ctx (.base .nat))
    (expected : SimpleEq chart length (natSucc requested)) :
    (exposure.projectReplica value expected).checkedTail =
      (normalizeLocalReplicaWith (simpleEq_natSucc_cancel (expected.symm.trans exposure.converts)) value).checked := by
  change (⟨.vec exposure.previous, (exposure.projectReplica value expected).tail.result, _⟩ :
    ConvertedLocalTerm chart ctx (.vec requested)) =
      ⟨.vec exposure.previous, (normalizeLocalContext (LocalTerm.replicate exposure.previous value)).result, _⟩
  rw [exposure.projectReplica_tail value expected]

namespace Examples

private def index : NatIndex [.nat] 1 := .var .here

private def actualHypotheses : LocalContext [.nat] 1 :=
  [.vec (natSucc index), .piNat (.vec (natSucc (.var .here)))]

private def vectorElement : LocalTerm [.nat] 1 actualHypotheses (.base .nat) :=
  .head (.var .here)

private def functionElement : LocalTerm [.nat] 1 actualHypotheses (.base .nat) :=
  .head ((LocalTerm.var (.there .here)).app index)

private def boxCode : Expr 1 1 :=
  .box (.succ (.var 0)) (.cons [(0, true)] (.succ (.var 0)) .empty)

private theorem boxTyped : Typed boxCode :=
  Typed.singletonBox [(0, true)] (.succ (.var 0)) (.succ (.var 0))
    (.succ (.var 0)) (.succ (.var 0)) (.refl (.succ (.var 0)))

private def boxedLength : NatIndex [.nat] 1 :=
  .natOp boxCode boxTyped (fun _ => index)

private theorem boxedLength_eq : SimpleEq [(0, true)] boxedLength (natSucc index) := by
  have exposed := BoundSides.Eqn.full (profile := [(0, true)]) boxTyped
    (branch := ([(0, true)], .succ (.var 0))) (by simp [BoundSides.System.entries])
    (fun _ present => present)
  change BoundSides.Eqn [(0, true)] boxCode (.succ (.var 0)) at exposed
  exact .payload exposed (fun _ => index)

private def hasOneVisibleElement : LocalTerm Γ d ctx family → Bool
  | .cons (.head (.var _)) (.replicate _ _) => true
  | _ => false

#guard hasOneVisibleElement (normalizeLocalReplicaOn (v := 1) [(0, true)] boxedLength vectorElement).computed.result

private def isHeadOfHypothesisApplication : LocalTerm Γ d ctx family → Bool
  | .head (.appOf (.var _) _ _) => true
  | _ => false

private def projectsExposedLength : Bool :=
  match observeLocalSuccessor (v := 1) [(0, true)] boxedLength with
  | some exposure =>
    let projections := exposure.projectReplica functionElement boxedLength_eq
    isHeadOfHypothesisApplication projections.head.result
  | none => false

#guard projectsExposedLength

end Examples

end NatCubical.DependentVectors
