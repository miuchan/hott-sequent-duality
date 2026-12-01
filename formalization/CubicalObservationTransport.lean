import CubicalObservationNormalization
import CubicalLocalReindex

namespace NatCubical.DependentVectors

open BoundSides (CubeSub)
open SimpleFunctions (Environment SymbolicValuation Ty)

def ObservationState.substOrdinary (state : ObservationState Γ d ctx motive) (env : Environment Γ Δ d) :
    ObservationState Δ d (ctx.subst env) (motive.subst env.lift) :=
  match state with
  | .suspended index body =>
    .suspended (index.substOrdinary env) ((body.substOrdinary env.lift).castContext (ctx.weakenNat_subst env))
  | .resolved index value =>
    .resolved (index.subst env) ((value.substOrdinary env).castFamily (motive.instantiate_subst index env))

theorem ObservationStep.substOrdinary {first next : ObservationState Γ d ctx motive}
    (step : ObservationStep first next) (env : Environment Γ Δ d) :
    ObservationStep (first.substOrdinary env) (next.substOrdinary env) := by
  cases step with
  | index move body => exact .index (move.substOrdinary env) _
  | body index move => exact .body _ ((move.substOrdinary env.lift).castContext (ctx.weakenNat_subst env))
  | resolve index body =>
    simp only [ObservationState.substOrdinary, LocalTerm.substOrdinary, Term.subst]
    rw [body.headCut_substOrdinary_cast index env]
    exact .resolve _ _
  | resolved index move => exact .resolved _ ((move.substOrdinary env).castFamily (motive.instantiate_subst index env))

theorem observationSteps_substOrdinary {first next : ObservationState Γ d ctx motive}
    (path : ObservationSteps first next) (env : Environment Γ Δ d) :
    ObservationSteps (first.substOrdinary env) (next.substOrdinary env) :=
  path.lift (fun state => state.substOrdinary env) (fun step => .single (step.substOrdinary env))

theorem normalizeObservation_substOrdinary (state : ObservationState Γ d ctx motive) (env : Environment Γ Δ d) :
    (normalizeObservation (state.substOrdinary env)).result =
      (normalizeObservation ((normalizeObservation state).result.substOrdinary env)).result :=
  observationSteps_normalForms_eq (observationSteps_substOrdinary (normalizeObservation state).reached env)

theorem ObservationState.eval_substOrdinary (state : ObservationState Γ d ctx motive)
    (env : Environment Γ Δ d) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Δ)
    (locals : LocalValuation numbers ordinary (ctx.subst env)) :
    HEq ((state.substOrdinary env).eval numbers ordinary locals)
      (state.eval numbers (valueEnv env ordinary) (LocalValuation.pullOrdinary ctx env numbers ordinary locals)) := by
  cases state with
  | suspended index body =>
    exact (⟨body⟩ : ObservedTerm (ObservedFamily.mk index motive)).eval_substOrdinary env numbers ordinary locals
  | resolved index value =>
    exact (LocalTerm.eval_castFamily (value.substOrdinary env) (motive.instantiate_subst index env) numbers ordinary locals).trans
      (value.eval_substOrdinary env numbers ordinary locals)

def ObservationState.reindex (state : ObservationState Γ d ctx motive) (sub : CubeSub d e) :
    ObservationState Γ e (ctx.reindex sub) (motive.reindex sub) :=
  match state with
  | .suspended index body =>
    .suspended (index.reindex sub) ((body.reindex sub).castContext (ctx.weakenNat_reindex sub))
  | .resolved index value =>
    .resolved (index.reindex sub) ((value.reindex sub).castFamily (motive.instantiate_reindex index sub))

theorem ObservationStep.reindex {first next : ObservationState Γ d ctx motive}
    (step : ObservationStep first next) (sub : CubeSub d e) :
    ObservationStep (first.reindex sub) (next.reindex sub) := by
  cases step with
  | index move body => exact .index (move.reindex sub) _
  | body index move => exact .body _ ((move.reindex sub).castContext (ctx.weakenNat_reindex sub))
  | resolve index body =>
    simp only [ObservationState.reindex, LocalTerm.reindex, Term.reindex]
    rw [body.headCut_reindex_cast index sub]
    exact .resolve _ _
  | resolved index move => exact .resolved _ ((move.reindex sub).castFamily (motive.instantiate_reindex index sub))

theorem observationSteps_reindex {first next : ObservationState Γ d ctx motive}
    (path : ObservationSteps first next) (sub : CubeSub d e) :
    ObservationSteps (first.reindex sub) (next.reindex sub) :=
  path.lift (fun state => state.reindex sub) (fun step => .single (step.reindex sub))

theorem normalizeObservation_reindex (state : ObservationState Γ d ctx motive) (sub : CubeSub d e) :
    (normalizeObservation (state.reindex sub)).result =
      (normalizeObservation ((normalizeObservation state).result.reindex sub)).result :=
  observationSteps_normalForms_eq (observationSteps_reindex (normalizeObservation state).reached sub)

def ObservationState.substLocals {source target : LocalContext Γ d}
    (state : ObservationState Γ d source motive) (replace : LocalAssignment source target) :
    ObservationState Γ d target motive :=
  match state with
  | .suspended index body => .suspended (index.substLocals replace) (body.substLocals (replace.lift rfl))
  | .resolved n value => .resolved n (value.substLocals replace)

theorem ObservationState.eval_substLocals {source target : LocalContext Γ d}
    (state : ObservationState Γ d source motive) (replace : LocalAssignment source target) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary target) :
    HEq ((state.substLocals replace).eval numbers ordinary locals)
      (state.eval numbers ordinary (LocalValuation.forAssignment replace locals)) := by
  cases state with
  | suspended index body =>
    exact (⟨body⟩ : ObservedTerm (ObservedFamily.mk index motive)).eval_substLocals replace numbers ordinary locals
  | resolved index value => exact heq_of_eq (value.eval_substLocals replace numbers ordinary locals)

private theorem suspended_heq {first next : LocalContext Γ d} {a b : Family (.nat :: Γ) d}
    {i : LocalTerm Γ d first (.base .nat)} {j : LocalTerm Γ d next (.base .nat)}
    {left : LocalTerm (.nat :: Γ) d first.weakenNat a} {right : LocalTerm (.nat :: Γ) d next.weakenNat b}
    (contexts : first = next) (families : a = b) (indices : HEq i j) (bodies : HEq left right) :
    HEq (ObservationState.suspended i left) (ObservationState.suspended j right) := by
  cases contexts
  cases families
  cases indices
  cases bodies
  rfl

private theorem resolved_heq {first next : LocalContext Γ d} {a b : Family (.nat :: Γ) d}
    {i j : NatIndex Γ d} {left : LocalTerm Γ d first (a.instantiate i)} {right : LocalTerm Γ d next (b.instantiate j)}
    (contexts : first = next) (families : a = b) (indices : i = j) (values : HEq left right) :
    HEq (ObservationState.resolved i left) (ObservationState.resolved j right) := by
  cases contexts
  cases families
  cases indices
  cases values
  rfl

theorem ObservationState.reindex_substOrdinary (state : ObservationState Γ d ctx motive)
    (env : Environment Γ Δ d) (sub : CubeSub d e) :
    HEq ((state.substOrdinary env).reindex sub) ((state.reindex sub).substOrdinary (reindexEnv sub env)) := by
  have contexts := ctx.reindex_subst env sub
  have families : (motive.subst env.lift).reindex sub = (motive.reindex sub).subst (Environment.lift (reindexEnv sub env)) := by
    rw [Family.reindex_subst, reindexEnv_lift]
  cases state with
  | suspended index body =>
    simp only [ObservationState.substOrdinary, ObservationState.reindex]
    apply suspended_heq contexts families (index.reindex_substOrdinary env sub)
    erw [LocalTerm.reindex_castContext, LocalTerm.substOrdinary_castContext]
    have compared := body.reindex_substOrdinary env.lift sub
    rw [reindexEnv_lift sub env] at compared
    exact ((LocalTerm.castContext_heq _ _).trans (LocalTerm.castContext_heq _ _)).trans
      (compared.trans (((LocalTerm.castContext_heq _ _).trans (LocalTerm.castContext_heq _ _)).symm))
  | resolved index value =>
    simp only [ObservationState.substOrdinary, ObservationState.reindex]
    apply resolved_heq contexts families (index.reindex_subst env sub)
    erw [LocalTerm.reindex_castFamily, LocalTerm.substOrdinary_castFamily]
    exact ((LocalTerm.castFamily_heq _ _).trans (LocalTerm.castFamily_heq _ _)).trans
      ((value.reindex_substOrdinary env sub).trans
        (((LocalTerm.castFamily_heq _ _).trans (LocalTerm.castFamily_heq _ _)).symm))

section LocalCutExample

private def unitIndex : NatIndex [] 0 := natSucc natZero
private def vectorType : Family [] 0 := .vec unitIndex
private def motive : Family [.nat] 0 := .vec (.var .here)

private def observedProgram : ObservationState [] 0 [vectorType] motive :=
  .suspended (.head (.var .here)) (.replicate (.var .here) (.inherited (.base (.var .here))))

private def vectorValue : LocalTerm [] 0 [] vectorType :=
  .cons (.inherited (.base unitIndex)) (.inherited Term.nil)

private def computesAfterLocalCut : Bool :=
  let substituted := observedProgram.substLocals (LocalAssignment.single vectorValue)
  match (normalizeObservation substituted).result with
  | .resolved _ (.cons _ (.inherited (.nilOf _ _))) => true
  | _ => false

#guard computesAfterLocalCut

end LocalCutExample

end NatCubical.DependentVectors
