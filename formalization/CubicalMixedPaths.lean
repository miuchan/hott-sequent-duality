import CubicalLocalSystems
import CubicalScheduledSubstitution

namespace NatCubical.DependentVectors

open BoundSides (CubeSub Dimension Eqn Expr Profile Typed)
open SimpleFunctions (ChartImage Environment OpenNativeCode SimpleEq SymbolicValuation)

private theorem simpleReindexPair_eqn (term : SimpleFunctions.Term Γ d type)
    (first : CubeSub d e) (next : CubeSub e f) (otherFirst : CubeSub d e') (otherNext : CubeSub e' f)
    (chart : Profile f)
    (codes : ∀ {n}, ∀ code : Expr n d, Typed code →
      Eqn chart (BoundSides.substituteCube next (BoundSides.substituteCube first code))
        (BoundSides.substituteCube otherNext (BoundSides.substituteCube otherFirst code))) :
    SimpleEq chart ((term.reindex first).reindex next) ((term.reindex otherFirst).reindex otherNext) := by
  induction term with
  | var name => exact .refl _
  | lam body ih => exact .lam (ih first otherFirst codes)
  | app function argument ihFunction ihArgument =>
    exact .app (ihFunction first otherFirst codes) (ihArgument first otherFirst codes)
  | natOp code typed arguments ih =>
    exact (SimpleEq.payload (codes code typed) _).trans
      (.natArgs _ _ (fun i => ih i first otherFirst codes))

private theorem familyReindexPair_eqn (family : Family Γ d)
    (first : CubeSub d e) (next : CubeSub e f) (otherFirst : CubeSub d e') (otherNext : CubeSub e' f)
    (chart : Profile f)
    (codes : ∀ {n}, ∀ code : Expr n d, Typed code →
      Eqn chart (BoundSides.substituteCube next (BoundSides.substituteCube first code))
        (BoundSides.substituteCube otherNext (BoundSides.substituteCube otherFirst code))) :
    FamilyEq chart ((family.reindex first).reindex next) ((family.reindex otherFirst).reindex otherNext) := by
  induction family with
  | base type => exact .base type
  | vec index => exact .vec (simpleReindexPair_eqn index first next otherFirst otherNext chart codes)
  | piNat body ih => exact .piNat (ih first otherFirst codes)

/-- Signed application and exterior substitution need not use identical native
    payloads. The two result families are related on every target chart. -/
theorem Family.signed_application_natural (family : Family Γ (d+1))
    (argument : Dimension d) (exterior : CubeSub d e) (chart : Profile e) :
    FamilyEq chart ((family.reindex (pathArgument argument)).reindex exterior)
      ((family.reindex exterior.lift).reindex (pathArgument (argument.subst exterior))) :=
  familyReindexPair_eqn family (pathArgument argument) exterior exterior.lift
    (pathArgument (argument.subst exterior)) chart
    (fun code typed => nativePathApplication_natural code typed argument exterior chart)

/-- A substitution of a path line preserves the bound dimension and acts
    on exterior dimensions, ordinary terms, and the actual local telescope. -/
structure PathMixedSubstitution (source : LocalContext Γ (d+1)) (target : LocalContext Δ (e+1)) where
  exterior : CubeSub d e
  terms : Environment Γ Δ (e+1)
  locals : LocalAssignment ((source.reindex exterior.lift).subst terms) target

def PathMixedSubstitution.onLine {source : LocalContext Γ (d+1)} {target : LocalContext Δ (e+1)}
    (sub : PathMixedSubstitution source target) : MixedLocalSubstitution source target :=
  ⟨sub.exterior.lift, sub.terms, sub.locals⟩

theorem PathMixedSubstitution.context_endpoint {source : LocalContext Γ (d+1)}
    {target : LocalContext Δ (e+1)} (sub : PathMixedSubstitution source target) (side : Bool) :
    ((source.reindex sub.exterior.lift).subst sub.terms).reindex (CubeSub.close side) =
      ((source.reindex (CubeSub.close side)).reindex sub.exterior).subst (reindexEnv (CubeSub.close side) sub.terms) := by
  rw [LocalContext.reindex_subst, LocalContext.reindex_endpoint_natural]

theorem PathMixedSubstitution.family_endpoint {source : LocalContext Γ (d+1)}
    {target : LocalContext Δ (e+1)} (sub : PathMixedSubstitution source target) (family : Family Γ (d+1))
    (side : Bool) :
    ((family.reindex sub.exterior.lift).subst sub.terms).reindex (CubeSub.close side) =
      ((family.reindex (CubeSub.close side)).reindex sub.exterior).subst (reindexEnv (CubeSub.close side) sub.terms) := by
  rw [Family.reindex_subst, Family.reindex_endpoint_natural]

def PathMixedSubstitution.atEndpoint {source : LocalContext Γ (d+1)} {target : LocalContext Δ (e+1)}
    (sub : PathMixedSubstitution source target) (side : Bool) :
    MixedLocalSubstitution (source.reindex (CubeSub.close side)) (target.reindex (CubeSub.close side)) where
  cube := sub.exterior
  terms := reindexEnv (CubeSub.close side) sub.terms
  locals := LocalAssignment.castSource (LocalAssignment.reindex sub.locals (CubeSub.close side))
    (sub.context_endpoint side)

private theorem ordinarySubst_heq {source next : LocalContext Γ d} {a b : Family Γ d}
    {left : LocalTerm Γ d source a} {right : LocalTerm Γ d next b}
    (contextEq : source = next) (familyEq : a = b) (same : HEq left right) (env : Environment Γ Δ d) :
    HEq (left.substOrdinary env) (right.substOrdinary env) := by
  cases contextEq
  cases familyEq
  cases same
  exact HEq.rfl

private theorem localSubst_heq {source next target : LocalContext Γ d} {a b : Family Γ d}
    {left : LocalTerm Γ d source a} {right : LocalTerm Γ d next b}
    (contextEq : source = next) (familyEq : a = b) (same : HEq left right)
    (replace : LocalAssignment source target) :
    HEq (left.substLocals replace) (right.substLocals (replace.castSource contextEq)) := by
  cases contextEq
  cases familyEq
  cases same
  rfl

theorem PathMixedSubstitution.term_endpoint {source : LocalContext Γ (d+1)}
    {target : LocalContext Δ (e+1)} (sub : PathMixedSubstitution source target)
    (term : LocalTerm Γ (d+1) source family) (side : Bool) :
    HEq ((sub.onLine.applyLocal term).reindex (CubeSub.close side))
      ((sub.atEndpoint side).applyLocal (term.reindex (CubeSub.close side))) := by
  unfold PathMixedSubstitution.onLine PathMixedSubstitution.atEndpoint MixedLocalSubstitution.applyLocal
  rw [LocalTerm.reindex_substLocals]
  apply localSubst_heq (sub.context_endpoint side) (sub.family_endpoint family side)
  exact ((term.reindex sub.exterior.lift).reindex_substOrdinary sub.terms (CubeSub.close side)).trans
    (ordinarySubst_heq (source.reindex_endpoint_natural side sub.exterior)
      (family.reindex_endpoint_natural side sub.exterior) (term.reindex_endpoint_natural side sub.exterior)
      (reindexEnv (CubeSub.close side) sub.terms))

def PathBoundary.substMixed {source : LocalContext Γ (d+1)} {target : LocalContext Δ (e+1)}
    (boundary : PathBoundary source family) (sub : PathMixedSubstitution source target) :
    PathBoundary target ((family.reindex sub.exterior.lift).subst sub.terms) where
  endpoint side :=
    ((sub.atEndpoint side).applyLocal (boundary.endpoint side)).castFamily (sub.family_endpoint family side).symm

theorem MixedLocalSubstitution.preserves_conversion {source : LocalContext Γ d} {target : LocalContext Δ e}
    (sub : MixedLocalSubstitution source target) {left right : LocalTerm Γ d source family}
    (same : LocalDirectedConversion left right) :
    LocalDirectedConversion (sub.applyLocal left) (sub.applyLocal right) :=
  (((same.reindex sub.cube).substOrdinary sub.terms).substLocals sub.locals)

def MixedLocalSubstitution.applySystem {source : LocalContext Γ d} {target : LocalContext Δ e}
    (sub : MixedLocalSubstitution source target) (system : LocalPartialSystem source family) :
    LocalPartialSystem target ((family.reindex sub.cube).subst sub.terms) :=
  ((system.reindex sub.cube).substOrdinary sub.terms).substLocals sub.locals

/-- A forced old choice remains valid after all three parts of a mixed
    substitution, even when the executable target search returns another row. -/
theorem MixedLocalSubstitution.runSystem_eq {source : LocalContext Γ d} {target : LocalContext Δ e}
    (sub : MixedLocalSubstitution source target) {system : LocalPartialSystem source family}
    {oldChart : Profile d} {row : LocalSystemRow source family} (found : system.choose oldChart = some row)
    {newChart : Profile e} (forced : ChartImage sub.cube oldChart newChart)
    (valid : CCHMGeometry.Consistent (BoundSides.signed newChart))
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v e Δ)
    (locals : LocalValuation numbers ordinary target) :
    (sub.applySystem system).runSelected newChart numbers ordinary locals =
      some ((sub.applyLocal row.term).eval numbers ordinary locals) := by
  have enabled := LocalPartialSystem.choose_reindex_isSome found sub.cube forced
  cases foundNew : (system.reindex sub.cube).choose newChart with
  | none => simp [foundNew] at enabled
  | some image =>
    have chosen : (sub.applySystem system).choose newChart =
        some ⟨image.face, (image.term.substOrdinary sub.terms).substLocals sub.locals⟩ := by
      simp only [applySystem, LocalPartialSystem.choose_substLocals, LocalPartialSystem.choose_substOrdinary,
        foundNew, Option.map_some]
    have same := LocalPartialSystem.choose_reindex_agree found sub.cube forced valid foundNew
    have evaluated := ((same.substOrdinary sub.terms).substLocals sub.locals).eval_eq numbers ordinary locals
    exact (LocalPartialSystem.runSelected_eq chosen numbers ordinary locals).trans (congrArg some evaluated.symm)

private theorem conversion_castFamily {ctx : LocalContext Γ d} {a b : Family Γ d}
    {left right : LocalTerm Γ d ctx a} (same : LocalDirectedConversion left right) (typeEq : a = b) :
    LocalDirectedConversion (left.castFamily typeEq) (right.castFamily typeEq) := by
  cases typeEq
  exact same

def DependentPath.substMixed {source : LocalContext Γ (d+1)} {target : LocalContext Δ (e+1)}
    {boundary : PathBoundary source family} (path : DependentPath boundary)
    (sub : PathMixedSubstitution source target) : DependentPath (boundary.substMixed sub) where
  line := sub.onLine.applyLocal path.line
  endpointEq side := by
    have moved := (sub.atEndpoint side).preserves_conversion (path.endpointEq side)
    have aligned : ((sub.atEndpoint side).applyLocal (path.line.reindex (CubeSub.close side))).castFamily
        (sub.family_endpoint family side).symm = (sub.onLine.applyLocal path.line).reindex (CubeSub.close side) :=
      eq_of_heq ((LocalTerm.castFamily_heq _ _).trans (sub.term_endpoint path.line side).symm)
    exact aligned ▸ conversion_castFamily moved (sub.family_endpoint family side).symm

theorem compileMixedPathEndpoint_terminal {source : LocalContext Γ (d+1)} {target : LocalContext Δ (e+1)}
    {boundary : PathBoundary source family} (path : DependentPath boundary) (sub : PathMixedSubstitution source target)
    (side : Bool) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v e Δ)
    (locals : LocalValuation numbers ordinary (target.reindex (CubeSub.close side)))
    {state : ReadyCuts.State (compileMixedLocal (path.apply (endpointArgument side)) (sub.atEndpoint side)
      numbers ordinary locals).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (compileMixedLocal (path.apply (endpointArgument side))
      (sub.atEndpoint side) numbers ordinary locals).program) state) (terminal : ReadyCuts.Terminal state) :
    let compiled := compileMixedLocal (path.apply (endpointArgument side)) (sub.atEndpoint side) numbers ordinary locals
    (state.values compiled.root).map (cast compiled.resultType) =
      some (((sub.atEndpoint side).applyLocal (boundary.endpoint side)).eval numbers ordinary locals) :=
  (compileMixedLocal_terminal (path.apply (endpointArgument side)) (sub.atEndpoint side)
    numbers ordinary locals reached terminal).trans
      (congrArg some (((sub.atEndpoint side).preserves_conversion (path.apply_endpoint side)).eval_eq
        numbers ordinary locals))

namespace Examples

private def guardedLength : BoundSides.Expr 1 2 :=
  .box (.var 0) (.cons [(0, true), (1, false)] (.var 0) .empty)

private theorem guardedLength_typed : BoundSides.Typed guardedLength :=
  BoundSides.Typed.singletonBox [(0, true), (1, false)] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private def lengthAt : NatIndex [.nat] 2 := .natOp guardedLength guardedLength_typed (fun _ => .var .here)
private def source : LocalContext [.nat] 2 := [.base .nat]

private def line : LocalTerm [.nat] 2 source (.vec lengthAt) :=
  .replicate lengthAt (.head (.cons (.var .here) (.inherited (.nilOf natZero rfl))))

private def boundary : PathBoundary source (.vec lengthAt) :=
  ⟨fun side => (normalizeLocalContext (line.reindex (CubeSub.close side))).result⟩

private def path : DependentPath boundary :=
  ⟨line, fun side => reductionPath_equation (normalizeLocalContext (line.reindex (CubeSub.close side))).reached⟩

private def mixed : PathMixedSubstitution source ([] : LocalContext [] 1) where
  exterior := CubeSub.close false
  terms := Environment.single (natSucc natZero)
  locals := fun {_} name => match name with
    | .here => .inherited (.base (natSucc natZero))

private def emptyOrdinary : SymbolicValuation 0 0 [] := fun {_} name => nomatch name
private def emptyLocals : LocalValuation Fin.elim0 emptyOrdinary ([] : LocalContext [] 0) :=
  fun {_} name => nomatch name

private def upperGraph :=
  compileMixedLocal (path.apply (endpointArgument true)) (mixed.atEndpoint true)
    Fin.elim0 emptyOrdinary emptyLocals

private def upperValue : Option (Fin 1 → OpenNativeCode 0 0) :=
  ((ReadyCuts.run (ReadyCuts.initial upperGraph.program)).target.values upperGraph.root).map
    (cast upperGraph.resultType)

private def readsOne (result : Option (Fin 1 → OpenNativeCode 0 0)) : Bool :=
  match result with
  | some value => match (value 0).code with
    | .succ .zero => true
    | _ => false
  | none => false

private def rows : List (LocalSystemRow (source.reindex (CubeSub.close true))
    ((Family.vec lengthAt).reindex (CubeSub.close true))) :=
  [⟨[(0, false)], path.apply (endpointArgument true)⟩,
   ⟨[(0, true)], .replicate (lengthAt.reindex (CubeSub.close true)) (.inherited (.base natZero))⟩]

private def selectedValue : Option (Fin 1 → OpenNativeCode 0 0) :=
  (checkLocalPartialSystem rows).bind fun system =>
    ((mixed.atEndpoint true).applySystem system).runSelected [] Fin.elim0 emptyOrdinary emptyLocals

#guard (checkPathAbstraction (boundary.substMixed mixed) (path.substMixed mixed).line).isSome
#guard readsOne upperValue
#guard readsOne selectedValue

end Examples

end NatCubical.DependentVectors
