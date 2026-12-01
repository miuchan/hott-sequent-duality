import CubicalPathEndpointReflection

namespace NatCubical.DependentVectors

open BoundSides (CubeSub Dimension Eqn Profile)
open SimpleFunctions (Environment OpenNativeCode RelatedValuationsWith SymbolicRelatedWith SymbolicValuation SymbolicValue Ty Var singleChart)

/-- Semantic observations keep actual vector lengths and apply
    dependent products to actual Nat arguments. The presentation of
    the family is absent from this value representation. -/
inductive FamilyObservation (v d : Nat) where
  | base (type : Ty) (value : SymbolicValue v d type)
  | vec (length : Nat) (entries : Fin length → OpenNativeCode v d)
  | piNat (apply : OpenNativeCode v d → FamilyObservation v d)

inductive FamilyObservation.Rel (chart : Profile d) :
    FamilyObservation v d → FamilyObservation v d → Prop
  | base {type : Ty} {first next : SymbolicValue v d type}
      (related : SymbolicRelatedWith (singleChart d) chart type first next) :
      Rel chart (.base type first) (.base type next)
  | vec {n m : Nat} {first : Fin n → OpenNativeCode v d} {next : Fin m → OpenNativeCode v d}
      (length : n = m) (entries : ∀ slot, Eqn chart (first slot).code (next (Fin.cast length slot)).code) :
      Rel chart (.vec n first) (.vec m next)
  | piNat {first next : OpenNativeCode v d → FamilyObservation v d}
      (apply : ∀ a b : OpenNativeCode v d, Eqn chart a.code b.code → Rel chart (first a) (next b)) :
      Rel chart (.piNat first) (.piNat next)

def Family.observe (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) :
    (family : Family Γ d) → family.eval numbers values → FamilyObservation v d
  | .base type, value => .base type value
  | .vec length, entries => .vec (indexValue numbers values length) entries
  | .piNat body, function =>
    .piNat (fun argument => body.observe numbers (values.extend (A := .nat) argument) (function argument))

private theorem observedVec_cast {n m : Nat} (same : n = m) (values : Fin n → OpenNativeCode v d)
    (types : (Fin n → OpenNativeCode v d) = (Fin m → OpenNativeCode v d)) :
    FamilyObservation.vec n values = .vec m (cast types values) := by
  cases same
  rfl

private theorem castPi_apply {A : Type} {left right : A → Type} (fibres : left = right)
    (types : ((x : A) → left x) = ((x : A) → right x))
    (function : (x : A) → left x) (argument : A) :
    (cast types function) argument = cast (congrFun fibres argument) (function argument) := by
  cases fibres
  rfl

private theorem cast_compose_eq {A B C : Type} (first : A = B) (next : B = C) (direct : A = C) (value : A) :
    cast direct value = cast next (cast first value) := by
  subst B C
  rfl

private theorem observedValuation_cast (family : Family Γ d) (numbers : Fin v → Nat)
    {first next : SymbolicValuation v d Γ} (same : @first = @next)
    (types : family.eval numbers first = family.eval numbers next)
    (value : family.eval numbers first) :
    family.observe numbers first value = family.observe numbers next (cast types value) := by
  cases same
  rfl

/-- Ordinary substitution acts exactly on observed values, including
    vector lengths and every application of a dependent product. -/
theorem Family.observe_subst (family : Family Γ d) (env : Environment Γ Δ d)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Δ)
    (value : (family.subst env).eval numbers ordinary) :
    (family.subst env).observe numbers ordinary value =
      family.observe numbers (valueEnv env ordinary) (cast (family.eval_subst env numbers ordinary) value) := by
  induction family generalizing Δ with
  | base type => rfl
  | vec length =>
    exact observedVec_cast (indexValue_subst length env numbers ordinary) value (Family.eval_subst (.vec length) env numbers ordinary)
  | piNat body ih =>
    rename_i Γ d
    change FamilyObservation.piNat _ = FamilyObservation.piNat _
    apply congrArg FamilyObservation.piNat
    funext argument
    let ext : SymbolicValuation v d (.nat :: Δ) := ordinary.extend (A := .nat) argument
    let old : SymbolicValuation v d (.nat :: Γ) := valueEnv env.lift ext
    let new : SymbolicValuation v d (.nat :: Γ) := SymbolicValuation.extend (A := .nat) (valueEnv env ordinary) argument
    have envEq : @old = @new := SimpleFunctions.SymbolicValuation.subst_extend (A := .nat) ordinary env argument
    let conversion : (body.subst env.lift).eval numbers ext = body.eval numbers old := body.eval_subst env.lift numbers ext
    have baseEq := congrArg (fun (values : SymbolicValuation v d (.nat :: Γ)) => body.eval numbers values) envEq
    have families : (fun a : OpenNativeCode v d => (body.subst env.lift).eval numbers (ordinary.extend (A := .nat) a)) =
        (fun a : OpenNativeCode v d => body.eval numbers (SymbolicValuation.extend (A := .nat) (valueEnv env ordinary) a)) := by
      funext a
      exact (body.eval_subst env.lift numbers (ordinary.extend (A := .nat) a)).trans
        (congrArg (fun (values : SymbolicValuation v d (.nat :: Γ)) => body.eval numbers values)
          (SimpleFunctions.SymbolicValuation.subst_extend (A := .nat) ordinary env a))
    have applied := castPi_apply families ((Family.piNat body).eval_subst env numbers ordinary) value argument
    have sameCast := cast_compose_eq conversion baseEq (congrFun families argument) (value argument)
    change (body.subst env.lift).observe numbers ext (value argument) =
      body.observe numbers new ((cast ((Family.piNat body).eval_subst env numbers ordinary) value) argument)
    exact (ih env.lift ext (value argument)).trans
      ((observedValuation_cast body numbers envEq baseEq (cast conversion (value argument))).trans
        (congrArg (body.observe numbers new) (applied.trans sameCast).symm))

theorem Family.observe_instantiate (body : Family (.nat :: Γ) d) (index : NatIndex Γ d)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (value : body.eval numbers (ordinary.extend (A := .nat) (index.evalSymbolic ordinary))) :
    (body.instantiate index).observe numbers ordinary (cast (body.eval_instantiate index numbers ordinary).symm value) =
      body.observe numbers (ordinary.extend (A := .nat) (index.evalSymbolic ordinary)) value := by
  let env : Environment (.nat :: Γ) Γ d := Environment.single index
  let old : SymbolicValuation v d (.nat :: Γ) := valueEnv env ordinary
  let new : SymbolicValuation v d (.nat :: Γ) := ordinary.extend (A := .nat) (index.evalSymbolic ordinary)
  have envEq : @old = @new := by
    funext type name
    cases name <;> rfl
  let fromBody := cast (body.eval_instantiate index numbers ordinary).symm value
  have once := body.observe_subst env numbers ordinary fromBody
  have actual := observedValuation_cast body numbers envEq
    (congrArg (fun (values : SymbolicValuation v d (.nat :: Γ)) => body.eval numbers values) envEq)
    (cast (body.eval_subst env numbers ordinary) fromBody)
  refine once.trans (actual.trans ?_)
  apply congrArg (body.observe numbers new)
  exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)))

theorem Family.observe_weakenNat (family : Family Γ d) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (argument : OpenNativeCode v d) (value : family.eval numbers ordinary) :
    family.weakenNat.observe numbers (ordinary.extend (A := .nat) argument)
      (cast (family.eval_weakenNat numbers ordinary argument).symm value) =
        family.observe numbers ordinary value := by
  let env : Environment Γ (.nat :: Γ) d := fun {_} name => .var (.there name)
  let actualValues : SymbolicValuation v d (.nat :: Γ) := ordinary.extend (A := .nat) argument
  let fromBody := cast (family.eval_weakenNat numbers ordinary argument).symm value
  have once := family.observe_subst env numbers actualValues fromBody
  exact once.trans (congrArg (family.observe numbers ordinary)
    (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))))

theorem Family.observe_application (body : Family (.nat :: Γ) d) (index : NatIndex Γ d)
    {result : Family Γ d} (cut : body.instantiate index = result)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (value : body.eval numbers (ordinary.extend (A := .nat) (index.evalSymbolic ordinary))) :
    result.observe numbers ordinary
      (cast ((body.eval_instantiate index numbers ordinary).symm.trans
        (congrArg (Family.eval numbers ordinary) cut)) value) =
      body.observe numbers (ordinary.extend (A := .nat) (index.evalSymbolic ordinary)) value := by
  subst result
  exact body.observe_instantiate index numbers ordinary value

private theorem relatedVecCons {chart : Profile d} {n m : Nat}
    {a b : OpenNativeCode v d} {as : Fin n → OpenNativeCode v d} {bs : Fin m → OpenNativeCode v d}
    (heads : Eqn chart a.code b.code) (tails : FamilyObservation.Rel chart (.vec n as) (.vec m bs)) :
    FamilyObservation.Rel chart (.vec (n+1) (Fin.cases a as)) (.vec (m+1) (Fin.cases b bs)) := by
  cases tails with
  | vec lengths entries =>
    cases lengths
    refine .vec rfl ?_
    intro slot
    refine Fin.cases heads (fun i => entries i) slot

private theorem relatedVecHead {chart : Profile d} {n m : Nat}
    {as : Fin (n+1) → OpenNativeCode v d} {bs : Fin (m+1) → OpenNativeCode v d}
    (same : FamilyObservation.Rel chart (.vec (n+1) as) (.vec (m+1) bs)) :
    FamilyObservation.Rel chart (.base .nat (as 0)) (.base .nat (bs 0)) := by
  cases same with
  | vec lengths entries =>
    have zero : Fin.cast lengths 0 = 0 := Fin.ext rfl
    exact .base (zero ▸ entries 0)

private theorem relatedVecTail {chart : Profile d} {n m : Nat}
    {as : Fin (n+1) → OpenNativeCode v d} {bs : Fin (m+1) → OpenNativeCode v d}
    (same : FamilyObservation.Rel chart (.vec (n+1) as) (.vec (m+1) bs)) :
    FamilyObservation.Rel chart (.vec n (fun i => as i.succ)) (.vec m (fun j => bs j.succ)) := by
  cases same with
  | vec lengths entries =>
    have shorter := Nat.succ.inj lengths
    refine .vec shorter (fun slot => ?_)
    have current : Fin.cast lengths slot.succ = (Fin.cast shorter slot).succ := Fin.ext rfl
    exact current ▸ entries slot.succ

private theorem relatedVecReplica {chart : Profile d} {n m : Nat} {a b : OpenNativeCode v d}
    (lengths : n = m) (values : Eqn chart a.code b.code) :
    FamilyObservation.Rel chart (.vec n (fun _ => a)) (.vec m (fun _ => b)) :=
  .vec lengths (fun _ => values)

open PathCuts (CubesAgree simpleReindex_agree)

private theorem indexRelated {chart : Profile e} {first next : CubeSub d e}
    (index : NatIndex Γ d) (same : CubesAgree chart first next)
    {a b : SymbolicValuation v e Γ} (related : RelatedValuationsWith (singleChart e) chart a b) :
    Eqn chart ((index.reindex first).evalSymbolic a).code ((index.reindex next).evalSymbolic b).code :=
  (simpleReindex_agree index same).evalSymbolic_soundWith (fun _ member => member) related

private theorem indexLengthRelated {chart : Profile e} {first next : CubeSub d e}
    (index : NatIndex Γ d) (same : CubesAgree chart first next)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) (numbers : Fin v → Nat)
    {a b : SymbolicValuation v e Γ} (related : RelatedValuationsWith (singleChart e) chart a b) :
    indexValue numbers a (index.reindex first) = indexValue numbers b (index.reindex next) :=
  (indexRelated index same related).readNat valid numbers

/-- Every inherited dependent term respects chartwise equality of cube
    substitutions. This compares functions on related arguments and
    vector entries on the actual identified finite lengths. -/
theorem Term.observe_reindex_agree (term : Term Γ d family)
    {chart : Profile e} {first next : CubeSub d e} (same : CubesAgree chart first next)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) (numbers : Fin v → Nat)
    {a b : SymbolicValuation v e Γ} (related : RelatedValuationsWith (singleChart e) chart a b) :
    FamilyObservation.Rel chart
      ((family.reindex first).observe numbers a ((term.reindex first).eval numbers a))
      ((family.reindex next).observe numbers b ((term.reindex next).eval numbers b)) := by
  induction term with
  | base payload =>
    exact .base ((simpleReindex_agree payload same).evalSymbolic_soundWith (fun _ member => member) related)
  | nilOf length empty =>
    have atA : indexValue numbers a (length.reindex first) = 0 := by
      rw [← empty, natZero_reindex]
      rfl
    refine .vec (indexLengthRelated length same valid numbers related) ?_
    intro slot
    exact Fin.elim0 (Fin.cast atA slot)
  | replicate length value ih =>
    have relatedValues := ih same related
    cases relatedValues with
    | base entries =>
      exact relatedVecReplica (indexLengthRelated length same valid numbers related) entries
  | cons head tail ihHead ihTail =>
    have relatedHead := ihHead same related
    cases relatedHead with
    | base heads => exact relatedVecCons heads (ihTail same related)
  | head value ih =>
    exact relatedVecHead (ih same related)
  | tail value ih =>
    exact relatedVecTail (ih same related)
  | lam body ih =>
    apply FamilyObservation.Rel.piNat
    intro firstArgument nextArgument compatible
    exact ih same (related.extend (A := .nat) rfl compatible)
  | appOf function index cut ih =>
    rename_i ordinaryContext depth body result
    cases cut
    let firstIndex := index.reindex first
    let nextIndex := index.reindex next
    let firstBody := body.reindex first
    let nextBody := body.reindex next
    let firstValue := (function.reindex first).eval numbers a (firstIndex.evalSymbolic a)
    let nextValue := (function.reindex next).eval numbers b (nextIndex.evalSymbolic b)
    let firstCut := (body.instantiate_reindex index first).symm
    let nextCut := (body.instantiate_reindex index next).symm
    have source := Family.observe_application firstBody firstIndex firstCut numbers a firstValue
    have target := Family.observe_application nextBody nextIndex nextCut numbers b nextValue
    have functions := ih same related
    cases functions with
    | piNat apply =>
      exact source.symm ▸ target.symm ▸ (apply _ _ (indexRelated index same related))

theorem Family.observe_congr {first next : Family Γ d} (equal : first = next)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    {a : first.eval numbers ordinary} {b : next.eval numbers ordinary} (values : HEq a b) :
    first.observe numbers ordinary a = next.observe numbers ordinary b := by
  subst next
  cases values
  rfl

/-- Local semantic values are related at the two occurrences of each
    original telescope position. The reindexed types can differ in
    their written indices. -/
def LocalReindexRelated (chart : Profile e) (ctx : LocalContext Γ d) (first next : CubeSub d e)
    (numbers : Fin v → Nat) (a b : SymbolicValuation v e Γ)
    (firstLocals : LocalValuation numbers a (ctx.reindex first))
    (nextLocals : LocalValuation numbers b (ctx.reindex next)) : Prop :=
  ∀ {family : Family Γ d} (name : LocalVar ctx family),
    FamilyObservation.Rel chart
      ((family.reindex first).observe numbers a (firstLocals (name.map (Family.reindex first))))
      ((family.reindex next).observe numbers b (nextLocals (name.map (Family.reindex next))))

private def weakenReindexed {ctx : LocalContext Γ d} (sub : CubeSub d e)
    {numbers : Fin v → Nat} {ordinary : SymbolicValuation v e Γ}
    (locals : LocalValuation numbers ordinary (ctx.reindex sub)) (argument : OpenNativeCode v e) :
    LocalValuation numbers (ordinary.extend (A := .nat) argument) (ctx.weakenNat.reindex sub) :=
  LocalValuation.castContext (LocalValuation.weaken locals argument) (ctx.weakenNat_reindex sub).symm

private theorem observe_weakenReindexed {ctx : LocalContext Γ d} {family : Family Γ d}
    (sub : CubeSub d e) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v e Γ)
    (locals : LocalValuation numbers ordinary (ctx.reindex sub)) (argument : OpenNativeCode v e)
    (name : LocalVar ctx family) :
    (family.weakenNat.reindex sub).observe numbers (ordinary.extend (A := .nat) argument)
      (weakenReindexed sub locals argument ((name.map Family.weakenNat).map (Family.reindex sub))) =
      (family.reindex sub).observe numbers ordinary (locals (name.map (Family.reindex sub))) := by
  let actual := name.map (Family.reindex sub)
  let before := actual.map Family.weakenNat
  let after := (name.map Family.weakenNat).map (Family.reindex sub)
  let ctxEq := (ctx.weakenNat_reindex sub).symm
  let familyEq := (family.weakenNat_reindex sub).symm
  have aligned := LocalVar.heq_of_position ctxEq familyEq (left := before) (right := after) (by
    simp only [before, after, actual, LocalVar.map_position])
  have first := castContext_at (LocalValuation.weaken locals argument) ctxEq familyEq aligned
  have observed := Family.observe_congr familyEq.symm numbers (ordinary.extend (A := .nat) argument) first
  let original := locals actual
  let adjusted := cast ((family.reindex sub).eval_weakenNat numbers ordinary argument).symm original
  have exactValue : (LocalValuation.weaken locals argument) before = adjusted :=
    eq_of_heq ((LocalValuation.weaken_map locals argument actual).trans (cast_heq _ _).symm)
  refine observed.trans ?_
  exact (congrArg ((family.reindex sub).weakenNat.observe numbers (ordinary.extend (A := .nat) argument))
    exactValue).trans ((family.reindex sub).observe_weakenNat numbers ordinary argument original)

theorem LocalReindexRelated.weaken {chart : Profile e} {ctx : LocalContext Γ d} {first next : CubeSub d e}
    {numbers : Fin v → Nat} {a b : SymbolicValuation v e Γ}
    {left : LocalValuation numbers a (ctx.reindex first)}
    {right : LocalValuation numbers b (ctx.reindex next)}
    (related : LocalReindexRelated chart ctx first next numbers a b left right)
    (firstArgument nextArgument : OpenNativeCode v e) :
    LocalReindexRelated chart ctx.weakenNat first next numbers
      (a.extend (A := .nat) firstArgument) (b.extend (A := .nat) nextArgument)
      (weakenReindexed first left firstArgument) (weakenReindexed next right nextArgument) := by
  intro type name
  obtain ⟨oldType, oldName, familyEq, nameEq⟩ := exists_mapped_var Family.weakenNat ctx name
  subst type
  have literal : oldName.map Family.weakenNat = name := eq_of_heq nameEq
  subst name
  exact (observe_weakenReindexed first numbers a left firstArgument oldName).symm ▸
    (observe_weakenReindexed next numbers b right nextArgument oldName).symm ▸ related oldName

theorem LocalReindexRelated.empty {chart : Profile e} {first next : CubeSub d e}
    {numbers : Fin v → Nat} {a b : SymbolicValuation v e Γ}
    (left : LocalValuation numbers a ([] : LocalContext Γ e))
    (right : LocalValuation numbers b ([] : LocalContext Γ e)) :
    LocalReindexRelated chart [] first next numbers a b left right := by
  intro type name
  cases name

/-- All checked local terms respect chartwise equality of cube maps
    on related ordinary and local valuations. -/
theorem LocalTerm.observe_reindex_agree (term : LocalTerm Γ d ctx family)
    {chart : Profile e} {first next : CubeSub d e} (same : CubesAgree chart first next)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) (numbers : Fin v → Nat)
    {a b : SymbolicValuation v e Γ} (related : RelatedValuationsWith (singleChart e) chart a b)
    (firstLocals : LocalValuation numbers a (ctx.reindex first))
    (nextLocals : LocalValuation numbers b (ctx.reindex next))
    (locals : LocalReindexRelated chart ctx first next numbers a b firstLocals nextLocals) :
    FamilyObservation.Rel chart
      ((family.reindex first).observe numbers a ((term.reindex first).eval numbers a firstLocals))
      ((family.reindex next).observe numbers b ((term.reindex next).eval numbers b nextLocals)) := by
  induction term with
  | inherited value => exact value.observe_reindex_agree same valid numbers related
  | var name => exact locals name
  | cons head tail ihHead ihTail =>
    have observed := ihHead same related firstLocals nextLocals locals
    cases observed with
    | base heads => exact relatedVecCons heads (ihTail same related firstLocals nextLocals locals)
  | head value ih =>
    exact relatedVecHead (ih same related firstLocals nextLocals locals)
  | tail value ih =>
    exact relatedVecTail (ih same related firstLocals nextLocals locals)
  | replicate length value ih =>
    have observed := ih same related firstLocals nextLocals locals
    cases observed with
    | base entries => exact relatedVecReplica (indexLengthRelated length same valid numbers related) entries
  | lamOf value extension ih =>
    cases extension
    apply FamilyObservation.Rel.piNat
    intro firstArgument nextArgument compatible
    exact ih same (related.extend (A := .nat) rfl compatible)
      (weakenReindexed first firstLocals firstArgument) (weakenReindexed next nextLocals nextArgument)
      (locals.weaken firstArgument nextArgument)
  | appOf function index cut ih =>
    rename_i ordinaryContext depth context body result
    cases cut
    let firstIndex := index.reindex first
    let nextIndex := index.reindex next
    let firstBody := body.reindex first
    let nextBody := body.reindex next
    let firstValue := (function.reindex first).eval numbers a firstLocals (firstIndex.evalSymbolic a)
    let nextValue := (function.reindex next).eval numbers b nextLocals (nextIndex.evalSymbolic b)
    let firstCut := (body.instantiate_reindex index first).symm
    let nextCut := (body.instantiate_reindex index next).symm
    have source := Family.observe_application firstBody firstIndex firstCut numbers a firstValue
    have target := Family.observe_application nextBody nextIndex nextCut numbers b nextValue
    have functions := ih same related firstLocals nextLocals locals
    cases functions with
    | piNat apply =>
      exact source.symm ▸ target.symm ▸ (apply _ _ (indexRelated index same related))

/-- Evaluating the same checked local assignment after the two cube
    maps supplies compatible semantic values in the source telescope. -/
theorem LocalReindexRelated.forAssignment {source target : LocalContext Γ d}
    (values : LocalAssignment source target) {chart : Profile e} {first next : CubeSub d e}
    (same : CubesAgree chart first next) (valid : CCHMGeometry.Consistent (BoundSides.signed chart))
    (numbers : Fin v → Nat) {a b : SymbolicValuation v e Γ}
    (ordinary : RelatedValuationsWith (singleChart e) chart a b)
    {left : LocalValuation numbers a (target.reindex first)}
    {right : LocalValuation numbers b (target.reindex next)}
    (locals : LocalReindexRelated chart target first next numbers a b left right) :
    LocalReindexRelated chart source first next numbers a b
      (LocalValuation.forAssignment (values.reindex first) left)
      (LocalValuation.forAssignment (values.reindex next) right) := by
  intro family name
  have firstEq := congrArg (fun term => term.eval numbers a left) (values.reindex_map first name)
  have nextEq := congrArg (fun term => term.eval numbers b right) (values.reindex_map next name)
  exact (congrArg ((family.reindex first).observe numbers a) firstEq).symm ▸
    (congrArg ((family.reindex next).observe numbers b) nextEq).symm ▸
      (values name).observe_reindex_agree same valid numbers ordinary left right locals

namespace PathCuts

open PathCuts (EndpointForced EndpointReadback)

/-- A semantically forced endpoint has the same local value observation
    as the authenticated endpoint, for an arbitrary checked path body. -/
theorem EndpointForced.local_eval {chart : Profile d} {argument : Dimension d} {side : Bool}
    (forced : EndpointForced chart argument side)
    {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    {boundary : PathBoundary lineContext family} (path : DependentPath boundary)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) (numbers : Fin v → Nat)
    {a b : SymbolicValuation v d Γ} (related : RelatedValuationsWith (singleChart d) chart a b)
    (atArgument : LocalValuation numbers a (lineContext.reindex (pathArgument argument)))
    (atEndpoint : LocalValuation numbers b (lineContext.reindex (CubeSub.close side)))
    (localSupport : LocalReindexRelated chart lineContext (pathArgument argument) (CubeSub.close side)
      numbers a b atArgument atEndpoint) :
    FamilyObservation.Rel chart
      ((family.reindex (pathArgument argument)).observe numbers a ((path.apply argument).eval numbers a atArgument))
      ((family.reindex (CubeSub.close side)).observe numbers b ((boundary.endpoint side).eval numbers b atEndpoint)) := by
  have values := path.line.observe_reindex_agree forced.cubesAgree valid numbers related atArgument atEndpoint localSupport
  have endpoint := congrArg ((family.reindex (CubeSub.close side)).observe numbers b)
    (path.apply_endpoint_eval side numbers b atEndpoint)
  cases side <;> exact endpoint ▸ values

/-- Agreement with the actual normalized endpoint returned by the
    geometric readback, including dependent products and local values. -/
theorem EndpointReadback.local_sound {chart : Profile d} {argument : Dimension d}
    {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    {boundary : PathBoundary lineContext family} (readback : EndpointReadback chart argument boundary)
    (path : DependentPath boundary) (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) (numbers : Fin v → Nat)
    {a b : SymbolicValuation v d Γ} (related : RelatedValuationsWith (singleChart d) chart a b)
    (atArgument : LocalValuation numbers a (lineContext.reindex (pathArgument argument)))
    (atEndpoint : LocalValuation numbers b (lineContext.reindex (CubeSub.close readback.side)))
    (localSupport : LocalReindexRelated chart lineContext (pathArgument argument) (CubeSub.close readback.side)
      numbers a b atArgument atEndpoint) :
    FamilyObservation.Rel chart
      ((family.reindex (pathArgument argument)).observe numbers a ((path.apply argument).eval numbers a atArgument))
      ((family.reindex (CubeSub.close readback.side)).observe numbers b (readback.term.eval numbers b atEndpoint)) := by
  have comparison := readback.forced.local_eval path valid numbers related atArgument atEndpoint localSupport
  have evaluated := congrArg ((family.reindex (CubeSub.close readback.side)).observe numbers b)
    (readback.eq.eval_eq numbers b atEndpoint)
  exact evaluated ▸ comparison

/-- Value correctness survives the actual joint dimension, ordinary
    term, and local telescope substitution. -/
theorem EndpointForced.local_eval_mixed {source : Profile d} {argument : Dimension d} {side : Bool}
    (forced : EndpointForced source argument side)
    {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    {boundary : PathBoundary lineContext family} (path : DependentPath boundary)
    {targetContext : LocalContext Δ (e+1)} (sub : PathMixedSubstitution lineContext targetContext)
    {target : Profile e} (image : SimpleFunctions.ChartImage sub.exterior source target)
    (valid : CCHMGeometry.Consistent (BoundSides.signed target)) (numbers : Fin v → Nat)
    {a b : SymbolicValuation v e Δ} (related : RelatedValuationsWith (singleChart e) target a b)
    (atArgument : LocalValuation numbers a (targetContext.reindex (pathArgument (argument.subst sub.exterior))))
    (atEndpoint : LocalValuation numbers b (targetContext.reindex (CubeSub.close side)))
    (localSupport : LocalReindexRelated target targetContext (pathArgument (argument.subst sub.exterior))
      (CubeSub.close side) numbers a b atArgument atEndpoint) :
    FamilyObservation.Rel target
      ((((family.reindex sub.exterior.lift).subst sub.terms).reindex (pathArgument (argument.subst sub.exterior))).observe
        numbers a (((path.substMixed sub).apply (argument.subst sub.exterior)).eval numbers a atArgument))
      ((((family.reindex sub.exterior.lift).subst sub.terms).reindex (CubeSub.close side)).observe
        numbers b (((boundary.substMixed sub).endpoint side).eval numbers b atEndpoint)) :=
  (forced.reindex sub.exterior image).local_eval (path.substMixed sub) valid numbers related atArgument atEndpoint localSupport

end PathCuts

end NatCubical.DependentVectors
