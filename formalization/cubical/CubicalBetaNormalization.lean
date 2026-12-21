import CubicalBetaTermination
import CubicalParallelBeta

namespace NatCubical.SimpleFunctions

abbrev BetaReduct (term : Term Γ d A) :=
  { result : Term Γ d A // BetaStep term result }

private def searchNatArgs (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
    (arguments : Fin n → Term Γ d .nat)
    (search : ∀ i, Option (BetaReduct (arguments i))) :
    Option (BetaReduct (.natOp code typed arguments)) :=
  (List.finRange n).findSome? fun i =>
    (search i).map fun found =>
      ⟨.natOp code typed (updateNatArg arguments i found.val), .natArg code typed i found.property⟩

/-- Find the first beta step. Try a head redex before entering its
    application. Native argument slots are searched in index order. -/
def nextBeta : (term : Term Γ d A) → Option (BetaReduct term)
  | .var _ => none
  | .lam body => (nextBeta body).map fun found => ⟨.lam found.val, .lam found.property⟩
  | .app (.lam body) argument => some ⟨beta body argument, .head body argument⟩
  | .app function argument =>
    match nextBeta function with
    | some found => some ⟨.app found.val argument, .appFun found.property⟩
    | none => (nextBeta argument).map fun found => ⟨.app function found.val, .appArg found.property⟩
  | .natOp code typed arguments =>
    searchNatArgs code typed arguments (fun i => nextBeta (arguments i))

theorem nextBeta_isSome_of_step {left right : Term Γ d A} (move : BetaStep left right) :
    (nextBeta left).isSome = true := by
  induction move with
  | head body argument => rfl
  | lam body ih => simpa only [nextBeta, Option.isSome_map] using ih
  | @appFun Γ d A B function newFunction argument move ih =>
    cases function with
    | var name => cases move
    | lam body => rfl
    | app fn arg => simp only [nextBeta]; split <;> simp_all
  | @appArg Γ d A B function argument newArgument move ih =>
    cases function with
    | var name => simpa only [nextBeta, Option.isSome_map] using ih
    | lam body => rfl
    | app fn arg => simp only [nextBeta]; split <;> simp_all
  | natArg code typed index move ih =>
    rw [nextBeta, searchNatArgs]
    apply List.findSome?_isSome_iff.mpr
    exact ⟨index, List.mem_finRange index, by simpa only [Option.isSome_map] using ih⟩

/-- Beta normality permits native Nat operations, with all their
    ordinary arguments beta-normal. -/
def BetaNormal (term : Term Γ d A) : Prop :=
  ∀ result, ¬BetaStep term result

theorem nextBeta_none_iff (term : Term Γ d A) : nextBeta term = none ↔ BetaNormal term := by
  constructor
  · intro exhausted result move
    have found := nextBeta_isSome_of_step move
    rw [exhausted] at found
    cases found
  · intro normal
    cases search : nextBeta term with
    | none => rfl
    | some reduct => exact (normal reduct.val reduct.property).elim

structure BetaNormalization (term : Term Γ d A) where
  result : Term Γ d A
  reached : BetaSteps term result
  normal : BetaNormal result

/-- Executable normalization with proof fields for reachability and
    beta normality. Each recursive call is justified by betaMeasure. -/
def normalizeBeta (term : Term Γ d A) : BetaNormalization term :=
  match search : nextBeta term with
  | none => ⟨term, .refl term, (nextBeta_none_iff term).mp search⟩
  | some reduct =>
    let rest := normalizeBeta reduct.val
    ⟨rest.result, .more reduct.property rest.reached, rest.normal⟩
termination_by betaMeasure term
decreasing_by exact reduct.property.measure_decreases

theorem BetaNormal.reduction_eq {left right : Term Γ d A} (normal : BetaNormal left)
    (path : BetaSteps left right) : left = right := by
  cases path with
  | refl => rfl
  | more first rest => exact (normal _ first).elim

/-- The value returned by normalization is the unique reachable ordinary
    beta normal form, in any term and dimension context. -/
theorem normalizeBeta_unique {term result : Term Γ d A} (path : BetaSteps term result)
    (normal : BetaNormal result) : (normalizeBeta term).result = result := by
  let chosen := normalizeBeta term
  obtain ⟨joined, fromChosen, fromOther⟩ := chosen.reached.confluent path
  exact (chosen.normal.reduction_eq fromChosen).trans (normal.reduction_eq fromOther).symm

theorem normalizeBeta_of_normal {term : Term Γ d A} (normal : BetaNormal term) :
    (normalizeBeta term).result = term :=
  normalizeBeta_unique (.refl term) normal

theorem BetaSteps.normalForms_eq {left right : Term Γ d A} (path : BetaSteps left right) :
    (normalizeBeta left).result = (normalizeBeta right).result :=
  normalizeBeta_unique (path.trans (normalizeBeta right).reached) (normalizeBeta right).normal

theorem betaJoinable_iff (left right : Term Γ d A) :
    (∃ joined, BetaSteps left joined ∧ BetaSteps right joined) ↔
      (normalizeBeta left).result = (normalizeBeta right).result := by
  constructor
  · rintro ⟨joined, fromLeft, fromRight⟩
    exact fromLeft.normalForms_eq.trans fromRight.normalForms_eq.symm
  · intro same
    exact ⟨(normalizeBeta left).result, (normalizeBeta left).reached,
      same.symm ▸ (normalizeBeta right).reached⟩

def BetaReduct.reindex {term : Term Γ d A} (reduct : BetaReduct term) (sub : BoundSides.CubeSub d e) :
    BetaReduct (term.reindex sub) :=
  ⟨reduct.val.reindex sub, reduct.property.reindex sub⟩

/-- The search order does not depend on the dimensions, and the selected
    reduct reindexes literally to the selected reduct of the reindexed term. -/
theorem nextBeta_reindex (term : Term Γ d A) (sub : BoundSides.CubeSub d e) :
    nextBeta (term.reindex sub) = (nextBeta term).map (fun step => step.reindex sub) := by
  induction term generalizing e with
  | var _ => rfl
  | lam body ih =>
    simp only [Term.reindex, nextBeta, ih, Option.map_map, Function.comp_def, BetaReduct.reindex]
  | app function argument functionIH argumentIH =>
    cases function with
    | var name =>
      simp only [Term.reindex, nextBeta, argumentIH, Option.map_map, Function.comp_def, BetaReduct.reindex]
    | lam body =>
      simp only [Term.reindex, nextBeta, Option.map_some, BetaReduct.reindex]
      congr 1
      apply Subtype.ext
      exact (beta_reindex body argument sub).symm
    | app inner input =>
      have innerSearch := functionIH sub
      simp only [Term.reindex, nextBeta] at innerSearch ⊢
      rw [innerSearch]
      cases nextBeta (.app inner input)
      · simp only [argumentIH]
        cases nextBeta argument <;> rfl
      · rfl
  | @natOp arity _ _ code typed arguments ih =>
    simp only [Term.reindex, nextBeta, searchNatArgs, ih, Option.map_map, Function.comp_def]
    let lifted (found : BetaReduct (.natOp code typed arguments)) :
        BetaReduct (.natOp (BoundSides.substituteCube sub code) (typed.substituteCube sub)
          (fun i => (arguments i).reindex sub)) :=
      ⟨found.val.reindex sub, found.property.reindex sub⟩
    change _ = (searchNatArgs code typed arguments (fun i => nextBeta (arguments i))).map lifted
    rw [searchNatArgs, List.map_findSome?]
    apply congrArg (fun search => (List.finRange arity).findSome? search)
    funext index
    simp only [Function.comp_def]
    cases nextBeta (arguments index) with
    | none => rfl
    | some reduct =>
      simp only [Option.map_some]
      apply congrArg Option.some
      apply Subtype.ext
      change Term.natOp (BoundSides.substituteCube sub code) (typed.substituteCube sub)
          (updateNatArg (fun j => (arguments j).reindex sub) index (reduct.val.reindex sub)) =
        Term.natOp (BoundSides.substituteCube sub code) (typed.substituteCube sub)
          (fun j => (updateNatArg arguments index reduct.val j).reindex sub)
      congr 1
      funext j
      by_cases chosen : j = index <;> simp [updateNatArg, chosen]

theorem BetaNormal.reindex {term : Term Γ d A} (normal : BetaNormal term) (sub : BoundSides.CubeSub d e) :
    BetaNormal (term.reindex sub) := by
  apply (nextBeta_none_iff _).mp
  rw [nextBeta_reindex, (nextBeta_none_iff _).mpr normal]
  rfl

theorem BetaSteps.reindex {left right : Term Γ d A} (path : BetaSteps left right)
    (sub : BoundSides.CubeSub d e) : BetaSteps (left.reindex sub) (right.reindex sub) :=
  path.lift (Term.reindex sub) (fun move => ReductionPath.single (move.reindex sub))

theorem normalizeBeta_reindex (term : Term Γ d A) (sub : BoundSides.CubeSub d e) :
    (normalizeBeta (term.reindex sub)).result = (normalizeBeta term).result.reindex sub :=
  normalizeBeta_unique ((normalizeBeta term).reached.reindex sub) ((normalizeBeta term).normal.reindex sub)

section Examples

private def ambient : Term [.nat, .nat] 1 .nat := .var (.there .here)

private def payload : BoundSides.Expr 2 1 := .var 0

private def inputs (i : Fin 2) : Term [.nat, .nat] 1 .nat :=
  if i = 0 then ambient else .app (.lam (.var .here)) ambient

private def underLambda : Term [.nat] 1 (.arrow .nat .nat) :=
  .lam (.natOp payload (.var 0) inputs)

private def expected : Term [.nat] 1 (.arrow .nat .nat) :=
  .lam (.natOp payload (.var 0) (fun _ => ambient))

-- The first slot is already normal. The second has an ordinary beta
-- redex using the ambient free variable under the enclosing lambda.
example : (normalizeBeta underLambda).result = expected := by
  have updated : updateNatArg inputs 1 ambient = fun _ => ambient := by
    funext i
    have index : i.val = 0 ∨ i.val = 1 := by
      have bound := i.isLt
      omega
    rcases index with zero | one
    · have same : i = 0 := Fin.ext zero
      subst i
      rfl
    · have same : i = 1 := Fin.ext one
      subst i
      rfl
  have nativeMove := BetaStep.natArg payload (.var 0) (arguments := inputs) 1
    (BetaStep.head (.var .here) ambient)
  simp only [beta, Term.subst, Environment.single] at nativeMove
  rw [updated] at nativeMove
  exact normalizeBeta_unique (ReductionPath.single (.lam nativeMove)) ((nextBeta_none_iff _).mp rfl)

private def hasAmbientArgs : Term [.nat] 1 (.arrow .nat .nat) → Bool
  | .lam (.natOp _ _ args) => (List.finRange _).all fun i =>
    match args i with
    | .var (.there .here) => true
    | _ => false
  | _ => false

#guard hasAmbientArgs (normalizeBeta underLambda).result

end Examples

end NatCubical.SimpleFunctions
