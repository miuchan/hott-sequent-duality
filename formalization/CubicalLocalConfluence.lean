import CubicalLocalStrategy
import CubicalDependentConfluence

namespace NatCubical.DependentVectors

open SimpleFunctions (Environment ReductionJoin ReductionPath Ty)

abbrev LocalContextJoin {Γ : List Ty} {d : Nat} {ctx : LocalContext Γ d} {family : Family Γ d} :=
  ReductionJoin (LocalContextStep : LocalTerm Γ d ctx family → LocalTerm Γ d ctx family → Prop)

private def PrincipalMoves : (source : LocalTerm Γ d ctx family) → LocalTerm Γ d ctx family → Prop
  | .appOf function index cut, right =>
    ∃ body, function = .lam body ∧ right = (body.headCut index).castFamily cut
  | .replicate length value, right =>
    (∃ guard : natZero = length, right = .inherited (.nilOf length guard)) ∨
      ∃ before, natSucc before = length ∧ HEq right (LocalTerm.cons value (LocalTerm.replicate before value))
  | .head (length := length) value, right =>
    ∃ (first : LocalTerm Γ d ctx (.base .nat)) (rest : LocalTerm Γ d ctx (.vec length)),
      value = .cons first rest ∧ right = first
  | .tail (length := length) value, right =>
    ∃ (first : LocalTerm Γ d ctx (.base .nat)) (rest : LocalTerm Γ d ctx (.vec length)),
      value = .cons first rest ∧ right = rest
  | _, _ => False

private def ChildMoves : (source : LocalTerm Γ d ctx family) → LocalTerm Γ d ctx family → Prop
  | .inherited term, right => ∃ next, ContextStep term next ∧ right = .inherited next
  | .lamOf body extension, right => ∃ next, LocalContextStep body next ∧ right = .lamOf next extension
  | .appOf function index cut, right => ∃ next, LocalContextStep function next ∧ right = .appOf next index cut
  | .replicate length value, right => ∃ next, LocalContextStep value next ∧ right = .replicate length next
  | .cons first rest, right =>
    (∃ next, LocalContextStep first next ∧ right = .cons next rest) ∨
      (∃ next, LocalContextStep rest next ∧ right = .cons first next)
  | .head value, right => ∃ next, LocalContextStep value next ∧ right = .head next
  | .tail value, right => ∃ next, LocalContextStep value next ∧ right = .tail next
  | _, _ => False

private theorem beta_principal {ctx : LocalContext Γ d} {lifted : LocalContext (.nat :: Γ) d}
    {family : Family (.nat :: Γ) d} {result : Family Γ d}
    (body : LocalTerm (.nat :: Γ) d lifted family) (extension : ctx.weakenNat = lifted)
    (index : NatIndex Γ d) (cut : family.instantiate index = result) :
    PrincipalMoves ((LocalTerm.lamOf body extension).appOf index cut)
      (((body.castContext extension.symm).headCut index).castFamily cut) := by
  cases extension
  exact ⟨body, rfl, rfl⟩

private theorem LocalContextStep.view {left right : LocalTerm Γ d ctx family} (step : LocalContextStep left right) :
    PrincipalMoves left right ∨ ChildMoves left right := by
  cases step with
  | beta body extension index cut => exact .inl (beta_principal body extension index cut)
  | replicateZero length guard value => exact .inl (.inl ⟨guard, rfl⟩)
  | replicateSucc length value => exact .inl (.inr ⟨length, rfl, HEq.rfl⟩)
  | headCons first rest => exact .inl ⟨first, rest, rfl, rfl⟩
  | tailCons first rest => exact .inl ⟨first, rest, rfl, rfl⟩
  | inherited step => exact .inr ⟨_, step, rfl⟩
  | lamOf _ step => exact .inr ⟨_, step, rfl⟩
  | appOf _ _ step => exact .inr ⟨_, step, rfl⟩
  | replicate _ step => exact .inr ⟨_, step, rfl⟩
  | consHead _ step => exact .inr (.inl ⟨_, step, rfl⟩)
  | consTail _ step => exact .inr (.inr ⟨_, step, rfl⟩)
  | head step => exact .inr ⟨_, step, rfl⟩
  | tail step => exact .inr ⟨_, step, rfl⟩

private theorem natSucc_injective {left right : NatIndex Γ d} (same : natSucc left = natSucc right) :
    left = right := by
  have ⟨_, _, args⟩ := SimpleFunctions.Term.natOp.inj same
  exact congrFun (eq_of_heq args) (0 : Fin 1)

private theorem natZero_ne_succ (index : NatIndex Γ d) : natZero ≠ natSucc index := by
  intro impossible
  exact Nat.noConfusion (SimpleFunctions.Term.natOp.inj impossible).1

private theorem principal_unique {source left right : LocalTerm Γ d ctx family}
    (first : PrincipalMoves source left) (second : PrincipalMoves source right) : left = right := by
  cases source with
  | inherited _ => exact False.elim first
  | var _ => exact False.elim first
  | lamOf _ _ => exact False.elim first
  | cons _ _ => exact False.elim first
  | appOf function index cut =>
    obtain ⟨leftBody, leftShape, rfl⟩ := first
    obtain ⟨rightBody, rightShape, rfl⟩ := second
    have equal := LocalTerm.lamOf.inj (leftShape.symm.trans rightShape)
    have bodies : leftBody = rightBody := eq_of_heq equal.2
    cases bodies
    rfl
  | replicate length value =>
    rcases first with ⟨leftZero, leftEq⟩ | ⟨leftBefore, leftSucc, leftEq⟩
    · rcases second with ⟨_, rfl⟩ | ⟨rightBefore, rightSucc, rightEq⟩
      · exact leftEq
      · exact (natZero_ne_succ rightBefore (leftZero.trans rightSucc.symm)).elim
    · rcases second with ⟨rightZero, rightEq⟩ | ⟨rightBefore, rightSucc, rightEq⟩
      · exact (natZero_ne_succ leftBefore (rightZero.trans leftSucc.symm)).elim
      · have indices := natSucc_injective (leftSucc.trans rightSucc.symm)
        cases indices
        exact eq_of_heq (leftEq.trans rightEq.symm)
  | head value =>
    obtain ⟨leftFirst, leftRest, leftShape, rfl⟩ := first
    obtain ⟨rightFirst, rightRest, rightShape, rfl⟩ := second
    exact (LocalTerm.cons.inj (leftShape.symm.trans rightShape)).1
  | tail value =>
    obtain ⟨leftFirst, leftRest, leftShape, rfl⟩ := first
    obtain ⟨rightFirst, rightRest, rightShape, rfl⟩ := second
    exact (LocalTerm.cons.inj (leftShape.symm.trans rightShape)).2

/-- A head cut joins a step in its lambda body at the actual body cut. -/
theorem LocalContextStep.beta_body_peak {ctx : LocalContext Γ d} {lifted : LocalContext (.nat :: Γ) d}
    {body : Family (.nat :: Γ) d} {result : Family Γ d} {left right : LocalTerm (.nat :: Γ) d lifted body}
    (step : LocalContextStep left right) (extension : ctx.weakenNat = lifted) (index : NatIndex Γ d)
    (cut : body.instantiate index = result) :
    LocalContextJoin (((left.castContext extension.symm).headCut index).castFamily cut)
      ((LocalTerm.lamOf right extension).appOf index cut) :=
  ⟨_, .single (((step.castContext extension.symm).headCut index).castFamily cut),
    .single (.beta right extension index cut)⟩

private theorem principal_context_peak {source left right : LocalTerm Γ d ctx family}
    (first : PrincipalMoves source left) (second : LocalContextStep source right) : LocalContextJoin left right := by
  rcases second.view with other | child
  · cases principal_unique first other
    exact ReductionJoin.refl _ _
  clear second
  cases source with
  | inherited _ => exact False.elim first
  | var _ => exact False.elim first
  | lamOf _ _ => exact False.elim first
  | cons _ _ => exact False.elim first
  | appOf function index cut =>
    obtain ⟨body, rfl, rfl⟩ := first
    obtain ⟨function, move, rfl⟩ := child
    rcases move.view with root | ⟨newBody, step, rfl⟩
    · exact False.elim root
    · exact step.beta_body_peak rfl index cut
  | replicate length value =>
    obtain ⟨next, move, rfl⟩ := child
    rcases first with ⟨atZero, rfl⟩ | ⟨before, atSucc, same⟩
    · exact ⟨_, .refl _, .single (.replicateZero length atZero next)⟩
    · cases atSucc
      cases eq_of_heq same
      exact ⟨_, .more (.consHead _ move) (.single (.consTail _ (.replicate before move))),
        .single (.replicateSucc before _)⟩
  | head value =>
    obtain ⟨first, rest, rfl, rfl⟩ := first
    obtain ⟨next, move, rfl⟩ := child
    rcases move.view with root | ⟨_, inHead, rfl⟩ | ⟨_, inTail, rfl⟩
    · exact False.elim root
    · exact ⟨_, .single inHead, .single (.headCons _ _)⟩
    · exact ⟨_, .refl _, .single (.headCons _ _)⟩
  | tail value =>
    obtain ⟨first, rest, rfl, rfl⟩ := first
    obtain ⟨next, move, rfl⟩ := child
    rcases move.view with root | ⟨_, inHead, rfl⟩ | ⟨_, inTail, rfl⟩
    · exact False.elim root
    · exact ⟨_, .refl _, .single (.tailCons _ _)⟩
    · exact ⟨_, .single inTail, .single (.tailCons _ _)⟩

/-- Every one-step peak, including peaks in inherited terms, joins. -/
theorem LocalContextStep.local_peak {source left right : LocalTerm Γ d ctx family}
    (first : LocalContextStep source left) (second : LocalContextStep source right) : LocalContextJoin left right := by
  induction first with
  | beta body extension index cut => exact principal_context_peak (beta_principal body extension index cut) second
  | replicateZero length guard value => exact principal_context_peak (source := .replicate length value) (.inl ⟨guard, rfl⟩) second
  | replicateSucc length value => exact principal_context_peak (source := .replicate (natSucc length) value) (.inr ⟨length, rfl, HEq.rfl⟩) second
  | headCons first rest =>
    exact principal_context_peak (source := .head (.cons first rest)) ⟨first, rest, rfl, rfl⟩ second
  | tailCons first rest =>
    exact principal_context_peak (source := .tail (.cons first rest)) ⟨first, rest, rfl, rfl⟩ second
  | inherited first =>
    rcases second.view with root | ⟨_, other, rfl⟩
    · exact False.elim root
    · exact (contextSteps_confluent (.single first) (.single other)).map LocalTerm.inherited LocalContextStep.inherited
  | lamOf extension first ih =>
    rcases second.view with root | ⟨_, other, rfl⟩
    · exact False.elim root
    · exact (ih other).map (fun body => LocalTerm.lamOf body extension) (LocalContextStep.lamOf extension)
  | appOf index cut first ih =>
    rcases second.view with root | ⟨_, other, rfl⟩
    · exact (principal_context_peak root (.appOf index cut first)).symm
    · exact (ih other).map (fun function => LocalTerm.appOf function index cut) (LocalContextStep.appOf index cut)
  | replicate length first ih =>
    rcases second.view with root | ⟨_, other, rfl⟩
    · exact (principal_context_peak root (.replicate length first)).symm
    · exact (ih other).map (LocalTerm.replicate length) (LocalContextStep.replicate length)
  | consHead rest first ih =>
    rcases second.view with root | ⟨_, inHead, rfl⟩ | ⟨_, inTail, rfl⟩
    · exact False.elim root
    · exact (ih inHead).map (fun head => LocalTerm.cons head rest) (LocalContextStep.consHead rest)
    · exact ⟨_, .single (.consTail _ inTail), .single (.consHead _ first)⟩
  | consTail firstElement first ih =>
    rcases second.view with root | ⟨_, inHead, rfl⟩ | ⟨_, inTail, rfl⟩
    · exact False.elim root
    · exact ⟨_, .single (.consHead _ inHead), .single (.consTail _ first)⟩
    · exact (ih inTail).map (LocalTerm.cons firstElement) (LocalContextStep.consTail firstElement)
  | head first ih =>
    rcases second.view with root | ⟨_, other, rfl⟩
    · exact (principal_context_peak root (.head first)).symm
    · exact (ih other).map LocalTerm.head LocalContextStep.head
  | tail first ih =>
    rcases second.view with root | ⟨_, other, rfl⟩
    · exact (principal_context_peak root (.tail first)).symm
    · exact (ih other).map LocalTerm.tail LocalContextStep.tail

theorem localContextSteps_confluent {source left right : LocalTerm Γ d ctx family}
    (first : LocalContextSteps source left) (second : LocalContextSteps source right) : LocalContextJoin left right :=
  ReductionPath.newman (localContextStep_wellFounded ctx family) LocalContextStep.local_peak first second

theorem normalizeLocalContext_unique {source result : LocalTerm Γ d ctx family}
    (reached : LocalContextSteps source result) (normal : ∀ next, ¬ LocalContextStep result next) :
    (normalizeLocalContext source).result = result := by
  let computed := normalizeLocalContext source
  obtain ⟨joined, fromComputed, fromResult⟩ := localContextSteps_confluent computed.reached reached
  exact (fromComputed.eq_of_normal computed.normal).trans (fromResult.eq_of_normal normal).symm

theorem localContextSteps_normalForms_eq {left right : LocalTerm Γ d ctx family} (path : LocalContextSteps left right) :
    (normalizeLocalContext left).result = (normalizeLocalContext right).result :=
  normalizeLocalContext_unique (path.trans (normalizeLocalContext right).reached) (normalizeLocalContext right).normal

theorem localContextJoin_iff_normalForms_eq (left right : LocalTerm Γ d ctx family) :
    LocalContextJoin left right ↔ (normalizeLocalContext left).result = (normalizeLocalContext right).result := by
  constructor
  · rintro ⟨_, fromLeft, fromRight⟩
    exact (localContextSteps_normalForms_eq fromLeft).trans (localContextSteps_normalForms_eq fromRight).symm
  · intro same
    exact ⟨_, (normalizeLocalContext left).reached, same.symm ▸ (normalizeLocalContext right).reached⟩

theorem localContextSteps_substOrdinary {left right : LocalTerm Γ d ctx family} (path : LocalContextSteps left right)
    (env : Environment Γ Δ d) : LocalContextSteps (left.substOrdinary env) (right.substOrdinary env) := by
  induction path with
  | refl term => exact .refl (term.substOrdinary env)
  | more step _ ih => exact .more (step.substOrdinary env) ih

theorem normalizeLocalContext_substOrdinary (term : LocalTerm Γ d ctx family) (env : Environment Γ Δ d) :
    (normalizeLocalContext (term.substOrdinary env)).result =
      (normalizeLocalContext ((normalizeLocalContext term).result.substOrdinary env)).result :=
  localContextSteps_normalForms_eq (localContextSteps_substOrdinary (normalizeLocalContext term).reached env)

end NatCubical.DependentVectors
