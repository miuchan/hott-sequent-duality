import CubicalDependentNormalization

namespace NatCubical.DependentVectors

open BoundSides (CubeSub)
open SimpleFunctions (Environment ReductionJoin ReductionPath)

abbrev ContextJoin {Γ : List SimpleFunctions.Ty} {d : Nat} {family : Family Γ d} :=
  ReductionJoin (ContextStep : Term Γ d family → Term Γ d family → Prop)

private def PrincipalMoves : (source : Term Γ d family) → Term Γ d family → Prop
  | .appOf function index _, right =>
    ∃ body, function = .lam body ∧ HEq right (beta body index)
  | .replicate length value, right =>
    (∃ guard : natZero = length, right = .nilOf length guard) ∨
      ∃ before, natSucc before = length ∧ HEq right (Term.cons value (Term.replicate before value))
  | .head (length := length) value, right =>
    ∃ (first : Term Γ d (.base .nat)) (rest : Term Γ d (.vec length)),
      value = .cons first rest ∧ right = first
  | .tail (length := length) value, right =>
    ∃ (first : Term Γ d (.base .nat)) (rest : Term Γ d (.vec length)),
      value = .cons first rest ∧ right = rest
  | _, _ => False

private theorem Step.view {left right : Term Γ d family} (step : Step left right) :
    PrincipalMoves left right := by
  cases step with
  | beta body index => exact ⟨body, rfl, HEq.rfl⟩
  | replicateZero _ guard _ => exact .inl ⟨guard, rfl⟩
  | replicateSucc before _ => exact .inr ⟨before, rfl, HEq.rfl⟩
  | headCons first rest => exact ⟨first, rest, rfl, rfl⟩
  | tailCons first rest => exact ⟨first, rest, rfl, rfl⟩

private def ChildMoves : (source : Term Γ d family) → Term Γ d family → Prop
  | .lam body, right => ∃ next, ContextStep body next ∧ right = .lam next
  | .appOf function index cut, right => ∃ next, ContextStep function next ∧ right = .appOf next index cut
  | .replicate length value, right => ∃ next, ContextStep value next ∧ right = .replicate length next
  | .cons first rest, right =>
    (∃ next, ContextStep first next ∧ right = .cons next rest) ∨
      (∃ next, ContextStep rest next ∧ right = .cons first next)
  | .head value, right => ∃ next, ContextStep value next ∧ right = .head next
  | .tail value, right => ∃ next, ContextStep value next ∧ right = .tail next
  | _, _ => False

private theorem ContextStep.view {left right : Term Γ d family} (step : ContextStep left right) :
    Step left right ∨ ChildMoves left right := by
  cases step with
  | root step => exact .inl step
  | lam step => exact .inr ⟨_, step, rfl⟩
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

private theorem Step.unique {source left right : Term Γ d family} (first : Step source left)
    (second : Step source right) : left = right := by
  have l := first.view
  have r := second.view
  clear first second
  cases source with
  | base _ => exact False.elim l
  | nilOf _ _ => exact False.elim l
  | lam _ => exact False.elim l
  | cons _ _ => exact False.elim l
  | appOf function index cut =>
    obtain ⟨bodyA, aShape, a⟩ := l
    obtain ⟨bodyB, bShape, b⟩ := r
    have bodies := Term.lam.inj (aShape.symm.trans bShape)
    cases bodies
    exact eq_of_heq (a.trans b.symm)
  | replicate length value =>
    rcases l with ⟨aZero, a⟩ | ⟨beforeA, aSucc, a⟩
    · rcases r with ⟨_, rfl⟩ | ⟨beforeB, bSucc, b⟩
      · exact a
      · exact (natZero_ne_succ beforeB (aZero.trans bSucc.symm)).elim
    · rcases r with ⟨bZero, b⟩ | ⟨beforeB, bSucc, b⟩
      · exact (natZero_ne_succ beforeA (bZero.trans aSucc.symm)).elim
      · have indices := natSucc_injective (aSucc.trans bSucc.symm)
        cases indices
        exact eq_of_heq (a.trans b.symm)
  | head value =>
    obtain ⟨firstA, restA, aShape, rfl⟩ := l
    obtain ⟨firstB, restB, bShape, rfl⟩ := r
    exact (Term.cons.inj (aShape.symm.trans bShape)).1
  | tail value =>
    obtain ⟨firstA, restA, aShape, rfl⟩ := l
    obtain ⟨firstB, restB, bShape, rfl⟩ := r
    exact (Term.cons.inj (aShape.symm.trans bShape)).2

private theorem principal_context_peak {source left right : Term Γ d family} (first : Step source left)
    (second : ContextStep source right) : ContextJoin left right := by
  rcases second.view with other | child
  · cases first.unique other
    exact ReductionJoin.refl _ _
  clear second
  cases first with
  | beta body index =>
    obtain ⟨function, move, rfl⟩ := child
    rcases move.view with root | ⟨nextBody, bodyStep, rfl⟩
    · exact False.elim root.view
    · exact ⟨_, .single (bodyStep.subst (Environment.single index)), .single (.root (.beta _ index))⟩
  | replicateZero length guard value =>
    obtain ⟨next, move, rfl⟩ := child
    exact ⟨_, .refl _, .single (.root (.replicateZero _ guard _))⟩
  | replicateSucc before value =>
    obtain ⟨next, move, rfl⟩ := child
    exact ⟨_, .more (.consHead _ move) (.single (.consTail _ (.replicate before move))),
      .single (.root (.replicateSucc before _))⟩
  | headCons first rest =>
    obtain ⟨next, move, rfl⟩ := child
    rcases move.view with root | ⟨_, inHead, rfl⟩ | ⟨_, inTail, rfl⟩
    · exact False.elim root.view
    · exact ⟨_, .single inHead, .single (.root (.headCons _ _))⟩
    · exact ⟨_, .refl _, .single (.root (.headCons _ _))⟩
  | tailCons first rest =>
    obtain ⟨next, move, rfl⟩ := child
    rcases move.view with root | ⟨_, inHead, rfl⟩ | ⟨_, inTail, rfl⟩
    · exact False.elim root.view
    · exact ⟨_, .refl _, .single (.root (.tailCons _ _))⟩
    · exact ⟨_, .single inTail, .single (.root (.tailCons _ _))⟩

/-- All one-step contextual peaks of the dependent fragment join. -/
theorem ContextStep.local_peak {source left right : Term Γ d family}
    (first : ContextStep source left) (second : ContextStep source right) : ContextJoin left right := by
  induction first with
  | root rootStep => exact principal_context_peak rootStep second
  | lam first ih =>
    cases second with
    | root rootStep => exact (principal_context_peak rootStep (.lam first)).symm
    | lam other => exact (ih other).map Term.lam ContextStep.lam
  | appOf index cut first ih =>
    cases second with
    | root rootStep => exact (principal_context_peak rootStep (.appOf index cut first)).symm
    | appOf _ _ other =>
      exact (ih other).map (fun function => Term.appOf function index cut) (ContextStep.appOf index cut)
  | replicate length first ih =>
    cases second with
    | root rootStep => exact (principal_context_peak rootStep (.replicate length first)).symm
    | replicate _ other => exact (ih other).map (Term.replicate length) (ContextStep.replicate length)
  | consHead tail first ih =>
    rcases second.view with rootStep | ⟨_, inHead, rfl⟩ | ⟨_, inTail, rfl⟩
    · exact False.elim rootStep.view
    · exact (ih inHead).map (fun head => Term.cons head tail) (ContextStep.consHead tail)
    · exact ⟨_, .single (.consTail _ inTail), .single (.consHead _ first)⟩
  | consTail head first ih =>
    rcases second.view with rootStep | ⟨_, inHead, rfl⟩ | ⟨_, inTail, rfl⟩
    · exact False.elim rootStep.view
    · exact ⟨_, .single (.consHead _ inHead), .single (.consTail _ first)⟩
    · exact (ih inTail).map (Term.cons head) (ContextStep.consTail head)
  | head first ih =>
    cases second with
    | root rootStep => exact (principal_context_peak rootStep (.head first)).symm
    | head other => exact (ih other).map Term.head ContextStep.head
  | tail first ih =>
    cases second with
    | root rootStep => exact (principal_context_peak rootStep (.tail first)).symm
    | tail other => exact (ih other).map Term.tail ContextStep.tail

/-- Arbitrary finite dependent contextual paths from the same term join
    by further contextual paths to an identical typed term. -/
theorem contextSteps_confluent {source left right : Term Γ d family}
    (first : ContextSteps source left) (second : ContextSteps source right) : ContextJoin left right :=
  ReductionPath.newman (contextStep_wellFounded family) ContextStep.local_peak first second

theorem normalizeContext_unique {source result : Term Γ d family} (reached : ContextSteps source result)
    (normal : ∀ next, ¬ ContextStep result next) : (normalizeContext source).result = result := by
  let computed := normalizeContext source
  obtain ⟨joined, fromComputed, fromResult⟩ := contextSteps_confluent computed.reached reached
  exact (fromComputed.eq_of_normal computed.normal).trans (fromResult.eq_of_normal normal).symm

theorem contextSteps_normalForms_eq {left right : Term Γ d family} (path : ContextSteps left right) :
    (normalizeContext left).result = (normalizeContext right).result :=
  normalizeContext_unique (path.trans (normalizeContext right).reached) (normalizeContext right).normal

theorem contextJoin_iff_normalForms_eq (left right : Term Γ d family) :
    ContextJoin left right ↔ (normalizeContext left).result = (normalizeContext right).result := by
  constructor
  · rintro ⟨_, fromLeft, fromRight⟩
    exact (contextSteps_normalForms_eq fromLeft).trans (contextSteps_normalForms_eq fromRight).symm
  · intro forms
    exact ⟨_, (normalizeContext left).reached, forms.symm ▸ (normalizeContext right).reached⟩

theorem contextSteps_reindex {left right : Term Γ d family} (path : ContextSteps left right) (sub : CubeSub d e) :
    ContextSteps (left.reindex sub) (right.reindex sub) := by
  induction path with
  | refl term => exact .refl (term.reindex sub)
  | more step _ ih => exact .more (step.reindex sub) ih

theorem normalizeContext_reindex (term : Term Γ d family) (sub : CubeSub d e) :
    (normalizeContext (term.reindex sub)).result =
      (normalizeContext ((normalizeContext term).result.reindex sub)).result :=
  contextSteps_normalForms_eq (contextSteps_reindex (normalizeContext term).reached sub)

end NatCubical.DependentVectors
