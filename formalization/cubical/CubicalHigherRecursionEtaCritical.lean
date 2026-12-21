import CubicalHigherRecursionEtaSubstitution

namespace NatCubical.HigherRecursion

open Glue.Sections
open SimpleFunctions (ReductionPath)

abbrev JoinWithEta (first next : Term Γ d A) : Prop :=
  ∃ result, StepsWithEta first result ∧ StepsWithEta next result

theorem JoinWithEta.symm {first next : Term Γ d A} :
    JoinWithEta first next → JoinWithEta next first
  | ⟨result, left, right⟩ => ⟨result, right, left⟩

theorem JoinWithEta.refl (term : Term Γ d A) : JoinWithEta term term :=
  ⟨term, .refl _, .refl _⟩

theorem JoinWithEta.lift {Γ Δ : List Ty} {A B : Ty} {d : Nat}
    (map : Term Γ d A → Term Δ d B)
    (preserves : ∀ {a b}, StepWithEta a b → StepWithEta (map a) (map b))
    {first next : Term Γ d A} (joined : JoinWithEta first next) :
    JoinWithEta (map first) (map next) := by
  obtain ⟨result, left, right⟩ := joined
  exact ⟨map result, left.lift map (fun move => .single (preserves move)),
    right.lift map (fun move => .single (preserves move))⟩

theorem beta_weaken (term : Term Γ d A) (argument : Term Γ d B) :
    beta term.weaken argument = term := by
  unfold beta Term.weaken
  rw [Term.subst_rename]
  exact term.subst_identity

private theorem join_beta_body (body : Term (A :: Γ) d B) (argument : Term Γ d A)
    {next : Term (A :: Γ) d B} (move : StepWithEta body next) :
    JoinWithEta (beta body argument) (.app (.lam next) argument) :=
  ⟨beta next argument, .single (move.subst (Environment.single argument)),
    .single (.inl (.beta next argument))⟩

private theorem join_beta_argument (body : Term (A :: Γ) d B) {argument next : Term Γ d A}
    (move : StepWithEta argument next) :
    JoinWithEta (beta body argument) (.app (.lam body) next) :=
  ⟨beta body next, StepsWithEta.beta_argument body (.single move), .single (.inl (.beta body next))⟩

theorem join_beta_root (body : Term (A :: Γ) d B) (argument : Term Γ d A) {next : Term Γ d B}
    (move : StepWithEta (.app (.lam body) argument) next) :
    JoinWithEta (beta body argument) next := by
  rcases move with cut | eta
  · cases cut with
    | beta => exact .refl _
    | appFun _ inner =>
      cases inner with
      | lam step => exact join_beta_body body argument (.inl step)
    | appArg _ step => exact join_beta_argument body (.inl step)
  · cases eta with
    | appFun _ inner =>
      cases inner with
      | lam step => exact join_beta_body body argument (.inr step)
      | function =>
        rename_i function
        change JoinWithEta (Term.app (beta function.weaken argument) argument) (.app function argument)
        rw [beta_weaken]
        exact .refl _
    | appArg _ step => exact join_beta_argument body (.inr step)

private theorem join_first_left {left next : Term Γ d A} (right : Term Γ d B) (move : StepWithEta left next) :
    JoinWithEta left (.first (.pair next right)) :=
  ⟨next, .single move, .single (.inl (.firstCut next right))⟩

private theorem join_first_right (left : Term Γ d A) (right : Term Γ d B) :
    JoinWithEta left (.first (.pair left right)) :=
  ⟨left, .refl _, .single (.inl (.firstCut left right))⟩

theorem join_first_root (left : Term Γ d A) (right : Term Γ d B) {next : Term Γ d A}
    (move : StepWithEta (.first (.pair left right)) next) : JoinWithEta left next := by
  rcases move with cut | eta
  · cases cut with
    | firstCut => exact .refl _
    | firstArg inside =>
      cases inside with
      | pairLeft _ step => exact join_first_left right (.inl step)
      | pairRight _ _ => exact join_first_right left _
  · cases eta with
    | firstArg inside =>
      cases inside with
      | pairLeft _ step => exact join_first_left right (.inr step)
      | pairRight _ _ => exact join_first_right left _
      | product => exact .refl _

private theorem join_second_left (left : Term Γ d A) (right : Term Γ d B) :
    JoinWithEta right (.second (.pair left right)) :=
  ⟨right, .refl _, .single (.inl (.secondCut left right))⟩

private theorem join_second_right (left : Term Γ d A) {right next : Term Γ d B} (move : StepWithEta right next) :
    JoinWithEta right (.second (.pair left next)) :=
  ⟨next, .single move, .single (.inl (.secondCut left next))⟩

theorem join_second_root (left : Term Γ d A) (right : Term Γ d B) {next : Term Γ d B}
    (move : StepWithEta (.second (.pair left right)) next) : JoinWithEta right next := by
  rcases move with cut | eta
  · cases cut with
    | secondCut => exact .refl _
    | secondArg inside =>
      cases inside with
      | pairLeft _ _ => exact join_second_left _ right
      | pairRight _ step => exact join_second_right left (.inl step)
  · cases eta with
    | secondArg inside =>
      cases inside with
      | pairLeft _ _ => exact join_second_left _ right
      | pairRight _ step => exact join_second_right left (.inr step)
      | product => exact .refl _

theorem join_zero_root (atZero : Term Γ d A) (method : Term Γ d (.arrow .nat (.arrow A A)))
    {next : Term Γ d A} (move : StepWithEta (.eliminate .zero atZero method) next) : JoinWithEta atZero next := by
  rcases move with cut | eta
  · cases cut with
    | zeroCut => exact .refl _
    | eliminateInput _ _ inside => cases inside
    | eliminateZero _ _ step =>
      exact ⟨_, .single (.inl step), .single (.inl (.zeroCut _ _))⟩
    | eliminateMethod _ _ _ => exact ⟨_, .refl _, .single (.inl (.zeroCut _ _))⟩
  · cases eta with
    | eliminateInput _ _ inside => cases inside
    | eliminateZero _ _ step => exact ⟨_, .single (.inr step), .single (.inl (.zeroCut _ _))⟩
    | eliminateMethod _ _ _ => exact ⟨_, .refl _, .single (.inl (.zeroCut _ _))⟩

private theorem join_successor_input (atZero : Term Γ d A) (method : Term Γ d (.arrow .nat (.arrow A A)))
    {input next : Term Γ d .nat} (move : StepWithEta input next) :
    JoinWithEta (successorContract input atZero method) (.eliminate (.succ next) atZero method) :=
  ⟨successorContract next atZero method,
    .more (StepWithEta.appFun _ (StepWithEta.appArg _ move))
      (.single (StepWithEta.appArg _ (StepWithEta.eliminateInput _ _ move))),
    .single (.inl (.successorCut next atZero method))⟩

private theorem join_successor_zero (predecessor : Term Γ d .nat) (method : Term Γ d (.arrow .nat (.arrow A A)))
    {atZero next : Term Γ d A} (move : StepWithEta atZero next) :
    JoinWithEta (successorContract predecessor atZero method) (.eliminate (.succ predecessor) next method) :=
  ⟨successorContract predecessor next method,
    .single (StepWithEta.appArg _ (StepWithEta.eliminateZero _ _ move)),
    .single (.inl (.successorCut predecessor next method))⟩

private theorem join_successor_method (predecessor : Term Γ d .nat) (atZero : Term Γ d A)
    {method next : Term Γ d (.arrow .nat (.arrow A A))} (move : StepWithEta method next) :
    JoinWithEta (successorContract predecessor atZero method) (.eliminate (.succ predecessor) atZero next) :=
  ⟨successorContract predecessor atZero next,
    .more (StepWithEta.appFun _ (StepWithEta.appFun _ move))
      (.single (StepWithEta.appArg _ (StepWithEta.eliminateMethod _ _ move))),
    .single (.inl (.successorCut predecessor atZero next))⟩

theorem join_successor_root (predecessor : Term Γ d .nat) (atZero : Term Γ d A)
    (method : Term Γ d (.arrow .nat (.arrow A A))) {next : Term Γ d A}
    (move : StepWithEta (.eliminate (.succ predecessor) atZero method) next) :
    JoinWithEta (successorContract predecessor atZero method) next := by
  rcases move with cut | eta
  · cases cut with
    | successorCut => exact .refl _
    | eliminateInput _ _ inside =>
      cases inside with
      | succ step => exact join_successor_input atZero method (.inl step)
    | eliminateZero _ _ step => exact join_successor_zero predecessor method (.inl step)
    | eliminateMethod _ _ step => exact join_successor_method predecessor atZero (.inl step)
  · cases eta with
    | eliminateInput _ _ inside =>
      cases inside with
      | succ step => exact join_successor_input atZero method (.inr step)
    | eliminateZero _ _ step => exact join_successor_zero predecessor method (.inr step)
    | eliminateMethod _ _ step => exact join_successor_method predecessor atZero (.inr step)

private theorem steps_addOffset {first next : Term Γ d .nat} (path : StepsWithEta first next) (offset : Nat) :
    StepsWithEta (first.addOffset offset) (next.addOffset offset) := by
  induction offset with
  | zero => exact path
  | succ _ ih => exact ih.lift Term.succ (fun move => .single (StepWithEta.succ move))

private theorem steps_affine_update (form : RecursiveAnnotatedNat.Affine arity)
    (args : Fin arity → Term Γ d .nat) (index : Fin arity) {next : Term Γ d .nat}
    (move : StepWithEta (args index) next) :
    StepsWithEta (Term.ofAffine args form) (Term.ofAffine (updateArg args index next) form) := by
  cases form with
  | constant => exact .refl _
  | shifted slot offset =>
    by_cases same : slot = index
    · subst slot
      simpa [Term.ofAffine, updateArg] using steps_addOffset (.single move) offset
    · simpa [Term.ofAffine, updateArg, same] using (ReductionPath.refl ((args slot).addOffset offset) :
        StepsWithEta ((args slot).addOffset offset) ((args slot).addOffset offset))

private theorem join_annotation_argument (code : RecursiveAnnotatedNat.Term arity d)
    (checked : code.symbolicCheck = true) (args : Fin arity → Term Γ d .nat)
    (index : Fin arity) {next : Term Γ d .nat} (move : StepWithEta (args index) next) :
    JoinWithEta (Term.ofAffine args code.affineRead) (.annotated code checked (updateArg args index next)) :=
  ⟨_, steps_affine_update code.affineRead args index move,
    .single (.inl (.annotation code checked _))⟩

theorem join_annotation_root (code : RecursiveAnnotatedNat.Term arity d)
    (checked : code.symbolicCheck = true) (args : Fin arity → Term Γ d .nat) {next : Term Γ d .nat}
    (move : StepWithEta (.annotated code checked args) next) :
    JoinWithEta (Term.ofAffine args code.affineRead) next := by
  rcases move with cut | eta
  · cases cut with
    | annotation => exact .refl _
    | annotatedArg _ _ _ index step => exact join_annotation_argument code checked args index (.inl step)
  · cases eta with
    | annotatedArg _ _ _ index step => exact join_annotation_argument code checked args index (.inr step)

private theorem join_product_left {term next : Term Γ d (.product A B)} (move : StepWithEta term next) :
    JoinWithEta term (.pair (.first next) (.second term)) :=
  ⟨next, .single move,
    .more (StepWithEta.pairRight _ (StepWithEta.secondArg move)) (.single (.inr (.product next)))⟩

private theorem join_product_right {term next : Term Γ d (.product A B)} (move : StepWithEta term next) :
    JoinWithEta term (.pair (.first term) (.second next)) :=
  ⟨next, .single move,
    .more (StepWithEta.pairLeft _ (StepWithEta.firstArg move)) (.single (.inr (.product next)))⟩

theorem join_product_root (term : Term Γ d (.product A B)) {next : Term Γ d (.product A B)}
    (move : StepWithEta (.pair (.first term) (.second term)) next) : JoinWithEta term next := by
  rcases move with cut | eta
  · cases cut with
    | pairLeft _ inside =>
      cases inside with
      | firstArg step => exact join_product_left (.inl step)
      | firstCut left right => exact ⟨_, .refl _, .single (.inl (.pairRight _ (.secondCut _ _)))⟩
    | pairRight _ inside =>
      cases inside with
      | secondArg step => exact join_product_right (.inl step)
      | secondCut left right => exact ⟨_, .refl _, .single (.inl (.pairLeft _ (.firstCut _ _)))⟩
  · cases eta with
    | pairLeft _ inside =>
      cases inside with
      | firstArg step => exact join_product_left (.inr step)
    | pairRight _ inside =>
      cases inside with
      | secondArg step => exact join_product_right (.inr step)
    | product => exact .refl _

end NatCubical.HigherRecursion
