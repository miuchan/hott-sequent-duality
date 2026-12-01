import CubicalHigherRecursionEtaCritical
import CubicalHigherRecursionEtaWeakening
import CubicalContextualMixedPeaks

namespace NatCubical.HigherRecursion

open Glue.Sections
open SimpleFunctions (ReductionPath)

private inductive Root : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | beta (body : Term (B :: Γ) d A) (argument : Term Γ d B) :
      Root (.app (.lam body) argument) (HigherRecursion.beta body argument)
  | firstCut (left : Term Γ d A) (right : Term Γ d B) : Root (.first (.pair left right)) left
  | secondCut (left : Term Γ d A) (right : Term Γ d B) : Root (.second (.pair left right)) right
  | zeroCut (atZero : Term Γ d A) (method : Term Γ d (.arrow .nat (.arrow A A))) :
      Root (.eliminate .zero atZero method) atZero
  | successorCut (predecessor : Term Γ d .nat) (atZero : Term Γ d A)
      (method : Term Γ d (.arrow .nat (.arrow A A))) :
      Root (.eliminate (.succ predecessor) atZero method) (successorContract predecessor atZero method)
  | annotation (code : RecursiveAnnotatedNat.Term arity d)
      (checked : code.symbolicCheck = true) (args : Fin arity → Term Γ d .nat) :
      Root (.annotated code checked args) (Term.ofAffine args code.affineRead)
  | function (term : Term Γ d (.arrow A B)) : Root (.lam (.app term.weaken (.var .here))) term
  | product (term : Term Γ d (.product A B)) : Root (.pair (.first term) (.second term)) term

private inductive Inner : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | lam {first next : Term (B :: Γ) d A} : StepWithEta first next → Inner (.lam first) (.lam next)
  | appFun (argument : Term Γ d B) {first next : Term Γ d (.arrow B A)} :
      StepWithEta first next → Inner (.app first argument) (.app next argument)
  | appArg (function : Term Γ d (.arrow B A)) {first next : Term Γ d B} :
      StepWithEta first next → Inner (.app function first) (.app function next)
  | pairLeft (right : Term Γ d B) {first next : Term Γ d A} :
      StepWithEta first next → Inner (.pair first right) (.pair next right)
  | pairRight (left : Term Γ d A) {first next : Term Γ d B} :
      StepWithEta first next → Inner (.pair left first) (.pair left next)
  | firstArg {first next : Term Γ d (.product A B)} : StepWithEta first next → Inner (.first first) (.first next)
  | secondArg {first next : Term Γ d (.product A B)} : StepWithEta first next → Inner (.second first) (.second next)
  | succ {first next : Term Γ d .nat} : StepWithEta first next → Inner (.succ first) (.succ next)
  | eliminateInput (atZero : Term Γ d A) (method : Term Γ d (.arrow .nat (.arrow A A))) {first next : Term Γ d .nat} :
      StepWithEta first next → Inner (.eliminate first atZero method) (.eliminate next atZero method)
  | eliminateZero (input : Term Γ d .nat) (method : Term Γ d (.arrow .nat (.arrow A A))) {first next : Term Γ d A} :
      StepWithEta first next → Inner (.eliminate input first method) (.eliminate input next method)
  | eliminateMethod (input : Term Γ d .nat) (atZero : Term Γ d A)
      {first next : Term Γ d (.arrow .nat (.arrow A A))} :
      StepWithEta first next → Inner (.eliminate input atZero first) (.eliminate input atZero next)
  | annotatedArg (code : RecursiveAnnotatedNat.Term arity d)
      (checked : code.symbolicCheck = true) (args : Fin arity → Term Γ d .nat) (index : Fin arity) :
      StepWithEta (args index) next → Inner (.annotated code checked args) (.annotated code checked (updateArg args index next))

private theorem StepWithEta.split {first next : Term Γ d A} :
    StepWithEta first next → Root first next ∨ Inner first next := by
  rintro (cut | eta)
  · cases cut with
    | beta body argument => exact .inl (.beta body argument)
    | firstCut left right => exact .inl (.firstCut _ right)
    | secondCut left right => exact .inl (.secondCut left _)
    | zeroCut atZero method => exact .inl (.zeroCut _ method)
    | successorCut predecessor atZero method => exact .inl (.successorCut predecessor atZero method)
    | annotation code checked args => exact .inl (.annotation code checked args)
    | lam move => exact .inr (.lam (.inl move))
    | appFun argument move => exact .inr (.appFun argument (.inl move))
    | appArg function move => exact .inr (.appArg function (.inl move))
    | pairLeft right move => exact .inr (.pairLeft right (.inl move))
    | pairRight left move => exact .inr (.pairRight left (.inl move))
    | firstArg move => exact .inr (.firstArg (.inl move))
    | secondArg move => exact .inr (.secondArg (.inl move))
    | succ move => exact .inr (.succ (.inl move))
    | eliminateInput atZero method move => exact .inr (.eliminateInput atZero method (.inl move))
    | eliminateZero input method move => exact .inr (.eliminateZero input method (.inl move))
    | eliminateMethod input atZero move => exact .inr (.eliminateMethod input atZero (.inl move))
    | annotatedArg code checked args index move => exact .inr (.annotatedArg code checked args index (.inl move))
  · cases eta with
    | function term => exact .inl (.function term)
    | product term => exact .inl (.product term)
    | lam move => exact .inr (.lam (.inr move))
    | appFun argument move => exact .inr (.appFun argument (.inr move))
    | appArg function move => exact .inr (.appArg function (.inr move))
    | pairLeft right move => exact .inr (.pairLeft right (.inr move))
    | pairRight left move => exact .inr (.pairRight left (.inr move))
    | firstArg move => exact .inr (.firstArg (.inr move))
    | secondArg move => exact .inr (.secondArg (.inr move))
    | succ move => exact .inr (.succ (.inr move))
    | eliminateInput atZero method move => exact .inr (.eliminateInput atZero method (.inr move))
    | eliminateZero input method move => exact .inr (.eliminateZero input method (.inr move))
    | eliminateMethod input atZero move => exact .inr (.eliminateMethod input atZero (.inr move))
    | annotatedArg code checked args index move => exact .inr (.annotatedArg code checked args index (.inr move))

private abbrev HasLocalJoins (term : Term Γ d A) : Prop :=
  ∀ {first next}, StepWithEta term first → StepWithEta term next → JoinWithEta first next

private abbrev FunctionRootJoins : Prop :=
  ∀ {Γ d A B} (function : Term Γ d (.arrow A B)) {next},
    StepWithEta (.lam (.app function.weaken (.var .here))) next → JoinWithEta function next

private theorem Root.join {term first next : Term Γ d A}
    (functionRoot : FunctionRootJoins) (root : Root term first) (move : StepWithEta term next) :
    JoinWithEta first next := by
  cases root with
  | beta body argument => exact join_beta_root body argument move
  | firstCut left right => exact join_first_root _ right move
  | secondCut left right => exact join_second_root left _ move
  | zeroCut atZero method => exact join_zero_root _ method move
  | successorCut predecessor atZero method => exact join_successor_root predecessor atZero method move
  | annotation code checked args => exact join_annotation_root code checked args move
  | function f => exact functionRoot f move
  | product value => exact join_product_root value move

private theorem local_from_inner {term : Term Γ d A}
    (functionRoot : FunctionRootJoins)
    (inner : ∀ {first next}, Inner term first → Inner term next → JoinWithEta first next) :
    HasLocalJoins term := by
  intro first next left right
  rcases left.split with root | leftInner
  · exact root.join functionRoot right
  rcases right.split with root | rightInner
  · exact (root.join functionRoot left).symm
  · exact inner leftInner rightInner

private theorem JoinWithEta.square {first next common : Term Γ d A}
    (left : StepWithEta first common) (right : StepWithEta next common) :
    JoinWithEta first next :=
  ⟨common, .single left, .single right⟩

private theorem join_annotation_inner (code : RecursiveAnnotatedNat.Term arity d)
    (checked : code.symbolicCheck = true) (args : Fin arity → Term Γ d .nat)
    (subjoins : ∀ i, HasLocalJoins (args i))
    {i j : Fin arity} {first next : Term Γ d .nat}
    (left : StepWithEta (args i) first) (right : StepWithEta (args j) next) :
    JoinWithEta (.annotated code checked (updateArg args i first))
      (.annotated code checked (updateArg args j next)) := by
  classical
  have across : ∀ k, JoinWithEta (updateArg args i first k) (updateArg args j next k) := by
    intro k
    by_cases atLeft : k = i <;> by_cases atRight : k = j
    · subst i; subst j
      simpa [updateArg] using subjoins k left right
    · subst i
      simpa [updateArg, atRight] using
        (show JoinWithEta first (args k) from ⟨first, .refl _, .single left⟩)
    · subst j
      simpa [updateArg, atLeft] using
        (show JoinWithEta (args k) next from ⟨next, .single right, .refl _⟩)
    · simpa [updateArg, atLeft, atRight] using JoinWithEta.refl (args k)
  let selected := fun k => Classical.choose (across k)
  exact ⟨.annotated code checked selected,
    StepsWithEta.annotatedArgs code checked fun k => (Classical.choose_spec (across k)).1,
    StepsWithEta.annotatedArgs code checked fun k => (Classical.choose_spec (across k)).2⟩

private theorem localJoins_of_functionRoot (functionRoot : FunctionRootJoins) (term : Term Γ d A) :
    HasLocalJoins term := by
  induction term with
  | var => apply local_from_inner functionRoot; intro _ _ left _; cases left
  | zero => apply local_from_inner functionRoot; intro _ _ left _; cases left
  | lam body ih =>
    apply local_from_inner functionRoot
    intro _ _ left right
    cases left with
    | lam left =>
      cases right with
      | lam right => exact (ih left right).lift Term.lam (fun move => StepWithEta.lam move)
  | app function argument fIH aIH =>
    apply local_from_inner functionRoot
    intro _ _ left right
    cases left with
    | appFun _ left =>
      cases right with
      | appFun _ right =>
        exact (fIH left right).lift (fun f => Term.app f argument) (fun move => StepWithEta.appFun argument move)
      | appArg _ right =>
        exact JoinWithEta.square (StepWithEta.appArg _ right) (StepWithEta.appFun _ left)
    | appArg _ left =>
      cases right with
      | appFun _ right =>
        exact JoinWithEta.square (StepWithEta.appFun _ right) (StepWithEta.appArg _ left)
      | appArg _ right =>
        exact (aIH left right).lift (Term.app function) (fun move => StepWithEta.appArg function move)
  | pair first next lIH rIH =>
    apply local_from_inner functionRoot
    intro _ _ left right
    cases left with
    | pairLeft _ left =>
      cases right with
      | pairLeft _ right =>
        exact (lIH left right).lift (fun l => Term.pair l next) (fun move => StepWithEta.pairLeft next move)
      | pairRight _ right =>
        exact JoinWithEta.square (StepWithEta.pairRight _ right) (StepWithEta.pairLeft _ left)
    | pairRight _ left =>
      cases right with
      | pairLeft _ right =>
        exact JoinWithEta.square (StepWithEta.pairLeft _ right) (StepWithEta.pairRight _ left)
      | pairRight _ right =>
        exact (rIH left right).lift (Term.pair first) (fun move => StepWithEta.pairRight first move)
  | first _ ih =>
    apply local_from_inner functionRoot
    intro _ _ left right
    cases left with
    | firstArg left =>
      cases right with
      | firstArg right => exact (ih left right).lift Term.first (fun move => StepWithEta.firstArg move)
  | second _ ih =>
    apply local_from_inner functionRoot
    intro _ _ left right
    cases left with
    | secondArg left =>
      cases right with
      | secondArg right => exact (ih left right).lift Term.second (fun move => StepWithEta.secondArg move)
  | succ _ ih =>
    apply local_from_inner functionRoot
    intro _ _ left right
    cases left with
    | succ left =>
      cases right with
      | succ right => exact (ih left right).lift Term.succ (fun move => StepWithEta.succ move)
  | eliminate input atZero method nIH zIH mIH =>
    apply local_from_inner functionRoot
    intro _ _ left right
    cases left with
    | eliminateInput _ _ left =>
      cases right with
      | eliminateInput _ _ right =>
        exact (nIH left right).lift (fun value => Term.eliminate value atZero method)
          (fun move => StepWithEta.eliminateInput _ _ move)
      | eliminateZero _ _ right =>
        exact JoinWithEta.square (StepWithEta.eliminateZero _ _ right) (StepWithEta.eliminateInput _ _ left)
      | eliminateMethod _ _ right =>
        exact JoinWithEta.square (StepWithEta.eliminateMethod _ _ right) (StepWithEta.eliminateInput _ _ left)
    | eliminateZero _ _ left =>
      cases right with
      | eliminateInput _ _ right =>
        exact JoinWithEta.square (StepWithEta.eliminateInput _ _ right) (StepWithEta.eliminateZero _ _ left)
      | eliminateZero _ _ right =>
        exact (zIH left right).lift (fun value => Term.eliminate input value method)
          (fun move => StepWithEta.eliminateZero _ _ move)
      | eliminateMethod _ _ right =>
        exact JoinWithEta.square (StepWithEta.eliminateMethod _ _ right) (StepWithEta.eliminateZero _ _ left)
    | eliminateMethod _ _ left =>
      cases right with
      | eliminateInput _ _ right =>
        exact JoinWithEta.square (StepWithEta.eliminateInput _ _ right) (StepWithEta.eliminateMethod _ _ left)
      | eliminateZero _ _ right =>
        exact JoinWithEta.square (StepWithEta.eliminateZero _ _ right) (StepWithEta.eliminateMethod _ _ left)
      | eliminateMethod _ _ right =>
        exact (mIH left right).lift (Term.eliminate input atZero)
          (fun move => StepWithEta.eliminateMethod _ _ move)
  | annotated code checked args ih =>
    apply local_from_inner functionRoot
    intro _ _ left right
    cases left with
    | annotatedArg code checked args i left =>
      cases right with
      | annotatedArg code checked args j right =>
        exact join_annotation_inner code checked args ih left right

private abbrev ReflectsWeakening : Prop :=
  ∀ {Γ d A B} (term : Term Γ d A) {next : Term (B :: Γ) d A},
    StepWithEta term.weaken next → ∃ reduct, next = reduct.weaken ∧ StepWithEta term reduct

private theorem beta_shift_at_newest (body : Term (A :: Γ) d B) :
    beta (body.rename (Renaming.lift (fun {_} name => Var.there (B := A) name)))
      (.var (Var.here : Var (A :: Γ) A)) = body := by
  unfold beta
  rw [Term.subst_rename]
  have atNames :
      (fun {T} (name : Var (A :: Γ) T) =>
        Environment.single (.var (Var.here : Var (A :: Γ) A))
          (Renaming.lift (fun {_} name => Var.there (B := A) name) name)) =
        (Environment.identity : Environment (A :: Γ) (A :: Γ) d) := by
    funext T name
    cases name <;> rfl
  rw [atNames, Term.subst_identity]

private theorem join_function_beta (function : Term Γ d (.arrow A B)) {next : Term (A :: Γ) d B}
    (move : Root (.app function.weaken (.var .here)) next) : JoinWithEta function (.lam next) := by
  cases function <;> cases move
  case lam.beta body =>
    change JoinWithEta (.lam body)
      (.lam (beta (body.rename (Renaming.lift (fun {_} name => Var.there (B := A) name))) (.var .here)))
    rw [beta_shift_at_newest]
    exact .refl _

private theorem Term.weaken_injective {first next : Term Γ d A} (same : (first.weaken (B := B)) = next.weaken) :
    first = next :=
  Option.some.inj (by simpa only [Term.strengthen_weaken] using congrArg Term.strengthen same)

private theorem join_function_root_of_reflection (reflection : ReflectsWeakening) : FunctionRootJoins := by
  intro Γ d A B function next move
  generalize equal : Term.app function.weaken (.var .here) = body at move
  rcases move.split with root | inside
  · cases root with
    | function =>
      have same : function.weaken (B := A) = next.weaken := by
        cases Term.app.inj equal with
        | intro typeEq fields =>
          exact eq_of_heq fields.1
      rw [Term.weaken_injective same]
      exact .refl _
  · cases inside with
    | lam inside =>
      rw [← equal] at inside
      rcases inside.split with root | inside
      · exact join_function_beta function root
      · cases inside with
        | appFun _ deeper =>
          obtain ⟨reduct, same, down⟩ := reflection function deeper
          rw [same]
          exact ⟨reduct, .single down, .single (.inr (.function reduct))⟩
        | appArg _ deeper =>
          rcases deeper with cut | eta
          · cases cut
          · cases eta

/-- Every mixed contextual peak joins once reducts reflect along ordinary weakening. -/
private theorem StepWithEta.local_join_of_weakening {source first next : Term Γ d A}
    (reflects : ReflectsWeakening) (left : StepWithEta source first) (right : StepWithEta source next) :
    JoinWithEta first next :=
  localJoins_of_functionRoot (join_function_root_of_reflection reflects) source left right

private theorem StepsWithEta.confluent_of_weakening {source first next : Term Γ d A}
    (reflects : ReflectsWeakening) (left : StepsWithEta source first) (right : StepsWithEta source next) :
    JoinWithEta first next :=
  ReductionPath.newman (stepWithEta_wellFounded Γ d A) (StepWithEta.local_join_of_weakening reflects) left right

private theorem reflectsWeakening : ReflectsWeakening := by
  intro Γ d A B term next move
  obtain ⟨reduct, reduced, equal⟩ := StepWithEta.reflect_weaken (term := term) move
  exact ⟨reduct, equal.symm, reduced⟩

/-- Every local peak of computational and eta steps joins by compatible reductions. -/
theorem StepWithEta.local_join {source first next : Term Γ d A}
    (left : StepWithEta source first) (right : StepWithEta source next) :
    JoinWithEta first next :=
  StepWithEta.local_join_of_weakening reflectsWeakening left right

/-- Mixed beta/iota/projection/affine and eta contraction is confluent. -/
theorem StepsWithEta.confluent {source first next : Term Γ d A}
    (left : StepsWithEta source first) (right : StepsWithEta source next) :
    JoinWithEta first next :=
  StepsWithEta.confluent_of_weakening reflectsWeakening left right

end NatCubical.HigherRecursion
