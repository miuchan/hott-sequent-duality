import CubicalHigherRecursionSubstitution
import CubicalParallelBeta

namespace NatCubical.HigherRecursion

open SimpleFunctions (ReductionPath)
open Glue.Sections

inductive Parallel : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | var (name : Var Γ A) : Parallel (.var name : Term Γ d A) (.var name)
  | lam : Parallel (first : Term (A :: Γ) d B) next → Parallel (.lam first) (.lam next)
  | app : Parallel (f : Term Γ d (.arrow A B)) g → Parallel a b → Parallel (.app f a) (.app g b)
  | beta : Parallel (body : Term (A :: Γ) d B) next → Parallel a b →
      Parallel (.app (.lam body) a) (HigherRecursion.beta next b)
  | pair : Parallel (left : Term Γ d A) nextLeft → Parallel (right : Term Γ d B) nextRight →
      Parallel (.pair left right) (.pair nextLeft nextRight)
  | first : Parallel (value : Term Γ d (.product A B)) next → Parallel (.first value) (.first next)
  | second : Parallel (value : Term Γ d (.product A B)) next → Parallel (.second value) (.second next)
  | firstCut (right : Term Γ d B) : Parallel (left : Term Γ d A) next →
      Parallel (.first (.pair left right)) next
  | secondCut (left : Term Γ d A) : Parallel (right : Term Γ d B) next →
      Parallel (.second (.pair left right)) next
  | zero : Parallel (.zero : Term Γ d .nat) .zero
  | succ : Parallel p q → Parallel (.succ p) (.succ q)
  | eliminate : Parallel (input : Term Γ d .nat) nextInput →
      Parallel (atZero : Term Γ d A) nextZero → Parallel method nextMethod →
      Parallel (.eliminate input atZero method) (.eliminate nextInput nextZero nextMethod)
  | zeroCut (method : Term Γ d (.arrow .nat (.arrow A A))) : Parallel atZero nextZero →
      Parallel (.eliminate .zero atZero method) nextZero
  | successorCut : Parallel (predecessor : Term Γ d .nat) nextPred →
      Parallel (atZero : Term Γ d A) nextZero → Parallel method nextMethod →
      Parallel (.eliminate (.succ predecessor) atZero method) (successorContract nextPred nextZero nextMethod)
  | annotated (code : RecursiveAnnotatedNat.Term arity d) (checked : code.symbolicCheck = true)
      {first next : Fin arity → Term Γ d .nat} : (∀ i, Parallel (first i) (next i)) →
      Parallel (.annotated code checked first) (.annotated code checked next)
  | annotation (code : RecursiveAnnotatedNat.Term arity d) (checked : code.symbolicCheck = true)
      {first next : Fin arity → Term Γ d .nat} : (∀ i, Parallel (first i) (next i)) →
      Parallel (.annotated code checked first) (Term.ofAffine next code.affineRead)

theorem Parallel.refl (term : Term Γ d A) : Parallel term term := by
  induction term with
  | var name => exact .var name
  | lam body ih => exact .lam ih
  | app function argument f a => exact .app f a
  | pair left right l r => exact .pair l r
  | first value ih => exact .first ih
  | second value ih => exact .second ih
  | zero => exact .zero
  | succ predecessor ih => exact .succ ih
  | eliminate input atZero method sn z m => exact .eliminate sn z m
  | annotated code checked arguments ih => exact .annotated code checked ih

private theorem parallel_offset {first next : Term Γ d .nat} (move : Parallel first next) (n : Nat) :
    Parallel (first.addOffset n) (next.addOffset n) := by
  induction n with
  | zero => exact move
  | succ n ih => exact .succ ih

theorem Parallel.affine {first next : Fin arity → Term Γ d .nat}
    (move : ∀ i, Parallel (first i) (next i)) (form : RecursiveAnnotatedNat.Affine arity) :
    Parallel (Term.ofAffine first form) (Term.ofAffine next form) := by
  cases form with
  | constant n => exact .refl _
  | shifted i n => exact parallel_offset (move i) n

theorem Parallel.rename {first next : Term Γ d A} (move : Parallel first next) (names : Renaming Γ Δ) :
    Parallel (first.rename names) (next.rename names) := by
  induction move generalizing Δ with
  | var name => exact .var (names name)
  | lam _ ih => exact .lam (ih names.lift)
  | app _ _ f a => exact .app (f names) (a names)
  | beta _ _ b a => simpa only [Term.rename, beta_rename] using Parallel.beta (b names.lift) (a names)
  | pair _ _ l r => exact .pair (l names) (r names)
  | first _ ih => exact .first (ih names)
  | second _ ih => exact .second (ih names)
  | firstCut right _ ih => exact .firstCut (right.rename names) (ih names)
  | secondCut left _ ih => exact .secondCut (left.rename names) (ih names)
  | zero => exact .zero
  | succ _ ih => exact .succ (ih names)
  | eliminate _ _ _ sn z m => exact .eliminate (sn names) (z names) (m names)
  | zeroCut method _ z => exact .zeroCut (method.rename names) (z names)
  | successorCut _ _ _ sn z m => exact .successorCut (sn names) (z names) (m names)
  | annotated code checked _ ih => exact .annotated code checked (fun i => ih i names)
  | annotation code checked _ ih =>
    simpa only [Term.rename, Term.ofAffine_rename] using Parallel.annotation code checked (fun i => ih i names)

private theorem Environment.lift_parallel {first next : Environment Γ Δ d}
    (equal : ∀ {T} (name : Var Γ T), Parallel (first name) (next name)) :
    ∀ {T} (name : Var (A :: Γ) T), Parallel (first.lift name) (next.lift name) := by
  intro T name
  cases name with
  | here => exact .var .here
  | there old => exact (equal old).rename Var.there

private theorem Environment.single_parallel {first next : Term Γ d A} (equal : Parallel first next) :
    ∀ {T} (name : Var (A :: Γ) T), Parallel ((Environment.single first) name) ((Environment.single next) name) := by
  intro T name
  cases name with
  | here => exact equal
  | there old => exact .var old

/-- Parallel contractions commute with simultaneous typed substitution,
including substitution under lambdas and into every annotated input. -/
theorem Parallel.subst {first next : Term Γ d A} (move : Parallel first next)
    (left right : Environment Γ Δ d)
    (related : ∀ {T} (name : Var Γ T), Parallel (left name) (right name)) :
    Parallel (first.subst left) (next.subst right) := by
  induction move generalizing Δ with
  | var name => exact related name
  | lam _ ih => exact .lam (ih left.lift right.lift (Environment.lift_parallel related))
  | app _ _ f a => exact .app (f left right related) (a left right related)
  | beta _ _ b a =>
    simp only [Term.subst, beta_subst]
    exact .beta (b left.lift right.lift (Environment.lift_parallel related)) (a left right related)
  | pair _ _ l r => exact .pair (l left right related) (r left right related)
  | first _ ih => exact .first (ih left right related)
  | second _ ih => exact .second (ih left right related)
  | firstCut rightTerm _ ih => exact .firstCut (rightTerm.subst left) (ih left right related)
  | secondCut leftTerm _ ih => exact .secondCut (leftTerm.subst left) (ih left right related)
  | zero => exact .zero
  | succ _ ih => exact .succ (ih left right related)
  | eliminate _ _ _ sn z m => exact .eliminate (sn left right related) (z left right related) (m left right related)
  | zeroCut method _ z => exact .zeroCut (method.subst left) (z left right related)
  | successorCut _ _ _ sn z m => exact .successorCut (sn left right related) (z left right related) (m left right related)
  | annotated code checked _ ih => exact .annotated code checked (fun i => ih i left right related)
  | annotation code checked _ ih =>
    simpa only [Term.subst, Term.ofAffine_subst] using Parallel.annotation code checked (fun i => ih i left right related)

/-- Contract the redexes already visible in the source; a successor
cut may generate fresh application or recursion cuts for a later pass. -/
def completeDevelopment : Term Γ d A → Term Γ d A
  | .var name => .var name
  | .lam body => .lam (completeDevelopment body)
  | .app (.lam body) argument => beta (completeDevelopment body) (completeDevelopment argument)
  | .app function argument => .app (completeDevelopment function) (completeDevelopment argument)
  | .pair left right => .pair (completeDevelopment left) (completeDevelopment right)
  | .first (.pair left _) => completeDevelopment left
  | .first value => .first (completeDevelopment value)
  | .second (.pair _ right) => completeDevelopment right
  | .second value => .second (completeDevelopment value)
  | .zero => .zero
  | .succ p => .succ (completeDevelopment p)
  | .eliminate .zero atZero _ => completeDevelopment atZero
  | .eliminate (.succ predecessor) atZero method =>
    successorContract (completeDevelopment predecessor) (completeDevelopment atZero) (completeDevelopment method)
  | .eliminate input atZero method => .eliminate (completeDevelopment input) (completeDevelopment atZero) (completeDevelopment method)
  | .annotated code _ arguments => Term.ofAffine (fun i => completeDevelopment (arguments i)) code.affineRead

theorem Parallel.to_development {term result : Term Γ d A} (move : Parallel term result) :
    Parallel result (completeDevelopment term) := by
  induction move with
  | var name => exact .var name
  | lam _ ih => exact .lam ih
  | app function _ f a =>
    cases function <;> try exact .app f a
    case lam =>
      cases f with
      | lam b => exact .beta b a
  | beta _ _ b a => exact b.subst _ _ (Environment.single_parallel a)
  | pair _ _ l r => exact .pair l r
  | first move ih =>
    cases move <;> try exact .first ih
    case pair =>
      cases ih with
      | pair selected _ => exact .firstCut _ selected
  | second move ih =>
    cases move <;> try exact .second ih
    case pair =>
      cases ih with
      | pair _ selected => exact .secondCut _ selected
  | firstCut _ _ ih => exact ih
  | secondCut _ _ ih => exact ih
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | eliminate input _ _ sn z m =>
    cases input <;> try exact .eliminate sn z m
    · cases sn
      exact .zeroCut _ z
    · cases sn with
      | succ p => exact .successorCut p z m
  | zeroCut _ _ ih => exact ih
  | successorCut _ _ _ sn z m => exact .app (.app m sn) (.eliminate sn z m)
  | annotated code checked _ ih => exact .annotation code checked ih
  | annotation code checked _ ih => exact Parallel.affine ih code.affineRead

theorem Parallel.diamond {term first next : Term Γ d A} (left : Parallel term first) (right : Parallel term next) :
    ∃ join, Parallel first join ∧ Parallel next join :=
  ⟨completeDevelopment term, left.to_development, right.to_development⟩

abbrev Steps {Γ : List Ty} {d : Nat} {A : Ty} : Term Γ d A → Term Γ d A → Prop :=
  ReductionPath Step

private theorem steps_annotatedArg (code : RecursiveAnnotatedNat.Term n d) (typed : code.symbolicCheck = true)
    (args : Fin n → Term Γ d .nat) (index : Fin n) {value : Term Γ d .nat}
    (path : Steps (args index) value) :
    Steps (.annotated code typed args) (.annotated code typed (updateArg args index value)) := by
  have initial : updateArg args index (args index) = args := by
    funext j
    by_cases choice : j = index
    · subst j; simp [updateArg]
    · simp [updateArg, choice]
  have moved := path.lift (fun term => Term.annotated code typed (updateArg args index term)) (by
    intro first last one
    apply ReductionPath.single
    have context := Step.annotatedArg code typed (updateArg args index first) index
      (by simpa [updateArg] using one)
    have updated : updateArg (updateArg args index first) index last =
        updateArg args index last := by
      funext j
      by_cases choice : j = index <;> simp [updateArg, choice]
    rw [updated] at context
    exact context)
  rw [initial] at moved
  exact moved

private theorem steps_annotatedArgs (code : RecursiveAnnotatedNat.Term n d) (typed : code.symbolicCheck = true)
    {left right : Fin n → Term Γ d .nat} (rows : ∀ i, Steps (left i) (right i)) :
    Steps (.annotated code typed left) (.annotated code typed right) := by
  have reduceOver (todo : List (Fin n)) (current : Fin n → Term Γ d .nat)
      (needed : ∀ i, Steps (current i) (right i))
      (fixed : ∀ i ∉ todo, current i = right i) :
      Steps (.annotated code typed current) (.annotated code typed right) := by
    induction todo generalizing current with
    | nil =>
      have agreed : current = right := funext (fun i => fixed i (by simp))
      rw [agreed]
      exact .refl _
    | cons index tail ih =>
      let changed := updateArg current index (right index)
      have one := steps_annotatedArg code typed current index (needed index)
      refine one.trans (ih changed ?_ ?_)
      · intro j
        by_cases choice : j = index
        · subst j
          simpa [changed, updateArg] using ReductionPath.refl (right index)
        · simpa [changed, updateArg, choice] using needed j
      · intro j external
        by_cases choice : j = index
        · subst j; simp [changed, updateArg]
        · simpa [changed, updateArg, choice] using
            fixed j (fun member => (List.mem_cons.mp member).elim choice external)
  exact reduceOver (List.finRange n) left rows (fun i outside => (outside (List.mem_finRange i)).elim)

theorem Step.parallel {first next : Term Γ d A} (move : Step first next) : Parallel first next := by
  induction move with
  | beta body argument => exact .beta (.refl body) (.refl argument)
  | firstCut left right => exact .firstCut right (.refl left)
  | secondCut left right => exact .secondCut left (.refl right)
  | zeroCut atZero method => exact .zeroCut method (.refl atZero)
  | successorCut p atZero method => exact .successorCut (.refl p) (.refl atZero) (.refl method)
  | annotation code checked args => exact .annotation code checked (fun _ => .refl _)
  | lam _ ih => exact .lam ih
  | appFun argument _ ih => exact .app ih (.refl argument)
  | appArg function _ ih => exact .app (.refl function) ih
  | pairLeft right _ ih => exact .pair ih (.refl right)
  | pairRight left _ ih => exact .pair (.refl left) ih
  | firstArg _ ih => exact .first ih
  | secondArg _ ih => exact .second ih
  | succ _ ih => exact .succ ih
  | eliminateInput z m _ ih => exact .eliminate ih (.refl z) (.refl m)
  | eliminateZero n m _ ih => exact .eliminate (.refl n) ih (.refl m)
  | eliminateMethod n z _ ih => exact .eliminate (.refl n) (.refl z) ih
  | annotatedArg code checked args index _ ih =>
    apply Parallel.annotated
    intro position
    by_cases same : position = index
    · subst position
      simpa [updateArg] using ih
    · simpa [updateArg, same] using Parallel.refl (args position)

private theorem steps_app {first next : Term Γ d (.arrow A B)} {a b : Term Γ d A}
    (function : Steps first next) (argument : Steps a b) : Steps (.app first a) (.app next b) :=
  (function.lift (fun f => Term.app f a) (fun step => .single (.appFun a step))).trans
    (argument.lift (Term.app next) (fun step => .single (.appArg next step)))

private theorem steps_eliminate {first next : Term Γ d .nat} {z z' : Term Γ d A}
    {m m' : Term Γ d (.arrow .nat (.arrow A A))}
    (input : Steps first next) (atZero : Steps z z') (method : Steps m m') :
    Steps (.eliminate first z m) (.eliminate next z' m') :=
  (input.lift (fun value => Term.eliminate value z m) (fun step => .single (.eliminateInput z m step))).trans
    ((atZero.lift (fun value => Term.eliminate next value m) (fun step => .single (.eliminateZero next m step))).trans
      (method.lift (Term.eliminate next z') (fun step => .single (.eliminateMethod next z' step))))

theorem Parallel.steps {first next : Term Γ d A} (move : Parallel first next) : Steps first next := by
  induction move with
  | var => exact .refl _
  | lam _ ih => exact ih.lift Term.lam (fun step => .single (.lam step))
  | app _ _ f a => exact steps_app f a
  | beta _ _ b a =>
    exact (steps_app (b.lift Term.lam (fun step => .single (.lam step))) a).trans (.single (.beta _ _))
  | pair _ _ l r =>
    exact (l.lift (fun value => Term.pair value _) (fun move => .single (.pairLeft _ move))).trans
      (r.lift (Term.pair _) (fun move => .single (.pairRight _ move)))
  | first _ ih => exact ih.lift Term.first (fun move => .single (.firstArg move))
  | second _ ih => exact ih.lift Term.second (fun move => .single (.secondArg move))
  | firstCut right _ ih => exact (.single (.firstCut _ right) : Steps _ _).trans ih
  | secondCut left _ ih => exact (.single (.secondCut left _) : Steps _ _).trans ih
  | zero => exact .refl _
  | succ _ ih => exact ih.lift Term.succ (fun step => .single (.succ step))
  | eliminate _ _ _ sn z m => exact steps_eliminate sn z m
  | zeroCut method _ z => exact (.single (.zeroCut _ method) : Steps _ _).trans z
  | successorCut _ _ _ sn z m =>
    exact (steps_eliminate (sn.lift Term.succ (fun step => .single (.succ step))) z m).trans
      (.single (.successorCut _ _ _))
  | annotated code checked _ ih => exact steps_annotatedArgs code checked ih
  | annotation code checked _ ih => exact (steps_annotatedArgs code checked ih).trans (.single (.annotation _ _ _))

/-- Compatible reduction is confluent at every simple result type.
The proof covers overlaps with β, higher-type recursion and reductions
inside the arguments of checked cubical annotations. -/
theorem Steps.confluent {term first next : Term Γ d A} (left : Steps term first) (right : Steps term next) :
    ∃ join, Steps first join ∧ Steps next join := by
  have parallelLeft := left.lift id (fun step => ReductionPath.single step.parallel)
  have parallelRight := right.lift id (fun step => ReductionPath.single step.parallel)
  obtain ⟨join, firstPath, nextPath⟩ :=
    ReductionPath.confluent Parallel.diamond parallelLeft parallelRight
  exact ⟨join, firstPath.lift id Parallel.steps, nextPath.lift id Parallel.steps⟩

end NatCubical.HigherRecursion
