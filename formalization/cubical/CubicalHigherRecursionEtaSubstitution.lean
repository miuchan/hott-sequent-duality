import CubicalHigherRecursionCode

namespace NatCubical.HigherRecursion

open SimpleFunctions (ReductionPath)

abbrev StepsWithEta {Γ : List Ty} {d : Nat} {A : Ty} : Term Γ d A → Term Γ d A → Prop :=
  ReductionPath StepWithEta

private theorem Environment.lift_renaming (names : Renaming Γ Δ) (A : Ty) (d : Nat) :
    (fun {T} (name : Var (A :: Γ) T) => (.var (names.lift name) : Term (A :: Δ) d T)) =
      (Environment.lift (fun {_} name => .var (names name)) : Environment (A :: Γ) (A :: Δ) d) := by
  funext T name
  cases name <;> rfl

private theorem Term.rename_as_subst (term : Term Γ d A) (names : Renaming Γ Δ) :
    term.rename names = term.subst (fun {_} name => .var (names name)) := by
  induction term generalizing Δ with
  | var => rfl
  | lam body ih => simp only [Term.rename, Term.subst, ih, Environment.lift_renaming]
  | app _ _ functionIH argumentIH => simp only [Term.rename, Term.subst, functionIH, argumentIH]
  | pair _ _ leftIH rightIH => simp only [Term.rename, Term.subst, leftIH, rightIH]
  | first _ ih => simp only [Term.rename, Term.subst, ih]
  | second _ ih => simp only [Term.rename, Term.subst, ih]
  | zero => rfl
  | succ _ ih => simp only [Term.rename, Term.subst, ih]
  | eliminate _ _ _ inputIH zeroIH methodIH => simp only [Term.rename, Term.subst, inputIH, zeroIH, methodIH]
  | annotated _ _ _ ih => simp only [Term.rename, Term.subst, ih]

private theorem updateArg_subst (args : Fin arity → Term Γ d .nat) (index : Fin arity)
    (value : Term Γ d .nat) (env : Environment Γ Δ d) :
    (fun i => (updateArg args index value i).subst env) =
      updateArg (fun i => (args i).subst env) index (value.subst env) := by
  funext i
  by_cases equal : i = index <;> simp [updateArg, equal]

theorem Step.subst {first next : Term Γ d A} (move : Step first next) (env : Environment Γ Δ d) :
    Step (first.subst env) (next.subst env) := by
  induction move generalizing Δ with
  | beta body argument =>
    rw [beta_subst]
    exact .beta (body.subst env.lift) (argument.subst env)
  | firstCut left right => exact .firstCut (left.subst env) (right.subst env)
  | secondCut left right => exact .secondCut (left.subst env) (right.subst env)
  | zeroCut atZero method => exact .zeroCut (atZero.subst env) (method.subst env)
  | successorCut pred atZero method => exact .successorCut (pred.subst env) (atZero.subst env) (method.subst env)
  | annotation code checked args =>
    rw [Term.ofAffine_subst]
    exact .annotation code checked _
  | lam _ ih => exact .lam (ih env.lift)
  | appFun argument _ ih => exact .appFun (argument.subst env) (ih env)
  | appArg function _ ih => exact .appArg (function.subst env) (ih env)
  | pairLeft right _ ih => exact .pairLeft (right.subst env) (ih env)
  | pairRight left _ ih => exact .pairRight (left.subst env) (ih env)
  | firstArg _ ih => exact .firstArg (ih env)
  | secondArg _ ih => exact .secondArg (ih env)
  | succ _ ih => exact .succ (ih env)
  | eliminateInput atZero method _ ih => exact .eliminateInput (atZero.subst env) (method.subst env) (ih env)
  | eliminateZero input method _ ih => exact .eliminateZero (input.subst env) (method.subst env) (ih env)
  | eliminateMethod input atZero _ ih => exact .eliminateMethod (input.subst env) (atZero.subst env) (ih env)
  | annotatedArg code checked args index _ ih =>
    simp only [Term.subst, updateArg_subst]
    exact .annotatedArg code checked _ index (ih env)

theorem EtaStep.subst {first next : Term Γ d A} (move : EtaStep first next) (env : Environment Γ Δ d) :
    EtaStep (first.subst env) (next.subst env) := by
  induction move generalizing Δ with
  | function term =>
    simp only [Term.subst, Term.subst_weaken]
    exact .function (term.subst env)
  | product term => exact .product (term.subst env)
  | lam _ ih => exact .lam (ih env.lift)
  | appFun argument _ ih => exact .appFun (argument.subst env) (ih env)
  | appArg function _ ih => exact .appArg (function.subst env) (ih env)
  | pairLeft right _ ih => exact .pairLeft (right.subst env) (ih env)
  | pairRight left _ ih => exact .pairRight (left.subst env) (ih env)
  | firstArg _ ih => exact .firstArg (ih env)
  | secondArg _ ih => exact .secondArg (ih env)
  | succ _ ih => exact .succ (ih env)
  | eliminateInput atZero method _ ih => exact .eliminateInput (atZero.subst env) (method.subst env) (ih env)
  | eliminateZero input method _ ih => exact .eliminateZero (input.subst env) (method.subst env) (ih env)
  | eliminateMethod input atZero _ ih => exact .eliminateMethod (input.subst env) (atZero.subst env) (ih env)
  | annotatedArg code checked args index _ ih =>
    simp only [Term.subst, updateArg_subst]
    exact .annotatedArg code checked _ index (ih env)

theorem StepWithEta.subst {first next : Term Γ d A} (move : StepWithEta first next) (env : Environment Γ Δ d) :
    StepWithEta (first.subst env) (next.subst env) :=
  move.elim (fun cut => .inl (cut.subst env)) (fun eta => .inr (eta.subst env))

theorem StepWithEta.rename {first next : Term Γ d A} (move : StepWithEta first next) (names : Renaming Γ Δ) :
    StepWithEta (first.rename names) (next.rename names) := by
  rw [Term.rename_as_subst, Term.rename_as_subst]
  exact move.subst (fun {_} name => .var (names name))

theorem StepsWithEta.rename {first next : Term Γ d A} (path : StepsWithEta first next) (names : Renaming Γ Δ) :
    StepsWithEta (first.rename names) (next.rename names) :=
  path.lift (Term.rename names) fun move => .single (StepWithEta.rename move names)

theorem StepsWithEta.subst {first next : Term Γ d A} (path : StepsWithEta first next) (env : Environment Γ Δ d) :
    StepsWithEta (first.subst env) (next.subst env) :=
  path.lift (Term.subst env) fun move => .single (StepWithEta.subst move env)

theorem StepWithEta.lam {first next : Term (B :: Γ) d A} (move : StepWithEta first next) :
    StepWithEta (.lam first) (.lam next) :=
  move.elim (fun cut => .inl (.lam cut)) (fun eta => .inr (.lam eta))

theorem StepWithEta.appFun (argument : Term Γ d B) {first next : Term Γ d (.arrow B A)} (move : StepWithEta first next) :
    StepWithEta (.app first argument) (.app next argument) :=
  move.elim (fun cut => .inl (.appFun argument cut)) (fun eta => .inr (.appFun argument eta))

theorem StepWithEta.appArg (function : Term Γ d (.arrow B A)) {first next : Term Γ d B} (move : StepWithEta first next) :
    StepWithEta (.app function first) (.app function next) :=
  move.elim (fun cut => .inl (.appArg function cut)) (fun eta => .inr (.appArg function eta))

theorem StepWithEta.pairLeft (right : Term Γ d B) {first next : Term Γ d A} (move : StepWithEta first next) :
    StepWithEta (.pair first right) (.pair next right) :=
  move.elim (fun cut => .inl (.pairLeft right cut)) (fun eta => .inr (.pairLeft right eta))

theorem StepWithEta.pairRight (left : Term Γ d A) {first next : Term Γ d B} (move : StepWithEta first next) :
    StepWithEta (.pair left first) (.pair left next) :=
  move.elim (fun cut => .inl (.pairRight left cut)) (fun eta => .inr (.pairRight left eta))

theorem StepWithEta.firstArg {first next : Term Γ d (.product A B)} (move : StepWithEta first next) :
    StepWithEta (.first first) (.first next) :=
  move.elim (fun cut => .inl (.firstArg cut)) (fun eta => .inr (.firstArg eta))

theorem StepWithEta.secondArg {first next : Term Γ d (.product A B)} (move : StepWithEta first next) :
    StepWithEta (.second first) (.second next) :=
  move.elim (fun cut => .inl (.secondArg cut)) (fun eta => .inr (.secondArg eta))

theorem StepWithEta.succ {first next : Term Γ d .nat} (move : StepWithEta first next) :
    StepWithEta (.succ first) (.succ next) :=
  move.elim (fun cut => .inl (.succ cut)) (fun eta => .inr (.succ eta))

theorem StepWithEta.eliminateInput (atZero : Term Γ d A) (method : Term Γ d (.arrow .nat (.arrow A A)))
    {first next : Term Γ d .nat} (move : StepWithEta first next) :
    StepWithEta (.eliminate first atZero method) (.eliminate next atZero method) :=
  move.elim (fun cut => .inl (.eliminateInput atZero method cut)) (fun eta => .inr (.eliminateInput atZero method eta))

theorem StepWithEta.eliminateZero (input : Term Γ d .nat) (method : Term Γ d (.arrow .nat (.arrow A A)))
    {first next : Term Γ d A} (move : StepWithEta first next) :
    StepWithEta (.eliminate input first method) (.eliminate input next method) :=
  move.elim (fun cut => .inl (.eliminateZero input method cut)) (fun eta => .inr (.eliminateZero input method eta))

theorem StepWithEta.eliminateMethod (input : Term Γ d .nat) (atZero : Term Γ d A)
    {first next : Term Γ d (.arrow .nat (.arrow A A))} (move : StepWithEta first next) :
    StepWithEta (.eliminate input atZero first) (.eliminate input atZero next) :=
  move.elim (fun cut => .inl (.eliminateMethod input atZero cut)) (fun eta => .inr (.eliminateMethod input atZero eta))

theorem StepWithEta.annotatedArg (code : Glue.Sections.RecursiveAnnotatedNat.Term arity d)
    (checked : code.symbolicCheck = true) (args : Fin arity → Term Γ d .nat) (index : Fin arity)
    {next : Term Γ d .nat} (move : StepWithEta (args index) next) :
    StepWithEta (.annotated code checked args) (.annotated code checked (updateArg args index next)) :=
  move.elim (fun cut => .inl (.annotatedArg code checked args index cut))
    (fun eta => .inr (.annotatedArg code checked args index eta))

theorem StepsWithEta.annotatedArg (code : Glue.Sections.RecursiveAnnotatedNat.Term arity d)
    (checked : code.symbolicCheck = true) (args : Fin arity → Term Γ d .nat) (index : Fin arity)
    {next : Term Γ d .nat} (path : StepsWithEta (args index) next) :
    StepsWithEta (.annotated code checked args) (.annotated code checked (updateArg args index next)) := by
  have same : updateArg args index (args index) = args := by
    funext j
    by_cases equal : j = index <;> simp [updateArg, equal]
  have lifted := path.lift (fun value => Term.annotated code checked (updateArg args index value)) (by
    intro left right move
    have step := StepWithEta.annotatedArg code checked (updateArg args index left) index
      (show StepWithEta (updateArg args index left index) right by simpa [updateArg] using move)
    have update : updateArg (updateArg args index left) index right = updateArg args index right := by
      funext j
      by_cases equal : j = index <;> simp [updateArg, equal]
    rw [update] at step
    exact ReductionPath.single step)
  rw [same] at lifted
  exact lifted

theorem StepsWithEta.annotatedArgs (code : Glue.Sections.RecursiveAnnotatedNat.Term arity d)
    (checked : code.symbolicCheck = true) {first next : Fin arity → Term Γ d .nat}
    (entries : ∀ i, StepsWithEta (first i) (next i)) :
    StepsWithEta (.annotated code checked first) (.annotated code checked next) := by
  suffices reduce : ∀ (todo : List (Fin arity)) (start : Fin arity → Term Γ d .nat),
      (∀ i, StepsWithEta (start i) (next i)) →
      (∀ i ∉ todo, start i = next i) →
      StepsWithEta (.annotated code checked start) (.annotated code checked next) from
    reduce (List.finRange arity) first entries (fun i absent => (absent (List.mem_finRange i)).elim)
  intro todo
  induction todo with
  | nil =>
    intro start entries fixed
    rw [show start = next by funext i; exact fixed i (by simp)]
    exact .refl _
  | cons index tail ih =>
    intro start entries fixed
    let changed := updateArg start index (next index)
    refine (StepsWithEta.annotatedArg code checked start index (entries index)).trans (ih changed ?_ ?_)
    · intro j
      by_cases equal : j = index
      · subst j
        simpa [changed, updateArg] using ReductionPath.refl (next index)
      · simpa [changed, updateArg, equal] using entries j
    · intro j absent
      by_cases equal : j = index
      · subst j
        simp [changed, updateArg]
      · simpa [changed, updateArg, equal] using
          fixed j (fun member => (List.mem_cons.mp member).elim equal absent)

private theorem Environment.lift_paths {first next : Environment Γ Δ d}
    (entries : ∀ {T} (name : Var Γ T), StepsWithEta (first name) (next name)) (A : Ty) :
    ∀ {T} (name : Var (A :: Γ) T), StepsWithEta (first.lift name) (next.lift name) := by
  intro T name
  cases name with
  | here => exact .refl _
  | there old => exact StepsWithEta.rename (entries old) Var.there

theorem StepsWithEta.subst_arguments (term : Term Γ d A) (first next : Environment Γ Δ d)
    (entries : ∀ {T} (name : Var Γ T), StepsWithEta (first name) (next name)) :
    StepsWithEta (term.subst first) (term.subst next) := by
  induction term generalizing Δ with
  | var name => exact entries name
  | lam body ih =>
    exact (ih first.lift next.lift (Environment.lift_paths entries _)).lift Term.lam
      fun step => .single (StepWithEta.lam step)
  | app function argument fIH aIH =>
    exact ((fIH first next entries).lift (fun f => Term.app f (argument.subst first))
      fun step => .single (StepWithEta.appFun _ step)).trans
      ((aIH first next entries).lift (Term.app (function.subst next))
        fun step => .single (StepWithEta.appArg _ step))
  | pair left right lIH rIH =>
    exact ((lIH first next entries).lift (fun l => Term.pair l (right.subst first))
      fun step => .single (StepWithEta.pairLeft _ step)).trans
      ((rIH first next entries).lift (Term.pair (left.subst next))
        fun step => .single (StepWithEta.pairRight _ step))
  | first value ih => exact (ih first next entries).lift Term.first fun step => .single (StepWithEta.firstArg step)
  | second value ih => exact (ih first next entries).lift Term.second fun step => .single (StepWithEta.secondArg step)
  | zero => exact .refl _
  | succ child ih => exact (ih first next entries).lift Term.succ fun step => .single (StepWithEta.succ step)
  | eliminate input atZero method inputIH zeroIH methodIH =>
    exact ((inputIH first next entries).lift (fun n => Term.eliminate n (atZero.subst first) (method.subst first))
      (fun step => .single (StepWithEta.eliminateInput _ _ step))).trans
      (((zeroIH first next entries).lift (fun z => Term.eliminate (input.subst next) z (method.subst first))
        (fun step => .single (StepWithEta.eliminateZero _ _ step))).trans
        ((methodIH first next entries).lift (Term.eliminate (input.subst next) (atZero.subst next))
          (fun step => .single (StepWithEta.eliminateMethod _ _ step))))
  | annotated code checked args ih =>
    exact StepsWithEta.annotatedArgs code checked fun i => ih i first next entries

theorem StepsWithEta.beta_argument {argument next : Term Γ d A}
    (body : Term (A :: Γ) d B) (path : StepsWithEta argument next) :
    StepsWithEta (beta body argument) (beta body next) :=
  StepsWithEta.subst_arguments body (Environment.single argument) (Environment.single next) fun name => by
    cases name with
    | here => exact path
    | there _ => exact .refl _

end NatCubical.HigherRecursion
