import NatBoundConversion

namespace NatCubical.SimpleFunctions

open BoundSides (CubeSub Profile)

inductive Ty where
  | nat
  | arrow (domain codomain : Ty)

inductive Var : List Ty → Ty → Type
  | here : Var (A :: Γ) A
  | there : Var Γ A → Var (B :: Γ) A

/-- The Nat node imports a certified recursive cubical natural-number
    expression. Its inputs are ordinary typed terms, so they may use
    applications and lambda-bound variables. -/
inductive Term : List Ty → Nat → Ty → Type
  | var : Var Γ A → Term Γ d A
  | lam : Term (A :: Γ) d B → Term Γ d (.arrow A B)
  | app : Term Γ d (.arrow A B) → Term Γ d A → Term Γ d B
  | natOp (code : BoundSides.Expr arity d) : BoundSides.Typed code →
      (Fin arity → Term Γ d .nat) → Term Γ d .nat

abbrev Renaming (Γ Δ : List Ty) := ∀ {A}, Var Γ A → Var Δ A

def Renaming.lift (renameNames : Renaming Γ Δ) : Renaming (A :: Γ) (A :: Δ) :=
  fun {_} name => match name with
    | .here => .here
    | .there old => .there (renameNames old)

def Term.rename (renameNames : Renaming Γ Δ) : Term Γ d A → Term Δ d A
  | .var name => .var (renameNames name)
  | .lam body => .lam (Term.rename (renameNames.lift) body)
  | .app function argument => .app (Term.rename renameNames function) (Term.rename renameNames argument)
  | .natOp code typed arguments =>
    .natOp code typed (fun index => Term.rename renameNames (arguments index))

def Term.weaken (term : Term Γ d A) : Term (B :: Γ) d A :=
  term.rename Var.there

abbrev Environment (Γ Δ : List Ty) (d : Nat) := ∀ {A}, Var Γ A → Term Δ d A

def Environment.lift (environment : Environment Γ Δ d) : Environment (A :: Γ) (A :: Δ) d :=
  fun {_} name => match name with
    | .here => .var .here
    | .there old => (environment old).weaken

def Term.subst (environment : Environment Γ Δ d) : Term Γ d A → Term Δ d A
  | .var name => environment name
  | .lam body => .lam (Term.subst environment.lift body)
  | .app function argument => .app (Term.subst environment function) (Term.subst environment argument)
  | .natOp code typed arguments =>
    .natOp code typed (fun index => Term.subst environment (arguments index))

def Environment.single (argument : Term Γ d A) : Environment (A :: Γ) Γ d :=
  fun {_} name => match name with
    | .here => argument
    | .there old => .var old

/-- The head cut for a lambda. Its variable substitution lifts past
    ordinary binders and acts on every actual Nat input. -/
def beta (body : Term (A :: Γ) d B) (argument : Term Γ d A) : Term Γ d B :=
  body.subst (Environment.single argument)

def Term.reindex (sub : CubeSub d e) : Term Γ d A → Term Γ e A
  | .var name => .var name
  | .lam body => .lam (Term.reindex sub body)
  | .app function argument => .app (Term.reindex sub function) (Term.reindex sub argument)
  | .natOp code typed arguments =>
    .natOp (BoundSides.substituteCube sub code) (typed.substituteCube sub)
      (fun index => Term.reindex sub (arguments index))

theorem Term.reindex_rename (term : Term Γ d A) (names : Renaming Γ Δ) (sub : CubeSub d e) :
    (term.rename names).reindex sub = (term.reindex sub).rename names := by
  induction term generalizing Δ e with
  | var name => rfl
  | lam body ih => simp only [Term.rename, Term.reindex, ih]
  | app function argument functionIH argumentIH =>
    simp only [Term.rename, Term.reindex, functionIH, argumentIH]
  | natOp code typed arguments ih =>
    simp only [Term.rename, Term.reindex, ih]

private theorem Environment.reindex_lift (environment : Environment Γ Δ d) (sub : CubeSub d e) :
    (fun {T} (name : Var (A :: Γ) T) =>
      (environment.lift (A := A) name).reindex sub) =
    (Environment.lift (fun {_} name => (environment name).reindex sub) :
      Environment (A :: Γ) (A :: Δ) e) := by
  funext type name
  cases name with
  | here => rfl
  | there old => exact (environment old).reindex_rename Var.there sub

/-- Ordinary typed substitution commutes literally with arbitrary De
    Morgan reindexing, including the actual inputs of a cubical Nat box. -/
theorem Term.reindex_subst (term : Term Γ d A) (environment : Environment Γ Δ d) (sub : CubeSub d e) :
    (term.subst environment).reindex sub =
      (term.reindex sub).subst (fun {_} name => (environment name).reindex sub) := by
  induction term generalizing Δ e with
  | var name => rfl
  | @lam binder _ _ _ body ih =>
    simp only [Term.subst, Term.reindex, ih]
    rw [Environment.reindex_lift (A := binder) environment sub]
  | app function argument functionIH argumentIH =>
    simp only [Term.subst, Term.reindex, functionIH, argumentIH]
  | natOp code typed arguments ih =>
    simp only [Term.subst, Term.reindex, ih]

private theorem Environment.reindex_single (argument : Term Γ d A) (sub : CubeSub d e) :
    (fun {T} (name : Var (A :: Γ) T) => ((Environment.single argument) name).reindex sub) =
      (Environment.single (argument.reindex sub) : Environment (A :: Γ) Γ e) := by
  funext type name
  cases name <;> rfl

theorem beta_reindex (body : Term (A :: Γ) d B) (argument : Term Γ d A) (sub : CubeSub d e) :
    (beta body argument).reindex sub = beta (body.reindex sub) (argument.reindex sub) := by
  simp only [beta, Term.reindex_subst, Environment.reindex_single]

structure ClosedNat (d : Nat) where
  code : BoundSides.Expr 0 d
  typed : BoundSides.Typed code

private def ClosedNat.apply (code : BoundSides.Expr arity d) (typed : BoundSides.Typed code)
    (arguments : Fin arity → ClosedNat d) : ClosedNat d :=
  ⟨BoundSides.replace (fun index => (arguments index).code) code,
    typed.replaceTerms _ (fun index => (arguments index).typed)⟩

/-- A ground value is a certified closed cubical expression. Higher
    types use ordinary, nondependent functions between values. -/
def Value (dimensions : Nat) : Ty → Type
  | .nat => ClosedNat dimensions
  | .arrow A B => Value dimensions A → Value dimensions B

abbrev Valuation (Γ : List Ty) (d : Nat) := ∀ {A}, Var Γ A → Value d A

def Valuation.extend (values : Valuation Γ d) (argument : Value d A) : Valuation (A :: Γ) d :=
  fun {_} name => match name with
    | .here => argument
    | .there old => values old

def Valuation.empty : Valuation [] d :=
  fun {_} name => nomatch name

def Term.denote (values : Valuation Γ d) : Term Γ d A → Value d A
  | .var name => values name
  | .lam body => fun argument => Term.denote (values.extend argument) body
  | .app function argument => Term.denote values function (Term.denote values argument)
  | .natOp code typed arguments =>
    ClosedNat.apply code typed (fun index => Term.denote values (arguments index))

private theorem Valuation.rename_extend (values : Valuation Δ d) (names : Renaming Γ Δ)
    (argument : Value d A) :
    (fun {T} (name : Var (A :: Γ) T) => (values.extend argument) (names.lift name)) =
      (Valuation.extend (fun {_} name => values (names name)) argument : Valuation (A :: Γ) d) := by
  funext type name
  cases name <;> rfl

theorem Term.denote_rename (term : Term Γ d A) (names : Renaming Γ Δ) (values : Valuation Δ d) :
    (term.rename names).denote values = term.denote (fun {_} name => values (names name)) := by
  induction term generalizing Δ with
  | var name => rfl
  | lam body ih =>
    funext argument
    simp only [Term.rename, Term.denote, ih, Valuation.rename_extend]
  | app function argument functionIH argumentIH =>
    simp only [Term.rename, Term.denote, functionIH, argumentIH]
  | natOp code typed arguments ih =>
    simp only [Term.rename, Term.denote, ih]
    rfl

theorem Term.denote_weaken (term : Term Γ d A) (values : Valuation Γ d) (argument : Value d B) :
    (term.weaken (B := B)).denote (values.extend argument) = term.denote values :=
  term.denote_rename Var.there (values.extend argument)

private theorem Valuation.subst_extend (values : Valuation Δ d) (env : Environment Γ Δ d)
    (argument : Value d A) :
    (fun {T} (name : Var (A :: Γ) T) => (env.lift (A := A) name).denote (values.extend argument)) =
      (Valuation.extend (fun {_} name => (env name).denote values) argument : Valuation (A :: Γ) d) := by
  funext type name
  cases name with
  | here => rfl
  | there old => exact (env old).denote_weaken values argument

theorem Term.denote_subst (term : Term Γ d A) (env : Environment Γ Δ d) (values : Valuation Δ d) :
    (term.subst env).denote values = term.denote (fun {_} name => (env name).denote values) := by
  induction term generalizing Δ with
  | var name => rfl
  | lam body ih =>
    funext argument
    simp only [Term.subst, Term.denote, ih, Valuation.subst_extend]
  | app function argument functionIH argumentIH =>
    simp only [Term.subst, Term.denote, functionIH, argumentIH]
  | natOp code typed arguments ih =>
    simp only [Term.subst, Term.denote, ih]
    rfl

private theorem Valuation.subst_single (values : Valuation Γ d) (argument : Term Γ d A) :
    (fun {T} (name : Var (A :: Γ) T) => ((Environment.single argument) name).denote values) =
      (values.extend (argument.denote values) : Valuation (A :: Γ) d) := by
  funext type name
  cases name <;> rfl

/-- Evaluational beta holds in every valuation, at arbitrary function
    type and with the actual cubical Nat values retained. -/
theorem denote_beta (body : Term (A :: Γ) d B) (argument : Term Γ d A) (values : Valuation Γ d) :
    (Term.app (.lam body) argument).denote values = (beta body argument).denote values := by
  simp only [beta, Term.denote, Term.denote_subst, Valuation.subst_single]

def Term.evalClosedNat (term : Term [] d .nat) : ClosedNat d :=
  term.denote Valuation.empty

def Term.groundNumeral (term : Term [] d .nat) : Nat :=
  BoundSides.readClosed term.evalClosedNat.code

/-- Closed ground computation uses the certified cubical Nat normalizer
    after evaluating all higher-order applications. -/
theorem Term.ground_canonicity (term : Term [] d .nat) (chart : Profile d) :
    BoundSides.chartPreparedValue chart term.evalClosedNat.code = BoundSides.numeral term.groundNumeral :=
  BoundSides.chartPreparedValue_closed chart term.evalClosedNat.typed

theorem Term.ground_equation (term : Term [] d .nat) (chart : Profile d) :
    BoundSides.Eqn chart term.evalClosedNat.code (BoundSides.numeral term.groundNumeral) := by
  have law := BoundSides.chartPreparedValue_sound chart term.evalClosedNat.typed
  rwa [term.ground_canonicity chart] at law

def checkGroundEqn (chart : Profile d) (left right : Term [] d .nat) : Bool :=
  BoundSides.checkEqn chart left.evalClosedNat.code right.evalClosedNat.code

theorem checkGroundEqn_iff (chart : Profile d) (left right : Term [] d .nat) :
    checkGroundEqn chart left right = true ↔
      BoundSides.Eqn chart left.evalClosedNat.code right.evalClosedNat.code :=
  BoundSides.checkEqn_iff chart left.evalClosedNat.typed right.evalClosedNat.typed

/-- The logical relation for reindexing compares the actual closed Nat
    codes by source equality. At arrows it tests related arguments. -/
def ReindexedValue (sub : CubeSub d e) : (A : Ty) → Value d A → Value e A → Prop
  | .nat, left, right => BoundSides.Eqn [] (BoundSides.substituteCube sub left.code) right.code
  | .arrow A B, left, right => ∀ {x : Value d A} {y : Value e A},
    ReindexedValue sub A x y → ReindexedValue sub B (left x) (right y)

private theorem Valuation.extend_reindexed {sub : CubeSub d e} {old : Valuation Γ d}
    {new : Valuation Γ e}
    (related : ∀ {T} (name : Var Γ T), ReindexedValue sub T (old name) (new name))
    {x : Value d A} {y : Value e A} (arguments : ReindexedValue sub A x y) :
    ∀ {T} (name : Var (A :: Γ) T), ReindexedValue sub T ((old.extend x) name) ((new.extend y) name) := by
  intro T name
  cases name with
  | here => exact arguments
  | there older => exact related older

theorem Term.denote_reindex (term : Term Γ d A) (sub : CubeSub d e)
    (old : Valuation Γ d) (new : Valuation Γ e)
    (related : ∀ {T} (name : Var Γ T), ReindexedValue sub T (old name) (new name)) :
    ReindexedValue sub A (term.denote old) ((term.reindex sub).denote new) := by
  induction term generalizing e with
  | var name => exact related name
  | lam body ih =>
    intro x y arguments
    exact ih sub (old.extend x) (new.extend y) (Valuation.extend_reindexed related arguments)
  | app function argument functionIH argumentIH =>
    exact functionIH sub old new related (argumentIH sub old new related)
  | @natOp arity _ _ code typed arguments ih =>
    let inputs (index : Fin arity) := (Term.denote old (arguments index)).code
    let reindexedInputs (index : Fin arity) := (Term.denote new ((arguments index).reindex sub)).code
    change BoundSides.Eqn [] (BoundSides.substituteCube sub (BoundSides.replace inputs code))
      (BoundSides.replace reindexedInputs (BoundSides.substituteCube sub code))
    rw [BoundSides.replace_substituteCube]
    exact BoundSides.mixedEnv_eqn typed sub _ _ (fun index => ih index sub old new related) []

/-- Reindexing either the syntax or its evaluated closed ground code gives
    source-equal results on every target chart. -/
theorem Term.evalClosedNat_reindex (term : Term [] d .nat) (sub : CubeSub d e) (chart : Profile e) :
    BoundSides.Eqn chart (BoundSides.substituteCube sub term.evalClosedNat.code)
      (term.reindex sub).evalClosedNat.code := by
  have actual : BoundSides.Eqn [] (BoundSides.substituteCube sub term.evalClosedNat.code)
      (term.reindex sub).evalClosedNat.code :=
    term.denote_reindex sub Valuation.empty Valuation.empty (fun {_} name => nomatch name)
  exact actual.restrict (BoundSides.covers_empty chart)

theorem Term.groundNumeral_reindex (term : Term [] d .nat) (sub : CubeSub d e) :
    (term.reindex sub).groundNumeral = term.groundNumeral := by
  have readback := (term.evalClosedNat_reindex sub []).readNat (by simp [CCHMGeometry.Consistent, BoundSides.signed])
    Fin.elim0
  exact readback.symm.trans (BoundSides.readNat_substituteCube Fin.elim0 term.evalClosedNat.code sub)

def natVar : {arity : Nat} → Fin arity → Var (List.replicate arity .nat) .nat
  | 0, name => Fin.elim0 name
  | _+1, name => Fin.cases .here (fun earlier => .there (natVar earlier)) name

/-- The old finite Nat context embeds in the ordinary typed context. -/
def embedNat (code : BoundSides.Expr arity d) (typed : BoundSides.Typed code) :
    Term (List.replicate arity .nat) d .nat :=
  .natOp code typed (fun index => .var (natVar index))

theorem embedNat_reindex (code : BoundSides.Expr arity d) (typed : BoundSides.Typed code)
    (sub : CubeSub d e) :
    (embedNat code typed).reindex sub = embedNat (BoundSides.substituteCube sub code) (typed.substituteCube sub) :=
  rfl

theorem embedNat_denote (code : BoundSides.Expr arity d) (typed : BoundSides.Typed code)
    (values : Valuation (List.replicate arity .nat) d) :
    ((embedNat code typed).denote values).code =
      BoundSides.replace (fun index => (values (natVar index)).code) code :=
  rfl

section Examples

private def twice (d : Nat) :
    Term [] d (.arrow (.arrow .nat .nat) (.arrow .nat .nat)) :=
  .lam (.lam (.app (.var (.there .here)) (.app (.var (.there .here)) (.var .here))))

private def increment (d : Nat) : Term [] d (.arrow .nat .nat) :=
  .lam (.natOp (BoundSides.Expr.succ (.var 0) : BoundSides.Expr 1 d)
    (.succ (.var 0)) (fun _ => .var .here))

private def zeroTerm (d : Nat) : Term [] d .nat :=
  .natOp (BoundSides.Expr.zero : BoundSides.Expr 0 d) .zero Fin.elim0

private def movingLine : BoundSides.Expr 1 2 :=
  .box (.var 0) (.cons [(0, true)] (.var 0) .empty)

private theorem movingLine_typed : BoundSides.Typed movingLine :=
  BoundSides.Typed.singletonBox [(0, true)] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private def capBox : BoundSides.Expr 1 1 :=
  .box (.var 0) .empty

private theorem capBox_typed : BoundSides.Typed capBox := by
  refine .box (.var 0) ?_ ?_ ?_ ?_ ?_
  all_goals intro _ member; cases member

private def movingBox : BoundSides.Expr 1 1 :=
  .box capBox (.cons [(0, true)] movingLine .empty)

private theorem movingBox_typed : BoundSides.Typed movingBox :=
  BoundSides.Typed.singletonBox [(0, true)] capBox_typed movingLine_typed
    (movingLine_typed.substitute (BoundSides.Sub.close false))
    (movingLine_typed.substitute (BoundSides.Sub.close true)) (.refl capBox_typed)

-- The argument to the moving cubical box applies a lambda that takes
-- a function twice. Both layers are evaluated before ground conversion.
private def higherOrderBox : Term [] 1 .nat :=
  .natOp movingBox movingBox_typed (fun _ =>
    .app (.app (twice 1) (increment 1)) (zeroTerm 1))

example : higherOrderBox.groundNumeral = 2 := rfl

example : BoundSides.Eqn [(0, true)] higherOrderBox.evalClosedNat.code (BoundSides.numeral 2) :=
  higherOrderBox.ground_equation [(0, true)]

-- The inserted open argument stays free under the inner lambda.
example (d : Nat) :
    beta (.lam (.var (.there .here)) : Term [.nat, .nat] d (.arrow .nat .nat))
      (.var .here) = .lam (.var (.there .here)) := rfl

private def splitByJoin : CubeSub 1 2 :=
  fun _ => .join (.literal 0 true) (.literal 1 true)

example : BoundSides.Eqn [(1, true)] (BoundSides.substituteCube splitByJoin higherOrderBox.evalClosedNat.code)
    (higherOrderBox.reindex splitByJoin).evalClosedNat.code :=
  higherOrderBox.evalClosedNat_reindex splitByJoin [(1, true)]

end Examples

end NatCubical.SimpleFunctions
