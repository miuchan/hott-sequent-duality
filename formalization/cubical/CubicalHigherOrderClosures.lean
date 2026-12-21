import CubicalOpenPiAbstraction

namespace NatCubical.Glue.Sections.HigherOrderClosures

open BoundSides (CubeSub)
open ComposedKanInference (Family)
open ComposedKanInference.NestedSystems.OpenPrograms (Environment OpenExpr)
open FaithfulCodeQuotient (Code)

inductive TypeExpr : Type 1
  | atom : Family → TypeExpr
  | arrow : TypeExpr → TypeExpr → TypeExpr

/-- Higher-order values are closures, executed on an incoming signed
cube with the actual argument in its extended environment. Atomic
observations use the existing faithful code quotient. -/
def Value : TypeExpr → Nat → Type
  | .atom family, d => Code family.codes.language d
  | .arrow a b, d => ∀ {e}, CubeSub d e → Value a e → Option (Value b e)

namespace Value

def restrict : {type : TypeExpr} → {d e : Nat} → Value type d → CubeSub d e → Value type e
  | .atom family, _, _, written, sub => (FaithfulCodeQuotient.family family).codes.rename written sub
  | .arrow _ _, _, _, function, sub => fun next arg => function (sub.thenDo next) arg

theorem restrict_identity {type : TypeExpr} {d : Nat} (value : Value type d) :
    restrict value CubeSub.identity = value := by
  cases type with
  | atom family =>
    apply FaithfulCodeQuotient.denote_injective family.codes.language
    exact ((FaithfulCodeQuotient.family family).codes.rename_denote value CubeSub.identity).trans
      (family.type.family.total.identity _)
  | arrow a b =>
    funext e probe arg
    change value (CubeSub.identity.thenDo probe) arg = _
    rw [cube_left_identity]

theorem restrict_compose {type : TypeExpr} {d e f : Nat} (value : Value type d)
    (first : CubeSub d e) (next : CubeSub e f) :
    restrict (restrict value first) next = restrict value (first.thenDo next) := by
  cases type with
  | atom family =>
    apply FaithfulCodeQuotient.denote_injective family.codes.language
    let codes := (FaithfulCodeQuotient.family family).codes
    change codes.denote (codes.rename (codes.rename value first) next) =
      codes.denote (codes.rename value (first.thenDo next))
    exact (codes.rename_denote (codes.rename value first) next).trans
      ((congrArg (fun member => family.type.family.total.restrict member next)
        (codes.rename_denote value first)).trans
          ((family.type.family.total.compose _ first next).trans (codes.rename_denote value (first.thenDo next)).symm))
  | arrow a b =>
    funext g probe arg
    change value (first.thenDo (next.thenDo probe)) arg = value ((first.thenDo next).thenDo probe) arg
    rw [cube_compose]

def call {a b : TypeExpr} {d : Nat} (function : Value (.arrow a b) d) (argument : Value a d) :
    Option (Value b d) :=
  function CubeSub.identity argument

end Value

inductive Variable : List TypeExpr → TypeExpr → Type 1
  | here : Variable (a :: Γ) a
  | there : Variable Γ a → Variable (b :: Γ) a

abbrev Values (Γ : List TypeExpr) (d : Nat) : Type 1 := {type : TypeExpr} → Variable Γ type → Value type d

namespace Values

def extend (env : Values Γ d) (head : Value type d) : Values (type :: Γ) d :=
  fun {_} index => match index with
  | .here => head
  | .there old => env old

def restrict (env : Values Γ d) (sub : CubeSub d e) : Values Γ e :=
  fun {_} index => Value.restrict (env index) sub

theorem restrict_identity (env : Values Γ d) :
    (restrict env (CubeSub.identity : CubeSub d d) : Values Γ d) = @env := by
  funext ty index
  exact Value.restrict_identity (env index)

theorem restrict_compose (env : Values Γ d) (sub : CubeSub d e) (next : CubeSub e f) :
    (restrict (restrict env sub) next : Values Γ f) = (restrict env (sub.thenDo next) : Values Γ f) := by
  funext ty index
  exact Value.restrict_compose (env index) sub next

end Values

/-- A native rule sees only the inspected base operands. Capturing
higher-order arguments never replaces a native subterm by an unknown
semantic function or requires equality of semantic functions. -/
abbrev QuotedContext (Δ : List Family) : List Family := Δ.map FaithfulCodeQuotient.family

def NativeValues : List Family → Nat → Type
  | [], _ => Unit
  | family :: rest, d => Value (.atom family) d × NativeValues rest d

def NativeValues.environment : {Δ : List Family} → NativeValues Δ d → Environment (QuotedContext Δ) d
  | [], _ => fun name => nomatch name
  | _ :: _, values => Environment.extend (NativeValues.environment values.2) (.ordinary (.given values.1))

mutual

inductive Term : List TypeExpr → TypeExpr → Nat → Type 1
  | var : Variable Γ type → Term Γ type d
  | stored : Value type d → Term Γ type d
  | lambda : Term (a :: Γ) b d → Term Γ (.arrow a b) d
  | apply : Term Γ (.arrow a b) d → Term Γ a d → Term Γ b d
  | cut : Term Γ a d → Term (a :: Γ) b d → Term Γ b d
  | native : OpenExpr (QuotedContext Δ) (FaithfulCodeQuotient.family family) d →
      Arguments Γ Δ d → Term Γ (.atom family) d

inductive Arguments : List TypeExpr → List Family → Nat → Type 1
  | nil : Arguments Γ [] d
  | cons : Term Γ (.atom family) d → Arguments Γ Δ d → Arguments Γ (family :: Δ) d

end

namespace Term

def ofNative (term : OpenExpr Δ family d) (inputs : Arguments Γ Δ d) : Term Γ (.atom family) d :=
  .native (FaithfulCodeQuotient.quoteOpen term) inputs

def ofCode (written : family.Code d) : Term Γ (.atom family) d :=
  .stored (FaithfulCodeQuotient.quote family.codes.language written)

private def nativeRead (term : OpenExpr (QuotedContext Δ) (FaithfulCodeQuotient.family family) d)
    (sub : CubeSub d e) (values : NativeValues Δ e) : Option (Value (.atom family) e) :=
  (term.reindex sub).inferAt values.environment CubeSub.identity

end Term

mutual

def Term.eval : {Γ : List TypeExpr} → {ty : TypeExpr} → {d e : Nat} →
    Term Γ ty d → CubeSub d e → Values Γ e → Option (Value ty e)
  | _, _, _, _, .var name, _, env => some (env name)
  | _, _, _, _, .stored value, sub, _ => some (Value.restrict value sub)
  | _, _, _, _, .lambda body, sub, env => some fun next arg =>
      Term.eval body (sub.thenDo next) (Values.extend (Values.restrict env next) arg)
  | _, _, _, _, .apply first next, sub, env => do
      let function ← Term.eval first sub env
      let argument ← Term.eval next sub env
      Value.call function argument
  | _, _, _, _, .cut arg body, sub, env => do
      let actual ← Term.eval arg sub env
      Term.eval body sub (Values.extend env actual)
  | _, _, _, _, .native term inputs, sub, env =>
      (Arguments.eval inputs sub env).bind (Term.nativeRead term sub)

def Arguments.eval : {Γ : List TypeExpr} → {Δ : List Family} → {d e : Nat} →
    Arguments Γ Δ d → CubeSub d e → Values Γ e → Option (NativeValues Δ e)
  | _, _, _, _, .nil, _, _ => some ()
  | _, _, _, _, .cons first rest, sub, env => do
      let value ← Term.eval first sub env
      let values ← Arguments.eval rest sub env
      return (value, values)

end

namespace Term

/-- An ordinary β cut shares the actual function or native argument.
The equality includes failure of the strict argument evaluation. -/
theorem beta (body : Term (a :: Γ) b d) (argument : Term Γ a d) (sub : CubeSub d e)
    (env : Values Γ e) : (Term.apply (.lambda body) argument).eval sub env =
      (Term.cut argument body).eval sub env := by
  unfold eval
  cases seen : argument.eval sub env with
  | none => rfl
  | some value =>
    change body.eval (sub.thenDo CubeSub.identity) (Values.extend (Values.restrict env CubeSub.identity) value) =
      body.eval sub (Values.extend env value)
    rw [cube_right_identity, Values.restrict_identity]

end Term

mutual

def Term.reindex : {Γ : List TypeExpr} → {ty : TypeExpr} → {d e : Nat} →
    Term Γ ty d → CubeSub d e → Term Γ ty e
  | _, _, _, _, .var name, _ => .var name
  | _, _, _, _, .stored value, sub => .stored (Value.restrict value sub)
  | _, _, _, _, .lambda body, sub => .lambda (body.reindex sub)
  | _, _, _, _, .apply fn arg, sub => .apply (fn.reindex sub) (arg.reindex sub)
  | _, _, _, _, .cut arg body, sub => .cut (arg.reindex sub) (body.reindex sub)
  | _, _, _, _, .native term inputs, sub => .native (term.reindex sub) (inputs.reindex sub)

def Arguments.reindex : {Γ : List TypeExpr} → {Δ : List Family} → {d e : Nat} →
    Arguments Γ Δ d → CubeSub d e → Arguments Γ Δ e
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons first rest, sub => .cons (first.reindex sub) (rest.reindex sub)

end

private theorem sameAtomCode {family : Family} {d : Nat}
    {first next : Option (Value (.atom family) d)}
    (observed : first.map (FaithfulCodeQuotient.family family).codes.denote =
      next.map (FaithfulCodeQuotient.family family).codes.denote) : first = next := by
  cases first with
  | none =>
    cases next
    · rfl
    · cases observed
  | some first =>
    cases next with
    | none => contradiction
    | some next =>
      exact congrArg some (FaithfulCodeQuotient.denote_injective family.codes.language (Option.some.inj observed))

private theorem nativeRead_reindex
    (term : OpenExpr (QuotedContext Δ) (FaithfulCodeQuotient.family family) d)
    (first : CubeSub d e) (next : CubeSub e f) (values : NativeValues Δ f) :
    Term.nativeRead (term.reindex first) next values = Term.nativeRead term (first.thenDo next) values :=
  sameAtomCode ((term.reindex_compose first next).observe values.environment CubeSub.identity)

mutual

theorem Term.eval_reindex : {Γ : List TypeExpr} → {ty : TypeExpr} → {d e f : Nat} →
    (term : Term Γ ty d) → (sub : CubeSub d e) → (probe : CubeSub e f) → (env : Values Γ f) →
    (term.reindex sub).eval probe env = term.eval (sub.thenDo probe) env
  | _, _, _, _, _, .var _, _, _, _ => rfl
  | _, _, _, _, _, .stored value, sub, probe, _ => congrArg some (Value.restrict_compose value sub probe)
  | _, _, _, _, _, .lambda body, sub, probe, env => by
    apply congrArg some
    funext g next argument
    change (body.reindex sub).eval (probe.thenDo next) (Values.extend (Values.restrict env next) argument) = _
    rw [body.eval_reindex, ← cube_compose]
  | _, _, _, _, _, .apply fn arg, sub, probe, env => by
    simp only [Term.reindex, Term.eval, fn.eval_reindex sub probe env, arg.eval_reindex sub probe env]
  | _, _, _, _, _, .cut arg body, sub, probe, env => by
    simp only [Term.reindex, Term.eval, arg.eval_reindex sub probe env, body.eval_reindex]
  | _, _, _, _, _, .native term inputs, sub, probe, env => by
    simp only [Term.reindex, Term.eval, inputs.eval_reindex sub probe env]
    apply congrArg ((inputs.eval (sub.thenDo probe) env).bind ·)
    funext values
    exact nativeRead_reindex term sub probe values

theorem Arguments.eval_reindex : {Γ : List TypeExpr} → {Δ : List Family} → {d e f : Nat} →
    (args : Arguments Γ Δ d) → (sub : CubeSub d e) → (probe : CubeSub e f) → (env : Values Γ f) →
    (args.reindex sub).eval probe env = args.eval (sub.thenDo probe) env
  | _, _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, _, .cons first rest, sub, probe, env => by
    simp only [Arguments.reindex, Arguments.eval,
      first.eval_reindex sub probe env, rest.eval_reindex sub probe env]
    rfl

end

/-- Substitution installs variables or already computed values into
typed closures. Arbitrary programs are first evaluated by a strict cut. -/
inductive Binding : List TypeExpr → TypeExpr → Nat → Type 1
  | variableRef : Variable Γ ty → Binding Γ ty d
  | value : Value ty d → Binding Γ ty d

namespace Binding

def term : Binding Γ ty d → Term Γ ty d
  | .variableRef name => .var name
  | .value actual => .stored actual

def weaken : Binding Γ ty d → Binding (binder :: Γ) ty d
  | .variableRef name => .variableRef (.there name)
  | .value actual => .value actual

def read (binding : Binding Γ ty d) (sub : CubeSub d e) (env : Values Γ e) : Value ty e :=
  match binding with
  | .variableRef name => env name
  | .value actual => actual.restrict sub

theorem read_restrict (binding : Binding Γ ty d) (sub : CubeSub d e) (probe : CubeSub e f)
    (env : Values Γ e) :
    binding.read (sub.thenDo probe) (Values.restrict env probe) = (binding.read sub env).restrict probe := by
  cases binding with
  | variableRef _ => rfl
  | value actual => exact (Value.restrict_compose actual sub probe).symm

theorem read_term (binding : Binding Γ ty d) (sub : CubeSub d e) (env : Values Γ e) :
    binding.term.eval sub env = some (binding.read sub env) := by
  cases binding <;> rfl

end Binding

abbrev Substitution (Γ Δ : List TypeExpr) (d : Nat) : Type 1 :=
  {ty : TypeExpr} → Variable Γ ty → Binding Δ ty d

namespace Substitution

def lift (substitution : Substitution Γ Δ d) (binder : TypeExpr) : Substitution (binder :: Γ) (binder :: Δ) d :=
  fun {_} name => match name with
  | .here => .variableRef .here
  | .there old => (substitution old).weaken

def single (value : Value binder d) : Substitution (binder :: Γ) Γ d :=
  fun {_} name => match name with
  | .here => .value value
  | .there old => .variableRef old

def read (substitution : Substitution Γ Δ d) (sub : CubeSub d e) (env : Values Δ e) : Values Γ e :=
  fun {_} name => (substitution name).read sub env

theorem read_lift (substitution : Substitution Γ Δ d) (sub : CubeSub d e) (env : Values Δ e)
    (value : Value binder e) :
    (read (lift substitution binder) sub (Values.extend env value) : Values (binder :: Γ) e) =
      (Values.extend (read substitution sub env) value : Values (binder :: Γ) e) := by
  funext ty name
  cases name with
  | here => rfl
  | there old =>
    change ((substitution old).weaken).read sub (Values.extend env value) = (substitution old).read sub env
    cases substitution old <;> rfl

theorem read_restrict (substitution : Substitution Γ Δ d) (sub : CubeSub d e) (probe : CubeSub e f)
    (env : Values Δ e) :
    (read substitution (sub.thenDo probe) (Values.restrict env probe) : Values Γ f) =
      (Values.restrict (read substitution sub env) probe : Values Γ f) := by
  funext ty name
  exact (substitution name).read_restrict sub probe env

theorem read_single (value : Value binder d) (sub : CubeSub d e) (env : Values Γ e) :
    (read (single value) sub env : Values (binder :: Γ) e) =
      (Values.extend env (value.restrict sub) : Values (binder :: Γ) e) := by
  funext ty name
  cases name <;> rfl

end Substitution

mutual

def Term.substitute : {Γ Δ : List TypeExpr} → {ty : TypeExpr} → {d : Nat} →
    Term Γ ty d → Substitution Γ Δ d → Term Δ ty d
  | _, _, _, _, .var name, substitution => (substitution name).term
  | _, _, _, _, .stored value, _ => .stored value
  | _, _, _, _, @Term.lambda a _ _ _ body, substitution => .lambda (body.substitute (Substitution.lift substitution a))
  | _, _, _, _, .apply fn arg, substitution => .apply (fn.substitute substitution) (arg.substitute substitution)
  | _, _, _, _, @Term.cut _ a _ _ arg body, substitution =>
      .cut (arg.substitute substitution) (body.substitute (Substitution.lift substitution a))
  | _, _, _, _, .native term args, substitution => .native term (args.substitute substitution)

def Arguments.substitute : {Γ Δ : List TypeExpr} → {native : List Family} → {d : Nat} →
    Arguments Γ native d → Substitution Γ Δ d → Arguments Δ native d
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons first rest, substitution => .cons (first.substitute substitution) (rest.substitute substitution)

end

mutual

theorem Term.eval_substitute : {Γ Δ : List TypeExpr} → {ty : TypeExpr} → {d e : Nat} →
    (term : Term Γ ty d) → (substitution : Substitution Γ Δ d) →
    (sub : CubeSub d e) → (env : Values Δ e) →
    (term.substitute substitution).eval sub env = term.eval sub (Substitution.read substitution sub env)
  | _, _, _, _, _, .var name, substitution, sub, env => (substitution name).read_term sub env
  | _, _, _, _, _, .stored _, _, _, _ => rfl
  | _, _, _, _, _, .lambda body, substitution, sub, env => by
    apply congrArg some
    funext g next actual
    rw [body.eval_substitute, Substitution.read_lift, Substitution.read_restrict]
  | _, _, _, _, _, .apply fn arg, substitution, sub, env => by
    simp only [Term.substitute, Term.eval, fn.eval_substitute substitution sub env, arg.eval_substitute substitution sub env]
  | _, _, _, _, _, .cut arg body, substitution, sub, env => by
    simp only [Term.substitute, Term.eval, arg.eval_substitute substitution sub env,
      body.eval_substitute, Substitution.read_lift]
  | _, _, _, _, _, .native term args, substitution, sub, env => by
    simp only [Term.substitute, Term.eval, args.eval_substitute substitution sub env]

theorem Arguments.eval_substitute : {Γ Δ : List TypeExpr} → {native : List Family} → {d e : Nat} →
    (args : Arguments Γ native d) → (substitution : Substitution Γ Δ d) →
    (sub : CubeSub d e) → (env : Values Δ e) →
    (args.substitute substitution).eval sub env = args.eval sub (Substitution.read substitution sub env)
  | _, _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, _, .cons first rest, substitution, sub, env => by
    simp only [Arguments.substitute, Arguments.eval, first.eval_substitute substitution sub env,
      rest.eval_substitute substitution sub env]
    rfl

end

theorem Term.beta_value (body : Term (a :: Γ) b d) (actual : Value a d) (sub : CubeSub d e) (env : Values Γ e) :
    (Term.apply (.lambda body) (.stored actual)).eval sub env =
      (body.substitute (Substitution.single actual)).eval sub env := by
  rw [Term.beta, Term.eval_substitute, Substitution.read_single]
  rfl

/-- A native call uses the same chosen value as the proof-relevant
execution of the ordinary term on the supplied actual inputs. -/
theorem Term.native_execution
    (term : OpenExpr (QuotedContext Δ) (FaithfulCodeQuotient.family family) d)
    (arguments : Arguments Γ Δ d) (sub : CubeSub d e) (env : Values Γ e) :
    ((Term.native term arguments).eval sub env).map (FaithfulCodeQuotient.family family).codes.denote =
      (arguments.eval sub env).bind (fun values =>
        ((term.reindex sub).execution values.environment CubeSub.identity).run) := by
  rw [Term.eval]
  cases arguments.eval sub env with
  | none => rfl
  | some values =>
    rw [Option.bind_some, Option.bind_some, ReadyCuts.Process.run_exact, OpenExpr.execution_exact]
    rfl

namespace Value

/-- An independently supplied higher-order value is admissible when
its accepted calls restrict their actual results. Rejected partial
computations may become available after restriction. -/
def Admissible : {type : TypeExpr} → {d : Nat} → Value type d → Prop
  | .atom _, _, _ => True
  | .arrow a b, _, function =>
    ∀ {e} (sub : CubeSub _ e) (arg : Value a e), Admissible arg →
      ∀ {result}, function sub arg = some result →
        Admissible (type := b) result ∧
        ∀ {f} (probe : CubeSub e f),
          function (sub.thenDo probe) (arg.restrict probe) = some (result.restrict probe)

theorem admissible_restrict {ty : TypeExpr} (value : Value ty d) (admissible : value.Admissible)
    (sub : CubeSub d e) : (value.restrict sub).Admissible := by
  cases ty with
  | atom _ => exact True.intro
  | arrow a b =>
    intro f next arg fits result accepted
    obtain ⟨good, read⟩ := admissible (sub.thenDo next) arg fits accepted
    refine ⟨good, fun probe => ?_⟩
    change value (sub.thenDo (next.thenDo probe)) (arg.restrict probe) = _
    rw [← cube_compose]
    exact read probe

end Value

namespace Values

abbrev Admissible (env : Values Γ d) : Prop :=
  ∀ {ty} (name : Variable Γ ty), (env name).Admissible

theorem admissible_restrict {env : Values Γ d} (admissible : Values.Admissible env) (sub : CubeSub d e) :
    Values.Admissible (restrict env sub) :=
  fun name => Value.admissible_restrict (env name) (admissible name) sub

theorem admissible_extend {env : Values Γ d} (admissible : Values.Admissible env) {actual : Value ty d}
    (fits : actual.Admissible) : Values.Admissible (extend env actual) := by
  intro type name
  cases name with
  | here => exact fits
  | there old => exact admissible old

theorem restrict_extend (env : Values Γ d) (actual : Value ty d) (sub : CubeSub d e) :
    (restrict (extend env actual) sub : Values (ty :: Γ) e) =
      (extend (restrict env sub) (actual.restrict sub) : Values (ty :: Γ) e) := by
  funext type name
  cases name <;> rfl

end Values

def NativeValues.restrict : {Δ : List Family} → NativeValues Δ d → CubeSub d e → NativeValues Δ e
  | [], _, _ => ()
  | _ :: _, values, sub => (Value.restrict values.1 sub, NativeValues.restrict values.2 sub)

private theorem native_environment_restrict : {Δ : List Family} →
    (values : NativeValues Δ d) → (sub : CubeSub d e) →
    ((values.restrict sub).environment : Environment (QuotedContext Δ) e) =
      (Environment.reindex values.environment sub : Environment (QuotedContext Δ) e)
  | [], _, _ => by funext family name; nomatch name
  | _ :: _, values, sub => by
    funext family name
    cases name with
    | here => rfl
    | there old => exact congrFun (congrFun (native_environment_restrict values.2 sub) _) old

private theorem nativeRead_pull {family : Family}
    (term : OpenExpr (QuotedContext Δ) (FaithfulCodeQuotient.family family) d)
    (sub : CubeSub d e) (probe : CubeSub e f) (values : NativeValues Δ e)
    {result : Value (.atom family) e} (found : Term.nativeRead term sub values = some result) :
    Term.nativeRead term (sub.thenDo probe) (values.restrict probe) = some (result.restrict probe) := by
  have foundHere : (term.reindex sub).inferAt values.environment CubeSub.identity = some result := found
  obtain ⟨code, read, semantic⟩ := (term.reindex sub).inferAt_stable values.environment
    CubeSub.identity probe foundHere
  rw [cube_left_identity] at read
  rw [← nativeRead_reindex]
  apply sameAtomCode
  change ((term.reindex sub).reindex probe |>.inferAt (values.restrict probe).environment CubeSub.identity).map
    (FaithfulCodeQuotient.family family).codes.denote = _
  rw [native_environment_restrict, OpenExpr.inferAt_after_reindex, cube_right_identity, read, Option.map_some]
  exact congrArg some (semantic.trans ((FaithfulCodeQuotient.family family).codes.rename_denote result probe).symm)

mutual

def Term.Admissible : {Γ : List TypeExpr} → {ty : TypeExpr} → {d : Nat} → Term Γ ty d → Prop
  | _, _, _, .var _ => True
  | _, _, _, .stored actual => actual.Admissible
  | _, _, _, .lambda body => body.Admissible
  | _, _, _, .apply fn arg => fn.Admissible ∧ arg.Admissible
  | _, _, _, .cut arg body => arg.Admissible ∧ body.Admissible
  | _, _, _, .native _ args => args.Admissible

def Arguments.Admissible : {Γ : List TypeExpr} → {Δ : List Family} → {d : Nat} → Arguments Γ Δ d → Prop
  | _, _, _, .nil => True
  | _, _, _, .cons first rest => first.Admissible ∧ rest.Admissible

end

mutual

/-- Accepted results of the open closure evaluator restrict
strictly, including functions passed as arguments and through cuts. -/
theorem Term.eval_preserves : {Γ : List TypeExpr} → {ty : TypeExpr} → {d e : Nat} →
    (term : Term Γ ty d) → term.Admissible → (sub : CubeSub d e) → (env : Values Γ e) →
    Values.Admissible env → {result : Value ty e} → term.eval sub env = some result →
    result.Admissible ∧ ∀ {f} (probe : CubeSub e f),
      term.eval (sub.thenDo probe) (Values.restrict env probe) = some (result.restrict probe)
  | _, _, _, _, .var name, _, _, _, environment, _, found => by
    have same := Option.some.inj found
    subst same
    exact ⟨environment name, fun _ => rfl⟩
  | _, _, _, _, .stored actual, regular, sub, _, _, _, found => by
    have same := Option.some.inj found
    subst same
    exact ⟨Value.admissible_restrict actual regular sub,
      fun probe => congrArg some (Value.restrict_compose actual sub probe).symm⟩
  | _, _, _, _, .lambda body, regular, sub, env, environment, _, found => by
    have same := Option.some.inj found
    subst same
    constructor
    · intro f incoming arg argumentRegular answer chosen
      obtain ⟨valid, read⟩ := body.eval_preserves regular (sub.thenDo incoming)
        (Values.extend (Values.restrict env incoming) arg)
        (Values.admissible_extend (Values.admissible_restrict environment incoming) argumentRegular) chosen
      refine ⟨valid, fun probe => ?_⟩
      have after := read probe
      rw [cube_compose, Values.restrict_extend, Values.restrict_compose] at after
      exact after
    · intro f probe
      apply congrArg some
      funext g next arg
      change body.eval ((sub.thenDo probe).thenDo next)
        (Values.extend (Values.restrict (Values.restrict env probe) next) arg) =
        body.eval (sub.thenDo (probe.thenDo next)) (Values.extend (Values.restrict env (probe.thenDo next)) arg)
      rw [cube_compose, Values.restrict_compose]
  | _, _, _, _, .apply fn arg, regular, sub, env, environment, _, found => by
    unfold Term.eval at found
    obtain ⟨function, fnRead, after⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨argument, argRead, call⟩ := Option.bind_eq_some_iff.mp after
    obtain ⟨lawful, fnStable⟩ := fn.eval_preserves regular.1 sub env environment fnRead
    obtain ⟨valid, argStable⟩ := arg.eval_preserves regular.2 sub env environment argRead
    obtain ⟨output, calls⟩ := lawful CubeSub.identity argument valid call
    refine ⟨output, fun probe => ?_⟩
    simp only [Term.eval, fnStable probe, argStable probe, Option.bind_eq_bind, Option.bind_some]
    change function (probe.thenDo CubeSub.identity) (argument.restrict probe) = _
    rw [cube_right_identity]
    have read := calls probe
    rw [cube_left_identity] at read
    exact read
  | _, _, _, _, .cut arg body, regular, sub, env, environment, _, found => by
    unfold Term.eval at found
    obtain ⟨actual, argRead, bodyRead⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨valid, argStable⟩ := arg.eval_preserves regular.1 sub env environment argRead
    obtain ⟨output, bodyStable⟩ := body.eval_preserves regular.2 sub (Values.extend env actual)
      (Values.admissible_extend environment valid) bodyRead
    refine ⟨output, fun probe => ?_⟩
    simp only [Term.eval, argStable probe, Option.bind_eq_bind, Option.bind_some]
    have read := bodyStable probe
    rw [Values.restrict_extend] at read
    exact read
  | _, _, _, _, .native term args, regular, sub, env, environment, _, found => by
    unfold Term.eval at found
    obtain ⟨values, inputs, read⟩ := Option.bind_eq_some_iff.mp found
    refine ⟨True.intro, fun probe => ?_⟩
    simp only [Term.eval, args.eval_preserves regular sub env environment inputs probe, Option.bind_some]
    exact nativeRead_pull term sub probe values read

theorem Arguments.eval_preserves : {Γ : List TypeExpr} → {Δ : List Family} → {d e : Nat} →
    (args : Arguments Γ Δ d) → args.Admissible → (sub : CubeSub d e) → (env : Values Γ e) →
    Values.Admissible env → {values : NativeValues Δ e} → args.eval sub env = some values →
    ∀ {f} (probe : CubeSub e f), args.eval (sub.thenDo probe) (Values.restrict env probe) = some (values.restrict probe)
  | _, _, _, _, .nil, _, _, _, _, _, found, _, _ => by
    have same := Option.some.inj found
    subst same
    rfl
  | _, _, _, _, .cons first rest, regular, sub, env, environment, _, found, _, probe => by
    unfold Arguments.eval at found
    obtain ⟨head, headRead, remaining⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨tail, tailRead, packed⟩ := Option.bind_eq_some_iff.mp remaining
    have paired := Option.some.inj packed
    subst paired
    simp only [Arguments.eval, (first.eval_preserves regular.1 sub env environment headRead).2 probe,
      rest.eval_preserves regular.2 sub env environment tailRead probe, Option.bind_eq_bind, Option.bind_some]
    rfl

end

namespace Example

open AnnotatedJudgementCheck (terminalLanguage)
open ComposedKanInference.NativeNat (successor)
open BoundSides (Dimension)

private abbrev numbers := ComposedKanInference.NativeNat.family terminalLanguage
private abbrev natType := TypeExpr.atom numbers
private abbrev unaryType := TypeExpr.arrow natType natType

private def empty : Values [] d := fun {_} name => nomatch name

private def twice : Term Γ (.arrow unaryType unaryType) d :=
  .lambda (.lambda (.apply (.var (.there .here)) (.apply (.var (.there .here)) (.var .here))))

private def increment : Term Γ unaryType d :=
  .lambda (.ofNative (.unary (successor terminalLanguage) (.var .here)) (.cons (.var .here) .nil))

private def input (n : Nat) : Term Γ natType d := .ofCode ((), n)

/-- A first-class function crosses a cut and a higher-order variable
before it gets called in two native Nat computations. -/
def applyTwice (n : Nat) : Term [] natType d :=
  .cut increment (.apply (.apply twice (.var .here)) (input n))

theorem twice_successor (n : Nat) (sub : CubeSub d e) :
    (applyTwice (d := d) n).eval sub empty =
      some (FaithfulCodeQuotient.quote numbers.codes.language ((), n+2)) := rfl

private def guarded : Term Γ unaryType 1 :=
  .lambda (.ofNative (.compose () (.var .here)
    (.cons (.literal 0 true) (.unary (successor terminalLanguage) (.var .here)) .nil))
    (.cons (.var .here) .nil))

private def runPartial : Term [] natType 1 :=
  .cut guarded (.apply (.apply twice (.var .here)) (input 5))

private def high : CubeSub 1 0 := fun _ => .top
private def low : CubeSub 1 0 := fun _ => .bottom
private def reversal : CubeSub 1 1 := fun name => .literal name false

theorem native_guard_rejected : runPartial.eval high empty = none := rfl

theorem native_outside_guard : runPartial.eval low empty =
    some (FaithfulCodeQuotient.quote numbers.codes.language ((), 5)) := rfl

theorem reversed_guard : (runPartial.reindex reversal).eval high empty =
    some (FaithfulCodeQuotient.quote numbers.codes.language ((), 5)) := by
  rw [Term.eval_reindex, show reversal.thenDo high = low from rfl]
  exact native_outside_guard

end Example

end NatCubical.Glue.Sections.HigherOrderClosures
