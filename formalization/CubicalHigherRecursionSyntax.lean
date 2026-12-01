import CubicalOpenNatElimination

namespace NatCubical.HigherRecursion

open BoundSides (CubeSub)
open Glue.Sections.RecursiveAnnotatedNat (Affine)

/-- Ordinary types of the intrinsic recursion language. -/
inductive Ty where
  | nat
  | arrow (domain codomain : Ty)
  | product (left right : Ty)
deriving DecidableEq

inductive Var : List Ty → Ty → Type
  | here : Var (A :: Γ) A
  | there : Var Γ A → Var (B :: Γ) A

def Var.position : Var Γ A → Nat
  | .here => 0
  | .there old => old.position + 1

abbrev Renaming (Γ Δ : List Ty) := ∀ {A}, Var Γ A → Var Δ A

def Renaming.lift (names : Renaming Γ Δ) : Renaming (A :: Γ) (A :: Δ) :=
  fun {_} name => match name with
    | .here => .here
    | .there old => .there (names old)

inductive Term : List Ty → Nat → Ty → Type
  | var : Var Γ A → Term Γ d A
  | lam : Term (A :: Γ) d B → Term Γ d (.arrow A B)
  | app : Term Γ d (.arrow A B) → Term Γ d A → Term Γ d B
  | pair : Term Γ d A → Term Γ d B → Term Γ d (.product A B)
  | first : Term Γ d (.product A B) → Term Γ d A
  | second : Term Γ d (.product A B) → Term Γ d B
  | zero : Term Γ d .nat
  | succ : Term Γ d .nat → Term Γ d .nat
  | eliminate : Term Γ d .nat → Term Γ d A → Term Γ d (.arrow .nat (.arrow A A)) → Term Γ d A
  | annotated (code : Glue.Sections.RecursiveAnnotatedNat.Term arity d)
      (checked : code.symbolicCheck = true) (args : Fin arity → Term Γ d .nat) : Term Γ d .nat

def Term.rename (names : Renaming Γ Δ) : Term Γ d A → Term Δ d A
  | .var name => .var (names name)
  | .lam body => .lam (body.rename names.lift)
  | .app function argument => .app (function.rename names) (argument.rename names)
  | .pair left right => .pair (left.rename names) (right.rename names)
  | .first value => .first (value.rename names)
  | .second value => .second (value.rename names)
  | .zero => .zero
  | .succ predecessor => .succ (predecessor.rename names)
  | .eliminate input atZero method => .eliminate (input.rename names) (atZero.rename names) (method.rename names)
  | .annotated code checked args => .annotated code checked (fun index => (args index).rename names)

def Term.weaken (term : Term Γ d A) : Term (B :: Γ) d A := term.rename Var.there

abbrev Environment (Γ Δ : List Ty) (d : Nat) := ∀ {A}, Var Γ A → Term Δ d A

def Environment.lift (env : Environment Γ Δ d) : Environment (A :: Γ) (A :: Δ) d :=
  fun {_} name => match name with
  | .here => .var .here
  | .there old => (env old).weaken

def Term.subst (env : Environment Γ Δ d) : Term Γ d A → Term Δ d A
  | .var name => env name
  | .lam body => .lam (body.subst env.lift)
  | .app function argument => .app (function.subst env) (argument.subst env)
  | .pair left right => .pair (left.subst env) (right.subst env)
  | .first value => .first (value.subst env)
  | .second value => .second (value.subst env)
  | .zero => .zero
  | .succ predecessor => .succ (predecessor.subst env)
  | .eliminate input atZero method => .eliminate (input.subst env) (atZero.subst env) (method.subst env)
  | .annotated code checked args => .annotated code checked (fun index => (args index).subst env)

def Environment.single (argument : Term Γ d A) : Environment (A :: Γ) Γ d :=
  fun {_} name => match name with
  | .here => argument
  | .there old => .var old

def beta (body : Term (A :: Γ) d B) (argument : Term Γ d A) : Term Γ d B :=
  body.subst (Environment.single argument)

def successorContract (predecessor : Term Γ d .nat) (atZero : Term Γ d A)
    (method : Term Γ d (.arrow .nat (.arrow A A))) : Term Γ d A :=
  .app (.app method predecessor) (.eliminate predecessor atZero method)

def Term.addOffset (base : Term Γ d .nat) : Nat → Term Γ d .nat
  | 0 => base
  | offset + 1 => .succ (base.addOffset offset)

def Term.ofAffine (args : Fin arity → Term Γ d .nat) : Affine arity → Term Γ d .nat
  | .constant offset => (.zero : Term Γ d .nat).addOffset offset
  | .shifted index offset => (args index).addOffset offset

def Term.reindex (sub : CubeSub d e) : Term Γ d A → Term Γ e A
  | .var name => .var name
  | .lam body => .lam (body.reindex sub)
  | .app function argument => .app (function.reindex sub) (argument.reindex sub)
  | .pair left right => .pair (left.reindex sub) (right.reindex sub)
  | .first value => .first (value.reindex sub)
  | .second value => .second (value.reindex sub)
  | .zero => .zero
  | .succ predecessor => .succ (predecessor.reindex sub)
  | .eliminate input atZero method =>
    .eliminate (input.reindex sub) (atZero.reindex sub) (method.reindex sub)
  | .annotated code checked args => .annotated (code.reindex sub)
    (code.symbolicCheck_reindex sub checked) (fun index => (args index).reindex sub)

def updateArg (args : Fin arity → Term Γ d .nat) (index : Fin arity) (next : Term Γ d .nat) :
    Fin arity → Term Γ d .nat :=
  fun position => if position = index then next else args position

/-- Compatible closure of beta, both Nat cuts at every simple result
type, and unfolding of checked affine cubical annotations. -/
inductive Step : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | beta (body : Term (B :: Γ) d A) (argument : Term Γ d B) :
      Step (.app (.lam body) argument) (HigherRecursion.beta body argument)
  | firstCut (left : Term Γ d A) (right : Term Γ d B) : Step (.first (.pair left right)) left
  | secondCut (left : Term Γ d A) (right : Term Γ d B) : Step (.second (.pair left right)) right
  | zeroCut (atZero : Term Γ d A) (method : Term Γ d (.arrow .nat (.arrow A A))) :
      Step (.eliminate .zero atZero method) atZero
  | successorCut (predecessor : Term Γ d .nat) (atZero : Term Γ d A)
      (method : Term Γ d (.arrow .nat (.arrow A A))) :
      Step (.eliminate (.succ predecessor) atZero method) (successorContract predecessor atZero method)
  | annotation (code : Glue.Sections.RecursiveAnnotatedNat.Term arity d)
      (checked : code.symbolicCheck = true) (args : Fin arity → Term Γ d .nat) :
      Step (.annotated code checked args) (Term.ofAffine args code.affineRead)
  | lam {body next : Term (B :: Γ) d A} : Step body next → Step (.lam body) (.lam next)
  | appFun (argument : Term Γ d B) {function next : Term Γ d (.arrow B A)} : Step function next → Step (.app function argument) (.app next argument)
  | appArg (function : Term Γ d (.arrow B A)) {argument next : Term Γ d B} : Step argument next → Step (.app function argument) (.app function next)
  | pairLeft (right : Term Γ d B) {left next : Term Γ d A} : Step left next → Step (.pair left right) (.pair next right)
  | pairRight (left : Term Γ d A) {right next : Term Γ d B} : Step right next → Step (.pair left right) (.pair left next)
  | firstArg {pair next : Term Γ d (.product A B)} : Step pair next → Step (.first pair) (.first next)
  | secondArg {pair next : Term Γ d (.product A B)} : Step pair next → Step (.second pair) (.second next)
  | succ {first next : Term Γ d .nat} : Step first next → Step (.succ first) (.succ next)
  | eliminateInput (atZero : Term Γ d A) (method : Term Γ d (.arrow .nat (.arrow A A))) {input next : Term Γ d .nat} :
      Step input next → Step (.eliminate input atZero method) (.eliminate next atZero method)
  | eliminateZero (input : Term Γ d .nat) (method : Term Γ d (.arrow .nat (.arrow A A))) {atZero next : Term Γ d A} :
      Step atZero next → Step (.eliminate input atZero method) (.eliminate input next method)
  | eliminateMethod (input : Term Γ d .nat) (atZero : Term Γ d A)
      {method next : Term Γ d (.arrow .nat (.arrow A A))} : Step method next → Step (.eliminate input atZero method) (.eliminate input atZero next)
  | annotatedArg (code : Glue.Sections.RecursiveAnnotatedNat.Term arity d)
      (checked : code.symbolicCheck = true) (args : Fin arity → Term Γ d .nat) (index : Fin arity) :
      Step (args index) next → Step (.annotated code checked args) (.annotated code checked (updateArg args index next))

end NatCubical.HigherRecursion
