import CubicalBetaNormalization
import CubicalPresheafGlueKan

namespace NatCubical.RankedNativeBeta

open BoundSides (CubeSub)
open SimpleFunctions (Ty Var Renaming)
open NatCubical.Glue.Sections (cube_left_identity cube_right_identity cube_compose weaken_lift)

/-- A native operand may bind ordinary variables and fresh dimensions.
The ordinary rank records the product spine of its actual type. -/
structure Slot where
  binders : List Ty
  dimensions : Nat
  rank : Ty

def spine (arguments : List Ty) (result : Ty) : Ty :=
  arguments.foldr Ty.arrow result

private def abstractRank (binders : List Ty) (result : Ty) : Ty :=
  binders.foldl (fun next binder => .arrow binder next) result

def Slot.operator (slot : Slot) : Ty :=
  abstractRank slot.binders slot.rank

/-- The rigid symbol of a native rule remains a variable in the
erased calculus, including when that rule has a functional result. -/
structure Signature where
  constants : List Ty
  Rule : Type
  result : Rule → Ty
  slots : Rule → List Slot
  rigid : (rule : Rule) → Var constants (spine ((slots rule).map Slot.operator) (result rule))
  Data : Rule → Nat → Type
  restrict : ∀ {rule : Rule} {d e}, Data rule d → CubeSub d e → Data rule e
  restrict_comp : ∀ {rule : Rule} {d e f} (data : Data rule d) (first : CubeSub d e) (next : CubeSub e f),
    restrict (restrict data first) next = restrict data (first.thenDo next)

variable {sig : Signature}

mutual
inductive Term (sig : Signature) : List Ty → Nat → Ty → Type
  | var : Var Γ A → Term sig Γ d A
  | lam : Term sig (A :: Γ) d B → Term sig Γ d (.arrow A B)
  | app : Term sig Γ d (.arrow A B) → Term sig Γ d A → Term sig Γ d B
  | cut : Term sig Γ d A → Term sig (A :: Γ) d B → Term sig Γ d B
  | native (rule : sig.Rule) : sig.Data rule d → Operands sig Γ d (sig.slots rule) → Term sig Γ d (sig.result rule)

inductive Operands (sig : Signature) : List Ty → Nat → List Slot → Type
  | nil : Operands sig Γ d []
  | cons {slot : Slot} :
      Term sig (slot.binders ++ Γ) (d + slot.dimensions) slot.rank →
      Operands sig Γ d slots → Operands sig Γ d (slot :: slots)
end

def liftCube (sub : CubeSub d e) : (extra : Nat) → CubeSub (d + extra) (e + extra)
  | 0 => sub
  | n+1 => (liftCube sub n).lift

def weakenCube (d : Nat) : (extra : Nat) → CubeSub d (d + extra)
  | 0 => CubeSub.identity
  | n+1 => (weakenCube d n).thenDo CubeSub.weaken

mutual
def Term.reindex (sub : CubeSub d e) : Term sig Γ d A → Term sig Γ e A
  | .var name => .var name
  | .lam body => .lam (body.reindex sub)
  | .app fn arg => .app (fn.reindex sub) (arg.reindex sub)
  | .cut arg body => .cut (arg.reindex sub) (body.reindex sub)
  | .native rule data operands => .native rule (sig.restrict data sub) (operands.reindex sub)

def Operands.reindex (sub : CubeSub d e) : Operands sig Γ d slots → Operands sig Γ e slots
  | .nil => .nil
  | .cons (slot := slot) body remaining => .cons (body.reindex (liftCube sub slot.dimensions)) (remaining.reindex sub)
end

def liftNames (names : Renaming Γ Δ) : (binders : List Ty) → Renaming (binders ++ Γ) (binders ++ Δ)
  | [] => names
  | _ :: rest => Renaming.lift (liftNames names rest)

mutual
def Term.rename (names : Renaming Γ Δ) : Term sig Γ d A → Term sig Δ d A
  | .var name => .var (names name)
  | .lam body => .lam (body.rename names.lift)
  | .app f a => .app (f.rename names) (a.rename names)
  | .cut a body => .cut (a.rename names) (body.rename names.lift)
  | .native rule data operands => .native rule data (operands.rename names)

def Operands.rename (names : Renaming Γ Δ) : Operands sig Γ d slots → Operands sig Δ d slots
  | .nil => .nil
  | .cons (slot := slot) body remaining =>
    .cons (body.rename (liftNames names slot.binders)) (remaining.rename names)
end

abbrev Environment (sig : Signature) (Γ Δ : List Ty) (d : Nat) :=
  ∀ {A}, Var Γ A → Term sig Δ d A

def Environment.single (argument : Term sig Γ d A) : Environment sig (A :: Γ) Γ d :=
  fun {_} name => match name with
    | .here => argument
    | .there name => .var name

def Environment.lift (env : Environment sig Γ Δ d) : Environment sig (A :: Γ) (A :: Δ) d :=
  fun {_} name => match name with
    | .here => .var .here
    | .there name => (env name).rename Var.there

def Environment.liftMany (env : Environment sig Γ Δ d) :
    (binders : List Ty) → Environment sig (binders ++ Γ) (binders ++ Δ) d
  | [] => env
  | _ :: rest => Environment.lift (env.liftMany rest)

def Environment.forSlot (env : Environment sig Γ Δ d) (slot : Slot) :
    Environment sig (slot.binders ++ Γ) (slot.binders ++ Δ) (d + slot.dimensions) :=
  let weakened : Environment sig Γ Δ (d + slot.dimensions) :=
    fun {_} name => (env name).reindex (weakenCube d slot.dimensions)
  weakened.liftMany slot.binders

mutual
def Term.subst (env : Environment sig Γ Δ d) : Term sig Γ d A → Term sig Δ d A
  | .var name => env name
  | .lam body => .lam (body.subst env.lift)
  | .app f a => .app (f.subst env) (a.subst env)
  | .cut a body => .cut (a.subst env) (body.subst env.lift)
  | .native rule data operands => .native rule data (operands.subst env)

def Operands.subst (env : Environment sig Γ Δ d) : Operands sig Γ d slots → Operands sig Δ d slots
  | .nil => .nil
  | .cons (slot := slot) body remaining => .cons (body.subst (env.forSlot slot)) (remaining.subst env)
end

private theorem liftCube_comp (first : CubeSub d e) (next : CubeSub e f) (extra : Nat) :
    (liftCube first extra).thenDo (liftCube next extra) = liftCube (first.thenDo next) extra := by
  induction extra with
  | zero => rfl
  | succ extra ih => rw [liftCube, liftCube, liftCube, CubeSub.lift_compose, ih]

private theorem weakenCube_lift (sub : CubeSub d e) (extra : Nat) :
    (weakenCube d extra).thenDo (liftCube sub extra) = sub.thenDo (weakenCube e extra) := by
  induction extra with
  | zero => rw [weakenCube, weakenCube, liftCube, cube_left_identity, cube_right_identity]
  | succ extra ih =>
    simp only [weakenCube, liftCube]
    rw [cube_compose, weaken_lift, ← cube_compose, ih, cube_compose]

mutual
theorem Term.reindex_comp (first : CubeSub d e) (next : CubeSub e f) :
    (term : Term sig Γ d A) → (term.reindex first).reindex next = term.reindex (first.thenDo next)
  | .var _ => rfl
  | .lam body => congrArg Term.lam (body.reindex_comp first next)
  | .app fn arg => by simp [Term.reindex, fn.reindex_comp first next, arg.reindex_comp first next]
  | .cut arg body => by simp [Term.reindex, body.reindex_comp first next, arg.reindex_comp first next]
  | .native rule data operands => by simp [Term.reindex, sig.restrict_comp data first next, operands.reindex_comp first next]

theorem Operands.reindex_comp (first : CubeSub d e) (next : CubeSub e f) :
    (terms : Operands sig Γ d slots) → (terms.reindex first).reindex next = terms.reindex (first.thenDo next)
  | .nil => rfl
  | .cons (slot := slot) body rest => by
    simp only [Operands.reindex, body.reindex_comp, liftCube_comp, rest.reindex_comp first next]
end

mutual
theorem Term.reindex_rename (names : Renaming Γ Δ) (sub : CubeSub d e) :
    (term : Term sig Γ d A) → (term.rename names).reindex sub = (term.reindex sub).rename names
  | .var _ => rfl
  | .lam body => congrArg Term.lam (body.reindex_rename names.lift sub)
  | .app fn arg => by simp [Term.rename, Term.reindex, fn.reindex_rename names sub, arg.reindex_rename names sub]
  | .cut arg body => by
    simp [Term.rename, Term.reindex, body.reindex_rename names.lift sub, arg.reindex_rename names sub]
  | .native rule data terms => congrArg (Term.native rule (sig.restrict data sub)) (terms.reindex_rename names sub)

theorem Operands.reindex_rename (names : Renaming Γ Δ) (sub : CubeSub d e) :
    (terms : Operands sig Γ d slots) → (terms.rename names).reindex sub = (terms.reindex sub).rename names
  | .nil => rfl
  | .cons (slot := slot) body rest => by
    simp only [Operands.rename, Operands.reindex,
      body.reindex_rename (liftNames names slot.binders) (liftCube sub slot.dimensions), rest.reindex_rename names sub]
end

def Environment.reindex (env : Environment sig Γ Δ d) (sub : CubeSub d e) : Environment sig Γ Δ e :=
  fun {_} name => (env name).reindex sub

private theorem Environment.reindex_lift (env : Environment sig Γ Δ d) (sub : CubeSub d e) :
    (Environment.reindex (Environment.lift (A := A) env) sub : Environment sig (A :: Γ) (A :: Δ) e) =
      (Environment.lift (A := A) (env.reindex sub) : Environment sig (A :: Γ) (A :: Δ) e) := by
  funext T name
  cases name with
  | here => rfl
  | there prior => exact (env prior).reindex_rename Var.there sub

private theorem Environment.reindex_many (env : Environment sig Γ Δ d) (sub : CubeSub d e)
    (binders : List Ty) :
    (Environment.reindex (env.liftMany binders) sub : Environment sig (binders ++ Γ) (binders ++ Δ) e) =
      (Environment.liftMany (env.reindex sub) binders : Environment sig (binders ++ Γ) (binders ++ Δ) e) := by
  induction binders with
  | nil => rfl
  | cons _ rest ih => simp only [Environment.liftMany, Environment.reindex_lift, ih]

private theorem Environment.reindex_slot (env : Environment sig Γ Δ d) (sub : CubeSub d e) (slot : Slot) :
    (Environment.reindex (env.forSlot slot) (liftCube sub slot.dimensions) :
      Environment sig (slot.binders ++ Γ) (slot.binders ++ Δ) (e + slot.dimensions)) =
    (Environment.forSlot (env.reindex sub) slot :
      Environment sig (slot.binders ++ Γ) (slot.binders ++ Δ) (e + slot.dimensions)) := by
  unfold Environment.forSlot
  rw [Environment.reindex_many]
  apply congrArg (fun shifted : Environment sig Γ Δ (e + slot.dimensions) =>
    (shifted.liftMany slot.binders : Environment sig (slot.binders ++ Γ) (slot.binders ++ Δ) (e + slot.dimensions)))
  funext T name
  change ((env name).reindex (weakenCube d slot.dimensions)).reindex (liftCube sub slot.dimensions) =
    ((env name).reindex sub).reindex (weakenCube e slot.dimensions)
  rw [Term.reindex_comp, Term.reindex_comp, weakenCube_lift]

mutual
theorem Term.reindex_subst (env : Environment sig Γ Δ d) (sub : CubeSub d e) :
    (term : Term sig Γ d A) → (term.subst env).reindex sub = (term.reindex sub).subst (env.reindex sub)
  | .var _ => rfl
  | .lam body => by simp [Term.subst, Term.reindex, body.reindex_subst env.lift sub, Environment.reindex_lift]
  | .app fn arg => by simp [Term.subst, Term.reindex, fn.reindex_subst env sub, arg.reindex_subst env sub]
  | .cut arg body => by
    simp [Term.subst, Term.reindex, body.reindex_subst env.lift sub, arg.reindex_subst env sub, Environment.reindex_lift]
  | .native rule data terms =>
    congrArg (Term.native rule (sig.restrict data sub)) (terms.reindex_subst env sub)

theorem Operands.reindex_subst (env : Environment sig Γ Δ d) (sub : CubeSub d e) :
    (terms : Operands sig Γ d slots) → (terms.subst env).reindex sub = (terms.reindex sub).subst (env.reindex sub)
  | .nil => rfl
  | .cons (slot := slot) body rest => by
    simp only [Operands.subst, Operands.reindex,
      body.reindex_subst (env.forSlot slot) (liftCube sub slot.dimensions), Environment.reindex_slot,
      rest.reindex_subst env sub]
end

private theorem Environment.single_reindex (argument : Term sig Γ d A) (sub : CubeSub d e) :
    (Environment.reindex (Environment.single argument) sub : Environment sig (A :: Γ) Γ e) =
      (Environment.single (argument.reindex sub) : Environment sig (A :: Γ) Γ e) := by
  funext T name
  cases name <;> rfl

private def outerVar (rest : List Ty) : Var Γ A → Var (Γ ++ rest) A
  | .here => .here
  | .there name => .there (outerVar rest name)

private def rigidVar (locals : List Ty) (name : Var Γ A) : Var (locals ++ Γ) A :=
  match locals with
  | [] => name
  | _ :: rest => .there (rigidVar rest name)

private def eraseBinder : (binders : List Ty) → {A : Ty} →
    SimpleFunctions.Term (binders ++ Γ) 0 A → SimpleFunctions.Term Γ 0 (abstractRank binders A)
  | [], _, term => term
  | _ :: rest, _, body => eraseBinder rest (.lam body)

private structure Inputs (sig : Signature) (Γ Δ : List Ty) where
  locals : SimpleFunctions.Environment Γ Δ 0
  rigid : SimpleFunctions.Environment sig.constants Δ 0

private def Inputs.lift (inputs : Inputs sig Γ Δ) : Inputs sig (A :: Γ) (A :: Δ) :=
  ⟨SimpleFunctions.Environment.lift inputs.locals, fun {_} name => (inputs.rigid name).weaken⟩

private def Inputs.liftMany (inputs : Inputs sig Γ Δ) :
    (binders : List Ty) → Inputs sig (binders ++ Γ) (binders ++ Δ)
  | [] => inputs
  | _ :: rest => (inputs.liftMany rest).lift

private def Inputs.preRename (inputs : Inputs sig Δ Θ) (names : Renaming Γ Δ) : Inputs sig Γ Θ :=
  ⟨fun {_} name => inputs.locals (names name), inputs.rigid⟩

private def Inputs.postRename (inputs : Inputs sig Γ Δ) (names : Renaming Δ Θ) : Inputs sig Γ Θ :=
  ⟨fun {_} name => (inputs.locals name).rename names, fun {_} name => (inputs.rigid name).rename names⟩

private def Inputs.postSubst (inputs : Inputs sig Γ Δ) (env : SimpleFunctions.Environment Δ Θ 0) :
    Inputs sig Γ Θ :=
  ⟨fun {_} name => (inputs.locals name).subst env, fun {_} name => (inputs.rigid name).subst env⟩

private theorem Inputs.ext {first next : Inputs sig Γ Δ}
    (locals : ∀ {A} (name : Var Γ A), first.locals name = next.locals name)
    (rigid : ∀ {A} (name : Var sig.constants A), first.rigid name = next.rigid name) :
    first = next := by
  cases first
  cases next
  congr
  · exact funext fun _ => funext locals
  · exact funext fun _ => funext rigid

private theorem Inputs.preRename_lift (inputs : Inputs sig Δ Θ) (names : Renaming Γ Δ) :
    ((inputs.preRename names).lift : Inputs sig (A :: Γ) (A :: Θ)) =
      inputs.lift.preRename (Renaming.lift (A := A) names) := by
  apply Inputs.ext
  · intro _ name
    cases name <;> rfl
  · intros
    rfl

private theorem Inputs.postRename_lift (inputs : Inputs sig Γ Δ) (names : Renaming Δ Θ) :
    ((inputs.postRename names).lift : Inputs sig (A :: Γ) (A :: Θ)) =
      inputs.lift.postRename (Renaming.lift (A := A) names) := by
  apply Inputs.ext
  · intro _ name
    cases name with
    | here => rfl
    | there prior =>
      change ((inputs.locals prior).rename names).rename Var.there =
        ((inputs.locals prior).rename Var.there).rename names.lift
      rw [SimpleFunctions.Term.rename_comp, SimpleFunctions.Term.rename_comp]
      rfl
  · intro _ name
    change ((inputs.rigid name).rename names).rename Var.there =
      ((inputs.rigid name).rename Var.there).rename names.lift
    rw [SimpleFunctions.Term.rename_comp, SimpleFunctions.Term.rename_comp]
    rfl

private theorem Inputs.postSubst_lift (inputs : Inputs sig Γ Δ) (env : SimpleFunctions.Environment Δ Θ 0) :
    ((inputs.postSubst env).lift : Inputs sig (A :: Γ) (A :: Θ)) =
      inputs.lift.postSubst (SimpleFunctions.Environment.lift (A := A) env) := by
  apply Inputs.ext
  · intro _ name
    cases name with
    | here => rfl
    | there prior => exact ((inputs.locals prior).subst_weaken env).symm
  · intro _ name
    exact ((inputs.rigid name).subst_weaken env).symm

private theorem Inputs.preRename_many (inputs : Inputs sig Δ Θ) (names : Renaming Γ Δ) (binders : List Ty) :
    (inputs.preRename names).liftMany binders = (inputs.liftMany binders).preRename (liftNames names binders) := by
  induction binders with
  | nil => rfl
  | cons _ rest ih => simp only [Inputs.liftMany, liftNames, ih, Inputs.preRename_lift]

private theorem Inputs.postRename_many (inputs : Inputs sig Γ Δ) (names : Renaming Δ Θ) (binders : List Ty) :
    (inputs.postRename names).liftMany binders = (inputs.liftMany binders).postRename (liftNames names binders) := by
  induction binders with
  | nil => rfl
  | cons _ rest ih => simp only [Inputs.liftMany, liftNames, ih, Inputs.postRename_lift]

private def liftTarget (env : SimpleFunctions.Environment Δ Θ 0) :
    (binders : List Ty) → SimpleFunctions.Environment (binders ++ Δ) (binders ++ Θ) 0
  | [] => env
  | _ :: rest => SimpleFunctions.Environment.lift (liftTarget env rest)

private theorem Inputs.postSubst_many (inputs : Inputs sig Γ Δ) (env : SimpleFunctions.Environment Δ Θ 0)
    (binders : List Ty) :
    (inputs.postSubst env).liftMany binders = (inputs.liftMany binders).postSubst (liftTarget env binders) := by
  induction binders with
  | nil => rfl
  | cons _ rest ih => simp only [Inputs.liftMany, liftTarget, ih, Inputs.postSubst_lift]

private theorem eraseBinder_rename (binders : List Ty) (names : Renaming Γ Δ)
    (body : SimpleFunctions.Term (binders ++ Γ) 0 A) :
    eraseBinder binders (body.rename (liftNames names binders)) =
      (eraseBinder binders body).rename names := by
  induction binders generalizing A with
  | nil => rfl
  | cons _ rest ih => exact ih (.lam body)

private theorem eraseBinder_subst (binders : List Ty) (env : SimpleFunctions.Environment Γ Δ 0)
    (body : SimpleFunctions.Term (binders ++ Γ) 0 A) :
    eraseBinder binders (body.subst (liftTarget env binders)) =
      (eraseBinder binders body).subst env := by
  induction binders generalizing A with
  | nil => rfl
  | cons _ rest ih => exact ih (.lam body)

mutual
private def Term.encode (inputs : Inputs sig Γ Δ) : Term sig Γ d A → SimpleFunctions.Term Δ 0 A
  | .var name => inputs.locals name
  | .lam body => .lam (body.encode inputs.lift)
  | .app fn arg => .app (fn.encode inputs) (arg.encode inputs)
  | .cut arg body => .app (.lam (body.encode inputs.lift)) (arg.encode inputs)
  | .native rule _ operands => operands.encode inputs (inputs.rigid (sig.rigid rule))

private def Operands.encode (inputs : Inputs sig Γ Δ) : {slots : List Slot} → Operands sig Γ d slots →
    SimpleFunctions.Term Δ 0 (spine (slots.map Slot.operator) A) → SimpleFunctions.Term Δ 0 A
  | [], .nil, head => head
  | _, .cons (slot := slot) body remaining, head =>
    remaining.encode inputs (.app head (eraseBinder slot.binders (body.encode (inputs.liftMany slot.binders))))
end

mutual
private theorem Term.encode_reindex (inputs : Inputs sig Γ Δ) :
    (term : Term sig Γ d A) → (sub : CubeSub d e) → (term.reindex sub).encode inputs = term.encode inputs
  | .var _, _ => rfl
  | .lam body, sub => congrArg SimpleFunctions.Term.lam (body.encode_reindex inputs.lift sub)
  | .app fn arg, sub => by simp only [Term.reindex, Term.encode, fn.encode_reindex inputs sub, arg.encode_reindex inputs sub]
  | .cut arg body, sub => by
    simp only [Term.reindex, Term.encode, body.encode_reindex inputs.lift sub, arg.encode_reindex inputs sub]
  | .native _ _ operands, sub => operands.encode_reindex inputs sub _

private theorem Operands.encode_reindex (inputs : Inputs sig Γ Δ) :
    (operands : Operands sig Γ d slots) → (sub : CubeSub d e) →
    (head : SimpleFunctions.Term Δ 0 (spine (slots.map Slot.operator) A)) →
    (operands.reindex sub).encode inputs head = operands.encode inputs head
  | .nil, _, _ => rfl
  | .cons (slot := slot) body tail, sub, head => by
    rw [Operands.reindex, Operands.encode, Operands.encode,
      body.encode_reindex (inputs.liftMany slot.binders) (liftCube sub slot.dimensions)]
    exact tail.encode_reindex inputs sub _
end

mutual
private theorem Term.encode_rename (inputs : Inputs sig Δ Θ) (names : Renaming Γ Δ) :
    (term : Term sig Γ d A) → (term.rename names).encode inputs = term.encode (inputs.preRename names)
  | .var _ => rfl
  | .lam body => by
    simp only [Term.rename, Term.encode, body.encode_rename inputs.lift names.lift, Inputs.preRename_lift]
  | .app fn arg => by simp only [Term.rename, Term.encode, fn.encode_rename inputs names, arg.encode_rename inputs names]
  | .cut arg body => by
    simp only [Term.rename, Term.encode, body.encode_rename inputs.lift names.lift,
      arg.encode_rename inputs names, Inputs.preRename_lift]
  | .native _ _ operands => operands.encode_rename inputs names _

private theorem Operands.encode_rename (inputs : Inputs sig Δ Θ) (names : Renaming Γ Δ) :
    (operands : Operands sig Γ d slots) → (head : SimpleFunctions.Term Θ 0 (spine (slots.map Slot.operator) A)) →
    (operands.rename names).encode inputs head = operands.encode (inputs.preRename names) head
  | .nil, _ => rfl
  | .cons (slot := slot) body tail, head => by
    rw [Operands.rename, Operands.encode, Operands.encode,
      body.encode_rename (inputs.liftMany slot.binders) (liftNames names slot.binders),
      ← Inputs.preRename_many]
    exact tail.encode_rename inputs names _
end

mutual
private theorem Term.encode_postRename (inputs : Inputs sig Γ Δ) (names : Renaming Δ Θ) :
    (term : Term sig Γ d A) → term.encode (inputs.postRename names) = (term.encode inputs).rename names
  | .var _ => rfl
  | .lam body => by
    simp only [Term.encode, SimpleFunctions.Term.rename, Inputs.postRename_lift,
      body.encode_postRename inputs.lift names.lift]
  | .app fn arg => by
    simp only [Term.encode, SimpleFunctions.Term.rename, fn.encode_postRename inputs names, arg.encode_postRename inputs names]
  | .cut arg body => by
    simp only [Term.encode, SimpleFunctions.Term.rename, Inputs.postRename_lift,
      body.encode_postRename inputs.lift names.lift, arg.encode_postRename inputs names]
  | .native _ _ operands => operands.encode_postRename inputs names _

private theorem Operands.encode_postRename (inputs : Inputs sig Γ Δ) (names : Renaming Δ Θ) :
    (operands : Operands sig Γ d slots) → (head : SimpleFunctions.Term Δ 0 (spine (slots.map Slot.operator) A)) →
    operands.encode (inputs.postRename names) (head.rename names) = (operands.encode inputs head).rename names
  | .nil, _ => rfl
  | .cons (slot := slot) body tail, head => by
    rw [Operands.encode, Operands.encode, Inputs.postRename_many, body.encode_postRename,
      eraseBinder_rename]
    exact tail.encode_postRename inputs names (.app head (eraseBinder slot.binders (body.encode (inputs.liftMany slot.binders))))
end

mutual
private theorem Term.encode_postSubst (inputs : Inputs sig Γ Δ) (env : SimpleFunctions.Environment Δ Θ 0) :
    (term : Term sig Γ d A) → term.encode (inputs.postSubst env) = (term.encode inputs).subst env
  | .var _ => rfl
  | .lam body => by
    simp only [Term.encode, SimpleFunctions.Term.subst, Inputs.postSubst_lift,
      body.encode_postSubst inputs.lift env.lift]
  | .app fn arg => by
    simp only [Term.encode, SimpleFunctions.Term.subst, fn.encode_postSubst inputs env, arg.encode_postSubst inputs env]
  | .cut arg body => by
    simp only [Term.encode, SimpleFunctions.Term.subst, Inputs.postSubst_lift,
      body.encode_postSubst inputs.lift env.lift, arg.encode_postSubst inputs env]
  | .native _ _ operands => operands.encode_postSubst inputs env _

private theorem Operands.encode_postSubst (inputs : Inputs sig Γ Δ) (env : SimpleFunctions.Environment Δ Θ 0) :
    (operands : Operands sig Γ d slots) → (head : SimpleFunctions.Term Δ 0 (spine (slots.map Slot.operator) A)) →
    operands.encode (inputs.postSubst env) (head.subst env) = (operands.encode inputs head).subst env
  | .nil, _ => rfl
  | .cons (slot := slot) body tail, head => by
    rw [Operands.encode, Operands.encode, Inputs.postSubst_many, body.encode_postSubst,
      eraseBinder_subst]
    exact tail.encode_postSubst inputs env (.app head (eraseBinder slot.binders (body.encode (inputs.liftMany slot.binders))))
end

private def Inputs.instantiate (inputs : Inputs sig Δ Θ) (env : Environment sig Γ Δ d) :
    Inputs sig Γ Θ :=
  ⟨fun {_} name => (env name).encode inputs, inputs.rigid⟩

private theorem Inputs.instantiate_lift (inputs : Inputs sig Δ Θ) (env : Environment sig Γ Δ d) :
    ((inputs.instantiate env).lift : Inputs sig (A :: Γ) (A :: Θ)) =
      inputs.lift.instantiate (Environment.lift (A := A) env) := by
  apply Inputs.ext
  · intro _ name
    cases name with
    | here => rfl
    | there prior =>
      change ((env prior).encode inputs).weaken =
        ((env prior).rename Var.there).encode inputs.lift
      rw [Term.encode_rename]
      exact ((env prior).encode_postRename inputs Var.there).symm
  · intros
    rfl

private theorem Inputs.instantiate_many (inputs : Inputs sig Δ Θ) (env : Environment sig Γ Δ d)
    (binders : List Ty) :
    (inputs.instantiate env).liftMany binders = (inputs.liftMany binders).instantiate (env.liftMany binders) := by
  induction binders with
  | nil => rfl
  | cons _ rest ih => simp only [Inputs.liftMany, Environment.liftMany, ih, Inputs.instantiate_lift]

private theorem Inputs.instantiate_slot (inputs : Inputs sig Δ Θ) (env : Environment sig Γ Δ d) (slot : Slot) :
    (inputs.instantiate env).liftMany slot.binders = (inputs.liftMany slot.binders).instantiate (env.forSlot slot) := by
  let shifted : Environment sig Γ Δ (d + slot.dimensions) :=
    fun {_} name => (env name).reindex (weakenCube d slot.dimensions)
  have same : inputs.instantiate env = inputs.instantiate shifted := by
    apply Inputs.ext
    · exact fun name => ((env name).encode_reindex inputs _).symm
    · intros
      rfl
  exact (congrArg (fun data => data.liftMany slot.binders) same).trans (inputs.instantiate_many shifted slot.binders)

mutual
private theorem Term.encode_subst (inputs : Inputs sig Δ Θ) (env : Environment sig Γ Δ d) :
    (term : Term sig Γ d A) → (term.subst env).encode inputs = term.encode (inputs.instantiate env)
  | .var _ => rfl
  | .lam body => by
    simp only [Term.subst, Term.encode, body.encode_subst inputs.lift env.lift, Inputs.instantiate_lift]
  | .app fn arg => by simp only [Term.subst, Term.encode, fn.encode_subst inputs env, arg.encode_subst inputs env]
  | .cut arg body => by
    simp only [Term.subst, Term.encode, body.encode_subst inputs.lift env.lift,
      arg.encode_subst inputs env, Inputs.instantiate_lift]
  | .native _ _ operands => operands.encode_subst inputs env _

private theorem Operands.encode_subst (inputs : Inputs sig Δ Θ) (env : Environment sig Γ Δ d) :
    (operands : Operands sig Γ d slots) → (head : SimpleFunctions.Term Θ 0 (spine (slots.map Slot.operator) A)) →
    (operands.subst env).encode inputs head = operands.encode (inputs.instantiate env) head
  | .nil, _ => rfl
  | .cons (slot := slot) body tail, head => by
    rw [Operands.subst, Operands.encode, Operands.encode,
      body.encode_subst (inputs.liftMany slot.binders) (env.forSlot slot), ← Inputs.instantiate_slot]
    exact tail.encode_subst inputs env _
end

private theorem encode_beta (inputs : Inputs sig Γ Δ) (argument : Term sig Γ d A)
    (body : Term sig (A :: Γ) d B) :
    SimpleFunctions.beta (body.encode inputs.lift) (argument.encode inputs) =
      (body.subst (Environment.single argument)).encode inputs := by
  rw [Term.encode_subst, SimpleFunctions.beta, ← Term.encode_postSubst]
  apply congrArg (fun data => body.encode data)
  apply Inputs.ext
  · intro _ name
    cases name with
    | here => rfl
    | there prior =>
      change ((inputs.locals prior).rename Var.there).subst
        (SimpleFunctions.Environment.single (argument.encode inputs)) = inputs.locals prior
      rw [SimpleFunctions.Term.subst_rename]
      exact (inputs.locals prior).subst_identity
  · intro _ name
    change ((inputs.rigid name).rename Var.there).subst
      (SimpleFunctions.Environment.single (argument.encode inputs)) = inputs.rigid name
    rw [SimpleFunctions.Term.subst_rename]
    exact (inputs.rigid name).subst_identity

private def withRigid (sig : Signature) (Γ : List Ty) : Inputs sig Γ (Γ ++ sig.constants) :=
  ⟨fun {_} name => .var (outerVar sig.constants name), fun {_} name => .var (rigidVar Γ name)⟩

def Term.erase (term : Term sig Γ d A) : SimpleFunctions.Term (Γ ++ sig.constants) 0 A :=
  term.encode (withRigid sig Γ)

theorem Term.erase_reindex (term : Term sig Γ d A) (sub : CubeSub d e) :
    (term.reindex sub).erase = term.erase :=
  term.encode_reindex (withRigid sig Γ) sub

mutual
/-- Compatible ordinary beta and principal cuts through all native
operand positions, with the original rule data held fixed. -/
inductive Step (sig : Signature) : {Γ : List Ty} → {d : Nat} → {A : Ty} →
    Term sig Γ d A → Term sig Γ d A → Prop
  | beta (argument : Term sig Γ d A) (body : Term sig (A :: Γ) d B) :
      Step sig (.app (.lam body) argument) (body.subst (Environment.single argument))
  | principal (argument : Term sig Γ d A) (body : Term sig (A :: Γ) d B) :
      Step sig (.cut argument body) (body.subst (Environment.single argument))
  | lam {before after : Term sig (A :: Γ) d B} :
      Step sig before after → Step sig (.lam before) (.lam after)
  | fn {before after : Term sig Γ d (.arrow A B)} (argument : Term sig Γ d A) :
      Step sig before after → Step sig (.app before argument) (.app after argument)
  | arg (function : Term sig Γ d (.arrow A B)) {before after : Term sig Γ d A} :
      Step sig before after → Step sig (.app function before) (.app function after)
  | cutArg (body : Term sig (A :: Γ) d B) {before after : Term sig Γ d A} :
      Step sig before after → Step sig (.cut before body) (.cut after body)
  | cutBody (argument : Term sig Γ d A) {before after : Term sig (A :: Γ) d B} :
      Step sig before after → Step sig (.cut argument before) (.cut argument after)
  | native (rule : sig.Rule) (data : sig.Data rule d) {before after : Operands sig Γ d (sig.slots rule)} :
      OperandStep sig before after → Step sig (.native rule data before) (.native rule data after)

inductive OperandStep (sig : Signature) : {Γ : List Ty} → {d : Nat} → {slots : List Slot} →
    Operands sig Γ d slots → Operands sig Γ d slots → Prop
  | first {slot : Slot} {before after : Term sig (slot.binders ++ Γ) (d + slot.dimensions) slot.rank}
      (tail : Operands sig Γ d slots) :
      Step sig before after → OperandStep sig (.cons (slot := slot) before tail) (.cons after tail)
  | rest {slot : Slot} (body : Term sig (slot.binders ++ Γ) (d + slot.dimensions) slot.rank)
      {before after : Operands sig Γ d slots} :
      OperandStep sig before after → OperandStep sig (.cons (slot := slot) body before) (.cons body after)
end

private theorem eraseBinder_step : (binders : List Ty) → {A : Ty} →
    {before after : SimpleFunctions.Term (binders ++ Γ) 0 A} →
    SimpleFunctions.BetaStep before after → SimpleFunctions.BetaStep (eraseBinder binders before) (eraseBinder binders after)
  | [], _, _, _, move => move
  | _ :: rest, _, _, _, move => eraseBinder_step rest (.lam move)

private theorem Operands.encode_head_step (inputs : Inputs sig Γ Δ) :
    (args : Operands sig Γ d slots) →
    {first next : SimpleFunctions.Term Δ 0 (spine (slots.map Slot.operator) A)} →
    SimpleFunctions.BetaStep first next →
    SimpleFunctions.BetaStep (args.encode inputs first) (args.encode inputs next)
  | .nil, _, _, move => move
  | .cons _ remaining, _, _, move => Operands.encode_head_step inputs remaining (.appFun move)

mutual
private theorem Step.encode_step (inputs : Inputs sig Γ Δ) :
    {before after : Term sig Γ d A} → Step sig before after →
    SimpleFunctions.BetaStep (before.encode inputs) (after.encode inputs)
  | _, _, .beta arg body => encode_beta inputs arg body ▸ .head _ _
  | _, _, .principal arg body => encode_beta inputs arg body ▸ .head _ _
  | _, _, .lam move => .lam (Step.encode_step inputs.lift move)
  | _, _, .fn _ move => .appFun (Step.encode_step inputs move)
  | _, _, .arg _ move => .appArg (Step.encode_step inputs move)
  | _, _, .cutArg _ move => .appArg (Step.encode_step inputs move)
  | _, _, .cutBody _ move => .appFun (.lam (Step.encode_step inputs.lift move))
  | _, _, .native rule _ move => OperandStep.encode_step inputs move (inputs.rigid (sig.rigid rule))

private theorem OperandStep.encode_step (inputs : Inputs sig Γ Δ) :
    {slots : List Slot} → {before after : Operands sig Γ d slots} → OperandStep sig before after →
    (head : SimpleFunctions.Term Δ 0 (spine (slots.map Slot.operator) A)) →
    SimpleFunctions.BetaStep (before.encode inputs head) (after.encode inputs head)
  | _, _, _, .first tail move, _ =>
    Operands.encode_head_step inputs tail (.appArg (eraseBinder_step _ (Step.encode_step (inputs.liftMany _) move)))
  | _, _, _, .rest _ move, _ => OperandStep.encode_step inputs move _
end

theorem Step.erase_step {before after : Term sig Γ d A} (move : Step sig before after) :
    SimpleFunctions.BetaStep before.erase after.erase :=
  move.encode_step (withRigid sig Γ)

mutual
theorem Step.reindex (sub : CubeSub d e) :
    {before after : Term sig Γ d A} → Step sig before after → Step sig (before.reindex sub) (after.reindex sub)
  | _, _, .beta arg body => by
    rw [Term.reindex_subst, Environment.single_reindex]
    exact .beta (arg.reindex sub) (body.reindex sub)
  | _, _, .principal arg body => by
    rw [Term.reindex_subst, Environment.single_reindex]
    exact .principal (arg.reindex sub) (body.reindex sub)
  | _, _, .lam move => .lam (Step.reindex sub move)
  | _, _, .fn arg move => .fn (arg.reindex sub) (Step.reindex sub move)
  | _, _, .arg fn move => .arg (fn.reindex sub) (Step.reindex sub move)
  | _, _, .cutArg body move => .cutArg (body.reindex sub) (Step.reindex sub move)
  | _, _, .cutBody arg move => .cutBody (arg.reindex sub) (Step.reindex sub move)
  | _, _, .native rule data move => .native rule (sig.restrict data sub) (OperandStep.reindex sub move)

theorem OperandStep.reindex (sub : CubeSub d e) :
    {slots : List Slot} → {before after : Operands sig Γ d slots} →
    OperandStep sig before after → OperandStep sig (before.reindex sub) (after.reindex sub)
  | _, _, _, .first tail move => .first (tail.reindex sub) (Step.reindex (liftCube sub _) move)
  | _, _, _, .rest body move => .rest (body.reindex (liftCube sub _)) (OperandStep.reindex sub move)
end

def Term.measure (term : Term sig Γ d A) : Nat :=
  SimpleFunctions.betaMeasure term.erase

theorem Step.decreases {before after : Term sig Γ d A} (move : Step sig before after) :
    after.measure < before.measure :=
  move.erase_step.measure_decreases

theorem step_wellFounded (sig : Signature) (Γ : List Ty) (d : Nat) (A : Ty) :
    WellFounded (fun after before : Term sig Γ d A => Step sig before after) :=
  Subrelation.wf (fun move => Step.decreases move) (measure Term.measure).wf

abbrev Reduct (term : Term sig Γ d A) := {out : Term sig Γ d A // Step sig term out}
abbrev OperandReduct (terms : Operands sig Γ d slots) :=
  {out : Operands sig Γ d slots // OperandStep sig terms out}

private def applicationHead (arg : Term sig Γ d A) :
    (function : Term sig Γ d (.arrow A B)) → Option (Reduct (Term.app function arg))
  | .lam body => some ⟨_, .beta arg body⟩
  | _ => none

mutual
def Term.next : (term : Term sig Γ d A) → Option (Reduct term)
  | .var _ => none
  | .lam body => body.next.map (fun move => ⟨.lam move.val, .lam move.property⟩)
  | .app function argument =>
    (applicationHead argument function).orElse (fun _ =>
      (function.next.map (fun move => ⟨.app move.val argument, .fn argument move.property⟩)).orElse
        (fun _ => argument.next.map (fun move => ⟨.app function move.val, .arg function move.property⟩)))
  | .cut argument body => some ⟨_, .principal argument body⟩
  | .native rule data args => args.next.map (fun move => ⟨.native rule data move.val, .native rule data move.property⟩)

def Operands.next : (args : Operands sig Γ d slots) → Option (OperandReduct args)
  | .nil => none
  | .cons body remaining =>
    (body.next.map (fun move => ⟨.cons move.val remaining, .first remaining move.property⟩)).orElse
      (fun _ => remaining.next.map (fun move => ⟨.cons body move.val, .rest body move.property⟩))
end

def Reduct.reindex {term : Term sig Γ d A} (step : Reduct term) (sub : CubeSub d e) :
    Reduct (term.reindex sub) :=
  ⟨step.val.reindex sub, step.property.reindex sub⟩

def OperandReduct.reindex {terms : Operands sig Γ d slots} (step : OperandReduct terms) (sub : CubeSub d e) :
    OperandReduct (terms.reindex sub) :=
  ⟨step.val.reindex sub, step.property.reindex sub⟩

private def Term.isLambda : Term sig Γ d A → Bool
  | .lam _ => true
  | _ => false

private theorem Term.isLambda_reindex (term : Term sig Γ d A) (sub : CubeSub d e) :
    (term.reindex sub).isLambda = term.isLambda := by
  cases term <;> rfl

private theorem applicationHead_lambda (fn : Term sig Γ d (.arrow A B))
    (active : fn.isLambda = true) : ∃ body, fn = .lam body := by
  unfold Term.isLambda at active
  split at active
  · rename_i rank written
    obtain ⟨rfl, rfl⟩ := Ty.arrow.inj rank
    exact ⟨_, eq_of_heq written⟩
  all_goals contradiction

private theorem applicationHead_isSome (arg : Term sig Γ d A) (fn : Term sig Γ d (.arrow A B)) :
    (applicationHead arg fn).isSome = fn.isLambda := by
  unfold applicationHead
  split
  · rfl
  · rename_i written impossible
    cases isLam : fn.isLambda with
    | false => rfl
    | true =>
      obtain ⟨body, same⟩ := applicationHead_lambda fn isLam
      exact (impossible body same).elim

private theorem applicationHead_reindex (arg : Term sig Γ d A) (fn : Term sig Γ d (.arrow A B)) (sub : CubeSub d e) :
    applicationHead (arg.reindex sub) (fn.reindex sub) =
      (applicationHead arg fn).map (fun move => move.reindex sub) := by
  cases found : applicationHead arg fn with
  | none =>
    have inactive : fn.isLambda = false := (applicationHead_isSome arg fn).symm.trans (congrArg Option.isSome found)
    have new := (applicationHead_isSome (arg.reindex sub) (fn.reindex sub)).trans
      ((fn.isLambda_reindex sub).trans inactive)
    cases seen : applicationHead (arg.reindex sub) (fn.reindex sub) with
    | none => rfl
    | some _ =>
      rw [seen] at new
      contradiction
  | some accepted =>
    have active := (applicationHead_isSome arg fn).symm.trans (congrArg Option.isSome found)
    obtain ⟨body, rfl⟩ := applicationHead_lambda fn active
    cases Option.some.inj found
    simp only [applicationHead, Term.reindex, Reduct.reindex, Term.reindex_subst, Environment.single_reindex,
      Option.map_some]

mutual
theorem Term.next_reindex : (term : Term sig Γ d A) → (sub : CubeSub d e) →
    (term.reindex sub).next = term.next.map (fun move => move.reindex sub)
  | .var _, _ => rfl
  | .cut _ _, _ => by
    simp only [Term.reindex, Term.next, Option.map_some, Reduct.reindex, Term.reindex_subst, Environment.single_reindex]
  | .lam body, sub => by
    simp only [Term.reindex, Term.next, body.next_reindex sub, Option.map_map]
    cases body.next <;> rfl
  | .app fn arg, sub => by
    simp only [Term.reindex, Term.next, applicationHead_reindex, fn.next_reindex sub, arg.next_reindex sub,
      Option.map_map]
    cases applicationHead arg fn <;> cases fn.next <;> cases arg.next <;> rfl
  | .native rule data args, sub => by
    simp only [Term.reindex, Term.next, args.next_reindex sub, Option.map_map]
    cases args.next <;> rfl

theorem Operands.next_reindex : (terms : Operands sig Γ d slots) → (sub : CubeSub d e) →
    (terms.reindex sub).next = terms.next.map (fun move => move.reindex sub)
  | .nil, _ => rfl
  | .cons (slot := slot) body tail, sub => by
    simp only [Operands.reindex, Operands.next, body.next_reindex (liftCube sub slot.dimensions),
      tail.next_reindex sub, Option.map_map]
    cases body.next <;> cases tail.next <;> rfl
end

mutual
theorem Step.next_isSome : {before after : Term sig Γ d A} → Step sig before after → before.next.isSome = true
  | _, _, .beta _ _ => rfl
  | _, _, .principal _ _ => rfl
  | _, _, .lam move => by simp [Term.next, Step.next_isSome move]
  | _, _, .fn (before := before) arg move => by
    cases first : applicationHead arg before <;>
      simp [Term.next, first, Step.next_isSome move]
  | _, _, .arg function (before := before) move => by
    cases first : applicationHead before function <;>
      simp [Term.next, first, Step.next_isSome move]
  | _, _, .cutArg _ _ => rfl
  | _, _, .cutBody _ _ => rfl
  | _, _, .native _ _ move => by simp [Term.next, OperandStep.next_isSome move]

theorem OperandStep.next_isSome : {slots : List Slot} → {before after : Operands sig Γ d slots} →
    OperandStep sig before after → before.next.isSome = true
  | _, _, _, .first _ move => by simp [Operands.next, Step.next_isSome move]
  | _, _, _, .rest _ move => by simp [Operands.next, OperandStep.next_isSome move]
end

mutual
def Term.cutFree : Term sig Γ d A → Prop
  | .var _ => True
  | .lam body => body.cutFree
  | .app fn arg => fn.cutFree ∧ arg.cutFree
  | .cut _ _ => False
  | .native _ _ args => args.cutFree

def Operands.cutFree : Operands sig Γ d slots → Prop
  | .nil => True
  | .cons body rest => body.cutFree ∧ rest.cutFree
end

mutual
theorem Term.terminal_cutFree : (term : Term sig Γ d A) →
    (∀ out, ¬ Step sig term out) → term.cutFree
  | .var _, _ => True.intro
  | .lam body, terminal => body.terminal_cutFree (fun _ move => terminal _ (.lam move))
  | .app fn arg, terminal =>
    ⟨fn.terminal_cutFree (fun _ move => terminal _ (.fn arg move)),
      arg.terminal_cutFree (fun _ move => terminal _ (.arg fn move))⟩
  | .cut arg body, terminal => terminal _ (.principal arg body)
  | .native rule data args, terminal => args.terminal_cutFree (fun _ move => terminal _ (.native rule data move))

theorem Operands.terminal_cutFree : (terms : Operands sig Γ d slots) →
    (∀ out, ¬ OperandStep sig terms out) → terms.cutFree
  | .nil, _ => True.intro
  | .cons body rest, terminal =>
    ⟨body.terminal_cutFree (fun _ move => terminal _ (.first rest move)),
      rest.terminal_cutFree (fun _ move => terminal _ (.rest body move))⟩
end

structure Normalization (term : Term sig Γ d A) where
  normal : Term sig Γ d A
  path : SimpleFunctions.ReductionPath (Step sig) term normal
  terminal : ∀ out, ¬ Step sig normal out

/-- The same decreasing measure certifies the executable search,
including under all ordinary and dimensional operand binders. -/
def Term.normalize (term : Term sig Γ d A) : Normalization term :=
  match chosen : term.next with
  | none => ⟨term, .refl term, by
      intro out move
      have found := move.next_isSome
      rw [chosen] at found
      contradiction⟩
  | some reduct =>
    let rest := reduct.val.normalize
    ⟨rest.normal, .more reduct.property rest.path, rest.terminal⟩
termination_by term.measure
decreasing_by exact reduct.property.decreases

theorem Term.normalize_cutFree (term : Term sig Γ d A) : term.normalize.normal.cutFree :=
  term.normalize.normal.terminal_cutFree term.normalize.terminal

private theorem Term.normal_none (term : Term sig Γ d A) (none : term.next = none) :
    term.normalize.normal = term := by
  rw [Term.normalize]
  split
  · rfl
  · simp_all

private theorem Term.normal_some (term : Term sig Γ d A) (move : Reduct term) (chosen : term.next = some move) :
    term.normalize.normal = move.val.normalize.normal := by
  rw [Term.normalize]
  split
  · simp_all
  · rename_i next found
    cases Option.some.inj (found.symm.trans chosen)
    rfl

theorem Term.normalize_reindex (term : Term sig Γ d A) (sub : CubeSub d e) :
    (term.reindex sub).normalize.normal = term.normalize.normal.reindex sub := by
  cases selected : term.next with
  | none =>
    rw [term.normal_none selected, (term.reindex sub).normal_none
      ((term.next_reindex sub).trans (congrArg (Option.map (fun move => move.reindex sub)) selected))]
  | some move =>
    have reselected : (term.reindex sub).next = some (move.reindex sub) :=
      (term.next_reindex sub).trans (congrArg (Option.map (fun step => step.reindex sub)) selected)
    rw [(term.reindex sub).normal_some (move.reindex sub) reselected, term.normal_some move selected]
    exact move.val.normalize_reindex sub
termination_by term.measure
decreasing_by exact move.property.decreases

namespace Example

private def slot : Slot := ⟨[.nat], 1, .nat⟩

private def signature : Signature where
  constants := [.arrow (.arrow .nat .nat) .nat]
  Rule := Unit
  result _ := .nat
  slots _ := [slot]
  rigid _ := .here
  Data _ d := BoundSides.Dimension d
  restrict written sub := written.subst sub
  restrict_comp written first next := BoundSides.Dimension.subst_compose written first next

private def scopedCut : Term signature [.nat] 2 .nat :=
  .cut (.var .here) (.var (.there .here))

private def written : Term signature [] 1 .nat :=
  .native () (.literal 0 true) (.cons (slot := slot) scopedCut .nil)

private def reduced : Term signature [] 1 .nat :=
  .native () (.literal 0 true) (.cons (slot := slot) (.var .here) .nil)

theorem reduces_under_both_binders : Step signature written reduced :=
  .native (sig := signature) () (.literal 0 true)
    (.first (slot := slot) .nil (.principal (.var .here) (.var (.there .here))))

theorem executable_normal : written.normalize.normal = reduced := by
  rw [Term.normalize]
  change reduced.normalize.normal = reduced
  rw [Term.normalize]
  rfl

end Example

end NatCubical.RankedNativeBeta
