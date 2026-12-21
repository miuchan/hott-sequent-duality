namespace SyntacticCwF.RawBinders

universe u

inductive Kind where
  | type
  | term

/-- The sort of a constructor argument and the number of local variables
    it binds in addition to the ambient scope. -/
structure Argument where
  sort : Kind
  binders : Nat

structure Signature where
  Head : Kind → Type u
  fields : ∀ {sort}, Head sort → List Argument

namespace Signature

variable {S : Signature.{u}} {sort : Kind} (head : S.Head sort)

abbrev positions := Fin (S.fields head).length

abbrev argument (position : positions head) : Argument := (S.fields head).get position

end Signature

/-- Raw terms and types with scope-correct variables. Each argument is in
    its own extended telescope. -/
inductive Expr (S : Signature.{u}) : Nat → Kind → Type u where
  | var {scope} : Fin scope → Expr S scope .term
  | node {scope sort} (head : S.Head sort)
      (children : ∀ position : Signature.positions (S := S) head, Expr S (scope + (Signature.argument (S := S) head position).binders) (Signature.argument (S := S) head position).sort) :
      Expr S scope sort

abbrev Renaming (source target : Nat) := Fin source → Fin target

namespace Renaming

variable {n m k : Nat}

def lift (rename : Renaming n m) : Renaming (n+1) (m+1) :=
  Fin.cases 0 fun address => (rename address).succ

/-- Extend a renaming through an argument's binders, preserving the new variables. -/
def under (count : Nat) (rename : Renaming n m) : Renaming (n+count) (m+count) :=
  match count with
  | 0 => rename
  | count+1 => lift (under count rename)

@[simp] theorem lift_identity : lift (id : Renaming n n) = id := by
  funext address
  exact Fin.cases rfl (fun _ => rfl) address

@[simp] theorem lift_comp (first : Renaming n m) (next : Renaming m k) :
    lift (next ∘ first) = lift next ∘ lift first := by
  funext address
  exact Fin.cases rfl (fun _ => rfl) address

@[simp] theorem under_identity (count : Nat) : under count (id : Renaming n n) = id := by
  induction count with
  | zero => rfl
  | succ count ih => exact (congrArg lift ih).trans lift_identity

@[simp] theorem under_comp (count : Nat) (first : Renaming n m) (next : Renaming m k) :
    under count (next ∘ first) = under count next ∘ under count first := by
  induction count with
  | zero => rfl
  | succ count ih =>
    exact (congrArg lift ih).trans (lift_comp (under count first) (under count next))

end Renaming

namespace Expr

variable {S : Signature.{u}} {n m k : Nat} {sort : Kind}

def rename : {n m : Nat} → {sort : Kind} → Renaming n m → Expr S n sort → Expr S m sort
  | _, _, _, map, .var address => .var (map address)
  | _, _, _, map, .node head children => .node head fun position =>
    rename (map.under (Signature.argument (S := S) head position).binders) (children position)

@[simp] theorem rename_identity (term : Expr S n sort) : term.rename id = term := by
  induction term with
  | var _ => rfl
  | node head children ih =>
    apply congrArg (Expr.node head)
    funext position
    exact (congrArg (fun map => (children position).rename map) (Renaming.under_identity _)).trans (ih position)

theorem rename_comp (first : Renaming n m) (next : Renaming m k) (term : Expr S n sort) :
    (term.rename first).rename next = term.rename (next ∘ first) := by
  induction term generalizing m k with
  | var _ => rfl
  | node head children ih =>
    apply congrArg (Expr.node head)
    funext position
    exact (ih position _ _).trans
      (congrArg (fun map => (children position).rename map) (Renaming.under_comp _ first next).symm)

end Expr

/-- A simultaneous substitution gives a raw term for each original variable. -/
abbrev Substitution (S : Signature.{u}) (source target : Nat) := Fin source → Expr S target .term

namespace Substitution

variable {S : Signature.{u}} {n m k : Nat}

def lift (substitution : Substitution S n m) : Substitution S (n+1) (m+1) :=
  Fin.cases (.var 0) fun earlier => (substitution earlier).rename Fin.succ

/-- Under binders, old images weaken, while each local variable reindexes to itself. -/
def under (count : Nat) (substitution : Substitution S n m) : Substitution S (n+count) (m+count) :=
  match count with
  | 0 => substitution
  | count+1 => lift (under count substitution)

@[simp] theorem lift_identity : lift (Expr.var : Substitution S n n) = Expr.var := by
  funext address
  exact Fin.cases rfl (fun _ => rfl) address

@[simp] theorem under_identity (count : Nat) : under count (Expr.var : Substitution S n n) = Expr.var := by
  induction count with
  | zero => rfl
  | succ count ih => exact (congrArg lift ih).trans lift_identity

/-- Lifting commutes with precomposition by a renaming. -/
theorem under_before_rename (count : Nat) (first : Renaming n m) (next : Substitution S m k) :
    under count (next ∘ first) = under count next ∘ first.under count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    refine (congrArg lift ih).trans ?_
    funext address
    exact Fin.cases rfl (fun _ => rfl) address

/-- Lifting commutes with renaming every term of a substitution. -/
theorem under_after_rename (count : Nat) (first : Substitution S n m) (next : Renaming m k) :
    under count (fun address => (first address).rename next) =
      fun address => (under count first address).rename (next.under count) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    refine (congrArg lift ih).trans ?_
    funext address
    refine Fin.cases rfl (fun earlier => ?_) address
    let term := under count first earlier
    change (term.rename (next.under count)).rename Fin.succ =
      (term.rename Fin.succ).rename (next.under count).lift
    exact (term.rename_comp (next.under count) Fin.succ).trans
      (term.rename_comp Fin.succ (next.under count).lift).symm

end Substitution

namespace Expr

variable {S : Signature.{u}} {n m k : Nat} {sort : Kind}

def substitute : {n m : Nat} → {sort : Kind} → Substitution S n m → Expr S n sort → Expr S m sort
  | _, _, _, map, .var address => map address
  | _, _, _, map, .node head children => .node head fun position =>
    substitute (map.under (Signature.argument (S := S) head position).binders) (children position)

@[simp] theorem substitute_identity (term : Expr S n sort) : term.substitute Expr.var = term := by
  induction term with
  | var _ => rfl
  | node head children ih =>
    apply congrArg (Expr.node head)
    funext position
    exact (congrArg (fun map => (children position).substitute map) (Substitution.under_identity _)).trans
      (ih position)

theorem substitute_rename (first : Renaming n m) (next : Substitution S m k) (term : Expr S n sort) :
    (term.rename first).substitute next = term.substitute (next ∘ first) := by
  induction term generalizing m k with
  | var _ => rfl
  | node head children ih =>
    apply congrArg (Expr.node head)
    funext position
    exact (ih position _ _).trans
      (congrArg (fun map => (children position).substitute map) (Substitution.under_before_rename _ first next).symm)

/-- A substitution consisting of variables is just a renaming. -/
theorem substitute_variables (map : Renaming n m) (term : Expr S n sort) :
    term.substitute (Expr.var ∘ map) = term.rename map :=
  (substitute_rename map Expr.var term).symm.trans (substitute_identity (term.rename map))

theorem rename_substitute (first : Substitution S n m) (next : Renaming m k) (term : Expr S n sort) :
    (term.substitute first).rename next = term.substitute (fun address => (first address).rename next) := by
  induction term generalizing m k with
  | var _ => rfl
  | node head children ih =>
    apply congrArg (Expr.node head)
    funext position
    exact (ih position _ _).trans
      (congrArg (fun map => (children position).substitute map) (Substitution.under_after_rename _ first next).symm)

end Expr

namespace Substitution

variable {S : Signature.{u}} {n m k : Nat}

def thenDo (first : Substitution S n m) (next : Substitution S m k) : Substitution S n k :=
  fun address => (first address).substitute next

@[simp] theorem lift_thenDo (first : Substitution S n m) (next : Substitution S m k) :
    lift (thenDo first next) = thenDo (lift first) (lift next) := by
  funext address
  refine Fin.cases rfl (fun earlier => ?_) address
  change ((first earlier).substitute next).rename Fin.succ = ((first earlier).rename Fin.succ).substitute (lift next)
  exact (Expr.rename_substitute next Fin.succ (first earlier)).trans
    (Expr.substitute_rename Fin.succ (lift next) (first earlier)).symm

@[simp] theorem under_thenDo (count : Nat) (first : Substitution S n m) (next : Substitution S m k) :
    under count (thenDo first next) = thenDo (under count first) (under count next) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    exact (congrArg lift ih).trans (lift_thenDo (under count first) (under count next))

end Substitution

namespace Expr

variable {S : Signature.{u}} {n m k : Nat} {sort : Kind}

/-- Fusing simultaneous substitutions gives literal equality, including in
    arguments whose scopes are extended by any finite number of binders. -/
theorem substitute_comp (first : Substitution S n m) (next : Substitution S m k) (term : Expr S n sort) :
    (term.substitute first).substitute next = term.substitute (first.thenDo next) := by
  induction term generalizing m k with
  | var _ => rfl
  | node head children ih =>
    apply congrArg (Expr.node head)
    funext position
    exact (ih position _ _).trans
      (congrArg (fun map => (children position).substitute map) (Substitution.under_thenDo _ first next).symm)

end Expr
/-- The actual ordered arguments of a node, with the local arity of each
    field fixed by the binding signature. -/
inductive Arguments (S : Signature.{u}) (scope : Nat) : List Argument → Type u where
  | nil : Arguments S scope []
  | cons {field tail} : Expr S (scope + field.binders) field.sort → Arguments S scope tail →
      Arguments S scope (field :: tail)

namespace Arguments

variable {S : Signature.{u}} {n m : Nat} {fields : List Argument}

def atPosition : {fields : List Argument} → Arguments S n fields → (position : Fin fields.length) →
    Expr S (n + (fields.get position).binders) (fields.get position).sort
  | _, .nil, position => Fin.elim0 position
  | _, .cons first rest, position => Fin.cases first (fun earlier => atPosition rest earlier) position

def substitute (map : Substitution S n m) : {fields : List Argument} → Arguments S n fields → Arguments S m fields
  | _, .nil => .nil
  | _, .cons (field := field) first rest => .cons (first.substitute (map.under field.binders)) (substitute map rest)

@[simp] theorem substituted_at (map : Substitution S n m) (args : Arguments S n fields) (position : Fin fields.length) :
    (args.atPosition position).substitute (map.under (fields.get position).binders) =
      (args.substitute map).atPosition position := by
  induction args with
  | nil => exact Fin.elim0 position
  | cons first rest ih => exact Fin.cases rfl (fun earlier => ih earlier) position

/-- Form a raw expression from a constructor and its scope-indexed arguments. -/
def node {sort : Kind} (head : S.Head sort) (args : Arguments S n (S.fields head)) : Expr S n sort :=
  .node head args.atPosition

@[simp] theorem substitute_node {sort : Kind} (head : S.Head sort) (args : Arguments S n (S.fields head))
    (map : Substitution S n m) :
    (node head args).substitute map = node head (args.substitute map) :=
  congrArg (Expr.node head) (funext fun position => substituted_at map args position)

end Arguments

namespace Substitution

variable {S : Signature.{u}} {n m : Nat}

def snoc (old : Substitution S n m) (new : Expr S m .term) : Substitution S (n+1) m := Fin.cases new old

def termSection (value : Expr S n .term) : Substitution S (n+1) n := snoc Expr.var value

/-- Projection forgets the newest variable. -/
def projection (scope : Nat) : Substitution S scope (scope+1) := fun address => .var address.succ

@[simp] theorem projection_section (value : Expr S n .term) :
    thenDo (projection n) (termSection value) = Expr.var := rfl

/-- A substitution to the extended context is determined by its older
    components and its image of the newest variable. -/
theorem tuple_eta (map : Substitution S (n+1) m) :
    snoc (thenDo (projection n) map) (map 0) = map := by
  funext address
  exact Fin.cases rfl (fun _ => rfl) address

/-- Lifting projection and then supplying the newest variable is the
    identity on the extended context. -/
theorem lift_projection_section :
    thenDo (lift (projection n : Substitution S n (n+1))) (termSection (.var 0)) = Expr.var := by
  funext address
  exact Fin.cases rfl (fun _ => rfl) address

/-- The raw section of a supplied term commutes with a lifted substitution. -/
theorem section_exchange (map : Substitution S n m) (value : Expr S n .term) :
    thenDo (termSection value) map = thenDo (lift map) (termSection (value.substitute map)) := by
  funext address
  refine Fin.cases rfl (fun earlier => ?_) address
  change map earlier = ((map earlier).rename Fin.succ).substitute (termSection (value.substitute map))
  exact ((Expr.substitute_rename Fin.succ (termSection (value.substitute map)) (map earlier)).trans
    (Expr.substitute_identity (map earlier))).symm

end Substitution
end SyntacticCwF.RawBinders
