namespace SyntacticCwF.IndexedRaw

/-- Indices have variables and freely generated numerals. A variable may
    also be a term in an indexed fibre. -/
inductive Expr (scope : Nat) (Literal : Type := Nat) : Type where
  | var : Fin scope → Expr scope Literal
  | numeral : Literal → Expr scope Literal

/-- An atomic family is indexed by an actual written term of the index type. -/
inductive Ty (scope : Nat) (Literal : Type := Nat) : Type where
  | index : Ty scope Literal
  | fibre : Nat → Expr scope Literal → Ty scope Literal

/-- Simultaneous terms substituting for all variables of the target. -/
abbrev Sub (source target : Nat) (Literal : Type := Nat) := Fin target → Expr source Literal

namespace Expr

variable {L : Type} {n m k : Nat}

def pull (substitution : Sub n m L) : Expr m L → Expr n L
  | .var address => substitution address
  | .numeral value => .numeral value

@[simp] theorem pull_identity (term : Expr n L) : term.pull Expr.var = term := by
  cases term <;> rfl

end Expr

namespace Sub

variable {L : Type} {n m k l : Nat}

def id (n : Nat) : Sub n n L := Expr.var

def thenDo (first : Sub n m L) (next : Sub m k L) : Sub n k L := fun address => (next address).pull first

def weakening (n : Nat) : Sub (n+1) n L := fun address => .var address.succ

def snoc (substitution : Sub n m L) (last : Expr n L) : Sub n (m+1) L := Fin.cases last substitution

@[simp] theorem snoc_zero (substitution : Sub n m L) (last : Expr n L) : snoc substitution last 0 = last := rfl

@[simp] theorem snoc_succ (substitution : Sub n m L) (last : Expr n L) (address : Fin m) :
    snoc substitution last address.succ = substitution address := rfl

@[simp] theorem snoc_weakening (substitution : Sub n m L) (last : Expr n L) :
    thenDo (snoc substitution last) (weakening m) = substitution := rfl

@[simp] theorem id_then (substitution : Sub n m L) : thenDo (id n) substitution = substitution :=
  funext fun address => (substitution address).pull_identity

@[simp] theorem then_id (substitution : Sub n m L) : thenDo substitution (id m) = substitution := rfl

theorem pull_comp (first : Sub n m L) (next : Sub m k L) (term : Expr k L) :
    (term.pull next).pull first = term.pull (thenDo first next) := by
  cases term <;> rfl

theorem assoc (first : Sub n m L) (next : Sub m k L) (last : Sub k l L) :
    thenDo (thenDo first next) last = thenDo first (thenDo next last) :=
  funext fun address => (pull_comp first next (last address)).symm

end Sub

namespace Ty

variable {L : Type} {n m k : Nat}

def pull (substitution : Sub n m L) : Ty m L → Ty n L
  | .index => .index
  | .fibre name arg => .fibre name (arg.pull substitution)

@[simp] theorem pull_identity (type : Ty n L) : type.pull (Sub.id n) = type := by
  cases type with
  | index => rfl
  | fibre name arg => exact congrArg (Ty.fibre name) arg.pull_identity

theorem pull_comp (first : Sub n m L) (next : Sub m k L) (type : Ty k L) :
    (type.pull next).pull first = type.pull (Sub.thenDo first next) := by
  cases type with
  | index => rfl
  | fibre name arg => exact congrArg (Ty.fibre name) (Sub.pull_comp first next arg)

end Ty

/-- A raw telescope stores each type in the scope preceding its binder. -/
inductive Context (Literal : Type := Nat) : Nat → Type where
  | empty : Context Literal 0
  | snoc : Context Literal n → Ty n Literal → Context Literal (n+1)

namespace Context

variable {L : Type} {n m k : Nat}

/-- A variable's type is read in the whole context after weakening the
    type from its original declaration. -/
def lookup : {n : Nat} → Context L n → Fin n → Ty n L
  | _, .empty => Fin.elim0
  | _, .snoc prior added => Fin.cases (added.pull (Sub.weakening _)) fun earlier =>
    (prior.lookup earlier).pull (Sub.weakening _)

@[simp] theorem lookup_zero (prior : Context L n) (added : Ty n L) :
    (prior.snoc added).lookup 0 = added.pull (Sub.weakening n) := rfl

@[simp] theorem lookup_succ (prior : Context L n) (added : Ty n L) (earlier : Fin n) :
    (prior.snoc added).lookup earlier.succ = (prior.lookup earlier).pull (Sub.weakening n) := rfl

def infer (context : Context L n) : Expr n L → Ty n L
  | .var address => context.lookup address
  | .numeral _ => .index

/-- A fibre type forms only when its index term checks at the index type. -/
def Forms (context : Context L n) : Ty n L → Prop
  | .index => True
  | .fibre _ argument => context.infer argument = .index

inductive Valid : {n : Nat} → Context L n → Prop where
  | empty : Valid .empty
  | snoc {n : Nat} {prior : Context L n} {added : Ty n L} : Valid prior → prior.Forms added → Valid (prior.snoc added)

/-- A typed substitution checks all variables at the actual substituted type
    of their original declaration. -/
def Checks (source : Context L n) (target : Context L m) (substitution : Sub n m L) : Prop :=
  ∀ address, source.infer (substitution address) = (target.lookup address).pull substitution

theorem infer_pull {source : Context L n} {target : Context L m} {substitution : Sub n m L}
    (typed : source.Checks target substitution) (term : Expr m L) :
    source.infer (term.pull substitution) = (target.infer term).pull substitution := by
  cases term with
  | var address => exact typed address
  | numeral _ => rfl

theorem forms_pull {source : Context L n} {target : Context L m} {substitution : Sub n m L}
    (typed : source.Checks target substitution) {type : Ty m L} (formed : target.Forms type) :
    source.Forms (type.pull substitution) := by
  cases type with
  | index => trivial
  | fibre name argument =>
    exact (infer_pull typed argument).trans (congrArg (Ty.pull substitution) formed)

theorem checks_id (context : Context L n) : context.Checks context (Sub.id n) :=
  fun address => (context.lookup address).pull_identity.symm

theorem checks_then {source : Context L n} {middle : Context L m} {target : Context L k}
    {first : Sub n m L} {next : Sub m k L}
    (firstAt : source.Checks middle first) (nextAt : middle.Checks target next) :
    source.Checks target (Sub.thenDo first next) := by
  intro address
  exact (infer_pull firstAt (next address)).trans
    ((congrArg (Ty.pull first) (nextAt address)).trans (Ty.pull_comp first next (target.lookup address)))

theorem checks_weakening (prior : Context L n) (added : Ty n L) :
    (prior.snoc added).Checks prior (Sub.weakening n) := fun address => prior.lookup_succ added address

theorem checks_snoc {source : Context L n} {target : Context L m} {substitution : Sub n m L}
    {added : Ty m L} {last : Expr n L} (typed : source.Checks target substitution)
    (lastAt : source.infer last = added.pull substitution) : source.Checks (target.snoc added) (substitution.snoc last) := by
  intro address
  refine Fin.cases ?_ (fun earlier => ?_) address
  · simpa only [Sub.snoc_zero, lookup_zero, Ty.pull_comp, Sub.snoc_weakening] using lastAt
  · simpa only [Sub.snoc_succ, lookup_succ, Ty.pull_comp, Sub.snoc_weakening] using typed earlier

/-- Every declared variable has a well-formed type in the whole context. -/
theorem lookup_forms {context : Context L n} (typed : Valid context) (address : Fin n) : context.Forms (context.lookup address) := by
  induction typed with
  | empty => exact Fin.elim0 address
  | @snoc n prior added validPrior formed earlier =>
    refine Fin.cases ?_ (fun address => ?_) address
    · exact forms_pull (checks_weakening prior added) formed
    · exact forms_pull (checks_weakening prior added) (earlier address)

end Context
end SyntacticCwF.IndexedRaw
