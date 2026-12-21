import SyntacticCwFRawBinders

namespace SyntacticCwF.HoTTRaw

open RawBinders (Argument Arguments Expr Kind Renaming Signature Substitution)

/-- The raw heads of the Church-annotated term presentation. -/
inductive Head : Kind → Type where
  | pi : Head .type
  | sigma : Head .type
  | identity : Head .type
  | universe : Head .type
  | decode : Head .type
  | lambda : Head .term
  | apply : Head .term
  | pair : Head .term
  | sigmaElim : Head .term
  | refl : Head .term
  | j : Head .term
  | piCode : Head .term
  | sigmaCode : Head .term
  | identityCode : Head .term
  | ua : Head .term

private def typeField (binders : Nat) : Argument := ⟨.type, binders⟩
private def termField (binders : Nat) : Argument := ⟨.term, binders⟩

/-- Codomains bind one variable. The sum motive and branch bind one and
    two variables. The identity motive and reflexive branch bind three
    and one variables. The axiom has no arguments. -/
def signature : Signature where
  Head := Head
  fields
    | .pi => [typeField 0, typeField 1]
    | .sigma => [typeField 0, typeField 1]
    | .identity => [typeField 0, termField 0, termField 0]
    | .universe => []
    | .decode => [termField 0]
    | .lambda => [typeField 0, typeField 1, termField 1]
    | .apply => [typeField 0, typeField 1, termField 0, termField 0]
    | .pair => [typeField 0, typeField 1, termField 0, termField 0]
    | .sigmaElim => [typeField 0, typeField 1, typeField 1, termField 2, termField 0]
    | .refl => [typeField 0, termField 0]
    | .j => [typeField 0, typeField 3, termField 1, termField 0, termField 0, termField 0]
    | .piCode => [termField 0, termField 1]
    | .sigmaCode => [termField 0, termField 1]
    | .identityCode => [termField 0, termField 0, termField 0]
    | .ua => []

abbrev Ty (scope : Nat) := Expr signature scope .type
abbrev Term (scope : Nat) := Expr signature scope .term
abbrev Sub (source target : Nat) := Substitution signature source target

variable {n m k : Nat}

def pi (domain : Ty n) (body : Ty (n+1)) : Ty n :=
  Arguments.node (S := signature) .pi (.cons domain (.cons body .nil))

def sigma (domain : Ty n) (body : Ty (n+1)) : Ty n :=
  Arguments.node (S := signature) .sigma (.cons domain (.cons body .nil))

def identity (type : Ty n) (first next : Term n) : Ty n :=
  Arguments.node (S := signature) .identity (.cons type (.cons first (.cons next .nil)))

def universeType : Ty n := Arguments.node (S := signature) .universe .nil

def decode (code : Term n) : Ty n := Arguments.node (S := signature) .decode (.cons code .nil)

def lambda (domain : Ty n) (codomain : Ty (n+1)) (body : Term (n+1)) : Term n :=
  Arguments.node (S := signature) .lambda (.cons domain (.cons codomain (.cons body .nil)))

def apply (domain : Ty n) (codomain : Ty (n+1)) (function argument : Term n) : Term n :=
  Arguments.node (S := signature) .apply (.cons domain (.cons codomain (.cons function (.cons argument .nil))))

/-- The literal dependent product η expansion with the fresh argument at index zero. -/
def etaExpansion (A : Ty n) (B : Ty (n+1)) (function : Term n) : Term n :=
  lambda A B (apply (A.rename Fin.succ) (B.substitute (Substitution.projection n).lift) (function.rename Fin.succ) (.var 0))

def pair (domain : Ty n) (codomain : Ty (n+1)) (first next : Term n) : Term n :=
  Arguments.node (S := signature) .pair (.cons domain (.cons codomain (.cons first (.cons next .nil))))

def sigmaElim (domain : Ty n) (codomain motive : Ty (n+1)) (branch : Term (n+2)) (principal : Term n) : Term n :=
  Arguments.node (S := signature) .sigmaElim
    (.cons domain (.cons codomain (.cons motive (.cons branch (.cons principal .nil)))))

def refl (type : Ty n) (term : Term n) : Term n :=
  Arguments.node (S := signature) .refl (.cons type (.cons term .nil))

def j (type : Ty n) (motive : Ty (n+3)) (branch : Term (n+1)) (first next proof : Term n) : Term n :=
  Arguments.node (S := signature) .j
    (.cons type (.cons motive (.cons branch (.cons first (.cons next (.cons proof .nil))))))

def piCode (domain : Term n) (codomain : Term (n+1)) : Term n :=
  Arguments.node (S := signature) .piCode (.cons domain (.cons codomain .nil))

def sigmaCode (domain : Term n) (codomain : Term (n+1)) : Term n :=
  Arguments.node (S := signature) .sigmaCode (.cons domain (.cons codomain .nil))

def identityCode (code first next : Term n) : Term n :=
  Arguments.node (S := signature) .identityCode (.cons code (.cons first (.cons next .nil)))

def ua : Term n := Arguments.node (S := signature) .ua .nil

/-- Both kinds of raw expression obey the same exact fusion law. -/
theorem fusion {sort : Kind} (term : Expr signature n sort) (first : Sub n m) (next : Sub m k) :
    (term.substitute first).substitute next = term.substitute (first.thenDo next) :=
  Expr.substitute_comp first next term

@[simp] theorem substitute_pi (map : Sub n m) (domain : Ty n) (body : Ty (n+1)) :
    (pi domain body).substitute map = pi (domain.substitute map) (body.substitute (map.under 1)) :=
  Arguments.substitute_node (S := signature) .pi (.cons domain (.cons body .nil)) map

@[simp] theorem substitute_sigma (map : Sub n m) (domain : Ty n) (body : Ty (n+1)) :
    (sigma domain body).substitute map = sigma (domain.substitute map) (body.substitute (map.under 1)) :=
  Arguments.substitute_node (S := signature) .sigma (.cons domain (.cons body .nil)) map

@[simp] theorem substitute_sigmaElim (map : Sub n m) (domain : Ty n) (codomain motive : Ty (n+1))
    (branch : Term (n+2)) (principal : Term n) :
    (sigmaElim domain codomain motive branch principal).substitute map =
      sigmaElim (domain.substitute map) (codomain.substitute (map.under 1)) (motive.substitute (map.under 1))
        (branch.substitute (map.under 2)) (principal.substitute map) :=
  Arguments.substitute_node (S := signature) .sigmaElim
    (.cons domain (.cons codomain (.cons motive (.cons branch (.cons principal .nil))))) map

@[simp] theorem substitute_refl (map : Sub n m) (type : Ty n) (term : Term n) :
    (refl type term).substitute map = refl (type.substitute map) (term.substitute map) :=
  Arguments.substitute_node (S := signature) .refl (.cons type (.cons term .nil)) map

@[simp] theorem substitute_j (map : Sub n m) (type : Ty n) (motive : Ty (n+3)) (branch : Term (n+1))
    (first next proof : Term n) :
    (j type motive branch first next proof).substitute map =
      j (type.substitute map) (motive.substitute (map.under 3)) (branch.substitute (map.under 1))
        (first.substitute map) (next.substitute map) (proof.substitute map) :=
  Arguments.substitute_node (S := signature) .j
    (.cons type (.cons motive (.cons branch (.cons first (.cons next (.cons proof .nil)))))) map

@[simp] theorem substitute_piCode (map : Sub n m) (domain : Term n) (codomain : Term (n+1)) :
    (piCode domain codomain).substitute map = piCode (domain.substitute map) (codomain.substitute (map.under 1)) :=
  Arguments.substitute_node (S := signature) .piCode (.cons domain (.cons codomain .nil)) map

@[simp] theorem substitute_sigmaCode (map : Sub n m) (domain : Term n) (codomain : Term (n+1)) :
    (sigmaCode domain codomain).substitute map = sigmaCode (domain.substitute map) (codomain.substitute (map.under 1)) :=
  Arguments.substitute_node (S := signature) .sigmaCode (.cons domain (.cons codomain .nil)) map

@[simp] theorem substitute_ua (map : Sub n m) : (ua : Term n).substitute map = ua :=
  Arguments.substitute_node (S := signature) .ua .nil map

end SyntacticCwF.HoTTRaw
