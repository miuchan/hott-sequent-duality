import SyntacticCwFHoTTIdentityTuples

namespace SyntacticCwF.HoTTJudgments

open HoTTRaw (Ty Term signature)
open RawBinders (Expr Kind)

variable {n : Nat}

abbrev weaken {sort : Kind} (expression : Expr signature n sort) : Expr signature (n+1) sort :=
  expression.rename Fin.succ

abbrev newest (n : Nat) : Term (n+1) := .var 0

/-- The last declaration of the `J` motive context is the identity of
    the two freshly bound endpoints. -/
def identityHypothesis (A : Ty n) : Ty (n+2) :=
  HoTTRaw.identity (weaken (weaken A)) (.var (0 : Fin (n+1)).succ) (.var 0)

end SyntacticCwF.HoTTJudgments

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments (newest)
open HoTTRaw (Ty Term Sub)
open RawBinders (Substitution)

variable {n : Nat}

/-- The written sum eliminator with the principal pair in the newest position. -/
def sigmaHeadTerm (A : Ty n) (B C : Ty (n+1)) (branch : Term (n+2)) : Term (n+1) :=
  let p : Sub n (n+1) := Substitution.projection n
  HoTTRaw.sigmaElim (A.substitute p) (B.substitute p.lift) (C.substitute p.lift) (branch.substitute (p.under 2)) (newest n)

end SyntacticCwF.HoTTSequent

namespace SyntacticCwF.HoTTEquivalence

open HoTTJudgments (weaken newest identityHypothesis)
open HoTTRaw (Ty Term)

variable {n : Nat}

/-- A nondependent arrow is a product whose codomain forgets the new argument. -/
def arrow (A B : Ty n) : Ty n := HoTTRaw.pi A (weaken B)

def application (A B : Ty n) (function argument : Term n) : Term n :=
  HoTTRaw.apply A (weaken B) function argument

/-- Over the domain variable, this is the identity from its image to the
    weakened target point. -/
def fibreBody (A B : Ty n) (function point : Term n) : Ty (n+1) :=
  HoTTRaw.identity (weaken B)
    (application (weaken A) (weaken B) (weaken function) (newest n)) (weaken point)

/-- `Σ x : A. Id_B(f x,y)`, with actual dependent syntax under the binder. -/
def Fib (A B : Ty n) (function point : Term n) : Ty n := HoTTRaw.sigma A (fibreBody A B function point)

/-- `Σ c : X. Π x : X. Id_X(c,x)`. -/
def isContr (X : Ty n) : Ty n := HoTTRaw.sigma X (HoTTRaw.pi (weaken X) (identityHypothesis X))

/-- `Π y : B. isContr(Fib(f,y))`. -/
def isEquiv (A B : Ty n) (function : Term n) : Ty n :=
  HoTTRaw.pi B (isContr (Fib (weaken A) (weaken B) (weaken function) (newest n)))

/-- `Σ f : A → B. isEquiv(f)`. -/
def Equiv (A B : Ty n) : Ty n := HoTTRaw.sigma (arrow A B) (isEquiv (weaken A) (weaken B) (newest n))

/-- The written identity function is abstraction of the actual newest variable. -/
def identityFunction (A : Ty n) : Term n := HoTTRaw.lambda A (weaken A) (newest n)

/-- The reflexive center of an identity fibre is the annotated pair `(y,refl y)`. -/
def identityFibreCenter (A : Ty n) (y : Term n) : Term n :=
  HoTTRaw.pair A (fibreBody A A (identityFunction A) y) y (HoTTRaw.refl A y)

/-- The raw pair in an identity fibre represented by its domain point and a path. -/
def identityFibreElement (A : Ty n) (x y p : Term n) : Term n :=
  HoTTRaw.pair A (fibreBody A A (identityFunction A) y) x p

/-- The specified path in the fibre goes from its reflexive center to the
    actual pair at the other endpoint. -/
def identityFibrePath (A : Ty n) (x y p : Term n) : Ty n :=
  HoTTRaw.identity (Fib A A (identityFunction A) y) (identityFibreCenter A y) (identityFibreElement A x y p)

/-- The motive of the identity-fibre contraction. It actually depends on
    both endpoints and their proof in the original three-variable J context. -/
def identityFibreMotive (A : Ty n) : Ty (n+3) :=
  identityFibrePath (weaken (weaken (weaken A))) (.var (0 : Fin (n+1)).succ.succ) (.var (0 : Fin (n+2)).succ) (newest (n+2))

def fibreCenterRefl (A : Ty n) (x : Term n) : Term n :=
  HoTTRaw.refl (Fib A A (identityFunction A) x) (identityFibreCenter A x)

/-- The written `J` that contracts the pair of a point and a path to the
    reflexive center of the identity fibre. -/
def contractIdentityPair (A : Ty n) (x y p : Term n) : Term n :=
  HoTTRaw.j A (identityFibreMotive A) (fibreCenterRefl (weaken A) (newest n)) x y p

/-- Paths from the specified center to the newest variable, as a type over
    the original display extended by that variable. -/
def contractionMotive (X : Ty n) (center : Term n) : Ty (n+1) :=
  HoTTRaw.identity (weaken X) (weaken center) (newest n)

def identityFibreBranch (A : Ty n) (y : Term n) : Term (n+2) :=
  contractIdentityPair (weaken (weaken A)) (.var (0 : Fin (n+1)).succ) (weaken (weaken y)) (newest (n+1))

/-- Sum elimination turns the checked branch into a contraction on every
    element of the identity fibre. -/
def identityFibreContraction (A : Ty n) (y : Term n) : Term n :=
  let X := Fib A A (identityFunction A) y
  let C := contractionMotive X (identityFibreCenter A y)
  HoTTRaw.lambda X C (HoTTSequent.sigmaHeadTerm A (fibreBody A A (identityFunction A) y) C (identityFibreBranch A y))

/-- The reflexive center and the dependent contraction are the actual
    two members of `isContr` for an identity fibre. -/
def identityFibreContractible (A : Ty n) (y : Term n) : Term n :=
  let X := Fib A A (identityFunction A) y
  HoTTRaw.pair X (HoTTRaw.pi (weaken X) (identityHypothesis X)) (identityFibreCenter A y) (identityFibreContraction A y)

/-- The identity function together with the actual fibrewise contraction. -/
def identityIsEquiv (A : Ty n) : Term n :=
  HoTTRaw.lambda A (isContr (Fib (weaken A) (weaken A) (weaken (identityFunction A)) (newest n)))
    (identityFibreContractible (weaken A) (newest n))

/-- The identity equivalence is the identity function with its actual
    checked fibrewise contraction. -/
def identityEquivalence (A : Ty n) : Term n :=
  HoTTRaw.pair (arrow A A) (isEquiv (weaken A) (weaken A) (newest n)) (identityFunction A) (identityIsEquiv A)

end SyntacticCwF.HoTTEquivalence

namespace SyntacticCwF.HoTTUnivalence

open HoTTJudgments (weaken newest)
open HoTTEquivalence (Equiv identityEquivalence isEquiv)
open HoTTRaw (Ty Term Sub)
open RawBinders (Expr Substitution)

variable {n m : Nat}

def codePath (u v : Term n) : Ty n := HoTTRaw.identity HoTTRaw.universeType u v

def codeEquivalence (u v : Term n) : Ty n := Equiv (HoTTRaw.decode u) (HoTTRaw.decode v)

/-- The universe J motive reads the two bound codes as actual Tarski
    families in its three-variable context. -/
def codeEquivalenceMotive (n : Nat) : Ty (n+3) :=
  codeEquivalence (.var (0 : Fin (n+1)).succ.succ) (.var (0 : Fin (n+2)).succ)

/-- `idtoequiv` applied to a path is the genuine universe `J` term with
    the checked identity equivalence as its diagonal method. -/
def idToEquiv (u v p : Term n) : Term n :=
  HoTTRaw.j HoTTRaw.universeType (codeEquivalenceMotive n)
    (identityEquivalence (HoTTRaw.decode (newest n))) u v p

/-- The written function from code identities to equivalences of the two
    decoded types, abstracted over its newest proof variable. -/
def idToEquivMap (u v : Term n) : Term n :=
  HoTTRaw.lambda (codePath u v) (weaken (codeEquivalence u v)) (idToEquiv (weaken u) (weaken v) (newest n))

abbrev earlierCode : Term 2 := .var (0 : Fin 1).succ

abbrev latestCode : Term 2 := .var 0

/-- The closed type of univalence, formed from the checked universe J map
    and its contractible-fibre predicate. -/
def uaType : Ty 0 :=
  HoTTRaw.pi HoTTRaw.universeType (HoTTRaw.pi HoTTRaw.universeType
    (isEquiv (codePath earlierCode latestCode) (codeEquivalence earlierCode latestCode) (idToEquivMap earlierCode latestCode)))

/-- The closed declaration type in an arbitrary written scope. -/
def uaTypeAt (scope : Nat) : Ty scope := uaType.substitute (Fin.elim0 : Sub 0 scope)

/-- Reindexing a closed type uses the unique empty substitution. -/
@[simp] theorem uaTypeAt_substitute (map : Sub n m) : (uaTypeAt n).substitute map = uaTypeAt m := by
  have same : Substitution.thenDo (Fin.elim0 : Sub 0 n) map = (Fin.elim0 : Sub 0 m) := funext fun address => Fin.elim0 address
  unfold uaTypeAt
  rw [Expr.substitute_comp, same]

end SyntacticCwF.HoTTUnivalence
