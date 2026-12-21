import SyntacticCwFHoTTSequentStructuralTranslation

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)

section IntrinsicSubstitutions

variable {n m : Nat} {Γ : Context n} {Δ : Context m}

/-- Reindex an intrinsic term tree along exact raw term and type equations. -/
def TermDerivation.relabel {a b : Term n} {A B : Ty n} (term : a = b) (type : A = B)
    (tree : TermDerivation Γ a A) : TermDerivation Γ b B := by
  cases term
  cases type
  exact tree

def TermTuple.relabel {f g : Sub n m} (same : f = g) (tuple : TermTuple Γ Δ f) : TermTuple Γ Δ g := by
  cases same
  exact tuple

/-- Pair the identity tuple with the actual supplied term. -/
def TermTuple.termSection {A : Ty n} {value : Term n} (base : WellFormed Γ) (type : Formed Γ A)
    (term : TermDerivation Γ value A) : TermTuple (Γ.snoc A) Γ (Substitution.termSection value) :=
  .pair type (.identity base) (term.relabel rfl (Expr.substitute_identity A).symm)

/-- The intrinsic lift keeps the actual newest variable and reindexes
    every older term in the structural tuple. -/
def TermTuple.lift {map : Sub n m} {A : Ty n} (tuple : TermTuple Γ Δ map)
    (target : WellFormed Δ) (type : Formed Γ A) :
    TermTuple (Γ.snoc A) (Δ.snoc (A.substitute map)) map.lift := by
  let B := A.substitute map
  have BAt : Formed Δ B := type.substitute tuple.typed
  let earlier : TermTuple Γ (Δ.snoc B) (map.thenDo (projection m)) := .compose tuple (.project BAt)
  let q : TermDerivation (Δ.snoc B) (newest m) (weaken B) := .var 0 (.snoc target BAt)
  have typeRead : A.substitute (map.thenDo (projection m)) = weaken B :=
    (Expr.substitute_comp map (projection m) A).symm.trans (substitute_projection B)
  let paired := TermTuple.pair type earlier (q.relabel rfl typeRead.symm)
  have same : (map.thenDo (projection m)).snoc (newest m) = map.lift := by
    funext address
    exact Fin.cases rfl (fun earlier => substitute_projection (map earlier)) address
  exact TermTuple.relabel same paired

def principalVariable {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
    TermDerivation (Γ.snoc A) (newest n) (A.substitute (projection n)) :=
  (TermDerivation.var 0 (.snoc base type)).relabel rfl (substitute_projection A).symm

end IntrinsicSubstitutions

section IntrinsicHeads

variable {n : Nat} {Γ : Context n}

/-- Read a product head as the direct dependent application to the
    newest function variable, using actually weakened term premises. -/
def TermDerivation.readPiHead {A : Ty n} {B : Ty (n+1)} {a : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (argument : TermDerivation Γ a A) :
    TermDerivation (Γ.snoc (HoTTRaw.pi A B)) (piHeadTerm A B a) (piHeadResult B a) := by
  let P := HoTTRaw.pi A B
  let p := projection n
  have PAt : Formed Γ P := .pi domain codomain
  have extended := WellFormed.snoc base PAt
  let projected : TermTuple Γ (Γ.snoc P) p := .project PAt
  have AAt := domain.substitute projected.typed
  have BAt := codomain.substitute (projected.lift extended domain).typed
  have principalRead : P.substitute p = HoTTRaw.pi (A.substitute p) (B.substitute p.lift) := HoTTRaw.substitute_pi p A B
  let function := (principalVariable base PAt).relabel rfl principalRead
  let result := TermDerivation.apply AAt BAt function (argument.substitute projected)
  have reads : (B.substitute p.lift).substitute (Substitution.termSection (a.substitute p)) = piHeadResult B a := by
    rw [Expr.substitute_comp, lift_termSection]
    rfl
  exact result.relabel rfl reads

/-- Read the sum head as a direct dependent eliminator over its newest
    pair variable. The original branch lifts through both component binders. -/
def TermDerivation.readSigmaHead {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (branchAt : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B))) :
    TermDerivation (Γ.snoc (HoTTRaw.sigma A B)) (sigmaHeadTerm A B C branch) C := by
  let P := HoTTRaw.sigma A B
  let p := projection n
  have PAt : Formed Γ P := .sigma domain codomain
  have extended := WellFormed.snoc base PAt
  let projected : TermTuple Γ (Γ.snoc P) p := .project PAt
  have AAt := domain.substitute projected.typed
  let domainTuple := projected.lift extended domain
  have BAt := codomain.substitute domainTuple.typed
  have Preads : P.substitute p = HoTTRaw.sigma (A.substitute p) (B.substitute p.lift) := HoTTRaw.substitute_sigma p A B
  have motiveRead := motive.substitute (projected.lift extended PAt).typed
  have CAt : Formed ((Γ.snoc P).snoc (HoTTRaw.sigma (A.substitute p) (B.substitute p.lift))) (C.substitute p.lift) := by
    rw [← Preads]
    exact motiveRead
  let body := branchAt.substitute (domainTuple.lift (.snoc extended AAt) codomain)
  have branchRead : (C.substitute (sumBranchMap A B)).substitute (p.under 2) =
      (C.substitute p.lift).substitute (sumBranchMap (A.substitute p) (B.substitute p.lift)) := by
    rw [Expr.substitute_comp, Expr.substitute_comp, sumBranchMap_exchange A B p]
  let principal := (principalVariable base PAt).relabel rfl Preads
  let read := TermDerivation.sigmaElim AAt BAt CAt (body.relabel rfl branchRead) principal
  have result : (C.substitute p.lift).substitute (Substitution.termSection (newest n)) = C := by
    rw [Expr.substitute_comp, Substitution.lift_projection_section, Expr.substitute_identity]
  exact read.relabel rfl result

/-- Read the identity head as `J` on the fresh variable. Its actual
    motive and diagonal branch reindex along the two typed lifts. -/
def TermDerivation.readJHead {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b : Term n}
    (base : WellFormed Γ) (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (branchAt : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : TermDerivation Γ a A) (next : TermDerivation Γ b A) :
    TermDerivation (Γ.snoc (HoTTRaw.identity A a b)) (jHeadTerm A C branch a b) (C.substitute (HoTTRaw.identityEndpoints a b)) := by
  let P := HoTTRaw.identity A a b
  let p := projection n
  have PAt : Formed Γ P := .identity type first.typed next.typed
  have extended := WellFormed.snoc base PAt
  let projected : TermTuple Γ (Γ.snoc P) p := .project PAt
  have AAt := type.substitute projected.typed
  have motiveAt := motive.substitute (identityContext_lift base extended type projected.typed)
  let body := branchAt.substitute (projected.lift extended type)
  have branchRead : (C.substitute (HoTTRaw.identityDiagonal A)).substitute p.lift =
      (C.substitute (p.under 3)).substitute (HoTTRaw.identityDiagonal (A.substitute p)) := by
    rw [Expr.substitute_comp, Expr.substitute_comp, HoTTRaw.identityDiagonal_exchange]
  let proof := (principalVariable base PAt).relabel rfl (substitute_identityType A a b p)
  let value := TermDerivation.j AAt motiveAt (body.relabel rfl branchRead)
    (first.substitute projected) (next.substitute projected) proof
  have result : (C.substitute (p.under 3)).substitute
      (identityArguments (a.substitute p) (b.substitute p) (newest n)) = C.substitute (HoTTRaw.identityEndpoints a b) := by
    rw [Expr.substitute_comp, identityHead_arguments]
  exact value.relabel rfl result

end IntrinsicHeads

mutual

/-- Construct the intrinsic term rule tree of an arbitrary sequent proof.
    This recursion follows all premise trees. In particular a head
    becomes a lexical eliminator, with the actual principal variable. -/
def Proof.toTermDerivation : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n}, Proof Γ a A → TermDerivation Γ a A
  | _, _, _, _, .var address base => .var address base
  | _, _, _, _, .lambda domain codomain body => .lambda domain codomain (Proof.toTermDerivation body)
  | _, _, _, _, .pair domain codomain first next => .pair domain codomain (Proof.toTermDerivation first) (Proof.toTermDerivation next)
  | _, _, _, _, .refl type a => .refl type (Proof.toTermDerivation a)
  | _, _, _, _, .piCode domain codomain => .piCode (Proof.toTermDerivation domain) (Proof.toTermDerivation codomain)
  | _, _, _, _, .sigmaCode domain codomain => .sigmaCode (Proof.toTermDerivation domain) (Proof.toTermDerivation codomain)
  | _, _, _, _, .identityCode code first next => .identityCode (Proof.toTermDerivation code) (Proof.toTermDerivation first) (Proof.toTermDerivation next)
  | _, _, _, _, .ua base declaration => .ua base declaration
  | _, _, _, _, .piHead base domain codomain argument => .readPiHead base domain codomain (Proof.toTermDerivation argument)
  | _, _, _, _, .sigmaHead base domain codomain motive branch => .readSigmaHead base domain codomain motive (Proof.toTermDerivation branch)
  | _, _, _, _, .jHead base type motive branch first next =>
    .readJHead base type motive (Proof.toTermDerivation branch) (Proof.toTermDerivation first) (Proof.toTermDerivation next)
  | _, _, _, _, .substitute body map => .substitute (Proof.toTermDerivation body) (SubstitutionProof.toTermTuple map)
  | _, _, _, _, .convert original conversion => .convert (Proof.toTermDerivation original) conversion
  | _, _, _, _, .cut base type head value =>
    .substitute (Proof.toTermDerivation head) (.termSection base type (Proof.toTermDerivation value))
  | _, _, _, _, .continuation base type head body =>
    .substitute (Proof.toTermDerivation body) (.termSection base type (Proof.toTermDerivation head))
termination_by structural _ _ _ _ proof => proof

/-- Read all sequent tuple constructors and recursively translate the
    actual component terms of each dependent pairing. -/
def SubstitutionProof.toTermTuple : ∀ {n m} {Γ : Context n} {Δ : Context m} {map : Sub n m},
    SubstitutionProof Γ Δ map → TermTuple Γ Δ map
  | _, _, _, _, _, .identity base => .identity base
  | _, _, _, _, _, .project type => .project type
  | _, _, _, _, _, .empty base => .empty base
  | _, _, _, _, _, .compose first next => .compose (SubstitutionProof.toTermTuple first) (SubstitutionProof.toTermTuple next)
  | _, _, _, _, _, .pair type earlier value => .pair type (SubstitutionProof.toTermTuple earlier) (Proof.toTermDerivation value)
termination_by structural _ _ _ _ _ proof => proof

end

end SyntacticCwF.HoTTSequent
