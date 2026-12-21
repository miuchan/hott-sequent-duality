import SyntacticCwFHoTTRegularity
import SyntacticCwFHoTTDependentIdentity
import SyntacticCwFHoTTSequentStructuralEliminatorSubstitution

namespace SyntacticCwF.HoTTJudgments

open HoTTRaw (Term Ty Sub)
open RawBinders (Expr Substitution)
open HoTTSequent (formed_context substitution_context piPrincipal_substitute sigmaPrincipal_substitute
  sumBranchMap_exchange identityContext_lift identityResult_substitute pairTerm_substitute
  identityCodeTerm_substitute productResult_substitute)

variable {n m : Nat} {Γ : Context n} {Δ : Context m} {a : Term n} {A : Ty n}

/-- The principal result of a written term is determined by its annotations
    and, for a variable, by its declaration. Formation is checked separately. -/
def principalType (Γ : Context n) : Term n → Ty n
  | .var position => Γ.lookup position
  | .node .lambda args => HoTTRaw.pi (args ⟨0, by decide⟩) (args ⟨1, by decide⟩)
  | .node .apply args => (args ⟨1, by decide⟩).substitute (Substitution.termSection (args ⟨3, by decide⟩))
  | .node .pair args => HoTTRaw.sigma (args ⟨0, by decide⟩) (args ⟨1, by decide⟩)
  | .node .sigmaElim args => (args ⟨2, by decide⟩).substitute (Substitution.termSection (args ⟨4, by decide⟩))
  | .node .refl args => HoTTRaw.identity (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) (args ⟨1, by decide⟩)
  | .node .j args => (args ⟨1, by decide⟩).substitute
      (identityArguments (args ⟨3, by decide⟩) (args ⟨4, by decide⟩) (args ⟨5, by decide⟩))
  | .node .piCode _ | .node .sigmaCode _ | .node .identityCode _ => HoTTRaw.universeType
  | .node .ua _ => HoTTUnivalence.uaTypeAt n

/-- The original typing premises of the outer syntax constructor. Inner
    terms retain their own dependent typing and may use conversion. -/
inductive HeadTyping (Γ : Context n) : Term n → Ty n → Prop where
  | var (address : Fin n) : WellFormed Γ → HeadTyping Γ (.var address) (Γ.lookup address)
  | lambda {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)} :
      Formed Γ A → Formed (Γ.snoc A) B → HasTerm (Γ.snoc A) body B →
        HeadTyping Γ (HoTTRaw.lambda A B body) (HoTTRaw.pi A B)
  | apply {A : Ty n} {B : Ty (n+1)} {f a : Term n} :
      Formed Γ A → Formed (Γ.snoc A) B → HasTerm Γ f (HoTTRaw.pi A B) → HasTerm Γ a A →
        HeadTyping Γ (HoTTRaw.apply A B f a) (B.substitute (Substitution.termSection a))
  | pair {A : Ty n} {B : Ty (n+1)} {a b : Term n} :
      Formed Γ A → Formed (Γ.snoc A) B → HasTerm Γ a A → HasTerm Γ b (B.substitute (Substitution.termSection a)) →
        HeadTyping Γ (HoTTRaw.pair A B a b) (HoTTRaw.sigma A B)
  | sigmaElim {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {p : Term n} :
      Formed Γ A → Formed (Γ.snoc A) B → Formed (Γ.snoc (HoTTRaw.sigma A B)) C →
      HasTerm ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)) → HasTerm Γ p (HoTTRaw.sigma A B) →
        HeadTyping Γ (HoTTRaw.sigmaElim A B C branch p) (C.substitute (Substitution.termSection p))
  | refl {A : Ty n} {a : Term n} :
      Formed Γ A → HasTerm Γ a A → HeadTyping Γ (HoTTRaw.refl A a) (HoTTRaw.identity A a a)
  | j {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b p : Term n} :
      Formed Γ A → Formed (identityContext Γ A) C →
      HasTerm (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)) →
      HasTerm Γ a A → HasTerm Γ b A → HasTerm Γ p (HoTTRaw.identity A a b) →
        HeadTyping Γ (HoTTRaw.j A C branch a b p) (C.substitute (identityArguments a b p))
  | piCode {a : Term n} {b : Term (n+1)} :
      HasTerm Γ a HoTTRaw.universeType → HasTerm (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType →
        HeadTyping Γ (HoTTRaw.piCode a b) HoTTRaw.universeType
  | sigmaCode {a : Term n} {b : Term (n+1)} :
      HasTerm Γ a HoTTRaw.universeType → HasTerm (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType →
        HeadTyping Γ (HoTTRaw.sigmaCode a b) HoTTRaw.universeType
  | identityCode {code a b : Term n} :
      HasTerm Γ code HoTTRaw.universeType → HasTerm Γ a (HoTTRaw.decode code) → HasTerm Γ b (HoTTRaw.decode code) →
        HeadTyping Γ (HoTTRaw.identityCode code a b) HoTTRaw.universeType
  | ua : WellFormed Γ → Formed Context.empty HoTTUnivalence.uaType →
      HeadTyping Γ HoTTRaw.ua (HoTTUnivalence.uaTypeAt n)

theorem HeadTyping.result (head : HeadTyping Γ a A) : principalType Γ a = A := by
  cases head <;> rfl

theorem HeadTyping.typed (head : HeadTyping Γ a A) : HasTerm Γ a A := by
  cases head with
  | var address base => exact .var address base
  | lambda domain codomain body => exact .lambda domain codomain body
  | apply domain codomain function argument => exact .apply domain codomain function argument
  | pair domain codomain first next => exact .pair domain codomain first next
  | sigmaElim domain codomain motive method principal => exact .sigmaElim domain codomain motive method principal
  | refl domain point => exact .refl domain point
  | j domain motive method first next path => exact .j domain motive method first next path
  | piCode first next => exact .piCode first next
  | sigmaCode first next => exact .sigmaCode first next
  | identityCode code first next => exact .identityCode code first next
  | ua base declaration => exact .ua base declaration

/-- A typing is justified by the principal rule followed by one conversion. -/
structure PrincipalTyping (Γ : Context n) (term : Term n) (type : Ty n) : Prop where
  head : HeadTyping Γ term (principalType Γ term)
  conversion : TypeEquality Γ (principalType Γ term) type

theorem HeadTyping.principal (head : HeadTyping Γ a A) : PrincipalTyping Γ a A :=
  ⟨head.result.symm ▸ head, head.result.symm ▸ .refl head.typed.type_formed⟩

private theorem HeadTyping.atResult {B : Ty n} (head : HeadTyping Γ a A) (read : A = B) :
    PrincipalTyping Γ a B :=
  read ▸ head.principal

theorem PrincipalTyping.convert {B : Ty n} (typed : PrincipalTyping Γ a A) (step : TypeEquality Γ A B) :
    PrincipalTyping Γ a B :=
  ⟨typed.head, typed.conversion.trans step⟩

/-- Each substitution coordinate checks at the reindexed type of the
    corresponding original variable. -/
def PrincipalCoordinates (Γ : Context n) (Δ : Context m) (map : Sub n m) : Prop :=
  ∀ i, PrincipalTyping Δ (map i) ((Γ.lookup i).substitute map)

private theorem codeBody_substitute {code : Term n} {body : Term (n+1)} {map : Sub n m}
    (domain : HasTerm Γ code HoTTRaw.universeType) (checked : HasTerm (Γ.snoc (HoTTRaw.decode code)) body HoTTRaw.universeType)
    (substitution : TypedSubstitution Γ Δ map) (target : WellFormed Δ) :
    HasTerm (Δ.snoc (HoTTRaw.decode (code.substitute map))) (body.substitute map.lift) HoTTRaw.universeType := by
  have lifted := substitution.lift target (.decode domain)
  rw [DependentIdentity.substitute_decode] at lifted
  have moved := checked.substitute lifted
  rw [DependentIdentity.substitute_universe] at moved
  exact moved

/-- Reindex each genuine premise at the head. In the variable case the
    head of the corresponding substitution coordinate is used. -/
theorem HeadTyping.substitute {map : Sub n m} (head : HeadTyping Γ a A)
    (substitution : TypedSubstitution Γ Δ map) (coordinates : PrincipalCoordinates Γ Δ map) :
    PrincipalTyping Δ (a.substitute map) (A.substitute map) := by
  let target := substitution_context substitution
  cases head with
  | var i _ => exact coordinates i
  | lambda domain codomain body =>
    rw [DependentIdentity.substitute_lambda, HoTTRaw.substitute_pi]
    let lifted := substitution.lift target domain
    exact (HeadTyping.lambda (domain.substitute substitution) (codomain.substitute lifted) (body.substitute lifted)).principal
  | apply domain codomain function argument =>
    rw [DependentIdentity.substitute_apply, productResult_substitute]
    let lifted := substitution.lift target domain
    have functionAt := function.substitute substitution
    rw [piPrincipal_substitute] at functionAt
    exact (HeadTyping.apply (domain.substitute substitution) (codomain.substitute lifted)
      functionAt (argument.substitute substitution)).principal
  | pair domain codomain first next =>
    rw [pairTerm_substitute, HoTTRaw.substitute_sigma]
    let lifted := substitution.lift target domain
    have nextAt := next.substitute substitution
    rw [productResult_substitute] at nextAt
    exact (HeadTyping.pair (domain.substitute substitution) (codomain.substitute lifted)
      (first.substitute substitution) nextAt).principal
  | @sigmaElim A B C branch p domain codomain motive method principal =>
    rw [HoTTRaw.substitute_sigmaElim, productResult_substitute]
    let domainAt := domain.substitute substitution
    let lifted := substitution.lift target domain
    let codomainAt := codomain.substitute lifted
    have motiveAt := motive.substitute (substitution.lift target (.sigma domain codomain))
    rw [sigmaPrincipal_substitute] at motiveAt
    have branchRead : (C.substitute (sumBranchMap A B)).substitute (map.under 2) =
        (C.substitute map.lift).substitute (sumBranchMap (A.substitute map) (B.substitute map.lift)) := by
      rw [Expr.substitute_comp, Expr.substitute_comp, sumBranchMap_exchange]
    have methodAt := branchRead ▸ method.substitute (lifted.lift (.snoc target domainAt) codomain)
    have principalAt := principal.substitute substitution
    rw [sigmaPrincipal_substitute] at principalAt
    exact (HeadTyping.sigmaElim domainAt codomainAt motiveAt methodAt principalAt).principal
  | refl domain point =>
    rw [HoTTRaw.substitute_refl, substitute_identityType]
    exact (HeadTyping.refl (domain.substitute substitution) (point.substitute substitution)).principal
  | j domain motive method first next path =>
    rw [HoTTRaw.substitute_j, identityResult_substitute]
    let motiveAt := motive.substitute (identityContext_lift (formed_context domain) target domain substitution)
    have methodAt := method.substitute (substitution.lift target domain)
    rw [Expr.substitute_comp, ← HoTTRaw.identityDiagonal_exchange, ← Expr.substitute_comp] at methodAt
    have pathAt := path.substitute substitution
    rw [substitute_identityType] at pathAt
    exact (HeadTyping.j (domain.substitute substitution) motiveAt methodAt (first.substitute substitution)
      (next.substitute substitution) pathAt).principal
  | piCode first next =>
    rw [HoTTRaw.substitute_piCode, DependentIdentity.substitute_universe]
    have firstAt := first.substitute substitution
    rw [DependentIdentity.substitute_universe] at firstAt
    exact (HeadTyping.piCode firstAt (codeBody_substitute first next substitution target)).principal
  | sigmaCode first next =>
    rw [HoTTRaw.substitute_sigmaCode, DependentIdentity.substitute_universe]
    have firstAt := first.substitute substitution
    rw [DependentIdentity.substitute_universe] at firstAt
    exact (HeadTyping.sigmaCode firstAt (codeBody_substitute first next substitution target)).principal
  | identityCode code first next =>
    rw [identityCodeTerm_substitute, DependentIdentity.substitute_universe]
    have codeAt := code.substitute substitution
    have firstAt := first.substitute substitution
    have nextAt := next.substitute substitution
    rw [DependentIdentity.substitute_universe] at codeAt
    rw [DependentIdentity.substitute_decode] at firstAt nextAt
    exact (HeadTyping.identityCode codeAt firstAt nextAt).principal
  | ua _ declaration =>
    rw [HoTTRaw.substitute_ua, HoTTUnivalence.uaTypeAt_substitute]
    exact (HeadTyping.ua target declaration).principal

theorem PrincipalTyping.substitute {map : Sub n m} (typed : PrincipalTyping Γ a A)
    (substitution : TypedSubstitution Γ Δ map) (coordinates : PrincipalCoordinates Γ Δ map) :
    PrincipalTyping Δ (a.substitute map) (A.substitute map) :=
  (typed.head.substitute substitution coordinates).convert (typed.conversion.substitute substitution)

mutual

/-- Every checked term admits inversion at its literal head, with the
    computed result type related to the original result by conversion. -/
theorem HasTerm.principal : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n}, HasTerm Γ a A → PrincipalTyping Γ a A
  | _, _, _, _, .var i base => (HeadTyping.var i base).principal
  | _, _, _, _, .lambda domain codomain body => (HeadTyping.lambda domain codomain body).principal
  | _, _, _, _, .apply domain codomain function argument => (HeadTyping.apply domain codomain function argument).principal
  | _, _, _, _, .pair domain codomain first next => (HeadTyping.pair domain codomain first next).principal
  | _, _, _, _, .sigmaElim domain codomain motive method principal =>
    (HeadTyping.sigmaElim domain codomain motive method principal).principal
  | _, _, _, _, .refl domain point => (HeadTyping.refl domain point).principal
  | _, _, _, _, .j domain motive method first next path => (HeadTyping.j domain motive method first next path).principal
  | _, _, _, _, .piCode first next => (HeadTyping.piCode first next).principal
  | _, _, _, _, .sigmaCode first next => (HeadTyping.sigmaCode first next).principal
  | _, _, _, _, .identityCode code first next => (HeadTyping.identityCode code first next).principal
  | _, _, _, _, .ua base declaration => (HeadTyping.ua base declaration).principal
  | _, _, _, _, .substitute term map => (HasTerm.principal term).substitute map (TypedSubstitution.principalCoordinates map)
  | _, _, _, _, .convert term equality => (HasTerm.principal term).convert equality
termination_by structural _ _ _ _ term => term

theorem TypedSubstitution.principalCoordinates :
    ∀ {n m} {Γ : Context n} {Δ : Context m} {map : Sub n m},
      TypedSubstitution Γ Δ map → PrincipalCoordinates Γ Δ map
  | _, _, _, _, _, .identity base => fun i => (HeadTyping.var i base).atResult (Expr.substitute_identity _).symm
  | _, _, _, _, _, .project domain => fun i =>
    (HeadTyping.var i.succ (.snoc (formed_context domain) domain)).atResult (substitute_projection _).symm
  | _, _, _, _, _, .empty _ => fun i => Fin.elim0 i
  | _, _, _, _, _, .compose first next => fun i =>
    Expr.substitute_comp _ _ _ ▸
      ((TypedSubstitution.principalCoordinates first) i).substitute next (TypedSubstitution.principalCoordinates next)
  | _, _, _, _, _, .pair _ map value =>
    Fin.cases ((weaken_snoc _ _ _).symm ▸ HasTerm.principal value)
      (fun i => (weaken_snoc _ _ _).symm ▸ (TypedSubstitution.principalCoordinates map) i)
termination_by structural _ _ _ _ _ map => map

end

/-- Two typing derivations for the same written term in the same context
    have judgmentally equal result types. -/
theorem HasTerm.type_unique {B : Ty n} (first : HasTerm Γ a A) (next : HasTerm Γ a B) :
    TypeEquality Γ A B :=
  first.principal.conversion.symm.trans next.principal.conversion

private theorem HeadTyping.lambdaPremises {D : Ty n} {B : Ty (n+1)} {body : Term (n+1)}
    (head : HeadTyping Γ a A) (read : a = HoTTRaw.lambda D B body) :
    Formed Γ D ∧ Formed (Γ.snoc D) B ∧ HasTerm (Γ.snoc D) body B := by
  cases head
  case lambda domain codomain method =>
    have fields := eq_of_heq (Expr.node.inj read).2
    have domainRead := congrFun fields ⟨0, by decide⟩
    have codomainRead := congrFun fields ⟨1, by decide⟩
    have bodyRead := congrFun fields ⟨2, by decide⟩
    change _ = D at domainRead
    change _ = B at codomainRead
    change _ = body at bodyRead
    cases domainRead
    cases codomainRead
    cases bodyRead
    exact ⟨domain, codomain, method⟩
  all_goals exact nomatch read

private theorem HeadTyping.applicationPremises {D : Ty n} {B : Ty (n+1)} {f x : Term n}
    (head : HeadTyping Γ a A) (read : a = HoTTRaw.apply D B f x) :
    Formed Γ D ∧ Formed (Γ.snoc D) B ∧ HasTerm Γ f (HoTTRaw.pi D B) ∧ HasTerm Γ x D := by
  cases head
  case apply domain codomain function argument =>
    have fields := eq_of_heq (Expr.node.inj read).2
    have domainRead := congrFun fields ⟨0, by decide⟩
    have codomainRead := congrFun fields ⟨1, by decide⟩
    have functionRead := congrFun fields ⟨2, by decide⟩
    have argumentRead := congrFun fields ⟨3, by decide⟩
    change _ = D at domainRead
    change _ = B at codomainRead
    change _ = f at functionRead
    change _ = x at argumentRead
    cases domainRead
    cases codomainRead
    cases functionRead
    cases argumentRead
    exact ⟨domain, codomain, function, argument⟩
  all_goals exact nomatch read

private theorem HeadTyping.pairPremises {D : Ty n} {B : Ty (n+1)} {x y : Term n}
    (head : HeadTyping Γ a A) (read : a = HoTTRaw.pair D B x y) :
    Formed Γ D ∧ Formed (Γ.snoc D) B ∧ HasTerm Γ x D ∧ HasTerm Γ y (B.substitute (Substitution.termSection x)) := by
  cases head
  case pair domain codomain first next =>
    have fields := eq_of_heq (Expr.node.inj read).2
    have domainRead := congrFun fields ⟨0, by decide⟩
    have codomainRead := congrFun fields ⟨1, by decide⟩
    have firstRead := congrFun fields ⟨2, by decide⟩
    have nextRead := congrFun fields ⟨3, by decide⟩
    change _ = D at domainRead
    change _ = B at codomainRead
    change _ = x at firstRead
    change _ = y at nextRead
    cases domainRead
    cases codomainRead
    cases firstRead
    cases nextRead
    exact ⟨domain, codomain, first, next⟩
  all_goals exact nomatch read

private theorem HeadTyping.sumEliminationPremises {D : Ty n} {B C : Ty (n+1)}
    {branch : Term (n+2)} {p : Term n} (head : HeadTyping Γ a A) (read : a = HoTTRaw.sigmaElim D B C branch p) :
    Formed Γ D ∧ Formed (Γ.snoc D) B ∧ Formed (Γ.snoc (HoTTRaw.sigma D B)) C ∧
      HasTerm ((Γ.snoc D).snoc B) branch (C.substitute (sumBranchMap D B)) ∧ HasTerm Γ p (HoTTRaw.sigma D B) := by
  cases head
  case sigmaElim domain codomain motive method principal =>
    have fields := eq_of_heq (Expr.node.inj read).2
    have domainRead := congrFun fields ⟨0, by decide⟩
    have codomainRead := congrFun fields ⟨1, by decide⟩
    have motiveRead := congrFun fields ⟨2, by decide⟩
    have methodRead := congrFun fields ⟨3, by decide⟩
    have principalRead := congrFun fields ⟨4, by decide⟩
    change _ = D at domainRead
    change _ = B at codomainRead
    change _ = C at motiveRead
    change _ = branch at methodRead
    change _ = p at principalRead
    cases domainRead
    cases codomainRead
    cases motiveRead
    cases methodRead
    cases principalRead
    exact ⟨domain, codomain, motive, method, principal⟩
  all_goals exact nomatch read

private theorem HeadTyping.identityEliminationPremises {D : Ty n} {C : Ty (n+3)}
    {branch : Term (n+1)} {x y p : Term n} (head : HeadTyping Γ a A) (read : a = HoTTRaw.j D C branch x y p) :
    Formed Γ D ∧ Formed (identityContext Γ D) C ∧
      HasTerm (Γ.snoc D) branch (C.substitute (HoTTRaw.identityDiagonal D)) ∧
      HasTerm Γ x D ∧ HasTerm Γ y D ∧ HasTerm Γ p (HoTTRaw.identity D x y) := by
  cases head
  case j domain motive method first next path =>
    have fields := eq_of_heq (Expr.node.inj read).2
    have domainRead := congrFun fields ⟨0, by decide⟩
    have motiveRead := congrFun fields ⟨1, by decide⟩
    have methodRead := congrFun fields ⟨2, by decide⟩
    have firstRead := congrFun fields ⟨3, by decide⟩
    have nextRead := congrFun fields ⟨4, by decide⟩
    have pathRead := congrFun fields ⟨5, by decide⟩
    change _ = D at domainRead
    change _ = C at motiveRead
    change _ = branch at methodRead
    change _ = x at firstRead
    change _ = y at nextRead
    change _ = p at pathRead
    cases domainRead
    cases motiveRead
    cases methodRead
    cases firstRead
    cases nextRead
    cases pathRead
    exact ⟨domain, motive, method, first, next, path⟩
  all_goals exact nomatch read

theorem HasTerm.lambdaPremises {D : Ty n} {B : Ty (n+1)} {body : Term (n+1)}
    (typed : HasTerm Γ (HoTTRaw.lambda D B body) A) :
    Formed Γ D ∧ Formed (Γ.snoc D) B ∧ HasTerm (Γ.snoc D) body B :=
  typed.principal.head.lambdaPremises rfl

theorem HasTerm.applicationPremises {D : Ty n} {B : Ty (n+1)} {f x : Term n}
    (typed : HasTerm Γ (HoTTRaw.apply D B f x) A) :
    Formed Γ D ∧ Formed (Γ.snoc D) B ∧ HasTerm Γ f (HoTTRaw.pi D B) ∧ HasTerm Γ x D :=
  typed.principal.head.applicationPremises rfl

theorem HasTerm.pairPremises {D : Ty n} {B : Ty (n+1)} {x y : Term n}
    (typed : HasTerm Γ (HoTTRaw.pair D B x y) A) :
    Formed Γ D ∧ Formed (Γ.snoc D) B ∧ HasTerm Γ x D ∧ HasTerm Γ y (B.substitute (Substitution.termSection x)) :=
  typed.principal.head.pairPremises rfl

theorem HasTerm.sumEliminationPremises {D : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {p : Term n}
    (typed : HasTerm Γ (HoTTRaw.sigmaElim D B C branch p) A) :
    Formed Γ D ∧ Formed (Γ.snoc D) B ∧ Formed (Γ.snoc (HoTTRaw.sigma D B)) C ∧
      HasTerm ((Γ.snoc D).snoc B) branch (C.substitute (sumBranchMap D B)) ∧ HasTerm Γ p (HoTTRaw.sigma D B) :=
  typed.principal.head.sumEliminationPremises rfl

theorem HasTerm.identityEliminationPremises {D : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {x y p : Term n}
    (typed : HasTerm Γ (HoTTRaw.j D C branch x y p) A) :
    Formed Γ D ∧ Formed (identityContext Γ D) C ∧
      HasTerm (Γ.snoc D) branch (C.substitute (HoTTRaw.identityDiagonal D)) ∧
      HasTerm Γ x D ∧ HasTerm Γ y D ∧ HasTerm Γ p (HoTTRaw.identity D x y) :=
  typed.principal.head.identityEliminationPremises rfl

/-- Formation of a written product has exactly the domain and codomain
    premises read from its two arguments. Other heads need no Pi premises. -/
private def PiPremises (Γ : Context n) : Ty n → Prop
  | .node .pi args =>
    Formed Γ (args ⟨0, by decide⟩) ∧ Formed (Γ.snoc (args ⟨0, by decide⟩)) (args ⟨1, by decide⟩)
  | _ => True

private theorem Formed.piHead : ∀ {n} {Γ : Context n} {A : Ty n}, Formed Γ A → PiPremises Γ A
  | _, _, _, .universeForm _ => True.intro
  | _, _, _, .pi domain codomain => ⟨domain, codomain⟩
  | _, _, _, .sigma _ _ => True.intro
  | _, _, _, .identity _ _ _ => True.intro
  | _, _, _, .decode _ => True.intro
  | _, _, _, .substitute (A := A) formed map => by
    have prior := Formed.piHead formed
    cases A with
    | node head args =>
      cases head with
      | pi =>
        let domain := args ⟨0, by decide⟩
        let codomain := args ⟨1, by decide⟩
        change Formed _ domain ∧ Formed (Context.snoc _ domain) codomain at prior
        exact ⟨prior.1.substitute map, prior.2.substitute (map.lift (substitution_context map) prior.1)⟩
      | sigma | identity | «universe» | decode => exact True.intro
termination_by structural _ _ _ formed => formed

/-- The domain and dependent codomain of any formed written product,
    including products presented by simultaneous substitution. -/
theorem Formed.piPremises {D : Ty n} {B : Ty (n+1)} (formed : Formed Γ (HoTTRaw.pi D B)) :
    Formed Γ D ∧ Formed (Γ.snoc D) B :=
  formed.piHead

end SyntacticCwF.HoTTJudgments
