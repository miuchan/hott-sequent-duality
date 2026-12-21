import SyntacticCwFHoTTSequentPrincipal
import SyntacticCwFHoTTDependentIdentity

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Arguments Expr Kind Substitution)

section StructuralMaps

variable {n m : Nat} {Γ : Context n} {Δ : Context m}

/-- Transport a tuple's syntax along an established raw substitution equation. -/
def SubstitutionProof.relabel {first next : Sub n m} (equation : first = next)
    (tuple : SubstitutionProof Γ Δ first) : SubstitutionProof Γ Δ next := by
  cases equation
  exact tuple

/-- Transport the target context of a structural tuple along literal equality. -/
def SubstitutionProof.relabelTarget {X : Context m} {map : Sub n m} (tuple : SubstitutionProof Γ Δ map)
    (same : Δ = X) : SubstitutionProof Γ X map := by
  cases same
  exact tuple


/-- Lift a sequent substitution by its actual extended tuple. The old
    map composes with the projection and the last variable is left fixed. -/
def SubstitutionProof.lift {map : Sub n m} {A : Ty n} (tuple : SubstitutionProof Γ Δ map)
    (target : WellFormed Δ) (formed : Formed Γ A) :
    SubstitutionProof (Γ.snoc A) (Δ.snoc (A.substitute map)) map.lift := by
  let B := A.substitute map
  have BAt : Formed Δ B := formed.substitute tuple.read
  let prior : SubstitutionProof Γ (Δ.snoc B) (map.thenDo (projection m)) := .compose tuple (.project BAt)
  let q : Proof (Δ.snoc B) (newest m) (weaken B) := .var 0 (.snoc target BAt)
  have reads : A.substitute (map.thenDo (projection m)) = weaken B :=
    (Expr.substitute_comp map (projection m) A).symm.trans (substitute_projection B)
  let paired := SubstitutionProof.pair formed prior (q.relabel rfl reads.symm)
  have same : (map.thenDo (projection m)).snoc (newest m) = map.lift := by
    funext address
    exact Fin.cases rfl (fun earlier => substitute_projection (map earlier)) address
  exact paired.relabel same

/-- Lift the context's projection as a sequent tuple. -/
def liftedProjection {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
    SubstitutionProof (Γ.snoc A) ((Γ.snoc A).snoc (A.substitute (projection n))) (projection n).lift :=
  (SubstitutionProof.project type).lift (.snoc base type) type

/-- The actual last-variable proof with its type read along the projection. -/
def lastProof {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
    Proof (Γ.snoc A) (newest n) (A.substitute (projection n)) :=
  (Proof.var 0 (.snoc base type)).relabel rfl (substitute_projection A).symm

/-- The section at the actual newest variable of the principal context. -/
def lastSection {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
    SubstitutionProof ((Γ.snoc A).snoc (A.substitute (projection n))) (Γ.snoc A) (Substitution.termSection (newest n)) :=
  SubstitutionProof.termSection (.snoc base type) (type.substitute (.project type)) (lastProof base type)

end StructuralMaps

section HeadExchange

variable {n m : Nat} {Γ : Context n} {Δ : Context m} {f : Sub n m}

/-- Transport a derivation along a literal equality of its ambient context. -/
def Proof.relabelContext {a : Term n} {A : Ty n} {next : Context n}
    (tree : Proof Γ a A) (same : Γ = next) : Proof next a A := by
  cases same
  exact tree

theorem piPrincipal_substitute (f : Sub n m) (A : Ty n) (B : Ty (n+1)) :
    (HoTTRaw.pi A B).substitute f = HoTTRaw.pi (A.substitute f) (B.substitute f.lift) :=
  HoTTRaw.substitute_pi f A B

theorem sigmaPrincipal_substitute (f : Sub n m) (A : Ty n) (B : Ty (n+1)) :
    (HoTTRaw.sigma A B).substitute f = HoTTRaw.sigma (A.substitute f) (B.substitute f.lift) :=
  HoTTRaw.substitute_sigma f A B

theorem pairTerm_substitute (A : Ty n) (B : Ty (n+1)) (a b : Term n) (map : Sub n m) :
    (HoTTRaw.pair A B a b).substitute map =
      HoTTRaw.pair (A.substitute map) (B.substitute map.lift) (a.substitute map) (b.substitute map) :=
  Arguments.substitute_node (S := signature) .pair (.cons A (.cons B (.cons a (.cons b .nil)))) map

theorem productResult_substitute (B : Ty (n+1)) (a : Term n) (map : Sub n m) :
    (B.substitute (Substitution.termSection a)).substitute map =
      (B.substitute map.lift).substitute (Substitution.termSection (a.substitute map)) := by
  rw [Expr.substitute_comp, Expr.substitute_comp, Substitution.section_exchange]

theorem identityCodeTerm_substitute (a b c : Term n) (f : Sub n m) :
    (HoTTRaw.identityCode a b c).substitute f =
      HoTTRaw.identityCode (a.substitute f) (b.substitute f) (c.substitute f) :=
  Arguments.substitute_node (S := signature) .identityCode (.cons a (.cons b (.cons c .nil))) f

/-- Substitute a code at the literal universe type. -/
def Proof.substituteCode {a : Term n} (code : Proof Γ a HoTTRaw.universeType) (map : SubstitutionProof Γ Δ f) :
    Proof Δ (a.substitute f) HoTTRaw.universeType :=
  (code.substitute map).relabel rfl (DependentIdentity.substitute_universe f)

/-- Substitute the dependent code body along the actual lifted tuple,
    using the literal read of the reindexed decoded declaration. -/
def Proof.substituteCodeBody {a : Term n} {b : Term (n+1)}
    (domain : HasTerm Γ a HoTTRaw.universeType)
    (body : Proof (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType)
    (target : WellFormed Δ) (map : SubstitutionProof Γ Δ f) :
    Proof (Δ.snoc (HoTTRaw.decode (a.substitute f))) (b.substitute f.lift) HoTTRaw.universeType :=
  (body.substituteCode (map.lift target (.decode domain))).relabelContext
    (congrArg (Context.snoc Δ) (DependentIdentity.substitute_decode a f))

/-- Substitute a member of a decoded type at the substituted code. -/
def Proof.substituteDecoded {a b : Term n} (tree : Proof Γ b (HoTTRaw.decode a)) (map : SubstitutionProof Γ Δ f) :
    Proof Δ (b.substitute f) (HoTTRaw.decode (a.substitute f)) :=
  (tree.substitute map).relabel rfl (DependentIdentity.substitute_decode a f)

/-- The product head formed with the written reindexed argument. -/
def Proof.reindexPiHead {A : Ty n} {B : Ty (n+1)} {a : Term n}
    (target : WellFormed Δ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (argument : Proof Γ a A) (map : SubstitutionProof Γ Δ f) :
    Proof (Δ.snoc (HoTTRaw.pi (A.substitute f) (B.substitute f.lift)))
      (piHeadTerm (A.substitute f) (B.substitute f.lift) (a.substitute f))
      (piHeadResult (B.substitute f.lift) (a.substitute f)) :=
  .piHead target (domain.substitute map.read) (codomain.substitute (map.lift target domain).read)
    (argument.substitute map)

/-- The sum head formed with the actual reindexed motive and branch. -/
def Proof.reindexSigmaHead {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)}
    (target : WellFormed Δ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : Proof ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B))) (map : SubstitutionProof Γ Δ f) :
    Proof (Δ.snoc (HoTTRaw.sigma (A.substitute f) (B.substitute f.lift)))
      (sigmaHeadTerm (A.substitute f) (B.substitute f.lift) (C.substitute f.lift) (branch.substitute (f.under 2)))
      (C.substitute f.lift) := by
  let AAt := domain.substitute map.read
  let domainLift := map.lift target domain
  let BAt := codomain.substitute domainLift.read
  have motiveAt := motive.substitute (map.lift target (.sigma domain codomain)).read
  rw [sigmaPrincipal_substitute] at motiveAt
  have branchRead : (C.substitute (sumBranchMap A B)).substitute (f.under 2) =
      (C.substitute f.lift).substitute (sumBranchMap (A.substitute f) (B.substitute f.lift)) := by
    rw [Expr.substitute_comp, Expr.substitute_comp, sumBranchMap_exchange A B f]
  let body := method.substitute (domainLift.lift (.snoc target AAt) codomain)
  exact .sigmaHead target AAt BAt motiveAt (body.relabel rfl branchRead)

/-- The `J` head formed in the reindexed motive context and with the
    original diagonal branch transported by the literal diagonal square. -/
def Proof.reindexJHead {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b : Term n}
    (base : WellFormed Γ) (target : WellFormed Δ) (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : Proof Γ a A) (next : Proof Γ b A) (map : SubstitutionProof Γ Δ f) :
    Proof (Δ.snoc (HoTTRaw.identity (A.substitute f) (a.substitute f) (b.substitute f)))
      (jHeadTerm (A.substitute f) (C.substitute (f.under 3)) (branch.substitute f.lift) (a.substitute f) (b.substitute f))
      ((C.substitute (f.under 3)).substitute (HoTTRaw.identityEndpoints (a.substitute f) (b.substitute f))) := by
  let AAt := type.substitute map.read
  let CAt := motive.substitute (identityContext_lift base target type map.read)
  let body := method.substitute (map.lift target type)
  have branchRead : (C.substitute (HoTTRaw.identityDiagonal A)).substitute f.lift =
      (C.substitute (f.under 3)).substitute (HoTTRaw.identityDiagonal (A.substitute f)) := by
    rw [Expr.substitute_comp, Expr.substitute_comp, HoTTRaw.identityDiagonal_exchange]
  exact .jHead target AAt CAt (body.relabel rfl branchRead) (first.substitute map) (next.substitute map)

end HeadExchange

mutual

/-- Structural proof congruence at one reading. It is generated by local
    proof rules and their compatible closure through the written premises. -/
inductive StructuralProofEq : {n : Nat} → {Γ : Context n} → {a : Term n} → {A : Ty n} →
    Proof Γ a A → Proof Γ a A → Prop where
  | refl (proof : Proof Γ a A) : StructuralProofEq proof proof
  | symm {left right : Proof Γ a A} : StructuralProofEq left right → StructuralProofEq right left
  | trans {first middle next : Proof Γ a A} : StructuralProofEq first middle → StructuralProofEq middle next → StructuralProofEq first next
  | expand {first next : Proof Γ a A} : StructuralExpansion first next → StructuralProofEq first next
  | identity {Γ : Context n} {a : Term n} {A : Ty n} (base : WellFormed Γ) (proof : Proof Γ a A) :
      StructuralProofEq
        ((proof.substitute (.identity base)).relabel (Expr.substitute_identity a) (Expr.substitute_identity A)) proof
  | fusion {Γ : Context n} {Δ : Context m} {X : Context k} {a : Term n} {A : Ty n} {f : Sub n m} {g : Sub m k}
      (proof : Proof Γ a A) (first : SubstitutionProof Γ Δ f) (next : SubstitutionProof Δ X g) :
      StructuralProofEq
        (((proof.substitute first).substitute next).relabel (Expr.substitute_comp f g a) (Expr.substitute_comp f g A))
        (proof.substitute (.compose first next))
  | newest_section {Γ : Context n} {A : Ty n} {a : Term n} (base : WellFormed Γ) (type : Formed Γ A)
      (value : Proof Γ a A) :
      StructuralProofEq
        (((lastProof base type).substitute (SubstitutionProof.termSection base type value)).relabel rfl (cancel_projection A a)) value
  | newest_lift {Γ : Context n} {Δ : Context m} {A : Ty n} {f : Sub n m}
      (base : WellFormed Γ) (target : WellFormed Δ) (type : Formed Γ A) (tuple : SubstitutionProof Γ Δ f) :
      StructuralProofEq
        (((lastProof base type).substitute (tuple.lift target type)).relabel rfl (reindex_projection A f))
        (lastProof target (type.substitute tuple.read))
  | ua_substitute {Γ : Context n} {Δ : Context m} {f : Sub n m}
      (source : WellFormed Γ) (target : WellFormed Δ) (declaration : Formed Context.empty HoTTUnivalence.uaType)
      (map : SubstitutionProof Γ Δ f) :
      StructuralProofEq
        (((Proof.ua source declaration).substitute map).relabel (HoTTRaw.substitute_ua f) (HoTTUnivalence.uaTypeAt_substitute f))
        (.ua target declaration)

  | lambda_substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)} {f : Sub n m}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (method : Proof (Γ.snoc A) body B) (target : WellFormed Δ) (map : SubstitutionProof Γ Δ f) :
      StructuralProofEq
        (((Proof.lambda domain codomain method).substitute map).relabel
          (DependentIdentity.substitute_lambda A B body f) (piPrincipal_substitute f A B))
        (.lambda (domain.substitute map.read) (codomain.substitute (map.lift target domain).read)
          (method.substitute (map.lift target domain)))
  | pair_substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {B : Ty (n+1)} {a b : Term n} {f : Sub n m}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (first : Proof Γ a A) (next : Proof Γ b (B.substitute (Substitution.termSection a)))
      (target : WellFormed Δ) (map : SubstitutionProof Γ Δ f) :
      StructuralProofEq (((Proof.pair domain codomain first next).substitute map).relabel
          (pairTerm_substitute A B a b f) (sigmaPrincipal_substitute f A B))
        (.pair (domain.substitute map.read) (codomain.substitute (map.lift target domain).read)
          (first.substitute map) ((next.substitute map).relabel rfl (productResult_substitute B a f)))
  | refl_substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term n} {f : Sub n m}
      (type : Formed Γ A) (value : Proof Γ a A) (map : SubstitutionProof Γ Δ f) :
      StructuralProofEq (((Proof.refl type value).substitute map).relabel
          (HoTTRaw.substitute_refl f A a) (substitute_identityType A a a f))
        (.refl (type.substitute map.read) (value.substitute map))
  | convert_substitute {Γ : Context n} {Δ : Context m} {A B : Ty n} {a : Term n} {f : Sub n m}
      (value : Proof Γ a A) (equation : TypeEquality Γ A B) (map : SubstitutionProof Γ Δ f) :
      StructuralProofEq ((Proof.convert value equation).substitute map)
        (.convert (value.substitute map) (equation.substitute map.read))
  | piCode_substitute {Γ : Context n} {Δ : Context m} {a : Term n} {b : Term (n+1)} {f : Sub n m}
      (domain : Proof Γ a HoTTRaw.universeType) (body : Proof (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType)
      (target : WellFormed Δ) (map : SubstitutionProof Γ Δ f) :
      StructuralProofEq (((Proof.piCode domain body).substitute map).relabel
          (HoTTRaw.substitute_piCode f a b) (DependentIdentity.substitute_universe f))
        (.piCode (domain.substituteCode map) (body.substituteCodeBody domain.read target map))
  | sigmaCode_substitute {Γ : Context n} {Δ : Context m} {a : Term n} {b : Term (n+1)} {f : Sub n m}
      (domain : Proof Γ a HoTTRaw.universeType) (body : Proof (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType)
      (target : WellFormed Δ) (map : SubstitutionProof Γ Δ f) :
      StructuralProofEq (((Proof.sigmaCode domain body).substitute map).relabel
          (HoTTRaw.substitute_sigmaCode f a b) (DependentIdentity.substitute_universe f))
        (.sigmaCode (domain.substituteCode map) (body.substituteCodeBody domain.read target map))
  | identityCode_substitute {Γ : Context n} {Δ : Context m} {a b c : Term n} {f : Sub n m}
      (code : Proof Γ a HoTTRaw.universeType)
      (first : Proof Γ b (HoTTRaw.decode a)) (next : Proof Γ c (HoTTRaw.decode a)) (map : SubstitutionProof Γ Δ f) :
      StructuralProofEq (((Proof.identityCode code first next).substitute map).relabel
          (identityCodeTerm_substitute a b c f) (DependentIdentity.substitute_universe f))
        (.identityCode (code.substituteCode map) (first.substituteDecoded map) (next.substituteDecoded map))
  | variable_project {Γ : Context n} {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) (i : Fin n) :
      StructuralProofEq (((Proof.var i base).substitute (.project type)).relabel rfl
          (substitute_projection (Γ.lookup i))) (.var i.succ (.snoc base type))
  | variable_pair_last {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term m} {f : Sub n m}
      (base : WellFormed Γ) (type : Formed Γ A) (map : SubstitutionProof Γ Δ f) (value : Proof Δ a (A.substitute f)) :
      StructuralProofEq (((Proof.var 0 (.snoc base type)).substitute (.pair type map value)).relabel rfl (weaken_snoc A f a)) value
  | variable_pair_earlier {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term m} {f : Sub n m}
      (base : WellFormed Γ) (type : Formed Γ A) (map : SubstitutionProof Γ Δ f) (value : Proof Δ a (A.substitute f))
      (i : Fin n) :
      StructuralProofEq (((Proof.var i.succ (.snoc base type)).substitute (.pair type map value)).relabel rfl
          (weaken_snoc (Γ.lookup i) f a)) ((Proof.var i base).substitute map)

  | lambda {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)}
      {first next : Proof (Γ.snoc A) body B} (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) :
      StructuralProofEq first next → StructuralProofEq (.lambda domain codomain first) (.lambda domain codomain next)
  | pair {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {a b : Term n}
      {first next : Proof Γ a A} {body bodyAfter : Proof Γ b (B.substitute (Substitution.termSection a))}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) :
      StructuralProofEq first next → StructuralProofEq body bodyAfter →
      StructuralProofEq (.pair domain codomain first body) (.pair domain codomain next bodyAfter)
  | reflTerm (type : Formed Γ A) {first next : Proof Γ a A} :
      StructuralProofEq first next → StructuralProofEq (.refl type first) (.refl type next)
  | piCode {Γ : Context n} {u : Term n} {v : Term (n+1)} {first next : Proof Γ u HoTTRaw.universeType}
      {body bodyAfter : Proof (Γ.snoc (HoTTRaw.decode u)) v HoTTRaw.universeType} :
      StructuralProofEq first next → StructuralProofEq body bodyAfter →
      StructuralProofEq (.piCode first body) (.piCode next bodyAfter)
  | sigmaCode {Γ : Context n} {u : Term n} {v : Term (n+1)} {first next : Proof Γ u HoTTRaw.universeType}
      {body bodyAfter : Proof (Γ.snoc (HoTTRaw.decode u)) v HoTTRaw.universeType} :
      StructuralProofEq first next → StructuralProofEq body bodyAfter →
      StructuralProofEq (.sigmaCode first body) (.sigmaCode next bodyAfter)
  | identityCode {Γ : Context n} {u a b : Term n} {first next : Proof Γ u HoTTRaw.universeType}
      {left leftAfter : Proof Γ a (HoTTRaw.decode u)} {right rightAfter : Proof Γ b (HoTTRaw.decode u)} :
      StructuralProofEq first next → StructuralProofEq left leftAfter → StructuralProofEq right rightAfter →
      StructuralProofEq (.identityCode first left right) (.identityCode next leftAfter rightAfter)
  | piHead {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {a : Term n} {first next : Proof Γ a A}
      (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) :
      StructuralProofEq first next → StructuralProofEq (.piHead base domain codomain first) (.piHead base domain codomain next)
  | sigmaHead {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)}
      {first next : Proof ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B))}
      (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C) :
      StructuralProofEq first next →
      StructuralProofEq (.sigmaHead base domain codomain motive first) (.sigmaHead base domain codomain motive next)
  | jHead {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b : Term n}
      {first next : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A))}
      {left leftAfter : Proof Γ a A} {right rightAfter : Proof Γ b A}
      (base : WellFormed Γ) (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C) :
      StructuralProofEq first next → StructuralProofEq left leftAfter → StructuralProofEq right rightAfter →
      StructuralProofEq (.jHead base domain motive first left right) (.jHead base domain motive next leftAfter rightAfter)
  | piHead_exchange {Γ : Context n} {Δ : Context m} {A : Ty n} {B : Ty (n+1)} {a : Term n} {f : Sub n m}
      (base : WellFormed Γ) (target : WellFormed Δ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (argument : Proof Γ a A) (map : SubstitutionProof Γ Δ f) :
      StructuralProofEq
        ((((Proof.piHead base domain codomain argument).substitute (map.lift target (.pi domain codomain))).relabel
          (HoTTSequent.piHead_exchange f A B a) (piHead_result_exchange f B a)).relabelContext
            (congrArg (Context.snoc Δ) (piPrincipal_substitute f A B)))
        (Proof.reindexPiHead target domain codomain argument map)
  | sigmaHead_exchange {Γ : Context n} {Δ : Context m} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {f : Sub n m}
      (base : WellFormed Γ) (target : WellFormed Δ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
      (method : Proof ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B))) (map : SubstitutionProof Γ Δ f) :
      StructuralProofEq
        ((((Proof.sigmaHead base domain codomain motive method).substitute (map.lift target (.sigma domain codomain))).relabel
          (HoTTSequent.sigmaHead_exchange f A B C branch) rfl).relabelContext
            (congrArg (Context.snoc Δ) (sigmaPrincipal_substitute f A B)))
        (Proof.reindexSigmaHead target domain codomain motive method map)
  | jHead_exchange {Γ : Context n} {Δ : Context m} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b : Term n} {f : Sub n m}
      (base : WellFormed Γ) (target : WellFormed Δ) (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
      (method : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
      (first : Proof Γ a A) (next : Proof Γ b A) (map : SubstitutionProof Γ Δ f) :
      StructuralProofEq
        ((((Proof.jHead base type motive method first next).substitute (map.lift target (.identity type first.read next.read))).relabel
          (HoTTSequent.jHead_exchange f A C branch a b) (jHead_result_exchange f C a b)).relabelContext
            (congrArg (Context.snoc Δ) (substitute_identityType A a b f)))
        (Proof.reindexJHead base target type motive method first next map)

  | substitute {Γ : Context n} {Δ : Context m} {a : Term n} {A : Ty n} {f : Sub n m}
      {first next : Proof Γ a A} {map mapAfter : SubstitutionProof Γ Δ f} :
      StructuralProofEq first next → StructuralTupleEq map mapAfter →
      StructuralProofEq (first.substitute map) (next.substitute mapAfter)
  | convert {first next : Proof Γ a A} (conversion : TypeEquality Γ A B) :
      StructuralProofEq first next → StructuralProofEq (.convert first conversion) (.convert next conversion)
  | cut {Γ : Context n} {P : Ty n} {R : Ty (n+1)} {head : Term (n+1)} {value : Term n}
      {first next : Proof (Γ.snoc P) head R} {left right : Proof Γ value P}
      (base : WellFormed Γ) (type : Formed Γ P) :
      StructuralProofEq first next → StructuralProofEq left right →
      StructuralProofEq (.cut base type first left) (.cut base type next right)
  | continuation {Γ : Context n} {R : Ty n} {K : Ty (n+1)} {head : Term n} {body : Term (n+1)}
      {first next : Proof Γ head R} {left right : Proof (Γ.snoc R) body K}
      (base : WellFormed Γ) (type : Formed Γ R) :
      StructuralProofEq first next → StructuralProofEq left right →
      StructuralProofEq (.continuation base type first left) (.continuation base type next right)

/-- The structural tuple congruence uses typed composition and pairing
    congruence, with the local lifted-projection/section law. -/
inductive StructuralTupleEq : {n m : Nat} → {Γ : Context n} → {Δ : Context m} → {map : Sub n m} →
    SubstitutionProof Γ Δ map → SubstitutionProof Γ Δ map → Prop where
  | refl (tuple : SubstitutionProof Γ Δ map) : StructuralTupleEq tuple tuple
  | symm {left right : SubstitutionProof Γ Δ map} : StructuralTupleEq left right → StructuralTupleEq right left
  | trans {first middle next : SubstitutionProof Γ Δ map} : StructuralTupleEq first middle → StructuralTupleEq middle next → StructuralTupleEq first next
  | compose {Γ : Context n} {Δ : Context m} {X : Context k} {f : Sub n m} {g : Sub m k}
      {first next : SubstitutionProof Γ Δ f} {left right : SubstitutionProof Δ X g} :
      StructuralTupleEq first next → StructuralTupleEq left right → StructuralTupleEq (.compose first left) (.compose next right)
  | pair {Γ : Context n} {Δ : Context m} {map : Sub n m} {A : Ty n} {a : Term m} (type : Formed Γ A)
      {first next : SubstitutionProof Γ Δ map} {left right : Proof Δ a (A.substitute map)} :
      StructuralTupleEq first next → StructuralProofEq left right → StructuralTupleEq (.pair type first left) (.pair type next right)
  | projection_section {Γ : Context n} {A : Ty n} {a : Term n} (base : WellFormed Γ) (type : Formed Γ A)
      (term : Proof Γ a A) :
      StructuralTupleEq
        (((SubstitutionProof.project type).compose (SubstitutionProof.termSection base type term)).relabel
          (Substitution.projection_section a)) (.identity base)
  | lift_congr {Γ : Context n} {Δ : Context m} {map : Sub n m} {A : Ty n} {first next : SubstitutionProof Γ Δ map}
      (target : WellFormed Δ) (type : Formed Γ A) :
      StructuralTupleEq first next → StructuralTupleEq (first.lift target type) (next.lift target type)
  | lift_identity {Γ : Context n} {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
      StructuralTupleEq
        ((((SubstitutionProof.identity base).lift base type).relabelTarget
          (congrArg (Context.snoc Γ) (Expr.substitute_identity A))).relabel Substitution.lift_identity)
        (.identity (.snoc base type))
  | lift_compose {Γ : Context n} {Δ : Context m} {X : Context k} {f : Sub n m} {g : Sub m k} {A : Ty n}
      (first : SubstitutionProof Γ Δ f) (next : SubstitutionProof Δ X g)
      (middle : WellFormed Δ) (target : WellFormed X) (type : Formed Γ A) :
      StructuralTupleEq
        ((((first.lift middle type).compose (next.lift target (type.substitute first.read))).relabelTarget
          (congrArg (Context.snoc X) (Expr.substitute_comp f g A))).relabel (Substitution.lift_thenDo f g).symm)
        ((first.compose next).lift target type)

  | projection_lift {Γ : Context n} {Δ : Context m} {f : Sub n m} {A : Ty n}
      (tuple : SubstitutionProof Γ Δ f) (target : WellFormed Δ) (type : Formed Γ A) :
      StructuralTupleEq
        (((SubstitutionProof.project type).compose (tuple.lift target type)).relabel (projection_exchange f))
        (tuple.compose (.project (type.substitute tuple.read)))

  | section_exchange {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term n} {f : Sub n m}
      (base : WellFormed Γ) (target : WellFormed Δ) (type : Formed Γ A) (head : Proof Γ a A)
      (map : SubstitutionProof Γ Δ f) :
      StructuralTupleEq
        ((SubstitutionProof.compose (SubstitutionProof.termSection base type head) map).relabel
          (Substitution.section_exchange f a))
        (.compose (map.lift target type)
          (SubstitutionProof.termSection target (type.substitute map.read) (head.substitute map)))

  | liftedProjection_section {Γ : Context n} {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
      StructuralTupleEq
        ((SubstitutionProof.compose (liftedProjection base type) (lastSection base type)).relabel Substitution.lift_projection_section)
        (.identity (.snoc base type))

end

section Transport

variable {n m : Nat} {Γ : Context n} {Δ : Context m}

theorem Proof.relabel_trans {a b c : Term n} {A B C : Ty n}
    (first : a = b) (next : b = c) (firstType : A = B) (nextType : B = C) (proof : Proof Γ a A) :
    (proof.relabel first firstType).relabel next nextType = proof.relabel (first.trans next) (firstType.trans nextType) := by
  cases first
  cases next
  cases firstType
  cases nextType
  rfl

/-- Exact relabelling preserves the generated structural congruence. -/
theorem StructuralProofEq.relabel {a b : Term n} {A B : Ty n} {first next : Proof Γ a A}
    (same : StructuralProofEq first next) (termRead : a = b) (typeRead : A = B) :
    StructuralProofEq (first.relabel termRead typeRead) (next.relabel termRead typeRead) := by
  cases termRead
  cases typeRead
  exact same

private theorem Proof.substitute_relabel_map {a : Term n} {A : Ty n} {f g : Sub n m}
    (proof : Proof Γ a A) (tuple : SubstitutionProof Γ Δ f) (same : f = g) :
    (proof.substitute tuple).relabel (congrArg (fun map => a.substitute map) same)
      (congrArg (fun map => A.substitute map) same) = proof.substitute (tuple.relabel same) := by
  cases same
  rfl

end Transport

section HeadRoundtrip

variable {n : Nat} {Γ : Context n} {A : Ty n} {a : Term (n+1)} {R : Ty (n+1)}

theorem projectionSection_read {kind : Kind} (expression : Expr signature (n+1) kind) :
    (expression.substitute (projection n).lift).substitute (Substitution.termSection (newest n)) = expression :=
  (Expr.substitute_comp _ _ expression).trans
    ((congrArg (fun map => expression.substitute map) Substitution.lift_projection_section).trans expression.substitute_identity)

/-- Weaken a proof in the principal context, then cut it against that
    context's newest variable. The raw annotations are read by the
    lifted-projection/section identity. -/
def headReconstruction (base : WellFormed Γ) (type : Formed Γ A) (head : Proof (Γ.snoc A) a R) :
    Proof (Γ.snoc A) a R :=
  (Proof.cut (.snoc base type) (type.substitute (.project type))
    (head.substitute (liftedProjection base type)) (lastProof base type)).relabel
      (projectionSection_read a) (projectionSection_read R)

/-- The reverse calculation for the one-principal-variable head is a
    derived structural congruence of proof trees. It expands the cut,
    fuses the two substitutions, uses the local tuple law, and removes
    the identity substitution. -/
theorem head_reconstruction (base : WellFormed Γ) (type : Formed Γ A) (head : Proof (Γ.snoc A) a R) :
    StructuralProofEq (headReconstruction base type head) head := by
  let lift := liftedProjection base type
  let sectionProof := lastSection base type
  let expanded := ((head.substitute lift).substitute sectionProof).relabel (projectionSection_read a) (projectionSection_read R)
  let coordinate := Substitution.lift_projection_section (S := signature) (n := n)
  let termRead : a.substitute ((projection n).lift.thenDo (Substitution.termSection (newest n))) = a :=
    (congrArg (fun map => a.substitute map) coordinate).trans a.substitute_identity
  let typeRead : R.substitute ((projection n).lift.thenDo (Substitution.termSection (newest n))) = R :=
    (congrArg (fun map => R.substitute map) coordinate).trans R.substitute_identity
  let fused := (head.substitute (.compose lift sectionProof)).relabel termRead typeRead
  let identity := (head.substitute (.identity (.snoc base type))).relabel a.substitute_identity R.substitute_identity
  have cut : StructuralProofEq (headReconstruction base type head) expanded :=
    (StructuralProofEq.expand (.cut (.snoc base type) (type.substitute (.project type))
      (head.substitute lift) (lastProof base type))).relabel (projectionSection_read a) (projectionSection_read R)
  have fusion : StructuralProofEq expanded fused := by
    have step := (StructuralProofEq.fusion head lift sectionProof).relabel termRead typeRead
    rw [Proof.relabel_trans] at step
    exact step
  have comparison : StructuralProofEq fused identity := by
    have step := (StructuralProofEq.substitute (StructuralProofEq.refl head)
      (StructuralTupleEq.liftedProjection_section base type)).relabel a.substitute_identity R.substitute_identity
    rw [← Proof.substitute_relabel_map, Proof.relabel_trans] at step
    exact step
  exact cut.trans (fusion.trans (comparison.trans (.identity (.snoc base type) head)))


private theorem Proof.cut_relabelContext {Δ : Context n} {P Q : Ty n} {head : Term (n+1)} {R : Ty (n+1)} {value : Term n}
    (base : WellFormed Δ) (first : Formed Δ P) (next : Formed Δ Q) (same : P = Q)
    (proof : Proof (Δ.snoc P) head R) (argument : Proof Δ value P) :
    Proof.cut base next (proof.relabelContext (congrArg (Context.snoc Δ) same)) (argument.relabel rfl same) =
      Proof.cut base first proof argument := by
  cases same
  rfl

private theorem Proof.cut_relabel {Δ : Context n} {P : Ty n} {head before : Term (n+1)}
    {R S : Ty (n+1)} {value : Term n} (base : WellFormed Δ) (type : Formed Δ P)
    (proof : Proof (Δ.snoc P) head R) (argument : Proof Δ value P) (termRead : head = before) (typeRead : R = S) :
    Proof.cut base type (proof.relabel termRead typeRead) argument =
      (Proof.cut base type proof argument).relabel (congrArg (fun t => t.substitute (Substitution.termSection value)) termRead)
        (congrArg (fun t => t.substitute (Substitution.termSection value)) typeRead) := by
  cases termRead
  cases typeRead
  rfl

/-- A head exchanged along the principal projection can be cut with the
    same newest variable. Its result is the original head modulo the
    generated local exchange and the structural head reconstruction. -/
theorem exchanged_head_cut {Q : Ty (n+1)} {h : Term (n+2)} {S : Ty (n+2)}
    (base : WellFormed Γ) (type : Formed Γ A) (original : Proof (Γ.snoc A) a R)
    (newType : Formed (Γ.snoc A) Q) (principalRead : A.substitute (projection n) = Q)
    (headRead : a.substitute (projection n).lift = h) (resultRead : R.substitute (projection n).lift = S)
    (changed : Proof ((Γ.snoc A).snoc Q) h S)
    (exchange : StructuralProofEq
      (((original.substitute (liftedProjection base type)).relabel headRead resultRead).relabelContext
        (congrArg (Context.snoc (Γ.snoc A)) principalRead)) changed)
    (cutRead : h.substitute (Substitution.termSection (newest n)) = a)
    (cutTypeRead : S.substitute (Substitution.termSection (newest n)) = R) :
    StructuralProofEq
      ((Proof.cut (.snoc base type) newType changed ((lastProof base type).relabel rfl principalRead)).relabel cutRead cutTypeRead)
      original := by
  have moved := (StructuralProofEq.cut (.snoc base type) newType exchange.symm
    (.refl ((lastProof base type).relabel rfl principalRead))).relabel cutRead cutTypeRead
  rw [Proof.cut_relabelContext (.snoc base type) (type.substitute (.project type)) newType principalRead,
    Proof.cut_relabel, Proof.relabel_trans] at moved
  exact moved.trans (head_reconstruction base type original)

end HeadRoundtrip
section Continuation

variable {n m : Nat} {Γ : Context n} {Δ : Context m}
variable {R : Ty n} {K : Ty (n+1)} {h : Term n} {body : Term (n+1)} {f : Sub n m}

/-- A raw continuation transports under its binder by the same lifted
    substitution on the term and on its family. -/
theorem continuation_substitute {kind : Kind} (expression : Expr signature (n+1) kind) (head : Term n) (map : Sub n m) :
    (expression.substitute (Substitution.termSection head)).substitute map =
      (expression.substitute map.lift).substitute (Substitution.termSection (head.substitute map)) := by
  rw [Expr.substitute_comp, Expr.substitute_comp, Substitution.section_exchange]

/-- Reindexing the actual continuation node agrees structurally with
    reindexing its head and lifting through its dependent result binder. -/
theorem continuation_reindexed (base : WellFormed Γ) (target : WellFormed Δ) (type : Formed Γ R)
    (head : Proof Γ h R) (branch : Proof (Γ.snoc R) body K) (map : SubstitutionProof Γ Δ f) :
    StructuralProofEq
      (((Proof.continuation base type head branch).substitute map).relabel
        (continuation_substitute body h f) (continuation_substitute K h f))
      (.continuation target (type.substitute map.read) (head.substitute map) (branch.substitute (map.lift target type))) := by
  let sectionProof := SubstitutionProof.termSection base type head
  let lifted := map.lift target type
  let nextType := type.substitute map.read
  let nextHead := head.substitute map
  let nextBody := branch.substitute lifted
  let nextSection := SubstitutionProof.termSection target nextType nextHead
  let rawRead := continuation_substitute body h f
  let typeRead := continuation_substitute K h f
  let rawFusion := Expr.substitute_comp f.lift (Substitution.termSection (h.substitute f)) body
  let typeFusion := Expr.substitute_comp f.lift (Substitution.termSection (h.substitute f)) K
  let tupleExchange := Substitution.section_exchange f h
  let rawExchange := (congrArg (fun map => body.substitute map) tupleExchange).trans rawFusion.symm
  let typeExchange := (congrArg (fun map => K.substitute map) tupleExchange).trans typeFusion.symm
  let expanded := ((branch.substitute sectionProof).substitute map).relabel rawRead typeRead
  let first := (branch.substitute (.compose sectionProof map)).relabel rawExchange typeExchange
  let next := (branch.substitute (.compose lifted nextSection)).relabel rawFusion.symm typeFusion.symm
  have left : StructuralProofEq
      (((Proof.continuation base type head branch).substitute map).relabel rawRead typeRead) expanded :=
    (StructuralProofEq.substitute (StructuralProofEq.expand (.continuation base type head branch))
      (StructuralTupleEq.refl map)).relabel rawRead typeRead
  have fused : StructuralProofEq expanded first := by
    have step := (StructuralProofEq.fusion branch sectionProof map).relabel rawExchange typeExchange
    rw [Proof.relabel_trans] at step
    exact step
  have exchange : StructuralProofEq first next := by
    have step := (StructuralProofEq.substitute (StructuralProofEq.refl branch)
      (StructuralTupleEq.section_exchange base target type head map)).relabel rawFusion.symm typeFusion.symm
    rw [← Proof.substitute_relabel_map, Proof.relabel_trans] at step
    exact step
  have split : StructuralProofEq next (nextBody.substitute nextSection) := by
    have step := (StructuralProofEq.fusion branch lifted nextSection).relabel rawFusion.symm typeFusion.symm
    rw [Proof.relabel_trans] at step
    exact step.symm
  have right : StructuralProofEq (nextBody.substitute nextSection)
      (.continuation target nextType nextHead nextBody) :=
    (StructuralProofEq.expand (.continuation target nextType nextHead nextBody)).symm
  exact left.trans (fused.trans (exchange.trans (split.trans right)))

end Continuation
section CutContinuation

variable {n : Nat} {Γ : Context n} {P : Ty n} {R : Ty (n+1)} {K : Ty (n+2)}
variable {value : Term n} {headTerm : Term (n+1)} {body : Term (n+2)}

/-- The written cut through a left-rule continuation is reconstructed by
    first cutting its head, then lifting the section through the result
    binder and continuing with the reindexed body. -/
theorem cut_continuation (base : WellFormed Γ) (principal : Formed Γ P)
    (result : Formed (Γ.snoc P) R) (head : Proof (Γ.snoc P) headTerm R)
    (branch : Proof ((Γ.snoc P).snoc R) body K) (argument : Proof Γ value P) :
    StructuralProofEq
      ((Proof.cut base principal (.continuation (.snoc base principal) result head branch) argument).relabel
        (continuation_cut body headTerm value) (continuation_cut K headTerm value))
      (.continuation base (result.substitute (TypedSubstitution.termSection base principal argument.read))
        (.cut base principal head argument) (branch.substitute ((SubstitutionProof.termSection base principal argument).lift base result))) := by
  let nested := Proof.continuation (.snoc base principal) result head branch
  let sectionProof := SubstitutionProof.termSection base principal argument
  have expand := (StructuralProofEq.expand (.cut base principal nested argument)).relabel
    (continuation_cut body headTerm value) (continuation_cut K headTerm value)
  have commute := continuation_reindexed (.snoc base principal) base result head branch sectionProof
  have keepHead := StructuralProofEq.continuation base (result.substitute sectionProof.read)
    (StructuralProofEq.expand (.cut base principal head argument)).symm
    (.refl (branch.substitute (sectionProof.lift base result)))
  exact expand.trans (commute.trans keepHead)

end CutContinuation
section CutReindexing

variable {n m : Nat} {Γ : Context n} {Δ : Context m} {f : Sub n m}
variable {P : Ty n} {R : Ty (n+1)} {h : Term (n+1)} {a : Term n}

private theorem cut_as_continuation (base : WellFormed Γ) (type : Formed Γ P)
    (head : Proof (Γ.snoc P) h R) (argument : Proof Γ a P) :
    StructuralProofEq (.cut base type head argument) (.continuation base type argument head) :=
  (StructuralProofEq.expand (.cut base type head argument)).trans
    (StructuralProofEq.expand (.continuation base type argument head)).symm

/-- Reindexing a cut is structurally equivalent to cutting the lifted head
    against the reindexed argument. -/
theorem cut_reindexed (base : WellFormed Γ) (target : WellFormed Δ) (type : Formed Γ P)
    (head : Proof (Γ.snoc P) h R) (argument : Proof Γ a P) (map : SubstitutionProof Γ Δ f) :
    StructuralProofEq
      (((Proof.cut base type head argument).substitute map).relabel (continuation_substitute h a f) (continuation_substitute R a f))
      (.cut target (type.substitute map.read) (head.substitute (map.lift target type)) (argument.substitute map)) := by
  have left := (StructuralProofEq.substitute (cut_as_continuation base type head argument) (.refl map)).relabel
    (continuation_substitute h a f) (continuation_substitute R a f)
  have moving := continuation_reindexed base target type argument head map
  have right := (cut_as_continuation target (type.substitute map.read)
    (head.substitute (map.lift target type)) (argument.substitute map)).symm
  exact left.trans (moving.trans right)

/-- Reindex a cut and then exchange its head by the specified local rule.
    The principal type and result travel along exact raw equations. -/
theorem exchanged_cut_reindexed (base : WellFormed Γ) (target : WellFormed Δ) (type : Formed Γ P)
    (head : Proof (Γ.snoc P) h R) (argument : Proof Γ a P) (map : SubstitutionProof Γ Δ f)
    {Q : Ty m} {hAfter : Term (m+1)} {RAfter : Ty (m+1)} (newType : Formed Δ Q)
    (principalRead : P.substitute f = Q) (termRead : h.substitute f.lift = hAfter) (typeRead : R.substitute f.lift = RAfter)
    (newHead : Proof (Δ.snoc Q) hAfter RAfter)
    (exchange : StructuralProofEq (((head.substitute (map.lift target type)).relabel termRead typeRead).relabelContext
      (congrArg (Context.snoc Δ) principalRead)) newHead) :
    StructuralProofEq
      (((Proof.cut base type head argument).substitute map).relabel
        ((continuation_substitute h a f).trans (congrArg (fun term => term.substitute (Substitution.termSection (a.substitute f))) termRead))
        ((continuation_substitute R a f).trans (congrArg (fun type => type.substitute (Substitution.termSection (a.substitute f))) typeRead)))
      (.cut target newType newHead ((argument.substitute map).relabel rfl principalRead)) := by
  have before := (cut_reindexed base target type head argument map).relabel
    (congrArg (fun term => term.substitute (Substitution.termSection (a.substitute f))) termRead)
    (congrArg (fun type => type.substitute (Substitution.termSection (a.substitute f))) typeRead)
  rw [Proof.relabel_trans] at before
  have after := StructuralProofEq.cut target newType exchange (.refl ((argument.substitute map).relabel rfl principalRead))
  rw [Proof.cut_relabelContext target (type.substitute map.read) newType principalRead, Proof.cut_relabel] at after
  exact before.trans after

end CutReindexing
end SyntacticCwF.HoTTSequent
