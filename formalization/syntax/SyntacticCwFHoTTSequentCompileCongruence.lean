import SyntacticCwFHoTTSequentStructuralEliminatorInverse

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)

section Transport

variable {n m : Nat} {Γ : Context n} {Δ : Context m}

private theorem Proof.substitute_relabel {a b : Term n} {A B : Ty n} {map : Sub n m}
    (term : a = b) (type : A = B) (tree : Proof Γ a A) (tuple : SubstitutionProof Γ Δ map) :
    (tree.relabel term type).substitute tuple =
    (tree.substitute tuple).relabel (congrArg (fun a => a.substitute map) term) (congrArg (fun A => A.substitute map) type) := by
  cases term
  cases type
  rfl

/-- Transport a checked substitution comparison through the literal
    readback equations on its two original derivation trees. -/
private theorem StructuralProofEq.relabel_substitution
    {a a' : Term n} {b b' : Term m} {A A' : Ty n} {B B' : Ty m} {f : Sub n m}
    {source : Proof Γ a A} {target : Proof Δ b B} (map : SubstitutionProof Γ Δ f)
    {readTerm : a.substitute f = b} {readType : A.substitute f = B}
    (same : StructuralProofEq ((source.substitute map).relabel readTerm readType) target)
    (oldTerm : a = a') (oldType : A = A') (newTerm : b = b') (newType : B = B')
    (term : a'.substitute f = b') (type : A'.substitute f = B') :
    StructuralProofEq (((source.relabel oldTerm oldType).substitute map).relabel term type)
      (target.relabel newTerm newType) := by
  rw [Proof.substitute_relabel, Proof.relabel_trans]
  have transported := same.relabel newTerm newType
  rw [Proof.relabel_trans] at transported
  exact transported

theorem TermTuple.compile_relabelTarget {X : Context m} {f : Sub n m} (tuple : TermTuple Γ Δ f) (same : Δ = X) :
    (tuple.relabelTarget same).compile = tuple.compile.relabelTarget same := by
  cases same
  rfl


theorem liftedProjectionTuple_compile {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
    (liftedProjectionTuple base type).compile = liftedProjection base type := by
  unfold liftedProjectionTuple liftedProjection
  rw [TermTuple.compile_lift]
  rfl

theorem lastSectionTuple_compile {A : Ty n} (base : WellFormed Γ) (type : Formed Γ A) :
    (lastSectionTuple base type).compile = lastSection base type := by
  unfold lastSectionTuple lastSection
  rw [TermTuple.compile_termSection, principalVariable_compile]

theorem compile_newest_section {A : Ty n} {a : Term n} (base : WellFormed Γ) (type : Formed Γ A)
    (value : TermDerivation Γ a A) :
    StructuralProofEq (((principalVariable base type).substitute (TermTuple.termSection base type value)).relabel
        rfl (cancel_projection A a)).compile value.compile := by
  rw [TermDerivation.compile_relabel]
  change StructuralProofEq
    (((principalVariable base type).compile.substitute (TermTuple.termSection base type value).compile).relabel
      rfl (cancel_projection A a)) _
  rw [principalVariable_compile, TermTuple.compile_termSection]
  exact .newest_section base type value.compile

theorem compile_newest_lift {A : Ty n} {f : Sub n m} (base : WellFormed Γ) (target : WellFormed Δ)
    (type : Formed Γ A) (tuple : TermTuple Γ Δ f) :
    StructuralProofEq (((principalVariable base type).substitute (tuple.lift target type)).relabel
        rfl (reindex_projection A f)).compile (principalVariable target (type.substitute tuple.typed)).compile := by
  rw [TermDerivation.compile_relabel]
  change StructuralProofEq
    (((principalVariable base type).compile.substitute (tuple.lift target type).compile).relabel
      rfl (reindex_projection A f)) _
  rw [principalVariable_compile, principalVariable_compile, TermTuple.compile_lift]
  exact .newest_lift base target type tuple.compile

private theorem TermDerivation.compile_relabelContext {X : Context n} {a : Term n} {A : Ty n}
    (tree : TermDerivation Γ a A) (same : Γ = X) :
    (tree.relabelContext same).compile = tree.compile.relabelContext same := by
  cases same
  rfl

private theorem TermDerivation.compile_substituteCode {a : Term n} {f : Sub n m}
    (code : TermDerivation Γ a HoTTRaw.universeType) (map : TermTuple Γ Δ f) :
    (code.substituteCode map).compile = code.compile.substituteCode map.compile :=
  TermDerivation.compile_relabel rfl (DependentIdentity.substitute_universe f) (code.substitute map)

private theorem TermDerivation.compile_substituteCodeBody {a : Term n} {b : Term (n+1)} {f : Sub n m}
    (domain : HasTerm Γ a HoTTRaw.universeType)
    (body : TermDerivation (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType)
    (target : WellFormed Δ) (map : TermTuple Γ Δ f) :
    (body.substituteCodeBody domain target map).compile = body.compile.substituteCodeBody domain target map.compile := by
  unfold TermDerivation.substituteCodeBody Proof.substituteCodeBody
  rw [TermDerivation.compile_relabelContext, TermDerivation.compile_substituteCode, TermTuple.compile_lift]

private theorem TermDerivation.compile_substituteDecoded {a b : Term n} {f : Sub n m}
    (tree : TermDerivation Γ b (HoTTRaw.decode a)) (map : TermTuple Γ Δ f) :
    (tree.substituteDecoded map).compile = tree.compile.substituteDecoded map.compile :=
  TermDerivation.compile_relabel rfl (DependentIdentity.substitute_decode a f) (tree.substitute map)

end Transport

section ProductSubstitution

variable {n m : Nat} {Γ : Context n} {Δ : Context m} {map : Sub n m}

/-- The translated dependent application commutes with substitution by
    the checked head exchange and section cut calculation. -/
theorem productEliminate_substitute {A : Ty n} {B : Ty (n+1)} {f a : Term n}
    (base : WellFormed Γ) (target : WellFormed Δ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (function : Proof Γ f (HoTTRaw.pi A B)) (argument : Proof Γ a A) (tuple : SubstitutionProof Γ Δ map) :
    StructuralProofEq
      (((Proof.productEliminate base domain codomain function argument).substitute tuple).relabel
        (productApplication_substitute A B f a map) (productResult_substitute B a map))
      (Proof.productEliminate target (domain.substitute tuple.read) (codomain.substitute (tuple.lift target domain).read)
        ((function.substitute tuple).relabel rfl (piPrincipal_substitute map A B)) (argument.substitute tuple)) := by
  let AAt := domain.substitute tuple.read
  let BAt := codomain.substitute (tuple.lift target domain).read
  have moved := exchanged_cut_reindexed base target (.pi domain codomain) (.piHead base domain codomain argument) function tuple
    (.pi AAt BAt) (piPrincipal_substitute map A B) (piHead_exchange map A B a) (piHead_result_exchange map B a)
    (Proof.reindexPiHead target domain codomain argument tuple) (.piHead_exchange base target domain codomain argument tuple)
  exact moved.relabel_substitution tuple (piHead_cut_term A B a f) (piHead_cut_result B a f)
    (piHead_cut_term (A.substitute map) (B.substitute map.lift) (a.substitute map) (f.substitute map))
    (piHead_cut_result (B.substitute map.lift) (a.substitute map) (f.substitute map))
    (productApplication_substitute A B f a map) (productResult_substitute B a map)

private theorem compile_application_substitute {A : Ty n} {B : Ty (n+1)} {f a : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : TermDerivation Γ f (HoTTRaw.pi A B))
    (argument : TermDerivation Γ a A) (target : WellFormed Δ) (tuple : TermTuple Γ Δ map) :
    StructuralProofEq
      (((TermDerivation.apply domain codomain function argument).substitute tuple).relabel
        (productApplication_substitute A B f a map) (productResult_substitute B a map)).compile
      (TermDerivation.apply (domain.substitute tuple.typed) (codomain.substitute (tuple.lift target domain).typed)
        ((function.substitute tuple).relabel rfl (piPrincipal_substitute map A B)) (argument.substitute tuple)).compile := by
  let base := formed_context domain
  rw [TermDerivation.compile_relabel]
  change StructuralProofEq
    (((Proof.productEliminate base domain codomain function.compile argument.compile).substitute tuple.compile).relabel
      (productApplication_substitute A B f a map) (productResult_substitute B a map))
    (Proof.productEliminate target (domain.substitute tuple.typed) (codomain.substitute (tuple.lift target domain).typed)
      ((function.substitute tuple).relabel rfl (piPrincipal_substitute map A B)).compile (argument.compile.substitute tuple.compile))
  rw [TermDerivation.compile_relabel]
  exact productEliminate_substitute base target domain codomain function.compile argument.compile tuple.compile

end ProductSubstitution
section SumSubstitution

variable {n m : Nat} {Γ : Context n} {Δ : Context m} {map : Sub n m}

private theorem compile_sigmaElimReindexed {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {p : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (principal : TermDerivation Γ p (HoTTRaw.sigma A B)) (target : WellFormed Δ) (tuple : TermTuple Γ Δ map) :
    (TermDerivation.sigmaElimReindexed domain codomain motive method principal target tuple).compile =
    (Proof.cut target (.sigma (domain.substitute tuple.typed) (codomain.substitute (tuple.lift target domain).typed))
      (Proof.reindexSigmaHead target domain codomain motive method.compile tuple.compile)
      ((principal.compile.substitute tuple.compile).relabel rfl (sigmaPrincipal_substitute map A B))).relabel
        (sigmaHead_cut_term (A.substitute map) (B.substitute map.lift) (C.substitute map.lift)
          (branch.substitute (map.under 2)) (p.substitute map)) rfl := by
  let AAt := domain.substitute tuple.typed
  let domainLift := tuple.lift target domain
  let BAt := codomain.substitute domainLift.typed
  have CAt : Formed (Δ.snoc (HoTTRaw.sigma (A.substitute map) (B.substitute map.lift))) (C.substitute map.lift) := by
    rw [← sigmaPrincipal_substitute]
    exact motive.substitute (tuple.lift target (.sigma domain codomain)).typed
  let branchTuple := domainLift.lift (.snoc target AAt) codomain
  have branchRead : (C.substitute (sumBranchMap A B)).substitute map.lift.lift =
      (C.substitute map.lift).substitute (sumBranchMap (A.substitute map) (B.substitute map.lift)) := by
    change (C.substitute (sumBranchMap A B)).substitute (map.under 2) = _
    rw [Expr.substitute_comp, Expr.substitute_comp, sumBranchMap_exchange]
  let body := (method.substitute branchTuple).relabel rfl branchRead
  let value := (principal.substitute tuple).relabel rfl (sigmaPrincipal_substitute map A B)
  change Proof.sumEliminate target AAt BAt CAt body.compile value.compile = _
  have bodyRead : body.compile =
      (method.compile.substitute ((tuple.compile.lift target domain).lift (.snoc target AAt) codomain)).relabel rfl branchRead := by
    unfold body
    rw [TermDerivation.compile_relabel]
    change (method.compile.substitute branchTuple.compile).relabel rfl branchRead = _
    unfold branchTuple domainLift
    rw [TermTuple.compile_lift, TermTuple.compile_lift]
  unfold Proof.sumEliminate value
  rw [bodyRead, TermDerivation.compile_relabel]
  rfl

/-- Compilation maps the term-side lexical sum substitution to the
    checked sequent cut/head exchange. -/
private theorem compile_sigma_substitute {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {p : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (principal : TermDerivation Γ p (HoTTRaw.sigma A B)) (target : WellFormed Δ) (tuple : TermTuple Γ Δ map) :
    StructuralProofEq
        (((TermDerivation.sigmaElim domain codomain motive method principal).substitute tuple).relabel
          (HoTTRaw.substitute_sigmaElim map A B C branch p) (productResult_substitute C p map)).compile
        (TermDerivation.sigmaElimReindexed domain codomain motive method principal target tuple).compile := by
  let base := formed_context domain
  rw [TermDerivation.compile_relabel, compile_sigmaElimReindexed]
  change StructuralProofEq (((Proof.sumEliminate base domain codomain motive method.compile principal.compile).substitute tuple.compile).relabel
    (HoTTRaw.substitute_sigmaElim map A B C branch p) (productResult_substitute C p map)) _
  let AAt := domain.substitute tuple.typed
  let BAt := codomain.substitute (tuple.lift target domain).typed
  have moving := exchanged_cut_reindexed base target (.sigma domain codomain)
    (.sigmaHead base domain codomain motive method.compile) principal.compile tuple.compile
    (.sigma AAt BAt) (sigmaPrincipal_substitute map A B) (sigmaHead_exchange map A B C branch) rfl
    (Proof.reindexSigmaHead target domain codomain motive method.compile tuple.compile)
    (.sigmaHead_exchange base target domain codomain motive method.compile tuple.compile)
  exact moving.relabel_substitution tuple.compile (sigmaHead_cut_term A B C branch p) rfl
    (sigmaHead_cut_term (A.substitute map) (B.substitute map.lift) (C.substitute map.lift)
      (branch.substitute (map.under 2)) (p.substitute map)) rfl
    (HoTTRaw.substitute_sigmaElim map A B C branch p) (productResult_substitute C p map)

end SumSubstitution
section IdentitySubstitution

variable {n m : Nat} {Γ : Context n} {Δ : Context m} {map : Sub n m}

private theorem compile_jReindexed {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b p : Term n}
    (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : TermDerivation Γ a A) (next : TermDerivation Γ b A) (path : TermDerivation Γ p (HoTTRaw.identity A a b))
    (target : WellFormed Δ) (tuple : TermTuple Γ Δ map) :
    (TermDerivation.jReindexed type motive method first next path target tuple).compile =
    (Proof.cut target (.identity (type.substitute tuple.typed) (first.typed.substitute tuple.typed) (next.typed.substitute tuple.typed))
      (Proof.reindexJHead (formed_context type) target type motive method.compile first.compile next.compile tuple.compile)
      ((path.compile.substitute tuple.compile).relabel rfl (substitute_identityType A a b map))).relabel
        (jHead_cut_term (A.substitute map) (C.substitute (map.under 3)) (branch.substitute map.lift)
          (a.substitute map) (b.substitute map) (p.substitute map))
        (jHead_cut_result (C.substitute (map.under 3)) (a.substitute map) (b.substitute map) (p.substitute map)) := by
  let AAt := type.substitute tuple.typed
  let CAt := motive.substitute (identityContext_lift (formed_context type) target type tuple.typed)
  have branchRead : (C.substitute (HoTTRaw.identityDiagonal A)).substitute map.lift =
      (C.substitute (map.under 3)).substitute (HoTTRaw.identityDiagonal (A.substitute map)) := by
    rw [Expr.substitute_comp, Expr.substitute_comp, HoTTRaw.identityDiagonal_exchange]
  let body := (method.substitute (tuple.lift target type)).relabel rfl branchRead
  let proof := (path.substitute tuple).relabel rfl (substitute_identityType A a b map)
  change Proof.identityEliminate target AAt CAt body.compile (first.compile.substitute tuple.compile)
    (next.compile.substitute tuple.compile) proof.compile = _
  have bodyRead : body.compile = (method.compile.substitute (tuple.compile.lift target type)).relabel rfl branchRead := by
    unfold body
    rw [TermDerivation.compile_relabel]
    change (method.compile.substitute (tuple.lift target type).compile).relabel rfl branchRead = _
    rw [TermTuple.compile_lift]
  unfold Proof.identityEliminate proof
  rw [bodyRead, TermDerivation.compile_relabel]
  rfl

/-- Compilation preserves the lexical identity substitution, using the
    checked universe-independent motive and diagonal head exchanges. -/
private theorem compile_identity_substitute {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b p : Term n}
    (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : TermDerivation Γ a A) (next : TermDerivation Γ b A) (path : TermDerivation Γ p (HoTTRaw.identity A a b))
    (target : WellFormed Δ) (tuple : TermTuple Γ Δ map) :
    StructuralProofEq
        (((TermDerivation.j type motive method first next path).substitute tuple).relabel
          (HoTTRaw.substitute_j map A C branch a b p) (identityResult_substitute C a b p map)).compile
        (TermDerivation.jReindexed type motive method first next path target tuple).compile := by
  let base := formed_context type
  rw [TermDerivation.compile_relabel, compile_jReindexed]
  change StructuralProofEq
    (((Proof.identityEliminate base type motive method.compile first.compile next.compile path.compile).substitute tuple.compile).relabel
      (HoTTRaw.substitute_j map A C branch a b p) (identityResult_substitute C a b p map)) _
  have moving := exchanged_cut_reindexed base target (.identity type first.typed next.typed)
    (.jHead base type motive method.compile first.compile next.compile) path.compile tuple.compile
    (.identity (type.substitute tuple.typed) (first.typed.substitute tuple.typed) (next.typed.substitute tuple.typed))
    (substitute_identityType A a b map) (jHead_exchange map A C branch a b) (jHead_result_exchange map C a b)
    (Proof.reindexJHead base target type motive method.compile first.compile next.compile tuple.compile)
    (.jHead_exchange base target type motive method.compile first.compile next.compile tuple.compile)
  exact moving.relabel_substitution tuple.compile (jHead_cut_term A C branch a b p) (jHead_cut_result C a b p)
    (jHead_cut_term (A.substitute map) (C.substitute (map.under 3)) (branch.substitute map.lift)
      (a.substitute map) (b.substitute map) (p.substitute map))
    (jHead_cut_result (C.substitute (map.under 3)) (a.substitute map) (b.substitute map) (p.substitute map))
    (HoTTRaw.substitute_j map A C branch a b p) (identityResult_substitute C a b p map)

end IdentitySubstitution
mutual

/-- The constructive compiler preserves the independently generated
    local congruence of typed term trees. -/
theorem TermStructuralEq.compile_congruence : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n}
    {first next : TermDerivation Γ a A}, TermStructuralEq first next → StructuralProofEq first.compile next.compile
  | _, _, _, _, _, _, .refl _ => .refl _
  | _, _, _, _, _, _, .symm same => (TermStructuralEq.compile_congruence same).symm
  | _, _, _, _, _, _, .trans first next => (TermStructuralEq.compile_congruence first).trans (TermStructuralEq.compile_congruence next)
  | _, _, _, _, _, _, .identity base tree => by
    rw [TermDerivation.compile_relabel]
    exact .identity base tree.compile
  | _, _, _, _, _, _, .fusion tree first next => by
    rw [TermDerivation.compile_relabel]
    exact .fusion tree.compile first.compile next.compile
  | _, _, _, _, _, _, .substitute terms maps =>
    .substitute (TermStructuralEq.compile_congruence terms) (TermTupleEq.compile_congruence maps)
  | n, Γ, a, A, _, _, @TermStructuralEq.newest_section .(n) .(Γ) .(A) .(a) base type value => compile_newest_section base type value
  | _, _, _, _, _, _, @TermStructuralEq.newest_lift n m Γ Δ A f base target type tuple =>
    compile_newest_lift (n := n) (m := m) (Γ := Γ) (Δ := Δ) (A := A) (f := f) base target type tuple
  | _, _, _, _, _, _, .lambda_substitute domain codomain method target map => by
    simp only [TermDerivation.compile_relabel, TermDerivation.compile, TermTuple.compile_lift]
    exact .lambda_substitute domain codomain method.compile target map.compile
  | _, _, _, _, _, _, .pair_substitute domain codomain first next target map => by
    simp only [TermDerivation.compile_relabel, TermDerivation.compile]
    exact .pair_substitute domain codomain first.compile next.compile target map.compile
  | _, _, _, _, _, _, .refl_substitute type value map => by
    simp only [TermDerivation.compile_relabel, TermDerivation.compile]
    exact .refl_substitute type value.compile map.compile
  | _, _, _, _, _, _, .convert_substitute value equation map =>
    .convert_substitute value.compile equation map.compile
  | _, _, _, _, _, _, .piCode_substitute domain body target map => by
    simp only [TermDerivation.compile_relabel, TermDerivation.compile, TermDerivation.compile_substituteCode]
    have moved := TermDerivation.compile_substituteCodeBody domain.typed body target map
    exact moved.symm ▸ StructuralProofEq.piCode_substitute domain.compile body.compile target map.compile
  | _, _, _, _, _, _, .sigmaCode_substitute domain body target map => by
    simp only [TermDerivation.compile_relabel, TermDerivation.compile, TermDerivation.compile_substituteCode]
    have moved := TermDerivation.compile_substituteCodeBody domain.typed body target map
    exact moved.symm ▸ StructuralProofEq.sigmaCode_substitute domain.compile body.compile target map.compile
  | _, _, _, _, _, _, .identityCode_substitute code first next map => by
    simp only [TermDerivation.compile_relabel, TermDerivation.compile, TermDerivation.compile_substituteCode,
      TermDerivation.compile_substituteDecoded]
    exact .identityCode_substitute code.compile first.compile next.compile map.compile
  | n+1, .snoc Γ A, _, _, _, _, @TermStructuralEq.variable_project .(n) .(Γ) .(A) base type i => by
    rw [TermDerivation.compile_relabel]
    exact .variable_project base type i
  | m, Δ, a, .(Expr.substitute f A), _, _, @TermStructuralEq.variable_pair_last n .(m) Γ .(Δ) A .(a) f base type map value => by
    have moved := TermDerivation.compile_relabel rfl (weaken_snoc A f a)
      ((TermDerivation.var 0 (.snoc base type)).substitute (.pair type map value))
    exact moved.symm ▸ StructuralProofEq.variable_pair_last base type map.compile value.compile
  | m, Δ, .((f : Sub n m) i), .(Expr.substitute f (Context.lookup Γ i)), _, _,
      @TermStructuralEq.variable_pair_earlier n .(m) Γ .(Δ) A a f base type map value i => by
    have moved := TermDerivation.compile_relabel rfl (weaken_snoc (Γ.lookup i) f a)
      ((TermDerivation.var i.succ (.snoc base type)).substitute (.pair type map value))
    exact moved.symm ▸ StructuralProofEq.variable_pair_earlier base type map.compile value.compile i
  | _, _, _, _, _, _, .apply (A := A) (B := B) (f := f) (a := a) domain codomain functions arguments =>
    let base := formed_context domain
    (StructuralProofEq.cut base (.pi domain codomain)
      (.piHead base domain codomain (TermStructuralEq.compile_congruence arguments)) (TermStructuralEq.compile_congruence functions)).relabel
      (piHead_cut_term A B a f) (piHead_cut_result B a f)
  | _, _, _, _, _, _, .ua_substitute source target declaration map => by
    rw [TermDerivation.compile_relabel]
    exact .ua_substitute source target declaration map.compile
  | _, _, _, _, _, _, .lambda domain codomain body => .lambda domain codomain (TermStructuralEq.compile_congruence body)
  | _, _, _, _, _, _, .pair domain codomain first next =>
    .pair domain codomain (TermStructuralEq.compile_congruence first) (TermStructuralEq.compile_congruence next)
  | _, _, _, _, _, _, .sigmaElim (A := A) (B := B) (C := C) (branch := branch) (p := p) domain codomain motive bodies principals =>
    let base := formed_context domain
    (StructuralProofEq.cut base (.sigma domain codomain)
      (.sigmaHead base domain codomain motive (TermStructuralEq.compile_congruence bodies))
      (TermStructuralEq.compile_congruence principals)).relabel (sigmaHead_cut_term A B C branch p) rfl
  | _, _, _, _, _, _, .j (A := A) (C := C) (branch := branch) (a := a) (b := b) (p := p)
      (left := left) (right := right) type motive bodies first next paths =>
    let base := formed_context type
    (StructuralProofEq.cut base (.identity type left.typed right.typed)
      (.jHead base type motive (TermStructuralEq.compile_congruence bodies) (TermStructuralEq.compile_congruence first)
        (TermStructuralEq.compile_congruence next)) (TermStructuralEq.compile_congruence paths)).relabel
      (jHead_cut_term A C branch a b p) (jHead_cut_result C a b p)
  | _, _, _, _, _, _, .reflTerm type value => .reflTerm type (TermStructuralEq.compile_congruence value)
  | _, _, _, _, _, _, .piCode first next => .piCode (TermStructuralEq.compile_congruence first) (TermStructuralEq.compile_congruence next)
  | _, _, _, _, _, _, .sigmaCode first next => .sigmaCode (TermStructuralEq.compile_congruence first) (TermStructuralEq.compile_congruence next)
  | _, _, _, _, _, _, .identityCode code first next =>
    .identityCode (TermStructuralEq.compile_congruence code) (TermStructuralEq.compile_congruence first) (TermStructuralEq.compile_congruence next)
  | _, _, _, _, _, _, .convert equation body => .convert equation (TermStructuralEq.compile_congruence body)
  | _, _, _, _, _, _, .apply_substitute domain codomain function argument target tuple =>
    compile_application_substitute domain codomain function argument target tuple
  | _, _, _, _, _, _, .sigmaElim_substitute domain codomain motive method principal target tuple =>
    compile_sigma_substitute domain codomain motive method principal target tuple
  | _, _, _, _, _, _, .j_substitute type motive method first next path target tuple =>
    compile_identity_substitute type motive method first next path target tuple
termination_by structural _ _ _ _ _ _ same => same

/-- The same descent on typed simultaneous tuple trees, including every
    local lift equation under extension. -/
theorem TermTupleEq.compile_congruence : ∀ {n m} {Γ : Context n} {Δ : Context m} {map : Sub n m}
    {first next : TermTuple Γ Δ map}, TermTupleEq first next → StructuralTupleEq first.compile next.compile
  | _, _, _, _, _, _, _, .refl _ => .refl _
  | _, _, _, _, _, _, _, .symm same => (TermTupleEq.compile_congruence same).symm
  | _, _, _, _, _, _, _, .trans first next => (TermTupleEq.compile_congruence first).trans (TermTupleEq.compile_congruence next)
  | _, _, _, _, _, _, _, .compose first next => .compose (TermTupleEq.compile_congruence first) (TermTupleEq.compile_congruence next)
  | _, _, _, _, _, _, _, .pair type map term => .pair type (TermTupleEq.compile_congruence map) (TermStructuralEq.compile_congruence term)
  | _, _, _, _, _, _, _, .lift_congr target type same => by
    rw [TermTuple.compile_lift, TermTuple.compile_lift]
    exact .lift_congr target type (TermTupleEq.compile_congruence same)
  | _, _, _, _, _, _, _, .lift_identity base type => by
    rw [TermTuple.compile_relabel, TermTuple.compile_relabelTarget, TermTuple.compile_lift]
    exact .lift_identity base type
  | _, _, _, _, _, _, _, .lift_compose (X := X) (f := f) (g := g) (A := A) first next middle target type => by
    rw [TermTuple.compile_relabel, TermTuple.compile_relabelTarget]
    change StructuralTupleEq
      ((((first.lift middle type).compile.compose (next.lift target (type.substitute first.typed)).compile).relabelTarget
        (congrArg (Context.snoc X) (Expr.substitute_comp f g A))).relabel (Substitution.lift_thenDo f g).symm) _
    rw [TermTuple.compile_lift, TermTuple.compile_lift, TermTuple.compile_lift]
    exact .lift_compose first.compile next.compile middle target type
  | _, _, _, _, _, _, _, .projection_lift (f := f) tuple target type => by
    rw [TermTuple.compile_relabel]
    change StructuralTupleEq
      (((SubstitutionProof.project type).compose (tuple.lift target type).compile).relabel (projection_exchange f)) _
    rw [TermTuple.compile_lift]
    exact .projection_lift tuple.compile target type
  | _, _, _, _, _, _, _, .section_exchange (a := a) (f := f) base target type head tuple => by
    rw [TermTuple.compile_relabel]
    change StructuralTupleEq
      (((TermTuple.termSection base type head).compile.compose tuple.compile).relabel (Substitution.section_exchange f a))
      ((tuple.lift target type).compile.compose
        (TermTuple.termSection target (type.substitute tuple.typed) (head.substitute tuple)).compile)
    rw [TermTuple.compile_termSection, TermTuple.compile_lift, TermTuple.compile_termSection]
    exact .section_exchange base target type head.compile tuple.compile
  | _, _, _, _, _, _, _, .liftedProjection_section base type => by
    rw [TermTuple.compile_relabel]
    change StructuralTupleEq
      (((liftedProjectionTuple base type).compile.compose (lastSectionTuple base type).compile).relabel
        Substitution.lift_projection_section) _
    rw [liftedProjectionTuple_compile, lastSectionTuple_compile]
    exact .liftedProjection_section base type
  | _, _, _, _, _, _, _, .projection_section (a := a) base type term => by
    rw [TermTuple.compile_relabel]
    change StructuralTupleEq
      (((SubstitutionProof.project type).compose (TermTuple.termSection base type term).compile).relabel (Substitution.projection_section a)) _
    rw [TermTuple.compile_termSection]
    exact .projection_section base type term.compile
termination_by structural _ _ _ _ _ _ _ same => same

end

namespace StructuralQuotient

variable {n m : Nat} {Γ : Context n} {Δ : Context m} {a : Term n} {A : Ty n} {map : Sub n m}

/-- Structural congruence on term trees at one written reading. -/
def termSetoid (Γ : Context n) (a : Term n) (A : Ty n) : Setoid (TermDerivation Γ a A) where
  r := TermStructuralEq
  iseqv := ⟨TermStructuralEq.refl, TermStructuralEq.symm, TermStructuralEq.trans⟩

/-- Structural congruence on sequent trees at that reading. -/
def proofSetoid (Γ : Context n) (a : Term n) (A : Ty n) : Setoid (Proof Γ a A) where
  r := StructuralProofEq
  iseqv := ⟨StructuralProofEq.refl, StructuralProofEq.symm, StructuralProofEq.trans⟩

def termTupleSetoid (Γ : Context n) (Δ : Context m) (map : Sub n m) : Setoid (TermTuple Γ Δ map) where
  r := TermTupleEq
  iseqv := ⟨TermTupleEq.refl, TermTupleEq.symm, TermTupleEq.trans⟩

def proofTupleSetoid (Γ : Context n) (Δ : Context m) (map : Sub n m) : Setoid (SubstitutionProof Γ Δ map) where
  r := StructuralTupleEq
  iseqv := ⟨StructuralTupleEq.refl, StructuralTupleEq.symm, StructuralTupleEq.trans⟩

/-- The compiler descends to the independently generated structural
    proof congruences at a fixed raw reading. -/
def compileTerm : Quotient (termSetoid Γ a A) → Quotient (proofSetoid Γ a A) :=
  Quotient.lift (fun tree => Quotient.mk _ tree.compile)
    (fun _ _ same => Quotient.sound (TermStructuralEq.compile_congruence same))

def compileTuple : Quotient (termTupleSetoid Γ Δ map) → Quotient (proofTupleSetoid Γ Δ map) :=
  Quotient.lift (fun tree => Quotient.mk _ tree.compile)
    (fun _ _ same => Quotient.sound (TermTupleEq.compile_congruence same))

@[simp] theorem compileTerm_mk (tree : TermDerivation Γ a A) :
    compileTerm (Quotient.mk (termSetoid Γ a A) tree) = Quotient.mk (proofSetoid Γ a A) tree.compile := rfl

@[simp] theorem compileTuple_mk (tuple : TermTuple Γ Δ map) :
    compileTuple (Quotient.mk (termTupleSetoid Γ Δ map) tuple) = Quotient.mk (proofTupleSetoid Γ Δ map) tuple.compile := rfl

/-- Every sequent class has the constructive reverse of a representative
    as a preimage under the descended compiler. -/
theorem compileTerm_surjective : Function.Surjective (@compileTerm n Γ a A) := by
  intro resultClass
  refine Quotient.inductionOn resultClass ?_
  intro proof
  exact ⟨Quotient.mk _ proof.toTermDerivation, Quotient.sound proof.roundtrip⟩

theorem compileTuple_surjective : Function.Surjective (@compileTuple n m Γ Δ map) := by
  intro resultClass
  refine Quotient.inductionOn resultClass ?_
  intro tuple
  exact ⟨Quotient.mk _ tuple.toTermTuple, Quotient.sound tuple.roundtrip⟩


/-- Reindex a term class by a tuple class. The common result family is
    the actual written family at the reindexed reading. -/
def substituteTerm (term : Quotient (termSetoid Γ a A)) (tuple : Quotient (termTupleSetoid Γ Δ map)) :
    Quotient (termSetoid Δ (a.substitute map) (A.substitute map)) :=
  Quotient.liftOn₂ term tuple (fun value arrow => Quotient.mk _ (value.substitute arrow))
    (fun _ _ _ _ values arrows => Quotient.sound (TermStructuralEq.substitute values arrows))

def substituteProof (proof : Quotient (proofSetoid Γ a A)) (tuple : Quotient (proofTupleSetoid Γ Δ map)) :
    Quotient (proofSetoid Δ (a.substitute map) (A.substitute map)) :=
  Quotient.liftOn₂ proof tuple (fun value arrow => Quotient.mk _ (value.substitute arrow))
    (fun _ _ _ _ values arrows => Quotient.sound (StructuralProofEq.substitute values arrows))

theorem compileTerm_substitute (term : Quotient (termSetoid Γ a A)) (tuple : Quotient (termTupleSetoid Γ Δ map)) :
    compileTerm (substituteTerm term tuple) = substituteProof (compileTerm term) (compileTuple tuple) :=
  Quotient.inductionOn₂ term tuple (fun _ _ => rfl)

variable {k : Nat} {X : Context k} {next : Sub m k}

def composeTermTuples (first : Quotient (termTupleSetoid Γ Δ map)) (later : Quotient (termTupleSetoid Δ X next)) :
    Quotient (termTupleSetoid Γ X (map.thenDo next)) :=
  Quotient.liftOn₂ first later (fun f g => Quotient.mk _ (f.compose g))
    (fun _ _ _ _ sources targets => Quotient.sound (TermTupleEq.compose sources targets))

def composeProofTuples (first : Quotient (proofTupleSetoid Γ Δ map)) (later : Quotient (proofTupleSetoid Δ X next)) :
    Quotient (proofTupleSetoid Γ X (map.thenDo next)) :=
  Quotient.liftOn₂ first later (fun f g => Quotient.mk _ (f.compose g))
    (fun _ _ _ _ sources targets => Quotient.sound (StructuralTupleEq.compose sources targets))

theorem compileTuple_compose (first : Quotient (termTupleSetoid Γ Δ map)) (later : Quotient (termTupleSetoid Δ X next)) :
    compileTuple (composeTermTuples first later) = composeProofTuples (compileTuple first) (compileTuple later) :=
  Quotient.inductionOn₂ first later (fun _ _ => rfl)

end StructuralQuotient

end SyntacticCwF.HoTTSequent
