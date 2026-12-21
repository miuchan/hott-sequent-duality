import SyntacticCwFHoTTSequentCompileCongruence

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Sub)
open RawBinders (Expr Substitution)

/-- Read the written coordinate of a typed tuple, keeping the type of
    that coordinate substituted along the entire original tuple. -/
def TermTuple.coordinate : ∀ {n m : Nat} {Γ : Context n} {Δ : Context m} {f : Sub n m},
    TermTuple Γ Δ f → (i : Fin n) → TermDerivation Δ (f i) ((Γ.lookup i).substitute f)
  | _, _, Γ, _, _, .identity base, i => (TermDerivation.var i base).relabel rfl (Expr.substitute_identity (Γ.lookup i)).symm
  | _, _, Γ, _, _, .project type, i =>
    (TermDerivation.var i.succ (.snoc (formed_context type) type)).relabel rfl (substitute_projection (Γ.lookup i)).symm
  | _, _, _, _, _, .empty _, i => Fin.elim0 i
  | _, _, Γ, _, _, @TermTuple.compose _ _ _ _ _ _ f g first next, i =>
    ((coordinate first i).substitute next).relabel rfl (Expr.substitute_comp f g (Γ.lookup i))
  | _, _, _, _, _, @TermTuple.pair n _ Γ _ A a f _ prior value, i =>
    Fin.cases (value.relabel rfl (weaken_snoc A f a).symm)
      (fun address : Fin n => (coordinate prior address).relabel rfl (weaken_snoc (Γ.lookup address) f a).symm) i
termination_by structural _ _ _ _ _ tuple _ => tuple

private theorem undo_coordinate_relabel {n : Nat} {Γ : Context n} {a : HoTTRaw.Term n} {A B : HoTTRaw.Ty n}
    {first : TermDerivation Γ a A} {next : TermDerivation Γ a B} (read : A = B)
    (same : TermStructuralEq (first.relabel rfl read) next) :
    TermStructuralEq first (next.relabel rfl read.symm) := by
  cases read
  exact same

/-- Substitution of a variable computes to its actual tuple coordinate.
    Composition uses fusion, and pairing selects the new or earlier
    component with its exact lookup-type substitution. -/
theorem TermTuple.variable_substitute : ∀ {n m : Nat} {Γ : Context n} {Δ : Context m} {f : Sub n m}
    (base : WellFormed Γ) (tuple : TermTuple Γ Δ f) (i : Fin n),
    TermStructuralEq ((TermDerivation.var i base).substitute tuple) (tuple.coordinate i)
  | _, _, Γ, _, _, _, .identity base, i =>
    undo_coordinate_relabel (Expr.substitute_identity (Γ.lookup i)) (.identity base (.var i base))
  | _, _, Γ, _, _, base, .project type, i =>
    undo_coordinate_relabel (substitute_projection (Γ.lookup i)) (.variable_project base type i)
  | _, _, _, _, _, _, .empty _, i => Fin.elim0 i
  | _, _, Γ, _, _, base, @TermTuple.compose _ _ _ _ _ _ f g first next, i =>
    (TermStructuralEq.fusion (.var i base) first next).symm.trans
      ((TermStructuralEq.substitute (variable_substitute base first i) (.refl next)).relabel rfl
        (Expr.substitute_comp f g (Γ.lookup i)))
  | n+1, m, .snoc Γ A, Δ, _, base, @TermTuple.pair .(n) .(m) .(Γ) .(Δ) .(A) a f type prior value, i => by
    let priorBase := formed_context type
    refine Fin.cases (motive := fun address => TermStructuralEq
      ((TermDerivation.var address base).substitute (TermTuple.pair type prior value))
      ((TermTuple.pair type prior value).coordinate address)) ?_ (fun address : Fin n => ?_) i
    · exact undo_coordinate_relabel (weaken_snoc A f a) (.variable_pair_last priorBase type prior value)
    · have moves := (TermStructuralEq.variable_pair_earlier priorBase type prior value address).trans
        (variable_substitute priorBase prior address)
      exact undo_coordinate_relabel (weaken_snoc (Γ.lookup address) f a) moves
termination_by structural _ _ _ _ _ _ tuple _ => tuple

/-- The lexical coordinate calculation translates to the actual
    sequent substitution without replacing the original tuple. -/
theorem TermTuple.compile_variable_substitute {n m : Nat} {Γ : Context n} {Δ : Context m} {f : Sub n m}
    (base : WellFormed Γ) (tuple : TermTuple Γ Δ f) (i : Fin n) :
    StructuralProofEq ((Proof.var i base).substitute tuple.compile) (tuple.coordinate i).compile :=
  (tuple.variable_substitute base i).compile_congruence

/-- A derived result of a substitution, at its original exact raw
    indices and justified by the generated local structural rules. -/
structure PushedSubstitution {n m : Nat} {Γ : Context n} {Δ : Context m} {a : HoTTRaw.Term n} {A : HoTTRaw.Ty n}
    {map : Sub n m} (source : TermDerivation Γ a A) (tuple : TermTuple Γ Δ map) where
  term : TermDerivation Δ (a.substitute map) (A.substitute map)
  structural : TermStructuralEq (source.substitute tuple) term

private theorem undo_relabel {n : Nat} {Γ : Context n} {a b : HoTTRaw.Term n} {A B : HoTTRaw.Ty n}
    {first : TermDerivation Γ a A} {next : TermDerivation Γ b B} (termRead : a = b) (typeRead : A = B)
    (same : TermStructuralEq (first.relabel termRead typeRead) next) :
    TermStructuralEq first (next.relabel termRead.symm typeRead.symm) := by
  cases termRead
  cases typeRead
  exact same

private def reindexPushedCodeBody {n m : Nat} {Γ : Context n} {Δ : Context m}
    {a : HoTTRaw.Term n} {b : HoTTRaw.Term (n+1)} {f : Sub n m}
    (domain : HasTerm Γ a HoTTRaw.universeType)
    (body : TermDerivation (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType)
    (target : WellFormed Δ) (tuple : TermTuple Γ Δ f)
    (pushed : PushedSubstitution body (tuple.lift target (.decode domain))) :
    { result : TermDerivation (Δ.snoc (HoTTRaw.decode (a.substitute f))) (b.substitute f.lift) HoTTRaw.universeType //
      TermStructuralEq (body.substituteCodeBody domain target tuple) result } := by
  let typeRead := DependentIdentity.substitute_universe f.lift
  let contextRead := congrArg (Context.snoc Δ) (DependentIdentity.substitute_decode a f)
  let result := (pushed.term.relabel rfl typeRead).relabelContext contextRead
  let same := pushed.structural.relabel rfl typeRead
  exact ⟨result, shift same contextRead⟩
where
  shift {n : Nat} {Γ Δ : Context n} {a : HoTTRaw.Term n} {A : HoTTRaw.Ty n}
      {left right : TermDerivation Γ a A} (same : TermStructuralEq left right) (move : Γ = Δ) :
      TermStructuralEq (left.relabelContext move) (right.relabelContext move) := by
    cases move
    exact same

/-- Push substitutions recursively through the term constructors and
    fuse nested substitutions. Variable leaves evaluate their actual
    tuple coordinates, including the substitutions of composed tuples. -/
def TermDerivation.pushIntroducerSubstitution : ∀ {n m : Nat} {Γ : Context n} {Δ : Context m}
    {a : HoTTRaw.Term n} {A : HoTTRaw.Ty n} {f : Sub n m} (source : TermDerivation Γ a A)
    (tuple : TermTuple Γ Δ f), WellFormed Δ → PushedSubstitution source tuple
  | _, _, _, _, _, _, _, .var i base, tuple, _ =>
    ⟨tuple.coordinate i, tuple.variable_substitute base i⟩
  | _, _, _, _, _, _, f, @TermDerivation.lambda _ _ A B body domain codomain method, tuple, target =>
    let lifted := tuple.lift target domain
    let nextDomain := domain.substitute tuple.typed
    let nextCodomain := codomain.substitute lifted.typed
    let after := pushIntroducerSubstitution method lifted (.snoc target nextDomain)
    let termRead := DependentIdentity.substitute_lambda A B body f
    let typeRead := piPrincipal_substitute f A B
    let step := (TermStructuralEq.lambda_substitute domain codomain method target tuple).trans
      (.lambda nextDomain nextCodomain after.structural)
    ⟨(TermDerivation.lambda nextDomain nextCodomain after.term).relabel termRead.symm typeRead.symm,
      undo_relabel termRead typeRead step⟩
  | _, _, _, _, _, _, f, @TermDerivation.apply _ _ A B fn arg domain codomain function argument, tuple, target =>
    let nextDomain := domain.substitute tuple.typed
    let nextCodomain := codomain.substitute (tuple.lift target domain).typed
    let nextFunction := pushIntroducerSubstitution function tuple target
    let nextArgument := pushIntroducerSubstitution argument tuple target
    let fnRead := piPrincipal_substitute f A B
    let termRead := productApplication_substitute A B fn arg f
    let typeRead := productResult_substitute B arg f
    let step := (TermStructuralEq.apply_substitute domain codomain function argument target tuple).trans
      (.apply nextDomain nextCodomain (nextFunction.structural.relabel rfl fnRead) nextArgument.structural)
    ⟨(TermDerivation.apply nextDomain nextCodomain (nextFunction.term.relabel rfl fnRead) nextArgument.term).relabel termRead.symm typeRead.symm, undo_relabel termRead typeRead step⟩
  | _, _, _, _, _, _, f, @TermDerivation.pair _ _ A B a b domain codomain first next, tuple, target =>
    let nextDomain := domain.substitute tuple.typed
    let nextCodomain := codomain.substitute (tuple.lift target domain).typed
    let nextFirst := pushIntroducerSubstitution first tuple target
    let nextSecond := pushIntroducerSubstitution next tuple target
    let componentRead := productResult_substitute B a f
    let termRead := pairTerm_substitute A B a b f
    let typeRead := sigmaPrincipal_substitute f A B
    let step := (TermStructuralEq.pair_substitute domain codomain first next target tuple).trans
      (.pair nextDomain nextCodomain nextFirst.structural (nextSecond.structural.relabel rfl componentRead))
    ⟨(TermDerivation.pair nextDomain nextCodomain nextFirst.term (nextSecond.term.relabel rfl componentRead)).relabel termRead.symm typeRead.symm, undo_relabel termRead typeRead step⟩
  | _, _, _, _, _, _, f, @TermDerivation.refl _ _ A a type value, tuple, target =>
    let nextType := type.substitute tuple.typed
    let nextValue := pushIntroducerSubstitution value tuple target
    let termRead := HoTTRaw.substitute_refl f A a
    let typeRead := substitute_identityType A a a f
    let step := (TermStructuralEq.refl_substitute type value tuple).trans
      (.reflTerm nextType nextValue.structural)
    ⟨(TermDerivation.refl nextType nextValue.term).relabel termRead.symm typeRead.symm,
      undo_relabel termRead typeRead step⟩
  | _, _, _, _, _, _, f, @TermDerivation.sigmaElim _ _ A B C branch p domain codomain motive method principal, tuple, target => by
    let domainLift := tuple.lift target domain
    let nextDomain := domain.substitute tuple.typed
    let nextCodomain := codomain.substitute domainLift.typed
    let nextBase := WellFormed.snoc target nextDomain
    let branchTuple := domainLift.lift nextBase codomain
    let nextMethod := pushIntroducerSubstitution method branchTuple (.snoc nextBase nextCodomain)
    let nextPrincipal := pushIntroducerSubstitution principal tuple target
    have nextMotive := motive.substitute (tuple.lift target (.sigma domain codomain)).typed
    rw [sigmaPrincipal_substitute] at nextMotive
    have branchRead : (C.substitute (sumBranchMap A B)).substitute (f.under 2) =
        (C.substitute f.lift).substitute (sumBranchMap (A.substitute f) (B.substitute f.lift)) := by
      rw [Expr.substitute_comp, Expr.substitute_comp, sumBranchMap_exchange]
    let principalRead := sigmaPrincipal_substitute f A B
    let termRead := HoTTRaw.substitute_sigmaElim f A B C branch p
    let typeRead := productResult_substitute C p f
    let result := TermDerivation.sigmaElim nextDomain nextCodomain nextMotive
      (nextMethod.term.relabel rfl branchRead) (nextPrincipal.term.relabel rfl principalRead)
    have comparison : TermStructuralEq
        (TermDerivation.sigmaElimReindexed domain codomain motive method principal target tuple) result :=
      .sigmaElim nextDomain nextCodomain nextMotive (nextMethod.structural.relabel rfl branchRead)
        (nextPrincipal.structural.relabel rfl principalRead)
    exact ⟨result.relabel termRead.symm typeRead.symm,
      undo_relabel termRead typeRead ((TermStructuralEq.sigmaElim_substitute domain codomain motive method principal target tuple).trans
        comparison)⟩
  | _, _, _, _, _, _, f, @TermDerivation.j _ _ A C branch a b p type motive method left right path, tuple, target => by
    let nextType := type.substitute tuple.typed
    let nextMotive := motive.substitute (identityContext_lift (formed_context type) target type tuple.typed)
    let nextMethod := pushIntroducerSubstitution method (tuple.lift target type) (.snoc target nextType)
    let nextLeft := pushIntroducerSubstitution left tuple target
    let nextRight := pushIntroducerSubstitution right tuple target
    let nextPath := pushIntroducerSubstitution path tuple target
    have branchRead : (C.substitute (HoTTRaw.identityDiagonal A)).substitute f.lift =
        (C.substitute (f.under 3)).substitute (HoTTRaw.identityDiagonal (A.substitute f)) := by
      rw [Expr.substitute_comp, Expr.substitute_comp, HoTTRaw.identityDiagonal_exchange]
    let pathRead := substitute_identityType A a b f
    let termRead := HoTTRaw.substitute_j f A C branch a b p
    let typeRead := identityResult_substitute C a b p f
    let result := TermDerivation.j nextType nextMotive (nextMethod.term.relabel rfl branchRead)
      nextLeft.term nextRight.term (nextPath.term.relabel rfl pathRead)
    have comparison : TermStructuralEq (TermDerivation.jReindexed type motive method left right path target tuple) result :=
      .j nextType nextMotive (nextMethod.structural.relabel rfl branchRead) nextLeft.structural nextRight.structural
        (nextPath.structural.relabel rfl pathRead)
    exact ⟨result.relabel termRead.symm typeRead.symm,
      undo_relabel termRead typeRead ((TermStructuralEq.j_substitute type motive method left right path target tuple).trans comparison)⟩
  | _, _, _, _, _, _, f, .ua source declaration, tuple, target =>
    let termRead := HoTTRaw.substitute_ua f
    let typeRead := HoTTUnivalence.uaTypeAt_substitute f
    ⟨(TermDerivation.ua target declaration).relabel termRead.symm typeRead.symm,
      undo_relabel termRead typeRead (.ua_substitute source target declaration tuple)⟩
  | _, _, _, _, _, _, f, @TermDerivation.piCode _ _ a b domain body, tuple, target =>
    let nextDomain := pushIntroducerSubstitution domain tuple target
    let decodedDomain := Formed.decode domain.typed
    let lifted := tuple.lift target decodedDomain
    let nextBody := pushIntroducerSubstitution body lifted (.snoc target (decodedDomain.substitute tuple.typed))
    let reindexedBody := reindexPushedCodeBody domain.typed body target tuple nextBody
    let typeRead := DependentIdentity.substitute_universe f
    let termRead := HoTTRaw.substitute_piCode f a b
    let result := TermDerivation.piCode (nextDomain.term.relabel rfl typeRead) reindexedBody.val
    let step := (TermStructuralEq.piCode_substitute domain body target tuple).trans
      (.piCode (nextDomain.structural.relabel rfl typeRead) reindexedBody.property)
    ⟨result.relabel termRead.symm typeRead.symm, undo_relabel termRead typeRead step⟩
  | _, _, _, _, _, _, f, @TermDerivation.sigmaCode _ _ a b domain body, tuple, target =>
    let nextDomain := pushIntroducerSubstitution domain tuple target
    let decodedDomain := Formed.decode domain.typed
    let lifted := tuple.lift target decodedDomain
    let nextBody := pushIntroducerSubstitution body lifted (.snoc target (decodedDomain.substitute tuple.typed))
    let reindexedBody := reindexPushedCodeBody domain.typed body target tuple nextBody
    let typeRead := DependentIdentity.substitute_universe f
    let termRead := HoTTRaw.substitute_sigmaCode f a b
    let result := TermDerivation.sigmaCode (nextDomain.term.relabel rfl typeRead) reindexedBody.val
    let step := (TermStructuralEq.sigmaCode_substitute domain body target tuple).trans
      (.sigmaCode (nextDomain.structural.relabel rfl typeRead) reindexedBody.property)
    ⟨result.relabel termRead.symm typeRead.symm, undo_relabel termRead typeRead step⟩
  | _, _, _, _, _, _, f, @TermDerivation.identityCode _ _ a b c code first next, tuple, target =>
    let nextCode := pushIntroducerSubstitution code tuple target
    let nextFirst := pushIntroducerSubstitution first tuple target
    let nextSecond := pushIntroducerSubstitution next tuple target
    let typeRead := DependentIdentity.substitute_universe f
    let termRead := identityCodeTerm_substitute a b c f
    let memberRead := DependentIdentity.substitute_decode a f
    let result := TermDerivation.identityCode (nextCode.term.relabel rfl typeRead)
      (nextFirst.term.relabel rfl memberRead) (nextSecond.term.relabel rfl memberRead)
    let step := (TermStructuralEq.identityCode_substitute code first next tuple).trans
      (.identityCode (nextCode.structural.relabel rfl typeRead) (nextFirst.structural.relabel rfl memberRead)
        (nextSecond.structural.relabel rfl memberRead))
    ⟨result.relabel termRead.symm typeRead.symm, undo_relabel termRead typeRead step⟩
  | _, _, _, _, _, _, _, .convert value equation, tuple, target =>
    let nextValue := pushIntroducerSubstitution value tuple target
    let nextEquation := equation.substitute tuple.typed
    ⟨.convert nextValue.term nextEquation,
      (TermStructuralEq.convert_substitute value equation tuple).trans (.convert nextEquation nextValue.structural)⟩
  | _, _, _, _, _, _, f, @TermDerivation.substitute _ _ _ _ A a earlier source first, tuple, target =>
    let after := pushIntroducerSubstitution source (.compose first tuple) target
    let termRead := Expr.substitute_comp earlier f a
    let typeRead := Expr.substitute_comp earlier f A
    let step := (TermStructuralEq.fusion source first tuple).trans after.structural
    ⟨after.term.relabel termRead.symm typeRead.symm, undo_relabel termRead typeRead step⟩
termination_by structural _ _ _ _ _ _ _ source _ _ => source

/-- Compiling the pushed result compares with substitution of the same
    term and tuple in the sequent presentation. -/
theorem PushedSubstitution.compile {n m : Nat} {Γ : Context n} {Δ : Context m} {a : HoTTRaw.Term n} {A : HoTTRaw.Ty n}
    {f : Sub n m} {source : TermDerivation Γ a A} {tuple : TermTuple Γ Δ f} (normal : PushedSubstitution source tuple) :
    StructuralProofEq (source.compile.substitute tuple.compile) normal.term.compile :=
  normal.structural.compile_congruence

end SyntacticCwF.HoTTSequent
