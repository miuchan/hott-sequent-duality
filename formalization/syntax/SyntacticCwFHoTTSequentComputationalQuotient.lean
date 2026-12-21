import SyntacticCwFHoTTSequentContextualComputation

namespace SyntacticCwF.HoTTSequent.ComputationalQuotient

open HoTTJudgments (Context Formed TermEquality TypeEquality identityContext sumBranchMap)
open HoTTRaw (Sub Term Ty)
open RawBinders (Substitution)

variable {n m : Nat} {Γ : Context n} {Δ : Context m} {A : Ty n} {a b : Term n}

/-- Representatives have a fixed written context and type and may
    contain different written terms. -/
abbrev TermEntry (Γ : Context n) (A : Ty n) := Σ a : Term n, TermDerivation Γ a A

abbrev ProofEntry (Γ : Context n) (A : Ty n) := Σ a : Term n, Proof Γ a A

def termSetoid (Γ : Context n) (A : Ty n) : Setoid (TermEntry Γ A) where
  r first next := TermComputation first.2 next.2
  iseqv :=
    ⟨fun tree => .structural (.refl tree.2), fun same => same.symm, fun first next => first.trans next⟩

def proofSetoid (Γ : Context n) (A : Ty n) : Setoid (ProofEntry Γ A) where
  r first next := ProofComputation first.2 next.2
  iseqv :=
    ⟨fun tree => .structural (.refl tree.2), fun same => same.symm, fun first next => first.trans next⟩

abbrev TermClass (Γ : Context n) (A : Ty n) := Quotient (termSetoid Γ A)

abbrev ProofClass (Γ : Context n) (A : Ty n) := Quotient (proofSetoid Γ A)

abbrev termClass (tree : TermDerivation Γ a A) : TermClass Γ A := Quotient.mk _ ⟨a, tree⟩

abbrev proofClass (tree : Proof Γ a A) : ProofClass Γ A := Quotient.mk _ ⟨a, tree⟩

/-- Computational equality is the independently generated relation on
    representatives, even when their written terms differ. -/
theorem termClass_eq_iff (first : TermDerivation Γ a A) (next : TermDerivation Γ b A) :
    termClass first = termClass next ↔ TermComputation first next :=
  ⟨Quotient.exact, fun same => Quotient.sound (s := termSetoid Γ A) same⟩

theorem proofClass_eq_iff (first : Proof Γ a A) (next : Proof Γ b A) :
    proofClass first = proofClass next ↔ ProofComputation first next :=
  ⟨Quotient.exact, fun same => Quotient.sound (s := proofSetoid Γ A) same⟩

/-- Computing an application argument changes the written result type.
    The checked argument equation supplies the dependent conversion. -/
theorem applyArgument_congruent {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : TermDerivation Γ f (HoTTRaw.pi A B))
    {first : TermDerivation Γ a A} {next : TermDerivation Γ b A}
    (equation : TermEquality Γ a b A) (same : termClass first = termClass next) :
    termClass (.apply domain codomain function first) =
      termClass (.convert (.apply domain codomain function next)
        (equation.sectionResult (formed_context domain) domain codomain).symm) :=
  (termClass_eq_iff _ _).mpr (.applyArgument domain codomain function
    (equation.sectionResult (formed_context domain) domain codomain) ((termClass_eq_iff _ _).mp same))

/-- Computing the first component of a dependent pair converts its
    second component to the new fibre. -/
theorem pairFirst_congruent {B : Ty (n+1)} {c : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (second : TermDerivation Γ c (B.substitute (Substitution.termSection a)))
    {first : TermDerivation Γ a A} {next : TermDerivation Γ b A}
    (equation : TermEquality Γ a b A) (same : termClass first = termClass next) :
    termClass (.pair domain codomain first second) =
      termClass (.pair domain codomain next (.convert second (equation.sectionResult (formed_context domain) domain codomain))) :=
  (termClass_eq_iff _ _).mpr (.pairFirst domain codomain second
    (equation.sectionResult (formed_context domain) domain codomain) ((termClass_eq_iff _ _).mp same))

/-- A change of the principal pair in sum elimination converts the
    new elimination result back to the original motive instance. -/
theorem sigmaPrincipal_congruent {B C : Ty (n+1)} {branch : Term (n+2)}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    {first : TermDerivation Γ a (HoTTRaw.sigma A B)} {next : TermDerivation Γ b (HoTTRaw.sigma A B)}
    (equation : TermEquality Γ a b (HoTTRaw.sigma A B)) (same : termClass first = termClass next) :
    termClass (.sigmaElim domain codomain motive method first) =
      termClass (.convert (.sigmaElim domain codomain motive method next)
        (equation.sectionResult (formed_context domain) (.sigma domain codomain) motive).symm) :=
  (termClass_eq_iff _ _).mpr (.sigmaPrincipal domain codomain motive method
    (equation.sectionResult (formed_context domain) (.sigma domain codomain) motive) ((termClass_eq_iff _ _).mp same))

/-- The two endpoint computations and the path computation in J
    identify the eliminations after the actual motive conversion. -/
theorem identityArguments_congruent {C : Ty (n+3)} {branch : Term (n+1)} {a' b' p p' : Term n}
    (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    {left : TermDerivation Γ a A} {left' : TermDerivation Γ a' A}
    {right : TermDerivation Γ b A} {right' : TermDerivation Γ b' A}
    {path : TermDerivation Γ p (HoTTRaw.identity A a b)} {path' : TermDerivation Γ p' (HoTTRaw.identity A a b)}
    (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A)
    (proof : TermEquality Γ p p' (HoTTRaw.identity A a b))
    (sameLeft : termClass left = termClass left') (sameRight : termClass right = termClass right')
    (samePath : termClass path = termClass path') :
    termClass (.j domain motive method left right path) =
      termClass (TermDerivation.jChangedArguments domain motive method left' right' path' first second proof) :=
  (termClass_eq_iff _ _).mpr (.identityArguments domain motive method first second proof
    ((termClass_eq_iff _ _).mp sameLeft) ((termClass_eq_iff _ _).mp sameRight) ((termClass_eq_iff _ _).mp samePath))

/-- Independently generated source and target computations descend under
    the actual constructive translations. -/
def compile : TermClass Γ A → ProofClass Γ A :=
  Quotient.lift (fun tree => proofClass tree.2.compile) (fun _ _ same => Quotient.sound (TermComputation.compile same))

def reverse : ProofClass Γ A → TermClass Γ A :=
  Quotient.lift (fun tree => termClass tree.2.toTermDerivation) (fun _ _ same => Quotient.sound (ProofComputation.reverse same))

@[simp] theorem compile_class (tree : TermDerivation Γ a A) :
    compile (termClass tree) = proofClass tree.compile := rfl

@[simp] theorem reverse_class (tree : Proof Γ a A) :
    reverse (proofClass tree) = termClass tree.toTermDerivation := rfl

@[simp] theorem reverse_compile (entry : TermClass Γ A) : reverse (compile entry) = entry :=
  Quotient.inductionOn entry fun tree => Quotient.sound (TermComputation.structural tree.2.roundtrip)

@[simp] theorem compile_reverse (entry : ProofClass Γ A) : compile (reverse entry) = entry :=
  Quotient.inductionOn entry fun tree => Quotient.sound (ProofComputation.structural tree.2.roundtrip)

/-- The exact quotient inverse gives a bijection at each fixed context
    and written type. -/
theorem compile_bijective : Function.Injective (@compile n Γ A) ∧ Function.Surjective (@compile n Γ A) := by
  constructor
  · intro first next same
    exact (reverse_compile first).symm.trans ((congrArg reverse same).trans (reverse_compile next))
  · intro tree
    exact ⟨reverse tree, compile_reverse tree⟩

/-- Conversion along a checked type equation descends to each
    computational quotient by its own conversion rule. -/
def convertTerm {B : Ty n} (equation : TypeEquality Γ A B) : TermClass Γ A → TermClass Γ B :=
  Quotient.lift (fun tree => termClass (tree.2.convert equation)) (fun _ _ same =>
    Quotient.sound (TermComputation.convert equation same))

def convertProof {B : Ty n} (equation : TypeEquality Γ A B) : ProofClass Γ A → ProofClass Γ B :=
  Quotient.lift (fun tree => proofClass (tree.2.convert equation)) (fun _ _ same =>
    Quotient.sound (ProofComputation.convert equation same))

theorem compile_convert {B : Ty n} (equation : TypeEquality Γ A B) (term : TermClass Γ A) :
    compile (convertTerm equation term) = convertProof equation (compile term) :=
  Quotient.inductionOn term (fun _ => rfl)

theorem reverse_convert {B : Ty n} (equation : TypeEquality Γ A B) (proof : ProofClass Γ A) :
    reverse (convertProof equation proof) = convertTerm equation (reverse proof) :=
  Quotient.inductionOn proof (fun _ => rfl)

/-- The transition from a fixed written term's structural quotient to
    computational classes is the canonical quotient projection. -/
def ofStructuralTerm : Quotient (StructuralQuotient.termSetoid Γ a A) → TermClass Γ A :=
  Quotient.lift termClass (fun _ _ same => Quotient.sound (TermComputation.structural same))

def ofStructuralProof : Quotient (StructuralQuotient.proofSetoid Γ a A) → ProofClass Γ A :=
  Quotient.lift proofClass (fun _ _ same => Quotient.sound (ProofComputation.structural same))

theorem compile_ofStructuralTerm (term : Quotient (StructuralQuotient.termSetoid Γ a A)) :
    compile (ofStructuralTerm term) = ofStructuralProof (StructuralQuotient.compileTerm term) :=
  Quotient.inductionOn term (fun _ => rfl)

theorem reverse_ofStructuralProof (proof : Quotient (StructuralQuotient.proofSetoid Γ a A)) :
    reverse (ofStructuralProof proof) = ofStructuralTerm (StructuralQuotient.reverseTerm actualHeadExchangeReads proof) :=
  Quotient.inductionOn proof (fun _ => rfl)

/-- Two fixed-reading term classes acquire the same class precisely when
    their representatives are connected by the checked contextual rules. -/
theorem ofStructuralTerm_eq_iff (first : Quotient (StructuralQuotient.termSetoid Γ a A))
    (next : Quotient (StructuralQuotient.termSetoid Γ b A)) :
    ofStructuralTerm first = ofStructuralTerm next ↔ StructuralQuotient.TermComputes first next := by
  refine Quotient.inductionOn₂ first next ?_
  intro first next
  constructor
  · intro same
    exact ⟨first, next, (termClass_eq_iff first next).mp same, rfl, rfl⟩
  · rintro ⟨source, target, step, start, stop⟩
    exact (congrArg ofStructuralTerm start).symm.trans
      (((termClass_eq_iff source target).mpr step).trans (congrArg ofStructuralTerm stop))

theorem ofStructuralProof_eq_iff (first : Quotient (StructuralQuotient.proofSetoid Γ a A))
    (next : Quotient (StructuralQuotient.proofSetoid Γ b A)) :
    ofStructuralProof first = ofStructuralProof next ↔ StructuralQuotient.ProofComputes first next := by
  refine Quotient.inductionOn₂ first next ?_
  intro first next
  constructor
  · intro same
    exact ⟨first, next, (proofClass_eq_iff first next).mp same, rfl, rfl⟩
  · rintro ⟨source, target, step, start, stop⟩
    exact (congrArg ofStructuralProof start).symm.trans
      (((proofClass_eq_iff source target).mpr step).trans (congrArg ofStructuralProof stop))

variable {map : Sub n m}

/-- Reindex computational classes by a checked tuple class with the
    indicated written substitution. -/
def substituteTerm (entry : TermClass Γ A) (tuple : Quotient (StructuralQuotient.termTupleSetoid Γ Δ map)) :
    TermClass Δ (A.substitute map) :=
  Quotient.liftOn₂ entry tuple (fun tree arrows => termClass (tree.2.substitute arrows)) (fun _ _ _ _ terms arrows =>
    Quotient.sound ((TermComputation.substitute _ terms).trans
      (.structural (.substitute (.refl _) arrows))))

def substituteProof (entry : ProofClass Γ A) (tuple : Quotient (StructuralQuotient.proofTupleSetoid Γ Δ map)) :
    ProofClass Δ (A.substitute map) :=
  Quotient.liftOn₂ entry tuple (fun tree arrows => proofClass (tree.2.substitute arrows)) (fun _ _ _ _ terms arrows =>
    Quotient.sound ((ProofComputation.substitute _ terms).trans
      (.structural (.substitute (.refl _) arrows))))

theorem compile_substitute (term : TermClass Γ A) (tuple : Quotient (StructuralQuotient.termTupleSetoid Γ Δ map)) :
    compile (substituteTerm term tuple) = substituteProof (compile term) (StructuralQuotient.compileTuple tuple) :=
  Quotient.inductionOn₂ term tuple (fun _ _ => rfl)

theorem reverse_substitute (proof : ProofClass Γ A) (tuple : Quotient (StructuralQuotient.proofTupleSetoid Γ Δ map)) :
    reverse (substituteProof proof tuple) =
      substituteTerm (reverse proof) (StructuralQuotient.reverseTuple actualHeadExchangeReads tuple) :=
  Quotient.inductionOn₂ proof tuple (fun _ _ => rfl)

end SyntacticCwF.HoTTSequent.ComputationalQuotient
