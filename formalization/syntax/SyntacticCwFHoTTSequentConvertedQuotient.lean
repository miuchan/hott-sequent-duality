import SyntacticCwFHoTTSequentComputationalQuotient
import SyntacticCwFHoTTJudgmentalFamilies
import SyntacticCwFHoTTRegularity

namespace SyntacticCwF.HoTTSequent.ConvertedQuotient

open HoTTJudgments (Context TypeEquality)
open HoTTRaw (Sub Term Ty)

abbrev TermJudgment (Γ : Context n) := Σ A : Ty n, ComputationalQuotient.TermEntry Γ A
abbrev ProofJudgment (Γ : Context n) := Σ A : Ty n, ComputationalQuotient.ProofEntry Γ A

abbrev writtenTerm {Γ : Context n} {a : Term n} {A : Ty n} (tree : TermDerivation Γ a A) : TermJudgment Γ :=
  ⟨A, a, tree⟩

abbrev writtenProof {Γ : Context n} {a : Term n} {A : Ty n} (tree : Proof Γ a A) : ProofJudgment Γ :=
  ⟨A, a, tree⟩

def TermJudgment.substitute {Γ : Context n} {Δ : Context m} {map : Sub n m}
    (term : TermJudgment Γ) (tuple : TermTuple Γ Δ map) : TermJudgment Δ :=
  writtenTerm (term.2.2.substitute tuple)

def ProofJudgment.substitute {Γ : Context n} {Δ : Context m} {map : Sub n m}
    (proof : ProofJudgment Γ) (tuple : SubstitutionProof Γ Δ map) : ProofJudgment Δ :=
  writtenProof (proof.2.2.substitute tuple)

/-- The type of a lexical judgment can change by checked conversion. This
    relation closes the independent term computations and typing conversions
    under the actual written substitutions. -/
inductive TermEquation : {n : Nat} → {Γ : Context n} → TermJudgment Γ → TermJudgment Γ → Prop where
  | compute {Γ : Context n} {A : Ty n} {a b : Term n} {first : TermDerivation Γ a A} {next : TermDerivation Γ b A} :
      TermComputation first next → TermEquation (writtenTerm first) (writtenTerm next)
  | convert {Γ : Context n} {A B : Ty n} {a : Term n} (tree : TermDerivation Γ a A) (conversion : TypeEquality Γ A B) :
      TermEquation (writtenTerm tree) (writtenTerm (.convert tree conversion))
  | symm {Γ : Context n} {first next : TermJudgment Γ} : TermEquation first next → TermEquation next first
  | trans {Γ : Context n} {first middle next : TermJudgment Γ} :
      TermEquation first middle → TermEquation middle next → TermEquation first next
  | substitute {Γ : Context n} {Δ : Context m} {map : Sub n m} {first next : TermJudgment Γ}
      (tuple : TermTuple Γ Δ map) : TermEquation first next → TermEquation (first.substitute tuple) (next.substitute tuple)

/-- The sequent relation has its own computation rules and the actual
    conversion and substitution constructors of proof trees. -/
inductive ProofEquation : {n : Nat} → {Γ : Context n} → ProofJudgment Γ → ProofJudgment Γ → Prop where
  | compute {Γ : Context n} {A : Ty n} {a b : Term n} {first : Proof Γ a A} {next : Proof Γ b A} :
      ProofComputation first next → ProofEquation (writtenProof first) (writtenProof next)
  | convert {Γ : Context n} {A B : Ty n} {a : Term n} (tree : Proof Γ a A) (conversion : TypeEquality Γ A B) :
      ProofEquation (writtenProof tree) (writtenProof (.convert tree conversion))
  | symm {Γ : Context n} {first next : ProofJudgment Γ} : ProofEquation first next → ProofEquation next first
  | trans {Γ : Context n} {first middle next : ProofJudgment Γ} :
      ProofEquation first middle → ProofEquation middle next → ProofEquation first next
  | substitute {Γ : Context n} {Δ : Context m} {map : Sub n m} {first next : ProofJudgment Γ}
      (tuple : SubstitutionProof Γ Δ map) : ProofEquation first next → ProofEquation (first.substitute tuple) (next.substitute tuple)

variable {n m : Nat} {Γ : Context n} {Δ : Context m}

def TermJudgment.compile (tree : TermJudgment Γ) : ProofJudgment Γ := writtenProof tree.2.2.compile

def ProofJudgment.reverse (tree : ProofJudgment Γ) : TermJudgment Γ := writtenTerm tree.2.2.toTermDerivation

theorem TermEquation.compile {first next : TermJudgment Γ} (step : TermEquation first next) :
    ProofEquation first.compile next.compile := by
  induction step with
  | compute step => exact .compute step.compile
  | convert tree conversion => exact .convert tree.compile conversion
  | symm _ ih => exact .symm ih
  | trans _ _ first next => exact .trans first next
  | substitute tuple _ ih => exact .substitute tuple.compile ih

theorem ProofEquation.reverse {first next : ProofJudgment Γ} (step : ProofEquation first next) :
    TermEquation first.reverse next.reverse := by
  induction step with
  | compute step => exact .compute step.reverse
  | convert tree conversion => exact .convert tree.toTermDerivation conversion
  | symm _ ih => exact .symm ih
  | trans _ _ first next => exact .trans first next
  | substitute tuple _ ih => exact .substitute tuple.toTermTuple ih

def termSetoid (Γ : Context n) : Setoid (TermJudgment Γ) where
  r := TermEquation
  iseqv := ⟨fun tree => .compute (.structural (.refl tree.2.2)), TermEquation.symm, TermEquation.trans⟩

def proofSetoid (Γ : Context n) : Setoid (ProofJudgment Γ) where
  r := ProofEquation
  iseqv := ⟨fun tree => .compute (.structural (.refl tree.2.2)), ProofEquation.symm, ProofEquation.trans⟩

abbrev TermClass (Γ : Context n) := Quotient (termSetoid Γ)
abbrev ProofClass (Γ : Context n) := Quotient (proofSetoid Γ)

def compile : TermClass Γ → ProofClass Γ :=
  Quotient.lift (fun tree => Quotient.mk _ tree.compile) (fun _ _ same => Quotient.sound (TermEquation.compile same))

def reverse : ProofClass Γ → TermClass Γ :=
  Quotient.lift (fun tree => Quotient.mk _ tree.reverse) (fun _ _ same => Quotient.sound (ProofEquation.reverse same))

@[simp] theorem reverse_compile (entry : TermClass Γ) : reverse (compile entry) = entry :=
  Quotient.inductionOn entry fun tree => Quotient.sound (TermEquation.compute (.structural tree.2.2.roundtrip))

@[simp] theorem compile_reverse (entry : ProofClass Γ) : compile (reverse entry) = entry :=
  Quotient.inductionOn entry fun tree => Quotient.sound (ProofEquation.compute (.structural tree.2.2.roundtrip))

theorem compile_bijective : Function.Injective (@compile n Γ) ∧ Function.Surjective (@compile n Γ) := by
  constructor
  · intro first next same
    exact (reverse_compile first).symm.trans ((congrArg reverse same).trans (reverse_compile next))
  · intro entry
    exact ⟨reverse entry, compile_reverse entry⟩

variable {map : Sub n m}

def substituteTerm (entry : TermClass Γ) (tuple : Quotient (StructuralQuotient.termTupleSetoid Γ Δ map)) : TermClass Δ :=
  Quotient.liftOn₂ entry tuple (fun tree arrows => Quotient.mk _ (tree.substitute arrows)) (fun _ next first _ terms arrows =>
    Quotient.sound ((TermEquation.substitute next terms).trans
      (.compute (.structural (.substitute (.refl first.2.2) arrows)))))

def substituteProof (entry : ProofClass Γ) (tuple : Quotient (StructuralQuotient.proofTupleSetoid Γ Δ map)) : ProofClass Δ :=
  Quotient.liftOn₂ entry tuple (fun tree arrows => Quotient.mk _ (tree.substitute arrows)) (fun _ next first _ terms arrows =>
    Quotient.sound ((ProofEquation.substitute next terms).trans
      (.compute (.structural (.substitute (.refl first.2.2) arrows)))))

theorem compile_substitute (entry : TermClass Γ) (tuple : Quotient (StructuralQuotient.termTupleSetoid Γ Δ map)) :
    compile (substituteTerm entry tuple) = substituteProof (compile entry) (StructuralQuotient.compileTuple tuple) :=
  Quotient.inductionOn₂ entry tuple (fun _ _ => rfl)

theorem reverse_substitute (entry : ProofClass Γ) (tuple : Quotient (StructuralQuotient.proofTupleSetoid Γ Δ map)) :
    reverse (substituteProof entry tuple) = substituteTerm (reverse entry) (StructuralQuotient.reverseTuple actualHeadExchangeReads tuple) :=
  Quotient.inductionOn₂ entry tuple (fun _ _ => rfl)

/-- The independently generated converted computation still records a
    well-defined family in the typed judgmental quotient. -/
theorem TermEquation.types : ∀ {n} {Γ : Context n} {first next : TermJudgment Γ},
    TermEquation first next → TypeEquality Γ first.1 next.1
  | _, _, _, _, .compute (first := tree) _ => .refl tree.typed.type_formed
  | _, _, _, _, .convert _ conversion => conversion
  | _, _, _, _, .symm same => (TermEquation.types same).symm
  | _, _, _, _, .trans old next => (TermEquation.types old).trans (TermEquation.types next)
  | _, _, _, _, .substitute tuple same => (TermEquation.types same).substitute tuple.typed
termination_by structural _ _ _ _ step => step

theorem ProofEquation.types : ∀ {n} {Γ : Context n} {first next : ProofJudgment Γ},
    ProofEquation first next → TypeEquality Γ first.1 next.1
  | _, _, _, _, .compute (first := tree) _ => .refl tree.read.type_formed
  | _, _, _, _, .convert _ conversion => conversion
  | _, _, _, _, .symm same => (ProofEquation.types same).symm
  | _, _, _, _, .trans old next => (ProofEquation.types old).trans (ProofEquation.types next)
  | _, _, _, _, .substitute tuple same => (ProofEquation.types same).substitute tuple.read
termination_by structural _ _ _ _ step => step

open HoTTComprehension (TelescopeContext)
open HoTTComprehension.Judgmental (Family familyClass familyClass_eq_iff)

def termFamily {Γ : TelescopeContext} : TermClass Γ.written → Family Γ :=
  Quotient.lift (fun tree => familyClass ⟨tree.1, tree.2.2.typed.type_formed⟩) (fun _ _ eq => familyClass_eq_iff.mpr (TermEquation.types eq))

def proofFamily {Γ : TelescopeContext} : ProofClass Γ.written → Family Γ :=
  Quotient.lift (fun tree => familyClass ⟨tree.1, tree.2.2.read.type_formed⟩) (fun _ _ eq => familyClass_eq_iff.mpr (ProofEquation.types eq))

theorem compile_family {Γ : TelescopeContext} (entry : TermClass Γ.written) :
    proofFamily (Γ := Γ) (compile entry) = termFamily (Γ := Γ) entry :=
  Quotient.inductionOn entry (fun _ => rfl)

end SyntacticCwF.HoTTSequent.ConvertedQuotient
