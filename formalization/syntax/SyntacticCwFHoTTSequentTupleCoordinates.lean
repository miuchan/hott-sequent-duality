import SyntacticCwFHoTTSequentTermNormalization
import SyntacticCwFHoTTSequentStructuralReverseCongruence

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Sub)
open RawBinders (Expr Substitution)

/-- Extract a coordinate directly from the written sequent tuple. The
    result has the original lookup type pulled along that entire tuple. -/
def SubstitutionProof.coordinate : ∀ {n m : Nat} {Γ : Context n} {Δ : Context m} {f : Sub n m},
    SubstitutionProof Γ Δ f → (i : Fin n) → Proof Δ (f i) ((Γ.lookup i).substitute f)
  | _, _, Γ, _, _, .identity base, i => (Proof.var i base).relabel rfl (Expr.substitute_identity (Γ.lookup i)).symm
  | _, _, Γ, _, _, .project type, i =>
    (Proof.var i.succ (.snoc (formed_context type) type)).relabel rfl (substitute_projection (Γ.lookup i)).symm
  | _, _, _, _, _, .empty _, i => Fin.elim0 i
  | _, _, Γ, _, _, @SubstitutionProof.compose _ _ _ _ _ _ f g first next, i =>
    ((coordinate first i).substitute next).relabel rfl (Expr.substitute_comp f g (Γ.lookup i))
  | _, _, _, _, _, @SubstitutionProof.pair n _ Γ _ A a f _ prior value, i =>
    Fin.cases (value.relabel rfl (weaken_snoc A f a).symm)
      (fun address : Fin n => (coordinate prior address).relabel rfl (weaken_snoc (Γ.lookup address) f a).symm) i
termination_by structural _ _ _ _ _ tuple _ => tuple

/-- Reverse reading commutes literally with sequent coordinate extraction,
    including the casts in the declared dependent lookup types. -/
theorem SubstitutionProof.coordinate_reads : ∀ {n m : Nat} {Γ : Context n} {Δ : Context m} {f : Sub n m}
    (tuple : SubstitutionProof Γ Δ f) (i : Fin n), (tuple.coordinate i).toTermDerivation = tuple.toTermTuple.coordinate i
  | _, _, Γ, _, _, .identity base, i =>
    Proof.toTermDerivation_relabels (.var i base) rfl (Expr.substitute_identity (Γ.lookup i)).symm
  | _, _, Γ, _, _, .project type, i =>
    Proof.toTermDerivation_relabels (.var i.succ (.snoc (formed_context type) type)) rfl (substitute_projection (Γ.lookup i)).symm
  | _, _, _, _, _, .empty _, i => Fin.elim0 i
  | _, _, Γ, _, _, @SubstitutionProof.compose _ _ _ _ _ _ f g first next, i =>
    let typeRead := Expr.substitute_comp f g (Γ.lookup i)
    (Proof.toTermDerivation_relabels ((first.coordinate i).substitute next) rfl typeRead).trans
      (congrArg (fun value => (TermDerivation.substitute value next.toTermTuple).relabel rfl typeRead) (coordinate_reads first i))
  | n+1, m, .snoc Γ A, Δ, _, @SubstitutionProof.pair .(n) .(m) .(Γ) .(Δ) .(A) a f type prior value, i => by
    let tuple := SubstitutionProof.pair type prior value
    refine Fin.cases (motive := fun address =>
      (tuple.coordinate address).toTermDerivation = tuple.toTermTuple.coordinate address) ?_ (fun address : Fin n => ?_) i
    · exact Proof.toTermDerivation_relabels value rfl (weaken_snoc A f a).symm
    · let typeRead := (weaken_snoc (Γ.lookup address) f a).symm
      exact (Proof.toTermDerivation_relabels (prior.coordinate address) rfl typeRead).trans
        (congrArg (fun tree => TermDerivation.relabel rfl typeRead tree) (coordinate_reads prior address))
termination_by structural _ _ _ _ _ tuple _ => tuple

/-- The constructive compiler keeps each actual lexical tuple coordinate. -/
theorem TermTuple.coordinate_compile : ∀ {n m : Nat} {Γ : Context n} {Δ : Context m} {f : Sub n m}
    (tuple : TermTuple Γ Δ f) (i : Fin n), (tuple.coordinate i).compile = tuple.compile.coordinate i
  | _, _, Γ, _, _, .identity base, i =>
    TermDerivation.compile_relabel rfl (Expr.substitute_identity (Γ.lookup i)).symm (.var i base)
  | _, _, Γ, _, _, .project type, i =>
    TermDerivation.compile_relabel rfl (substitute_projection (Γ.lookup i)).symm
      (.var i.succ (.snoc (formed_context type) type))
  | _, _, _, _, _, .empty _, i => Fin.elim0 i
  | _, _, Γ, _, _, @TermTuple.compose _ _ _ _ _ _ f g first next, i =>
    let typeRead := Expr.substitute_comp f g (Γ.lookup i)
    (TermDerivation.compile_relabel rfl typeRead ((first.coordinate i).substitute next)).trans
      (congrArg (fun value => (Proof.substitute value next.compile).relabel rfl typeRead) (coordinate_compile first i))
  | n+1, m, .snoc Γ A, Δ, _, @TermTuple.pair .(n) .(m) .(Γ) .(Δ) .(A) a f type prior value, i => by
    let tuple := TermTuple.pair type prior value
    refine Fin.cases (motive := fun address =>
      (tuple.coordinate address).compile = tuple.compile.coordinate address) ?_ (fun address : Fin n => ?_) i
    · exact TermDerivation.compile_relabel rfl (weaken_snoc A f a).symm value
    · let typeRead := (weaken_snoc (Γ.lookup address) f a).symm
      exact (TermDerivation.compile_relabel rfl typeRead (prior.coordinate address)).trans
        (congrArg (fun tree => Proof.relabel rfl typeRead tree) (coordinate_compile prior address))
termination_by structural _ _ _ _ _ tuple _ => tuple

private theorem undo_coordinate_read {n : Nat} {Γ : Context n} {a : HoTTRaw.Term n} {A B : HoTTRaw.Ty n}
    {first : Proof Γ a A} {next : Proof Γ a B} (read : A = B) (same : StructuralProofEq (first.relabel rfl read) next) :
    StructuralProofEq first (next.relabel rfl read.symm) := by
  cases read
  exact same

/-- A sequent variable cut through an arbitrary written tuple computes
    to that tuple's independently extracted coordinate. -/
theorem SubstitutionProof.variable_substitute : ∀ {n m : Nat} {Γ : Context n} {Δ : Context m} {f : Sub n m}
    (base : WellFormed Γ) (tuple : SubstitutionProof Γ Δ f) (i : Fin n),
    StructuralProofEq ((Proof.var i base).substitute tuple) (tuple.coordinate i)
  | _, _, Γ, _, _, _, .identity base, i =>
    undo_coordinate_read (Expr.substitute_identity (Γ.lookup i)) (.identity base (.var i base))
  | _, _, Γ, _, _, base, .project type, i =>
    undo_coordinate_read (substitute_projection (Γ.lookup i)) (.variable_project base type i)
  | _, _, _, _, _, _, .empty _, i => Fin.elim0 i
  | _, _, Γ, _, _, base, @SubstitutionProof.compose _ _ _ _ _ _ f g first next, i =>
    (StructuralProofEq.fusion (.var i base) first next).symm.trans
      ((StructuralProofEq.substitute (variable_substitute base first i) (.refl next)).relabel rfl
        (Expr.substitute_comp f g (Γ.lookup i)))
  | n+1, m, .snoc Γ A, Δ, _, base, @SubstitutionProof.pair .(n) .(m) .(Γ) .(Δ) .(A) a f type prior value, i => by
    let priorBase := formed_context type
    let tuple := SubstitutionProof.pair type prior value
    refine Fin.cases (motive := fun address => StructuralProofEq ((Proof.var address base).substitute tuple)
      (tuple.coordinate address)) ?_ (fun address : Fin n => ?_) i
    · exact undo_coordinate_read (weaken_snoc A f a) (.variable_pair_last priorBase type prior value)
    · have moves := (StructuralProofEq.variable_pair_earlier priorBase type prior value address).trans
        (variable_substitute priorBase prior address)
      exact undo_coordinate_read (weaken_snoc (Γ.lookup address) f a) moves
termination_by structural _ _ _ _ _ _ tuple _ => tuple

/-- Structural tuple congruence preserves the computed sequent coordinate. -/
theorem StructuralTupleEq.coordinate_congr {n m : Nat} {Γ : Context n} {Δ : Context m} {f : Sub n m}
    {first next : SubstitutionProof Γ Δ f} (same : StructuralTupleEq first next) (base : WellFormed Γ) (i : Fin n) :
    StructuralProofEq (first.coordinate i) (next.coordinate i) :=
  (first.variable_substitute base i).symm.trans
    ((StructuralProofEq.substitute (.refl _) same).trans (next.variable_substitute base i))

theorem TermTupleEq.coordinate_congr {n m : Nat} {Γ : Context n} {Δ : Context m} {f : Sub n m}
    {first next : TermTuple Γ Δ f} (same : TermTupleEq first next) (base : WellFormed Γ) (i : Fin n) :
    TermStructuralEq (first.coordinate i) (next.coordinate i) :=
  (first.variable_substitute base i).symm.trans
    ((TermStructuralEq.substitute (.refl _) same).trans (next.variable_substitute base i))

end SyntacticCwF.HoTTSequent
