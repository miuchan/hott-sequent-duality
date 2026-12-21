import SyntacticCwFHoTTJudgments

namespace SyntacticCwF.HoTTJudgments

open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Kind Substitution)

variable {n m : Nat}

theorem weaken_snoc {sort : Kind} (expression : Expr signature n sort) (map : Sub n m) (last : Term m) :
    (weaken expression).substitute (map.snoc last) = expression.substitute map :=
  Expr.substitute_rename Fin.succ (map.snoc last) expression

@[simp] theorem substitute_identityType (A : Ty n) (a b : Term n) (map : Sub n m) :
    (HoTTRaw.identity A a b).substitute map =
      HoTTRaw.identity (A.substitute map) (a.substitute map) (b.substitute map) :=
  RawBinders.Arguments.substitute_node (S := signature) .identity (.cons A (.cons a (.cons b .nil))) map

theorem weaken_identityType (A : Ty n) (a b : Term n) :
    weaken (HoTTRaw.identity A a b) = HoTTRaw.identity (weaken A) (weaken a) (weaken b) := by
  rw [← substitute_projection (HoTTRaw.identity A a b), substitute_identityType,
    substitute_projection, substitute_projection, substitute_projection]

/-- The identity premise is formed in the context of the two endpoints. -/
theorem identityHypothesis_formed {Γ : Context n} {A : Ty n} (base : WellFormed Γ) (formed : Formed Γ A) :
    Formed ((Γ.snoc A).snoc (weaken A)) (identityHypothesis A) := by
  let after := formed.weaken formed
  have scope : WellFormed ((Γ.snoc A).snoc (weaken A)) := .snoc (.snoc base formed) after
  exact .identity (after.weaken after) (.var (0 : Fin (n+1)).succ scope) (.var 0 scope)

/-- The complete motive context of `J`, including both endpoints and their
    actual dependent identity proof, is well formed. -/
theorem identityContext_formed {Γ : Context n} {A : Ty n} (base : WellFormed Γ) (formed : Formed Γ A) :
    WellFormed (identityContext Γ A) :=
  .snoc (.snoc (.snoc base formed) (formed.weaken formed)) (identityHypothesis_formed base formed)

theorem identityHypothesis_substitute (A : Ty n) (map : Sub n m) (a b : Term m) :
    (identityHypothesis A).substitute ((map.snoc a).snoc b) = HoTTRaw.identity (A.substitute map) a b := by
  rw [identityHypothesis, substitute_identityType, weaken_snoc, weaken_snoc]
  rfl

/-- An earlier substitution followed by two typed endpoints and an
    identity proof is a typed substitution into the motive context of `J`. -/
theorem identityTuple_typed {Γ : Context n} {Δ : Context m} {A : Ty n} {map : Sub n m}
    {first next path : Term m} (base : WellFormed Γ) (formed : Formed Γ A) (arguments : TypedSubstitution Γ Δ map)
    (readFirst : HasTerm Δ first (A.substitute map)) (readNext : HasTerm Δ next (A.substitute map))
    (readPath : HasTerm Δ path (HoTTRaw.identity (A.substitute map) first next)) :
    TypedSubstitution (identityContext Γ A) Δ (((map.snoc first).snoc next).snoc path) := by
  have firstPair := arguments.pair formed readFirst
  have fixedNext : HasTerm Δ next ((weaken A).substitute (map.snoc first)) := by
    rw [weaken_snoc]
    exact readNext
  have nextPair := firstPair.pair (formed.weaken formed) fixedNext
  have fixedPath : HasTerm Δ path ((identityHypothesis A).substitute ((map.snoc first).snoc next)) := by
    rw [identityHypothesis_substitute]
    exact readPath
  exact nextPair.pair (identityHypothesis_formed base formed) fixedPath

/-- The diagonal for the reflexivity branch of `J` is an actual typed
    tuple. Its endpoints read the same variable and its last component
    is reflexivity at that variable. -/
theorem identityDiagonal_typed {Γ : Context n} {A : Ty n} (base : WellFormed Γ) (formed : Formed Γ A) :
    TypedSubstitution (identityContext Γ A) (Γ.snoc A) (HoTTRaw.identityDiagonal A) := by
  have latest : HasTerm (Γ.snoc A) (newest n) (weaken A) := .var 0 (.snoc base formed)
  have reads : HasTerm (Γ.snoc A) (newest n) (A.substitute (Substitution.projection n)) := by
    rw [substitute_projection]
    exact latest
  have proofAt : HasTerm (Γ.snoc A) (HoTTRaw.refl (weaken A) (newest n))
      (HoTTRaw.identity (A.substitute (Substitution.projection n)) (newest n) (newest n)) := by
    rw [substitute_projection]
    exact .refl (formed.weaken formed) latest
  exact identityTuple_typed base formed (.project formed) reads reads proofAt

/-- The two weakened endpoints and the assumed proof name a typed map
    into the motive context, over the original base projection. -/
theorem identityEndpoints_typed {Γ : Context n} {A : Ty n} {a b : Term n} (base : WellFormed Γ)
    (formed : Formed Γ A) (first : HasTerm Γ a A) (next : HasTerm Γ b A) :
    TypedSubstitution (identityContext Γ A) (Γ.snoc (HoTTRaw.identity A a b)) (HoTTRaw.identityEndpoints a b) := by
  let P := HoTTRaw.identity A a b
  have Pformed : Formed Γ P := .identity formed first next
  have left : HasTerm (Γ.snoc P) (weaken a) (A.substitute (Substitution.projection n)) := by
    rw [substitute_projection]
    exact first.weaken Pformed
  have right : HasTerm (Γ.snoc P) (weaken b) (A.substitute (Substitution.projection n)) := by
    rw [substitute_projection]
    exact next.weaken Pformed
  have proofAt : HasTerm (Γ.snoc P) (newest n)
      (HoTTRaw.identity (A.substitute (Substitution.projection n)) (weaken a) (weaken b)) := by
    rw [substitute_projection, ← weaken_identityType]
    exact .var 0 (.snoc base Pformed)
  exact identityTuple_typed base formed (.project Pformed) left right proofAt

/-- The ordinary arguments of `J` induce a typed substitution into the
    actual motive, so evaluation of the motive forms its result type. -/
theorem identityArguments_typed {Γ : Context n} {A : Ty n} {a b p : Term n}
    (base : WellFormed Γ) (formed : Formed Γ A) (first : HasTerm Γ a A) (next : HasTerm Γ b A)
    (proofAt : HasTerm Γ p (HoTTRaw.identity A a b)) :
    TypedSubstitution (identityContext Γ A) Γ (identityArguments a b p) :=
  identityTuple_typed base formed (.identity base) (by simpa using first) (by simpa using next)
    (by simpa using proofAt)

theorem identityMotive_formed {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {a b p : Term n}
    (base : WellFormed Γ) (formed : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (first : HasTerm Γ a A) (next : HasTerm Γ b A) (proofAt : HasTerm Γ p (HoTTRaw.identity A a b)) :
    Formed Γ (C.substitute (identityArguments a b p)) :=
  motive.substitute (identityArguments_typed base formed first next proofAt)

/-- Restricting the path context by the section `p` recovers the ordinary
    motive arguments literally. -/
theorem identityArguments_section (a b p : Term n) :
    (HoTTRaw.identityEndpoints a b).thenDo (Substitution.termSection p) = identityArguments a b p := by
  funext address
  refine Fin.cases rfl (fun nextAddress => ?_) address
  refine Fin.cases ?_ (fun firstAddress => ?_) nextAddress
  · exact HoTTRaw.weaken_termSection b p
  refine Fin.cases ?_ (fun _ => rfl) firstAddress
  exact HoTTRaw.weaken_termSection a p

theorem identityArguments_refl (A : Ty n) (a : Term n) :
    identityArguments a a (HoTTRaw.refl A a) = (HoTTRaw.identityDiagonal A).thenDo (Substitution.termSection a) :=
  (identityArguments_section a a (HoTTRaw.refl A a)).symm.trans (HoTTRaw.identityEndpoints_refl A a)

/-- Both sides of the reflexivity computation for `J` inhabit its same
    substituted motive, using only the raw diagonal equation. -/
theorem j_beta_typed {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a : Term n}
    (base : WellFormed Γ) (formed : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (branchAt : HasTerm (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (aAt : HasTerm Γ a A) :
    HasTerm Γ (HoTTRaw.j A C branch a a (HoTTRaw.refl A a)) (C.substitute (identityArguments a a (HoTTRaw.refl A a))) ∧
    HasTerm Γ (branch.substitute (Substitution.termSection a)) (C.substitute (identityArguments a a (HoTTRaw.refl A a))) := by
  refine ⟨.j formed motive branchAt aAt aAt (.refl formed aAt), ?_⟩
  have branchValue := branchAt.substitute (TypedSubstitution.termSection base formed aAt)
  rw [Expr.substitute_comp, ← identityArguments_refl] at branchValue
  exact branchValue

/-- A concrete dependent motive for `J`: the identity of its two bound
    endpoints, weakened past the bound proof. -/
def endpointMotive (A : Ty n) : Ty (n+3) := weaken (identityHypothesis A)

theorem endpointMotive_diagonal (A : Ty n) :
    (endpointMotive A).substitute (HoTTRaw.identityDiagonal A) =
      HoTTRaw.identity (weaken A) (newest n) (newest n) := by
  let copy := ((Substitution.projection n).snoc (newest n)).snoc (newest n)
  change (weaken (identityHypothesis A)).substitute (copy.snoc (HoTTRaw.refl (weaken A) (newest n))) = _
  rw [weaken_snoc]
  exact (identityHypothesis_substitute A (Substitution.projection n) (newest n) (newest n)).trans
    (congrArg (fun A => HoTTRaw.identity A (newest n) (newest n)) (substitute_projection A))

theorem endpointMotive_at (A : Ty n) (a b p : Term n) :
    (endpointMotive A).substitute (identityArguments a b p) = HoTTRaw.identity A a b := by
  unfold endpointMotive identityArguments
  rw [weaken_snoc, identityHypothesis_substitute, Expr.substitute_identity]

/-- Instantiate `J` at its genuinely endpoint-dependent identity motive.
    The reflexive branch has the identity type at the fresh variable. -/
theorem j_endpoint_identity {Γ : Context n} {A : Ty n} {a b p : Term n}
    (base : WellFormed Γ) (formed : Formed Γ A) (aAt : HasTerm Γ a A) (bAt : HasTerm Γ b A)
    (pAt : HasTerm Γ p (HoTTRaw.identity A a b)) :
    HasTerm Γ (HoTTRaw.j A (endpointMotive A) (HoTTRaw.refl (weaken A) (newest n)) a b p)
      (HoTTRaw.identity A a b) := by
  let method := HoTTRaw.refl (weaken A) (newest n)
  have motive := identityHypothesis_formed base formed
  have motiveAt : Formed (identityContext Γ A) (endpointMotive A) := motive.weaken motive
  have branchAt : HasTerm (Γ.snoc A) method ((endpointMotive A).substitute (HoTTRaw.identityDiagonal A)) := by
    rw [endpointMotive_diagonal]
    exact .refl (formed.weaken formed) (.var 0 (.snoc base formed))
  have result := HasTerm.j formed motiveAt branchAt aAt bAt pAt
  rw [endpointMotive_at] at result
  exact result

end SyntacticCwF.HoTTJudgments
