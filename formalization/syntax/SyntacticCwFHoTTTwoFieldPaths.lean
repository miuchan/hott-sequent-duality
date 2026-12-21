import SyntacticCwFHoTTFamilyTransport

namespace SyntacticCwF.HoTTJudgments.TwoFieldPaths

open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Kind Substitution)
open FamilyTransport (atTerm fibre_over leftVar rightVar proofVar transport)
open DependentIdentity (baseProjection lower upper originalLine leftValue rightValue leftEndpoint rightEndpoint)

variable {n m : Nat}

def endpoint (Γ : Context n) (A : Ty n) (B : Ty (n+1)) : Context (n+2) := (Γ.snoc A).snoc B

def firstFamily (B : Ty (n+1)) : Ty (n+3) := B.substitute (FamilyTransport.left n)
def secondFamily (B : Ty (n+1)) : Ty (n+4) := weaken (B.substitute (FamilyTransport.right n))

def beforeProof (Γ : Context n) (A : Ty n) (B : Ty (n+1)) : Context (n+5) :=
  ((identityContext Γ A).snoc (firstFamily B)).snoc (secondFamily B)

def proofFamily (A : Ty n) (B : Ty (n+1)) : Ty (n+5) :=
  HoTTRaw.identity (B.substitute ((baseProjection n).snoc (upper n)))
    (transport (A.substitute (baseProjection n)) (B.substitute (baseProjection n).lift)
      (lower n) (upper n) (originalLine n) (leftValue n))
    (rightValue n)

/-- The ordinary dependent identity telescope keeps the original first
    path and an identity between its transported lower and upper elements. -/
def pathContext (Γ : Context n) (A : Ty n) (B : Ty (n+1)) : Context (n+6) :=
  (beforeProof Γ A B).snoc (proofFamily A B)

private theorem base_renamed {sort : Kind} (E : Expr signature n sort) :
    E.substitute (baseProjection n) = weaken (weaken (E.substitute (FamilyTransport.baseProjection n))) := by
  unfold baseProjection FamilyTransport.baseProjection
  rw [← Expr.substitute_comp, ← Expr.substitute_comp, substitute_projection, substitute_projection]

theorem left_at_family (B : Ty (n+1)) :
    weaken (weaken (firstFamily B)) = B.substitute ((baseProjection n).snoc (lower n)) := by
  rw [firstFamily, ← substitute_projection, ← substitute_projection, Expr.substitute_comp, Expr.substitute_comp]
  congr 1
  exact funext fun address => Fin.cases rfl (fun _ => rfl) address

theorem right_at_family (B : Ty (n+1)) :
    weaken (secondFamily B) = B.substitute ((baseProjection n).snoc (upper n)) := by
  rw [secondFamily, ← substitute_projection, ← substitute_projection, Expr.substitute_comp, Expr.substitute_comp]
  congr 1
  exact funext fun address => Fin.cases rfl (fun _ => rfl) address

section Typed

variable {Γ : Context n} {A : Ty n} {B : Ty (n+1)}
  (base : WellFormed Γ) (formed : Formed Γ A) (family : Formed (Γ.snoc A) B)

include base formed family in
theorem endpoint_formed : WellFormed (endpoint Γ A B) :=
  .snoc (.snoc base formed) family

include base formed family in
theorem first_formed : Formed (identityContext Γ A) (firstFamily B) :=
  family.substitute (FamilyTransport.endpoint_tuples base formed).1

include base formed family in
theorem second_formed : Formed ((identityContext Γ A).snoc (firstFamily B)) (secondFamily B) :=
  (family.substitute (FamilyTransport.endpoint_tuples base formed).2).weaken (first_formed base formed family)

include base formed family in
theorem beforeProof_formed : WellFormed (beforeProof Γ A B) :=
  .snoc (.snoc (identityContext_formed base formed) (first_formed base formed family)) (second_formed base formed family)

include base formed family in
theorem originalBase_typed : TypedSubstitution Γ (beforeProof Γ A B) (baseProjection n) :=
  ((FamilyTransport.prefix_typed base formed).compose (.project (first_formed base formed family))).compose
    (.project (second_formed base formed family))

include base formed family in
theorem named_paths :
    HasTerm (beforeProof Γ A B) (lower n) (A.substitute (baseProjection n)) ∧
      HasTerm (beforeProof Γ A B) (upper n) (A.substitute (baseProjection n)) ∧
      HasTerm (beforeProof Γ A B) (originalLine n)
        (HoTTRaw.identity (A.substitute (baseProjection n)) (lower n) (upper n)) := by
  let found := FamilyTransport.endpoint_values base formed
  let first := first_formed base formed family
  let next := second_formed base formed family
  rw [base_renamed]
  refine ⟨(found.1.weaken first).weaken next, (found.2.1.weaken first).weaken next, ?_⟩
  have proof := (found.2.2.weaken first).weaken next
  rw [weaken_identityType, weaken_identityType] at proof
  exact proof

include base formed family in
theorem named_values :
    HasTerm (beforeProof Γ A B) (leftValue n) (B.substitute ((baseProjection n).snoc (lower n))) ∧
      HasTerm (beforeProof Γ A B) (rightValue n) (B.substitute ((baseProjection n).snoc (upper n))) := by
  rw [← left_at_family, ← right_at_family]
  exact ⟨.var _ (beforeProof_formed base formed family), .var _ (beforeProof_formed base formed family)⟩

include base formed family in
theorem transported_value :
    HasTerm (beforeProof Γ A B)
      (transport (A.substitute (baseProjection n)) (B.substitute (baseProjection n).lift)
        (lower n) (upper n) (originalLine n) (leftValue n))
      (B.substitute ((baseProjection n).snoc (upper n))) := by
  let placed := beforeProof_formed base formed family
  let projected := originalBase_typed base formed family
  let paths := named_paths base formed family
  let values := named_values base formed family
  have before : HasTerm (beforeProof Γ A B) (leftValue n)
      (atTerm (B.substitute (baseProjection n).lift) (lower n)) :=
    (fibre_over B (baseProjection n) (lower n)).symm ▸ values.1
  exact (fibre_over B (baseProjection n) (upper n)) ▸
    FamilyTransport.typed placed (formed.substitute projected) (family.substitute (projected.lift placed formed))
      paths.1 paths.2.1 paths.2.2 before

include base formed family in
theorem proof_formed : Formed (beforeProof Γ A B) (proofFamily A B) :=
  let named := named_paths base formed family
  let projected := originalBase_typed base formed family
  .identity (family.substitute (projected.pair formed named.2.1)) (transported_value base formed family)
    (named_values base formed family).2

include base formed family in
theorem pathContext_formed : WellFormed (pathContext Γ A B) :=
  .snoc (beforeProof_formed base formed family) (proof_formed base formed family)

include base formed family in
theorem endpoints_typed :
    TypedSubstitution (endpoint Γ A B) (pathContext Γ A B) (leftEndpoint n) ∧
      TypedSubstitution (endpoint Γ A B) (pathContext Γ A B) (rightEndpoint n) :=
  let named := named_paths base formed family
  let values := named_values base formed family
  let projected := originalBase_typed base formed family
  let last := TypedSubstitution.project (proof_formed base formed family)
  ⟨((projected.pair formed named.1).pair family values.1).compose last,
    ((projected.pair formed named.2.1).pair family values.2).compose last⟩

end Typed

section Diagonal

def diagonalA (A : Ty n) : Sub (n+3) (n+2) :=
  (HoTTRaw.identityDiagonal A).thenDo (Substitution.projection (n+1))

def diagonalPrefix (A : Ty n) : Sub (n+5) (n+2) :=
  ((diagonalA A).snoc (newest (n+1))).snoc (newest (n+1))

def diagonal (A : Ty n) (B : Ty (n+1)) : Sub (n+6) (n+2) :=
  (diagonalPrefix A).snoc (HoTTRaw.refl (weaken B) (newest (n+1)))

def diagBase (n : Nat) : Sub n (n+2) :=
  (Substitution.projection n).thenDo (Substitution.projection (n+1))

def diagLeft (n : Nat) : Term (n+2) := weaken (newest n)

theorem diagonal_endpoints (A : Ty n) (B : Ty (n+1)) :
    (leftEndpoint n).thenDo (diagonal A B) = Expr.var ∧
      (rightEndpoint n).thenDo (diagonal A B) = Expr.var := by
  constructor <;> funext address
  all_goals
    refine Fin.cases rfl ?_ address
    intro first
    exact Fin.cases rfl (fun _ => rfl) first

private theorem originalBase_diagonal (A : Ty n) :
    (baseProjection n).thenDo (diagonalPrefix A) = diagBase n := by
  funext address
  rfl

private theorem diagonalA_left (A : Ty n) : (FamilyTransport.left n).thenDo (diagonalA A) = Substitution.projection (n+1) :=
  funext fun name => Fin.cases rfl (fun _ => rfl) name

private theorem diagonalA_right (A : Ty n) : (FamilyTransport.right n).thenDo (diagonalA A) = Substitution.projection (n+1) :=
  funext fun name => Fin.cases rfl (fun _ => rfl) name

private theorem diagonal_firstFamily (A : Ty n) (B : Ty (n+1)) :
    (firstFamily B).substitute (diagonalA A) = weaken B := by
  rw [firstFamily, Expr.substitute_comp, diagonalA_left, substitute_projection]

private theorem diagonal_secondFamily (A : Ty n) (B : Ty (n+1)) :
    (secondFamily B).substitute ((diagonalA A).snoc (newest (n+1))) = weaken B := by
  rw [secondFamily, weaken_snoc, Expr.substitute_comp, diagonalA_right, substitute_projection]

theorem diagFibre (B : Ty (n+1)) :
    atTerm (B.substitute (diagBase n).lift) (diagLeft n) = weaken B := by
  rw [fibre_over, ← substitute_projection]
  apply congrArg (fun f => B.substitute f)
  funext address
  exact Fin.cases rfl (fun _ => rfl) address

theorem diagonal_last (A : Ty n) (B : Ty (n+1)) :
    (proofFamily A B).substitute (diagonalPrefix A) =
      HoTTRaw.identity (weaken B)
        (transport (A.substitute (diagBase n)) (B.substitute (diagBase n).lift) (diagLeft n) (diagLeft n)
          (HoTTRaw.refl (A.substitute (diagBase n)) (diagLeft n)) (newest (n+1)))
        (newest (n+1)) := by
  have endpoints : ((baseProjection n).snoc (upper n)).thenDo (diagonalPrefix A) = Substitution.projection (n+1) :=
    funext fun address => Fin.cases rfl (fun _ => rfl) address
  have path : (originalLine n).substitute (diagonalPrefix A) =
      HoTTRaw.refl (A.substitute (diagBase n)) (diagLeft n) := by
    unfold originalLine diagonalPrefix
    rw [weaken_snoc, weaken_snoc]
    change (HoTTRaw.refl (weaken A) (newest n)).substitute (Substitution.projection (n+1)) = _
    rw [HoTTRaw.substitute_refl, ← substitute_projection A, Expr.substitute_comp]
    rfl
  unfold proofFamily
  have lifts : (baseProjection n).lift.thenDo (diagonalPrefix A).lift =
      ((baseProjection n).thenDo (diagonalPrefix A)).lift :=
    (Substitution.under_thenDo 1 (baseProjection n) (diagonalPrefix A)).symm
  rw [substitute_identityType, Expr.substitute_comp, endpoints, substitute_projection,
    FamilyTransport.transport_substitute, Expr.substitute_comp, Expr.substitute_comp,
    lifts, originalBase_diagonal, path]
  rfl

variable {Γ : Context n} {A : Ty n} {B : Ty (n+1)}
  (base : WellFormed Γ) (formed : Formed Γ A) (family : Formed (Γ.snoc A) B)

include base formed family in
theorem diagonalPrefix_typed :
    TypedSubstitution (beforeProof Γ A B) (endpoint Γ A B) (diagonalPrefix A) := by
  have first := (identityDiagonal_typed base formed).compose (TypedSubstitution.project family)
  have atFirst : HasTerm (endpoint Γ A B) (newest (n+1)) ((firstFamily B).substitute (diagonalA A)) := by
    rw [diagonal_firstFamily]
    exact .var _ (endpoint_formed base formed family)
  have atNext : HasTerm (endpoint Γ A B) (newest (n+1))
      ((secondFamily B).substitute ((diagonalA A).snoc (newest (n+1)))) := by
    rw [diagonal_secondFamily]
    exact .var _ (endpoint_formed base formed family)
  exact (first.pair (first_formed base formed family) atFirst).pair (second_formed base formed family) atNext

include base formed family in
theorem diagonal_transport_beta :
    TermEquality (endpoint Γ A B)
      (transport (A.substitute (diagBase n)) (B.substitute (diagBase n).lift) (diagLeft n) (diagLeft n)
        (HoTTRaw.refl (A.substitute (diagBase n)) (diagLeft n)) (newest (n+1)))
      (newest (n+1)) (weaken B) := by
  let target := endpoint_formed base formed family
  let map := (TypedSubstitution.project formed).compose (TypedSubstitution.project family)
  have first : HasTerm (endpoint Γ A B) (diagLeft n) (A.substitute (diagBase n)) := by
    have latest : HasTerm (Γ.snoc A) (newest n) (weaken A) := .var _ (.snoc base formed)
    rw [diagBase, ← Expr.substitute_comp, substitute_projection, substitute_projection]
    exact latest.weaken family
  have next : HasTerm (endpoint Γ A B) (newest (n+1)) (atTerm (B.substitute (diagBase n).lift) (diagLeft n)) := by
    rw [diagFibre]
    exact .var _ target
  exact (diagFibre B) ▸ FamilyTransport.beta target (formed.substitute map)
    (family.substitute (map.lift target formed)) first next

include base formed family in
/-- The original fully dependent reflexivity tuple checks in the
    source judgment. The last conversion is the typed transport β. -/
theorem diagonal_typed : TypedSubstitution (pathContext Γ A B) (endpoint Γ A B) (diagonal A B) := by
  let type := family.weaken family
  have value : HasTerm (endpoint Γ A B) (newest (n+1)) (weaken B) :=
    .var _ (endpoint_formed base formed family)
  have last : HasTerm (endpoint Γ A B) (HoTTRaw.refl (weaken B) (newest (n+1)))
      ((proofFamily A B).substitute (diagonalPrefix A)) := by
    rw [diagonal_last]
    exact (HasTerm.refl type value).convert (.identityLeft type (diagonal_transport_beta base formed family).symm value)
  exact (diagonalPrefix_typed base formed family).pair (proof_formed base formed family) last

end Diagonal

section Reindex

private theorem hypothesis_reindex (A : Ty n) (map : Sub n m) :
    (identityHypothesis A).substitute (map.under 2) = identityHypothesis (A.substitute map) := by
  unfold identityHypothesis
  rw [substitute_identityType]
  change HoTTRaw.identity ((weaken (weaken A)).substitute map.lift.lift) _ _ = _
  rw [HoTTRaw.weaken_lift, HoTTRaw.weaken_lift]
  rfl

theorem firstFamily_reindex (B : Ty (n+1)) (map : Sub n m) :
    (firstFamily B).substitute (map.under 3) = firstFamily (B.substitute map.lift) := by
  rw [firstFamily, Expr.substitute_comp, FamilyTransport.left_exchange, ← Expr.substitute_comp]
  rfl

theorem secondFamily_reindex (B : Ty (n+1)) (map : Sub n m) :
    (secondFamily B).substitute (map.under 4) = secondFamily (B.substitute map.lift) := by
  unfold secondFamily
  change (weaken (B.substitute (FamilyTransport.right n))).substitute (map.under 3).lift = _
  rw [HoTTRaw.weaken_lift, Expr.substitute_comp, FamilyTransport.right_exchange, ← Expr.substitute_comp]

private theorem baseProjection_exchange (map : Sub n m) :
    (baseProjection n).thenDo (map.under 5) = map.thenDo (baseProjection m) := by
  funext address
  change weaken (weaken (weaken (weaken (weaken (map address))))) =
    (map address).substitute (baseProjection m)
  rw [base_renamed, FamilyTransport.prefix_renamed]

private theorem namedUpper_exchange (map : Sub n m) :
    ((baseProjection n).snoc (upper n)).thenDo (map.under 5) =
      map.lift.thenDo ((baseProjection m).snoc (upper m)) := by
  funext address
  refine Fin.cases rfl ?_ address
  intro older
  change ((baseProjection n).thenDo (map.under 5)) older =
    (weaken (map older)).substitute ((baseProjection m).snoc (upper m))
  rw [weaken_snoc, baseProjection_exchange]
  rfl

/-- The original transport-bearing proof type is stable under the
    simultaneous substitution of every earlier field. -/
theorem proofFamily_reindex (A : Ty n) (B : Ty (n+1)) (map : Sub n m) :
    (proofFamily A B).substitute (map.under 5) = proofFamily (A.substitute map) (B.substitute map.lift) := by
  have lifts : (baseProjection n).lift.thenDo (map.under 5).lift = map.lift.thenDo (baseProjection m).lift :=
    (Substitution.under_thenDo 1 (baseProjection n) (map.under 5)).symm.trans
      ((congrArg Substitution.lift (baseProjection_exchange map)).trans (Substitution.under_thenDo 1 map (baseProjection m)))
  unfold proofFamily
  rw [substitute_identityType, Expr.substitute_comp, namedUpper_exchange, ← Expr.substitute_comp,
    FamilyTransport.transport_substitute,
    Expr.substitute_comp (baseProjection n) (map.under 5) A,
    baseProjection_exchange, ← Expr.substitute_comp map (baseProjection m) A,
    Expr.substitute_comp (baseProjection n).lift (map.under 5).lift B,
    lifts, ← Expr.substitute_comp map.lift (baseProjection m).lift B]
  rfl

private theorem firstPath_reindex {Γ : Context n} {Δ : Context m} {A : Ty n} {map : Sub n m}
    (source : WellFormed Γ) (target : WellFormed Δ) (formed : Formed Γ A) (checked : TypedSubstitution Γ Δ map) :
    TypedSubstitution (identityContext Γ A) (identityContext Δ (A.substitute map)) (map.under 3) := by
  let after := formed.substitute checked
  have earlier := checked.lift target formed
  have twice := earlier.lift (.snoc target after) (formed.weaken formed)
  rw [HoTTRaw.weaken_lift] at twice
  have final := twice.lift (.snoc (.snoc target after) (after.weaken after)) (identityHypothesis_formed source formed)
  have named := hypothesis_reindex A map
  change (identityHypothesis A).substitute map.lift.lift = _ at named
  rw [named] at final
  exact final

/-- All six dependent declarations lift an arbitrary checked
    simultaneous substitution of the original base. -/
theorem pathContext_reindex {Γ : Context n} {Δ : Context m} {A : Ty n} {B : Ty (n+1)} {map : Sub n m}
    (source : WellFormed Γ) (target : WellFormed Δ) (formed : Formed Γ A) (family : Formed (Γ.snoc A) B)
    (checked : TypedSubstitution Γ Δ map) :
    TypedSubstitution (pathContext Γ A B) (pathContext Δ (A.substitute map) (B.substitute map.lift)) (map.under 6) := by
  let after := formed.substitute checked
  let later := family.substitute (checked.lift target formed)
  have first := (firstPath_reindex source target formed checked).lift
    (identityContext_formed target after) (first_formed source formed family)
  rw [firstFamily_reindex] at first
  have second := first.lift (.snoc (identityContext_formed target after) (first_formed target after later))
    (second_formed source formed family)
  have readSecond := secondFamily_reindex B map
  change (secondFamily B).substitute (map.under 3).lift = _ at readSecond
  rw [readSecond] at second
  have last := second.lift (beforeProof_formed target after later) (proof_formed source formed family)
  have readLast := proofFamily_reindex A B map
  change (proofFamily A B).substitute (map.under 3).lift.lift = _ at readLast
  rw [readLast] at last
  exact last

end Reindex
end SyntacticCwF.HoTTJudgments.TwoFieldPaths
