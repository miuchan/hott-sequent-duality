import SyntacticCwFHoTTCoreComputation

namespace SyntacticCwF.HoTTJudgments.DependentIdentity

open HoTTRaw (Ty Term Sub signature universeType decode)
open RawBinders (Expr Kind Substitution Arguments)

variable {n m : Nat}

@[simp] theorem substitute_universe (map : Sub n m) :
    (universeType : Ty n).substitute map = universeType :=
  Arguments.substitute_node (S := signature) .universe .nil map

@[simp] theorem substitute_decode (code : Term n) (map : Sub n m) :
    (decode code).substitute map = decode (code.substitute map) :=
  Arguments.substitute_node (S := signature) .decode (.cons code .nil) map

@[simp] theorem weaken_universe : weaken (universeType : Ty n) = universeType :=
  (substitute_projection (universeType : Ty n)).symm.trans (substitute_universe _)

theorem weaken_decode (code : Term n) : weaken (decode code) = decode (weaken code) :=
  (substitute_projection (decode code)).symm.trans ((substitute_decode code _).trans
    (congrArg decode (substitute_projection code)))

@[simp] theorem substitute_apply (F : Ty n) (G : Ty (n+1)) (function argument : Term n) (map : Sub n m) :
    (HoTTRaw.apply F G function argument).substitute map =
      HoTTRaw.apply (F.substitute map) (G.substitute map.lift) (function.substitute map) (argument.substitute map) :=
  Arguments.substitute_node (S := signature) .apply (.cons F (.cons G (.cons function (.cons argument .nil)))) map

@[simp] theorem substitute_lambda (F : Ty n) (G : Ty (n+1)) (body : Term (n+1)) (map : Sub n m) :
    (HoTTRaw.lambda F G body).substitute map =
      HoTTRaw.lambda (F.substitute map) (G.substitute map.lift) (body.substitute map.lift) :=
  Arguments.substitute_node (S := signature) .lambda (.cons F (.cons G (.cons body .nil))) map

def leftCode (n : Nat) : Term (n+3) := .var (Fin.succ (Fin.succ (0 : Fin (n+1))))
def rightCode (n : Nat) : Term (n+3) := .var (Fin.succ (0 : Fin (n+2)))
def codeProof (n : Nat) : Term (n+3) := .var 0

/-- Transport is computed in the actual family of functions between
    the two decoded endpoint codes. -/
def transportMotive (n : Nat) : Ty (n+3) :=
  HoTTRaw.pi (decode (leftCode n)) (weaken (decode (rightCode n)))

def copy (code : Term n) : Term n :=
  HoTTRaw.lambda (decode code) (weaken (decode code)) (newest n)

def transportFunction (first next proof : Term n) : Term n :=
  HoTTRaw.j universeType (transportMotive n) (copy (newest n)) first next proof

def transport (first next proof value : Term n) : Term n :=
  HoTTRaw.apply (decode first) (weaken (decode next)) (transportFunction first next proof) value

theorem motive_at (first next proof : Term n) :
    (transportMotive n).substitute (identityArguments first next proof) =
      HoTTRaw.pi (decode first) (weaken (decode next)) := by
  rw [transportMotive, HoTTRaw.substitute_pi]
  simp only [Substitution.under, HoTTRaw.weaken_lift]
  rw [substitute_decode, substitute_decode]
  rfl

theorem motive_diagonal (n : Nat) :
    (transportMotive n).substitute (HoTTRaw.identityDiagonal universeType) =
      HoTTRaw.pi (decode (newest n)) (weaken (decode (newest n))) := by
  rw [transportMotive, HoTTRaw.substitute_pi]
  simp only [Substitution.under, HoTTRaw.weaken_lift]
  rw [substitute_decode, substitute_decode]
  rfl

theorem refresh_motive (map : Sub n m) :
    (transportMotive n).substitute (map.under 3) = transportMotive m := by
  rw [transportMotive, HoTTRaw.substitute_pi]
  simp only [Substitution.under, HoTTRaw.weaken_lift]
  rw [substitute_decode, substitute_decode]
  rfl

theorem copy_substitute (code : Term n) (map : Sub n m) :
    (copy code).substitute map = copy (code.substitute map) := by
  rw [copy, substitute_lambda, HoTTRaw.weaken_lift, substitute_decode]
  rfl

theorem transport_substitute (map : Sub n m) (first next proof value : Term n) :
    (transport first next proof value).substitute map =
      transport (first.substitute map) (next.substitute map) (proof.substitute map) (value.substitute map) := by
  unfold transport transportFunction
  rw [substitute_apply, HoTTRaw.weaken_lift, substitute_decode, substitute_decode, HoTTRaw.substitute_j,
    substitute_universe, refresh_motive, copy_substitute]
  rfl

section Typed

variable {Γ : Context n} (base : WellFormed Γ)
include base

theorem code_endpoints :
    HasTerm (identityContext Γ universeType) (leftCode n) universeType ∧
      HasTerm (identityContext Γ universeType) (rightCode n) universeType ∧
      HasTerm (identityContext Γ universeType) (codeProof n)
        (HoTTRaw.identity universeType (leftCode n) (rightCode n)) := by
  have scope := identityContext_formed base (.universeForm base)
  have left : HasTerm (identityContext Γ universeType) (leftCode n) (weaken (weaken (weaken universeType))) :=
    .var _ scope
  have right : HasTerm (identityContext Γ universeType) (rightCode n) (weaken (weaken (weaken universeType))) :=
    .var _ scope
  have proof : HasTerm (identityContext Γ universeType) (codeProof n) (weaken (identityHypothesis universeType)) :=
    .var _ scope
  refine ⟨by simpa using left, by simpa using right, ?_⟩
  rw [identityHypothesis, weaken_identityType] at proof
  change HasTerm (identityContext Γ universeType) (codeProof n)
    (HoTTRaw.identity (weaken (weaken (weaken universeType))) (leftCode n) (rightCode n)) at proof
  simpa only [weaken_universe] using proof

theorem motive_formed : Formed (identityContext Γ universeType) (transportMotive n) :=
  let endpoints := code_endpoints base
  .pi (.decode endpoints.1) ((Formed.decode endpoints.2.1).weaken (.decode endpoints.1))

theorem copy_typed {code : Term n} (checked : HasTerm Γ code universeType) :
    HasTerm Γ (copy code) (HoTTRaw.pi (decode code) (weaken (decode code))) :=
  .lambda (.decode checked) ((Formed.decode checked).weaken (.decode checked))
    (.var 0 (.snoc base (.decode checked)))

theorem method_typed :
    HasTerm (Γ.snoc universeType) (copy (newest n)) ((transportMotive n).substitute (HoTTRaw.identityDiagonal universeType)) := by
  have formed := Formed.universeForm base
  have scope := WellFormed.snoc base formed
  have value : HasTerm (Γ.snoc universeType) (newest n) universeType := by
    have named : HasTerm (Γ.snoc universeType) (newest n) (weaken universeType) := .var 0 scope
    simpa using named
  rw [motive_diagonal]
  exact copy_typed scope value

theorem function_typed {first next proof : Term n}
    (firstAt : HasTerm Γ first universeType) (nextAt : HasTerm Γ next universeType)
    (proofAt : HasTerm Γ proof (HoTTRaw.identity universeType first next)) :
    HasTerm Γ (transportFunction first next proof) (HoTTRaw.pi (decode first) (weaken (decode next))) := by
  rw [← motive_at first next proof]
  exact .j (.universeForm base) (motive_formed base) (method_typed base) firstAt nextAt proofAt

theorem transport_typed {first next proof value : Term n}
    (firstAt : HasTerm Γ first universeType) (nextAt : HasTerm Γ next universeType)
    (proofAt : HasTerm Γ proof (HoTTRaw.identity universeType first next))
    (valueAt : HasTerm Γ value (decode first)) :
    HasTerm Γ (transport first next proof value) (decode next) := by
  rw [← HoTTRaw.weaken_termSection (decode next) value]
  exact .apply (.decode firstAt) ((Formed.decode nextAt).weaken (.decode firstAt))
    (function_typed base firstAt nextAt proofAt) valueAt

/-- The two typed contractions of transport on reflexivity: first
    contract the original J in the function premise, then contract Π
    application. Both preserve the displayed decoded result. -/
theorem transport_beta {code value : Term n} (codeAt : HasTerm Γ code universeType) (valueAt : HasTerm Γ value (decode code)) :
    TypedPrincipalBeta Γ (transportFunction code code (HoTTRaw.refl universeType code)) (copy code)
      (HoTTRaw.pi (decode code) (weaken (decode code))) ∧
    TypedPrincipalBeta Γ (HoTTRaw.apply (decode code) (weaken (decode code)) (copy code) value) value (decode code) := by
  have first := j_beta base (.universeForm base) (motive_formed base) (method_typed base) codeAt
  rw [motive_at, copy_substitute] at first
  have second := pi_beta base (.decode codeAt) ((Formed.decode codeAt).weaken (.decode codeAt))
    (.var 0 (.snoc base (.decode codeAt))) valueAt
  rw [HoTTRaw.weaken_termSection] at second
  exact ⟨first, second⟩

end Typed

section Telescope

/-- The original two-field telescope is a code and a member of that code. -/
def endpoint (Γ : Context n) : Context (n+2) :=
  (Γ.snoc universeType).snoc (decode (newest n))

def firstFamily (n : Nat) : Ty (n+3) := decode (leftCode n)
def secondFamily (n : Nat) : Ty (n+4) := weaken (decode (rightCode n))

def beforeProof (Γ : Context n) : Context (n+5) :=
  ((identityContext Γ universeType).snoc (firstFamily n)).snoc (secondFamily n)

def lower (n : Nat) : Term (n+5) := weaken (weaken (leftCode n))
def upper (n : Nat) : Term (n+5) := weaken (weaken (rightCode n))
def originalLine (n : Nat) : Term (n+5) := weaken (weaken (codeProof n))
def leftValue (n : Nat) : Term (n+5) := .var (Fin.succ (0 : Fin (n+4)))
def rightValue (n : Nat) : Term (n+5) := .var 0

def proofFamily (n : Nat) : Ty (n+5) :=
  HoTTRaw.identity (decode (upper n))
    (transport (lower n) (upper n) (originalLine n) (leftValue n)) (rightValue n)

/-- The second path tests actual J transport along the proof of code
    equality in the earlier part of the path telescope. -/
def pathContext (Γ : Context n) : Context (n+6) :=
  (beforeProof Γ).snoc (proofFamily n)

variable {Γ : Context n} (base : WellFormed Γ)
include base

private theorem endpoint_family : Formed (Γ.snoc universeType) (decode (newest n)) := by
  apply Formed.decode
  have value : HasTerm (Γ.snoc universeType) (newest n) (weaken universeType) :=
    .var _ (.snoc base (.universeForm base))
  simpa only [weaken_universe] using value

theorem endpoint_formed : WellFormed (endpoint Γ) :=
  .snoc (.snoc base (.universeForm base)) (endpoint_family base)

private theorem first_formed : Formed (identityContext Γ universeType) (firstFamily n) :=
  .decode (code_endpoints base).1

private theorem second_formed : Formed ((identityContext Γ universeType).snoc (firstFamily n)) (secondFamily n) :=
  (Formed.decode (code_endpoints base).2.1).weaken (first_formed base)

theorem beforeProof_formed : WellFormed (beforeProof Γ) :=
  .snoc (.snoc (identityContext_formed base (.universeForm base)) (first_formed base)) (second_formed base)

private theorem lower_typed : HasTerm (beforeProof Γ) (lower n) universeType := by
  simpa only [beforeProof, lower, weaken_universe] using
    (((code_endpoints base).1.weaken (first_formed base)).weaken (second_formed base))

private theorem upper_typed : HasTerm (beforeProof Γ) (upper n) universeType := by
  simpa only [beforeProof, upper, weaken_universe] using
    (((code_endpoints base).2.1.weaken (first_formed base)).weaken (second_formed base))

private theorem line_typed :
    HasTerm (beforeProof Γ) (originalLine n) (HoTTRaw.identity universeType (lower n) (upper n)) := by
  have given := (((code_endpoints base).2.2.weaken (first_formed base)).weaken (second_formed base))
  rw [weaken_identityType, weaken_identityType] at given
  simpa only [beforeProof, lower, upper, originalLine, weaken_universe] using given

private theorem left_typed : HasTerm (beforeProof Γ) (leftValue n) (decode (lower n)) := by
  have given : HasTerm (beforeProof Γ) (leftValue n) (weaken (weaken (firstFamily n))) :=
    .var _ (beforeProof_formed base)
  simpa only [firstFamily, lower, weaken_decode] using given

private theorem right_typed : HasTerm (beforeProof Γ) (rightValue n) (decode (upper n)) := by
  have given : HasTerm (beforeProof Γ) (rightValue n) (weaken (secondFamily n)) :=
    .var _ (beforeProof_formed base)
  simpa only [secondFamily, upper, weaken_decode] using given

theorem proofFamily_formed : Formed (beforeProof Γ) (proofFamily n) :=
  .identity (.decode (upper_typed base))
    (transport_typed (beforeProof_formed base) (lower_typed base) (upper_typed base) (line_typed base) (left_typed base))
    (right_typed base)

theorem pathContext_formed : WellFormed (pathContext Γ) :=
  .snoc (beforeProof_formed base) (proofFamily_formed base)

def baseProjection (n : Nat) : Sub n (n+5) :=
  ((((Substitution.projection n).thenDo (Substitution.projection (n+1))).thenDo
      (Substitution.projection (n+2))).thenDo (Substitution.projection (n+3))).thenDo
      (Substitution.projection (n+4))

private theorem projection_typed : TypedSubstitution Γ (beforeProof Γ) (baseProjection n) :=
  let formed := Formed.universeForm base
  ((((TypedSubstitution.project formed).compose (.project (formed.weaken formed))).compose
      (.project (identityHypothesis_formed base formed))).compose (.project (first_formed base))).compose
      (.project (second_formed base))

def leftEndpoint (n : Nat) : Sub (n+2) (n+6) :=
  (((baseProjection n).snoc (lower n)).snoc (leftValue n)).thenDo (Substitution.projection (n+5))

def rightEndpoint (n : Nat) : Sub (n+2) (n+6) :=
  (((baseProjection n).snoc (upper n)).snoc (rightValue n)).thenDo (Substitution.projection (n+5))

private theorem addEndpoint {Δ : Context m} {map : Sub n m} {code value : Term m}
    (named : TypedSubstitution Γ Δ map)
    (codeAt : HasTerm Δ code universeType) (valueAt : HasTerm Δ value (decode code)) :
    TypedSubstitution (endpoint Γ) Δ ((map.snoc code).snoc value) := by
  have first := named.pair (.universeForm base) (by simpa only [substitute_universe] using codeAt)
  have second : HasTerm Δ value ((decode (newest n)).substitute (map.snoc code)) := by
    rw [substitute_decode]
    exact valueAt
  exact first.pair (endpoint_family base) second

theorem leftEndpoint_typed : TypedSubstitution (endpoint Γ) (pathContext Γ) (leftEndpoint n) :=
  (addEndpoint base (projection_typed base) (lower_typed base) (left_typed base)).compose
    (.project (proofFamily_formed base))

theorem rightEndpoint_typed : TypedSubstitution (endpoint Γ) (pathContext Γ) (rightEndpoint n) :=
  (addEndpoint base (projection_typed base) (upper_typed base) (right_typed base)).compose
    (.project (proofFamily_formed base))

end Telescope

section Diagonal

def diagonalCodes (n : Nat) : Sub (n+3) (n+2) :=
  (HoTTRaw.identityDiagonal (universeType : Ty n)).thenDo (Substitution.projection (n+1))

def diagonalPrefix (n : Nat) : Sub (n+5) (n+2) :=
  ((diagonalCodes n).snoc (newest (n+1))).snoc (newest (n+1))

def diagonalCode (n : Nat) : Term (n+2) := weaken (newest n)

def diagonal (n : Nat) : Sub (n+6) (n+2) :=
  (diagonalPrefix n).snoc (HoTTRaw.refl (decode (diagonalCode n)) (newest (n+1)))

/-- The raw diagonal selects both whole endpoints as the original
    two-field identity substitution. -/
theorem diagonal_endpoints (n : Nat) :
    (leftEndpoint n).thenDo (diagonal n) = Expr.var ∧
      (rightEndpoint n).thenDo (diagonal n) = Expr.var := by
  constructor <;> funext address
  all_goals
    refine Fin.cases rfl ?_ address
    intro first
    exact Fin.cases rfl (fun _ => rfl) first

theorem diagonal_last (n : Nat) :
    (proofFamily n).substitute (diagonalPrefix n) =
      HoTTRaw.identity (decode (diagonalCode n))
        (transport (diagonalCode n) (diagonalCode n) (HoTTRaw.refl universeType (diagonalCode n)) (newest (n+1)))
        (newest (n+1)) := by
  unfold proofFamily
  rw [substitute_identityType, substitute_decode, transport_substitute]
  have pathRead : (originalLine n).substitute (diagonalPrefix n) =
      HoTTRaw.refl universeType (diagonalCode n) := by
    unfold originalLine diagonalPrefix
    rw [weaken_snoc, weaken_snoc]
    change (HoTTRaw.refl (weaken universeType) (newest n)).substitute (Substitution.projection (n+1)) = _
    rw [substitute_projection, ← substitute_projection (HoTTRaw.refl (weaken universeType) (newest n)),
      HoTTRaw.substitute_refl, substitute_projection, substitute_projection, weaken_universe, weaken_universe]
    rfl
  rw [pathRead]
  rfl

variable {Γ : Context n} (base : WellFormed Γ)
include base

private theorem diagonal_code_at : HasTerm (endpoint Γ) (diagonalCode n) universeType := by
  have prior : HasTerm (Γ.snoc universeType) (newest n) (weaken universeType) :=
    .var 0 (.snoc base (.universeForm base))
  simpa only [endpoint, diagonalCode, weaken_universe] using prior.weaken (endpoint_family base)

private theorem diagonal_member_at : HasTerm (endpoint Γ) (newest (n+1)) (decode (diagonalCode n)) := by
  rw [diagonalCode, ← weaken_decode]
  exact .var 0 (endpoint_formed base)

/-- All components of the reflexivity tuple before the final proof
    check in the original typing judgment. -/
theorem diagonalPrefix_typed : TypedSubstitution (beforeProof Γ) (endpoint Γ) (diagonalPrefix n) := by
  have codes : TypedSubstitution (identityContext Γ universeType) (endpoint Γ) (diagonalCodes n) :=
    (identityDiagonal_typed base (.universeForm base)).compose (.project (endpoint_family base))
  have first : HasTerm (endpoint Γ) (newest (n+1)) ((firstFamily n).substitute (diagonalCodes n)) := by
    rw [firstFamily, substitute_decode]
    exact diagonal_member_at base
  have next : HasTerm (endpoint Γ) (newest (n+1)) ((secondFamily n).substitute ((diagonalCodes n).snoc (newest (n+1)))) := by
    rw [secondFamily, weaken_snoc, substitute_decode]
    exact diagonal_member_at base
  exact (codes.pair (first_formed base) first).pair (second_formed base) next

/-- This is the actual endpoint conversion needed for the final
    reflexivity component, as a composite of typed reductions. -/
theorem diagonal_transport_computes :
    TermEquality (endpoint Γ)
      (transport (diagonalCode n) (diagonalCode n) (HoTTRaw.refl universeType (diagonalCode n)) (newest (n+1)))
      (newest (n+1)) (decode (diagonalCode n)) := by
  have codeAt := diagonal_code_at base
  have valueAt := diagonal_member_at base
  obtain ⟨jAt, applyAt⟩ := transport_beta (endpoint_formed base) codeAt valueAt
  have inside := TermEquality.applyFunction (.decode codeAt)
    ((Formed.decode codeAt).weaken (.decode codeAt)) jAt.equality valueAt
  rw [HoTTRaw.weaken_termSection] at inside
  exact inside.trans applyAt.equality

/-- The final component of the raw diagonal is a checked reflexivity
    term at the result of the explicit endpoint computation. -/
theorem diagonal_reflexivity :
    HasTerm (endpoint Γ)
      (HoTTRaw.refl (decode (diagonalCode n)) (newest (n+1)))
      (HoTTRaw.identity (decode (diagonalCode n)) (newest (n+1)) (newest (n+1))) :=
  .refl (.decode (diagonal_code_at base)) (diagonal_member_at base)

/-- The complete written diagonal, including the final converted
    reflexivity term, checks in the original typed substitution judgment. -/
theorem diagonal_typed : TypedSubstitution (pathContext Γ) (endpoint Γ) (diagonal n) := by
  have conversion := TypeEquality.identityLeft (.decode (diagonal_code_at base))
    (diagonal_transport_computes base).symm (diagonal_member_at base)
  have last : HasTerm (endpoint Γ) (HoTTRaw.refl (decode (diagonalCode n)) (newest (n+1)))
      ((proofFamily n).substitute (diagonalPrefix n)) := by
    rw [diagonal_last]
    exact (diagonal_reflexivity base).convert conversion
  exact (diagonalPrefix_typed base).pair (proofFamily_formed base) last

end Diagonal

section Reindex

private theorem hypothesis_reindex (map : Sub n m) :
    (identityHypothesis (universeType : Ty n)).substitute (map.under 2) = identityHypothesis universeType := by
  rw [identityHypothesis, substitute_identityType]
  simp only [Substitution.under, HoTTRaw.weaken_lift, substitute_universe]
  rfl

theorem firstFamily_reindex (map : Sub n m) :
    (firstFamily n).substitute (map.under 3) = firstFamily m := by
  rw [firstFamily, substitute_decode]
  rfl

theorem secondFamily_reindex (map : Sub n m) :
    (secondFamily n).substitute (map.under 4) = secondFamily m := by
  rw [secondFamily]
  change (weaken (decode (rightCode n))).substitute (map.under 3).lift = _
  rw [HoTTRaw.weaken_lift, substitute_decode]
  rfl

/-- The actual dependent last declaration reindexes with the old
    parameters while preserving both transported endpoints and the proof. -/
theorem proofFamily_reindex (map : Sub n m) :
    (proofFamily n).substitute (map.under 5) = proofFamily m := by
  rw [proofFamily, substitute_identityType, substitute_decode, transport_substitute]
  rfl

private theorem codes_reindex {Γ : Context n} {Δ : Context m} {map : Sub n m}
    (source : WellFormed Γ) (target : WellFormed Δ) (checked : TypedSubstitution Γ Δ map) :
    TypedSubstitution (identityContext Γ universeType) (identityContext Δ universeType) (map.under 3) := by
  let oldU := Formed.universeForm source
  let newU := Formed.universeForm target
  have single := checked.lift target oldU
  rw [substitute_universe] at single
  have twice := single.lift (.snoc target newU) (oldU.weaken oldU)
  rw [HoTTRaw.weaken_lift, substitute_universe] at twice
  have third := twice.lift (.snoc (.snoc target newU) (newU.weaken newU)) (identityHypothesis_formed source oldU)
  have formed := hypothesis_reindex map
  change (identityHypothesis (universeType : Ty n)).substitute map.lift.lift = identityHypothesis universeType at formed
  rw [formed] at third
  exact third

/-- All six declarations of the concrete dependent path telescope
    lift a simultaneously typed change of the earlier prefix. -/
theorem pathContext_reindex {Γ : Context n} {Δ : Context m} {map : Sub n m}
    (source : WellFormed Γ) (target : WellFormed Δ) (checked : TypedSubstitution Γ Δ map) :
    TypedSubstitution (pathContext Γ) (pathContext Δ) (map.under 6) := by
  have first := (codes_reindex source target checked).lift
    (identityContext_formed target (.universeForm target)) (first_formed source)
  rw [firstFamily_reindex] at first
  have second := first.lift
    (.snoc (identityContext_formed target (.universeForm target)) (first_formed target)) (second_formed source)
  have reindexSecond := secondFamily_reindex map
  change (secondFamily n).substitute (map.under 3).lift = secondFamily m at reindexSecond
  rw [reindexSecond] at second
  have last := second.lift (beforeProof_formed target) (proofFamily_formed source)
  have reindexLast := proofFamily_reindex map
  change (proofFamily n).substitute (map.under 3).lift.lift = proofFamily m at reindexLast
  rw [reindexLast] at last
  exact last

end Reindex

end SyntacticCwF.HoTTJudgments.DependentIdentity
