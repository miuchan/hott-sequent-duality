import SyntacticCwFHoTTJudgmentalContractibleDisplay
import SyntacticCwFHoTTIdentityEquivalence

namespace SyntacticCwF.HoTTJudgments.RightSingleton

open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)
open HoTTEquivalence (pairedTerm_substitute contractionMotive contractionMotive_formed)

variable {n m : Nat} {Γ : Context n}

/-- The original right based identity declaration under the variable. -/
def fibre (A : Ty n) (a : Term n) : Ty (n+1) :=
  HoTTRaw.identity (weaken A) (weaken a) (.var 0)

/-- The one-family presentation of the two based path declarations. -/
def type (A : Ty n) (a : Term n) : Ty n := HoTTRaw.sigma A (fibre A a)

theorem fibre_formed {A : Ty n} {a : Term n} (formed : Formed Γ A) (point : HasTerm Γ a A) :
    Formed (Γ.snoc A) (fibre A a) :=
  .identity (formed.weaken formed) (point.weaken formed) (.var 0 (.snoc (HoTTSequent.formed_context formed) formed))

theorem type_formed {A : Ty n} {a : Term n} (formed : Formed Γ A) (point : HasTerm Γ a A) :
    Formed Γ (type A a) :=
  .sigma formed (fibre_formed formed point)

/-- Substitution under the second field retains the actual bound
    endpoint variable and reindexes the fixed first endpoint. -/
theorem fibre_substitute (A : Ty n) (a : Term n) (map : Sub n m) :
    (fibre A a).substitute map.lift = fibre (A.substitute map) (a.substitute map) := by
  unfold fibre
  rw [substitute_identityType, HoTTRaw.weaken_lift, HoTTRaw.weaken_lift]
  rfl

theorem fibre_section (A : Ty n) (a b : Term n) :
    (fibre A a).substitute (Substitution.termSection b) = HoTTRaw.identity A a b := by
  unfold fibre
  rw [substitute_identityType, HoTTRaw.weaken_termSection, HoTTRaw.weaken_termSection]
  rfl

theorem type_substitute (A : Ty n) (a : Term n) (map : Sub n m) :
    (type A a).substitute map = type (A.substitute map) (a.substitute map) := by
  unfold type
  have reads : (fibre A a).substitute (map.under 1) = fibre (A.substitute map) (a.substitute map) :=
    fibre_substitute A a map
  rw [HoTTRaw.substitute_sigma, reads]

/-- The actual pair of the second endpoint and its path. -/
def point (A : Ty n) (a b p : Term n) : Term n :=
  HoTTRaw.pair A (fibre A a) b p

def centre (A : Ty n) (a : Term n) : Term n := point A a a (HoTTRaw.refl A a)

theorem point_typed {A : Ty n} {a b p : Term n} (formed : Formed Γ A)
    (first : HasTerm Γ a A) (second : HasTerm Γ b A) (proof : HasTerm Γ p (HoTTRaw.identity A a b)) :
    HasTerm Γ (point A a b p) (type A a) := by
  refine .pair formed (fibre_formed formed first) second ?_
  rw [fibre_section]
  exact proof

theorem centre_typed {A : Ty n} {a : Term n} (formed : Formed Γ A) (first : HasTerm Γ a A) :
    HasTerm Γ (centre A a) (type A a) :=
  point_typed formed first first (.refl formed first)

theorem point_substitute (A : Ty n) (a b p : Term n) (map : Sub n m) :
    (point A a b p).substitute map = point (A.substitute map) (a.substitute map) (b.substitute map) (p.substitute map) := by
  unfold point
  rw [pairedTerm_substitute, fibre_substitute]

theorem centre_substitute (A : Ty n) (a : Term n) (map : Sub n m) :
    (centre A a).substitute map = centre (A.substitute map) (a.substitute map) := by
  unfold centre
  rw [point_substitute, HoTTRaw.substitute_refl]

/-- The motive reads both endpoint variables and the entire identity
    proof in the original three-entry context. -/
def pairPath (A : Ty n) (x y p : Term n) : Ty n :=
  HoTTRaw.identity (type A x) (centre A x) (point A x y p)

theorem pairPath_substitute (A : Ty n) (x y p : Term n) (map : Sub n m) :
    (pairPath A x y p).substitute map =
      pairPath (A.substitute map) (x.substitute map) (y.substitute map) (p.substitute map) := by
  unfold pairPath
  rw [substitute_identityType, type_substitute, centre_substitute, point_substitute]

def motive (A : Ty n) : Ty (n+3) :=
  pairPath (weaken (weaken (weaken A))) (.var (0 : Fin (n+1)).succ.succ) (.var (0 : Fin (n+2)).succ) (newest (n+2))

theorem motive_formed {A : Ty n} (formed : Formed Γ A) : Formed (identityContext Γ A) (motive A) := by
  let Θ := identityContext Γ A
  let AAt := weaken (weaken (weaken A))
  let x : Term (n+3) := .var (0 : Fin (n+1)).succ.succ
  let y : Term (n+3) := .var (0 : Fin (n+2)).succ
  have contextAt : WellFormed Θ := identityContext_formed (HoTTSequent.formed_context formed) formed
  have xAt : HasTerm Θ x AAt := .var (0 : Fin (n+1)).succ.succ contextAt
  have yAt : HasTerm Θ y AAt := .var (0 : Fin (n+2)).succ contextAt
  have pAt : HasTerm Θ (newest (n+2)) (HoTTRaw.identity AAt x y) := by
    have path : HasTerm Θ (newest (n+2)) (weaken (identityHypothesis A)) := .var 0 contextAt
    unfold identityHypothesis at path
    rw [weaken_identityType] at path
    exact path
  exact .identity (type_formed xAt.type_formed xAt) (centre_typed xAt.type_formed xAt)
    (point_typed xAt.type_formed xAt yAt pAt)

theorem motive_arguments (A : Ty n) (x y p : Term n) :
    (motive A).substitute (identityArguments x y p) = pairPath A x y p := by
  unfold motive identityArguments
  rw [pairPath_substitute, weaken_snoc, weaken_snoc, weaken_snoc, Expr.substitute_identity]
  rfl

theorem motive_diagonal (A : Ty n) :
    (motive A).substitute (HoTTRaw.identityDiagonal A) =
    HoTTRaw.identity (type (weaken A) (newest n)) (centre (weaken A) (newest n)) (centre (weaken A) (newest n)) := by
  have oldRead : (weaken (weaken (weaken A))).substitute (HoTTRaw.identityDiagonal A) = weaken A := by
    let earlier := Substitution.projection (S := signature) n
    change (weaken (weaken (weaken A))).substitute
      (((earlier.snoc (newest n)).snoc (newest n)).snoc (HoTTRaw.refl (weaken A) (newest n))) = _
    rw [weaken_snoc, weaken_snoc, weaken_snoc, substitute_projection]
  unfold motive
  rw [pairPath_substitute, oldRead]
  rfl

/-- The checked pair contraction is a single actual use of dependent J. -/
def contractPair (A : Ty n) (a b p : Term n) : Term n :=
  HoTTRaw.j A (motive A) (HoTTRaw.refl (type (weaken A) (newest n)) (centre (weaken A) (newest n))) a b p

theorem contractPair_typed {A : Ty n} {a b p : Term n} (formed : Formed Γ A)
    (first : HasTerm Γ a A) (second : HasTerm Γ b A) (proof : HasTerm Γ p (HoTTRaw.identity A a b)) :
    HasTerm Γ (contractPair A a b p) (pairPath A a b p) := by
  have latest : HasTerm (Γ.snoc A) (newest n) (weaken A) := .var 0 (.snoc (HoTTSequent.formed_context formed) formed)
  have centreAt := centre_typed (formed.weaken formed) latest
  have branch : HasTerm (Γ.snoc A) (HoTTRaw.refl (type (weaken A) (newest n)) (centre (weaken A) (newest n)))
      ((motive A).substitute (HoTTRaw.identityDiagonal A)) := by
    rw [motive_diagonal]
    exact .refl centreAt.type_formed centreAt
  have checked := HasTerm.j formed (motive_formed formed) branch first second proof
  rw [motive_arguments] at checked
  exact checked

private abbrev doubleProjection (n : Nat) : Sub n (n+2) :=
  (Substitution.projection n).thenDo (Substitution.projection (n+1))

private theorem doubleProjection_reads {kind : RawBinders.Kind} (expression : Expr signature n kind) :
    expression.substitute (doubleProjection n) = weaken (weaken expression) := by
  rw [← Expr.substitute_comp, substitute_projection, substitute_projection]

private def branch (A : Ty n) (a : Term n) : Term (n+2) :=
  contractPair (weaken (weaken A)) (weaken (weaken a)) (.var (0 : Fin (n+1)).succ) (newest (n+1))

private theorem branch_reads (A : Ty n) (a : Term n) :
    (contractionMotive (type A a) (centre A a)).substitute (sumBranchMap A (fibre A a)) =
    pairPath (weaken (weaken A)) (weaken (weaken a)) (.var (0 : Fin (n+1)).succ) (newest (n+1)) := by
  let older := doubleProjection n
  let b : Term (n+2) := .var (0 : Fin (n+1)).succ
  let p : Term (n+2) := newest (n+1)
  let tuple := older.snoc (HoTTRaw.pair (A.substitute older) ((fibre A a).substitute older.lift) b p)
  change (contractionMotive (type A a) (centre A a)).substitute tuple = _
  have familyRead : (fibre A a).substitute older.lift =
      fibre (weaken (weaken A)) (weaken (weaken a)) := by
    rw [fibre_substitute, doubleProjection_reads, doubleProjection_reads]
  unfold contractionMotive pairPath point
  rw [substitute_identityType, weaken_snoc, weaken_snoc, type_substitute, centre_substitute, doubleProjection_reads, doubleProjection_reads]
  change HoTTRaw.identity (type (weaken (weaken A)) (weaken (weaken a)))
    (centre (weaken (weaken A)) (weaken (weaken a)))
    (HoTTRaw.pair (A.substitute older) ((fibre A a).substitute older.lift) b p) = _
  rw [familyRead, doubleProjection_reads]

private theorem branch_typed {A : Ty n} {a : Term n} (formed : Formed Γ A) (first : HasTerm Γ a A) :
    HasTerm ((Γ.snoc A).snoc (fibre A a)) (branch A a)
      ((contractionMotive (type A a) (centre A a)).substitute (sumBranchMap A (fibre A a))) := by
  let Θ := (Γ.snoc A).snoc (fibre A a)
  let AAt := weaken (weaken A)
  let b : Term (n+2) := .var (0 : Fin (n+1)).succ
  let p : Term (n+2) := newest (n+1)
  let aAt := weaken (weaken a)
  have body := fibre_formed formed first
  have contextAt : WellFormed Θ := .snoc (.snoc (HoTTSequent.formed_context formed) formed) body
  have bAt : HasTerm Θ b AAt := .var (0 : Fin (n+1)).succ contextAt
  have firstAt : HasTerm Θ aAt AAt := (first.weaken formed).weaken body
  have proofType : weaken (fibre A a) = HoTTRaw.identity AAt aAt b := by
    unfold fibre
    rw [weaken_identityType]
    rfl
  have proofAt : HasTerm Θ p (HoTTRaw.identity AAt aAt b) := by
    rw [← proofType]
    exact .var 0 contextAt
  rw [branch_reads]
  exact contractPair_typed bAt.type_formed firstAt bAt proofAt

/-- Apply the J branch by sum elimination to a fresh singleton member. -/
def contract (A : Ty n) (a : Term n) : Term (n+1) :=
  HoTTSequent.sigmaHeadTerm A (fibre A a) (contractionMotive (type A a) (centre A a)) (branch A a)

theorem contract_typed {A : Ty n} {a : Term n} (formed : Formed Γ A) (first : HasTerm Γ a A) :
    HasTerm (Γ.snoc (type A a)) (contract A a) (contractionMotive (type A a) (centre A a)) :=
  (HoTTSequent.sigmaHead (HoTTSequent.formed_context formed) formed (fibre_formed formed first)
    (contractionMotive_formed (type_formed formed first) (centre_typed formed first)) (branch_typed formed first)).checked

end SyntacticCwF.HoTTJudgments.RightSingleton

namespace SyntacticCwF.HoTTComprehension.Judgmental.RightSingleton

open HoTTJudgments.RightSingleton (type type_formed centre centre_typed contract contract_typed)
open RawBinders (Substitution)

variable {Γ : TelescopeContext}

/-- The written one-family presentation over the original base. -/
def family (A : TypeAt Γ) (a : TermAt A) : TypeAt Γ :=
  ⟨type A.val a.val, type_formed A.property a.property⟩

/-- The typed right singleton carries a centre and a contraction that
    satisfy the display criterion under arbitrary quotient reindexing. -/
def contraction (A : TypeAt Γ) (a : TermAt A) : DisplayContraction (family A a) := by
  let B := family A a
  let zero : TermAt B := ⟨centre A.val a.val, centre_typed A.property a.property⟩
  refine ⟨zero, ⟨contract A.val a.val, ?_⟩⟩
  change HoTTJudgments.HasTerm (extend B).written (contract A.val a.val)
    (HoTTRaw.identity (B.val.substitute (Substitution.projection Γ.size))
      (zero.val.substitute (Substitution.projection Γ.size)) (.var 0))
  rw [HoTTJudgments.substitute_projection B.val, HoTTJudgments.substitute_projection zero.val]
  exact contract_typed A.property a.property

end SyntacticCwF.HoTTComprehension.Judgmental.RightSingleton
