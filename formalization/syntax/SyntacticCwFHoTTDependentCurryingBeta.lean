import SyntacticCwFHoTTDependentCurrying
import SyntacticCwFHoTTApplicationSpineEquality
import SyntacticCwFHoTTDependentIdentity

namespace SyntacticCwF.HoTTJudgments.DependentCurrying

open HoTTRaw (Sub Term Ty apply lambda pi)
open RawBinders (Expr Substitution)
open DependentIdentity (substitute_lambda)

variable {n m : Nat}

private theorem sectionLift (map : Sub n m) (value : Term m) :
    map.lift.thenDo (Substitution.termSection value) = map.snoc value := by
  funext address
  exact Fin.cases rfl (fun earlier => HoTTRaw.weaken_termSection (map earlier) value) address

private theorem sectionLiftTwice (map : Sub n m) (value : Term m) :
    (map.under 2).thenDo (Substitution.termSection value).lift = (map.snoc value).lift :=
  (Substitution.lift_thenDo map.lift (Substitution.termSection value)).symm.trans
    (congrArg Substitution.lift (sectionLift map value))

theorem abstract_substitute (A : Ty n) (B : Ty (n+1)) (C : Ty (n+2)) (D : Ty (n+3))
    (branch : Term (n+3)) (map : Sub n m) :
    (abstract A B C D branch).substitute map =
      abstract (A.substitute map) (B.substitute map.lift) (C.substitute (map.under 2)) (D.substitute (map.under 3))
        (branch.substitute (map.under 3)) := by
  unfold abstract
  rw [substitute_lambda, HoTTRaw.substitute_pi, HoTTRaw.substitute_pi, substitute_lambda,
    HoTTRaw.substitute_pi, substitute_lambda]
  rfl

section Consume

variable {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {C : Ty (n+2)} {D : Ty (n+3)}
  (base : WellFormed Γ) (first : Formed Γ A) (second : Formed (Γ.snoc A) B)
  (third : Formed ((Γ.snoc A).snoc B) C) (result : Formed (((Γ.snoc A).snoc B).snoc C) D)
  {a b c : Term n}
  (atA : HasTerm Γ a A) (atB : HasTerm Γ b (B.substitute (Substitution.termSection a)))
  (atC : HasTerm Γ c (C.substitute (sumArguments a b)))

private abbrev one := Substitution.termSection a
private abbrev two := sumArguments a b
private abbrev three := identityArguments a b c
private abbrev B1 := B.substitute (one (a := a))
private abbrev C1 := C.substitute (one (a := a)).lift
private abbrev D1 := D.substitute ((one (a := a)).under 2)
private abbrev C2 := C.substitute (two (a := a) (b := b))
private abbrev D2 := D.substitute (two (a := a) (b := b)).lift

private theorem firstResult :
    (pi B (pi C D)).substitute (one (a := a)) = pi (B1 (a := a) (B := B))
      (pi (C1 (a := a) (C := C)) (D1 (a := a) (D := D))) := by
  rw [HoTTRaw.substitute_pi, HoTTRaw.substitute_pi]
  rfl

private theorem secondResult :
    (pi (C1 (a := a) (C := C)) (D1 (a := a) (D := D))).substitute (Substitution.termSection b) =
      pi (C2 (a := a) (b := b) (C := C)) (D2 (a := a) (b := b) (D := D)) := by
  rw [HoTTRaw.substitute_pi, Expr.substitute_comp, Expr.substitute_comp,
    sectionLift (one (a := a)) b]
  change pi (C2 (a := a) (b := b) (C := C))
    (D.substitute (((one (a := a)).under 2).thenDo (Substitution.termSection b).lift)) = _
  rw [sectionLiftTwice]
  rfl

private theorem thirdResult :
    (D2 (a := a) (b := b) (D := D)).substitute (Substitution.termSection c) =
      D.substitute (three (a := a) (b := b) (c := c)) := by
  rw [Expr.substitute_comp, sectionLift (two (a := a) (b := b)) c]
  rfl

include base first second third result atA atB atC in
/-- Whole equality of the curried function gives equality after the
    three original dependent applications with fixed arguments. -/
theorem consume_congruent {f g : Term n} (same : TermEquality Γ f g (family A B C D)) :
    TermEquality Γ (consume A B C D f a b c) (consume A B C D g a b c)
      (D.substitute (identityArguments a b c)) := by
  let oneTyped := TypedSubstitution.termSection base first atA
  let twoTyped := oneTyped.pair second atB
  let oneMore := oneTyped.lift base second
  let twoMore := twoTyped.lift base third
  have firstEq := same.applyFunction first (.pi second (.pi third result)) atA
  rw [firstResult (B := B) (C := C) (D := D)] at firstEq
  have secondType := (Formed.pi third result).substitute oneMore
  rw [HoTTRaw.substitute_pi] at secondType
  have secondEq := firstEq.applyFunction (second.substitute oneTyped) secondType atB
  have lastResult := secondResult (a := a) (b := b) (C := C) (D := D)
  change TermEquality Γ _ _
    ((pi (C1 (a := a) (C := C)) (D1 (a := a) (D := D))).substitute (Substitution.termSection b)) at secondEq
  rw [lastResult] at secondEq
  have thirdEq := secondEq.applyFunction (third.substitute twoTyped) (result.substitute twoMore) atC
  change TermEquality Γ _ _ ((D2 (a := a) (b := b) (D := D)).substitute (Substitution.termSection c)) at thirdEq
  rw [thirdResult (a := a) (b := b) (c := c) (D := D)] at thirdEq
  exact thirdEq

include base first second third result atA atB atC in
/-- The three actual λ contractions thread the dependent annotations
    through the same simultaneous tuple used by consumption. -/
theorem consume_beta {branch : Term (n+3)} (method : HasTerm (((Γ.snoc A).snoc B).snoc C) branch D) :
    TermEquality Γ (consume A B C D (abstract A B C D branch) a b c)
      (branch.substitute (identityArguments a b c)) (D.substitute (identityArguments a b c)) := by
  let oneTyped := TypedSubstitution.termSection base first atA
  let twoTyped := oneTyped.pair second atB
  let oneMore := oneTyped.lift base second
  let twoMore := twoTyped.lift base third
  let B1Form := second.substitute oneTyped
  let C1Form := third.substitute oneMore
  let withB1 := WellFormed.snoc base B1Form
  let oneLast := oneMore.lift withB1 third
  let D1Form := result.substitute oneLast
  let C2Form := third.substitute twoTyped
  let D2Form := result.substitute twoMore
  let afterOne := branch.substitute ((one (a := a)).under 2)
  let afterTwo := branch.substitute (two (a := a) (b := b)).lift
  have betaFirst := (pi_beta base first (.pi second (.pi third result))
    (.lambda second (.pi third result) (.lambda third result method)) atA).equality
  have readFirst :
      (lambda B (pi C D) (lambda C D branch)).substitute (one (a := a)) =
        lambda (B1 (a := a) (B := B)) (pi (C1 (a := a) (C := C)) (D1 (a := a) (D := D)))
          (lambda (C1 (a := a) (C := C)) (D1 (a := a) (D := D)) afterOne) := by
    rw [substitute_lambda, HoTTRaw.substitute_pi, substitute_lambda]
    rfl
  rw [firstResult (B := B) (C := C) (D := D), readFirst] at betaFirst
  have throughSecond := TermEquality.applyFunction B1Form (.pi C1Form D1Form) betaFirst atB
  have readSecondType := secondResult (a := a) (b := b) (C := C) (D := D)
  change TermEquality Γ _ _
    ((pi (C1 (a := a) (C := C)) (D1 (a := a) (D := D))).substitute (Substitution.termSection b)) at throughSecond
  rw [readSecondType] at throughSecond
  have throughThird := TermEquality.applyFunction C2Form D2Form throughSecond atC
  change TermEquality Γ _ _ ((D2 (a := a) (b := b) (D := D)).substitute (Substitution.termSection c)) at throughThird
  rw [thirdResult (a := a) (b := b) (c := c) (D := D)] at throughThird
  have betaSecond := (pi_beta base B1Form (.pi C1Form D1Form) (.lambda C1Form D1Form (method.substitute oneLast)) atB).equality
  have readSecond :
      (lambda (C1 (a := a) (C := C)) (D1 (a := a) (D := D)) afterOne).substitute (Substitution.termSection b) =
        lambda (C2 (a := a) (b := b) (C := C)) (D2 (a := a) (b := b) (D := D)) afterTwo := by
    rw [substitute_lambda, Expr.substitute_comp, Expr.substitute_comp, sectionLift (one (a := a)) b]
    change lambda (C2 (a := a) (b := b) (C := C))
      (D.substitute (((one (a := a)).under 2).thenDo (Substitution.termSection b).lift))
      ((branch.substitute ((one (a := a)).under 2)).substitute (Substitution.termSection b).lift) = _
    rw [Expr.substitute_comp, sectionLiftTwice]
    rfl
  change TermEquality Γ _ ((lambda (C1 (a := a) (C := C)) (D1 (a := a) (D := D)) afterOne).substitute (Substitution.termSection b))
    ((pi (C1 (a := a) (C := C)) (D1 (a := a) (D := D))).substitute (Substitution.termSection b)) at betaSecond
  rw [readSecondType, readSecond] at betaSecond
  have secondThroughThird := TermEquality.applyFunction C2Form D2Form betaSecond atC
  change TermEquality Γ _ _ ((D2 (a := a) (b := b) (D := D)).substitute (Substitution.termSection c)) at secondThroughThird
  rw [thirdResult (a := a) (b := b) (c := c) (D := D)] at secondThroughThird
  have betaThird := (pi_beta base C2Form D2Form (method.substitute twoMore) atC).equality
  have readThird : afterTwo.substitute (Substitution.termSection c) = branch.substitute (identityArguments a b c) := by
    change (branch.substitute (two (a := a) (b := b)).lift).substitute (Substitution.termSection c) = _
    rw [Expr.substitute_comp, sectionLift (two (a := a) (b := b)) c]
    rfl
  change TermEquality Γ _ (afterTwo.substitute (Substitution.termSection c))
    ((D2 (a := a) (b := b) (D := D)).substitute (Substitution.termSection c)) at betaThird
  rw [thirdResult (a := a) (b := b) (c := c) (D := D), readThird] at betaThird
  exact throughThird.trans (secondThroughThird.trans betaThird)

end Consume

section GenericVariables

variable {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {C : Ty (n+2)} {D : Ty (n+3)}
  (base : WellFormed Γ) (first : Formed Γ A) (second : Formed (Γ.snoc A) B)
  (third : Formed ((Γ.snoc A).snoc B) C) (result : Formed (((Γ.snoc A).snoc B).snoc C) D)

private abbrev Extended := (((Γ.snoc A).snoc B).snoc C)

include base first second third result in
private theorem consumeVariables_laws :
    (∀ {f g : Term n}, TermEquality Γ f g (family A B C D) →
      TermEquality (Extended (Γ := Γ) (A := A) (B := B) (C := C)) (consumeVariables A B C D f)
        (consumeVariables A B C D g) D) ∧
    (∀ {branch : Term (n+3)}, HasTerm (Extended (Γ := Γ) (A := A) (B := B) (C := C)) branch D →
      TermEquality (Extended (Γ := Γ) (A := A) (B := B) (C := C))
        (consumeVariables A B C D (abstract A B C D branch)) branch D) := by
  let map := prefixProjection n
  let target := Extended (Γ := Γ) (A := A) (B := B) (C := C)
  have targetForm : WellFormed target := .snoc (.snoc (.snoc base first) second) third
  have typed : TypedSubstitution Γ target map :=
    ((TypedSubstitution.project first).compose (.project second)).compose (.project third)
  let typedOne := typed.lift targetForm first
  let oneForm := targetForm.snoc (first.substitute typed)
  let typedTwo := typedOne.lift oneForm second
  let twoForm := oneForm.snoc (second.substitute typedOne)
  let typedThree := typedTwo.lift twoForm third
  have atFirst : HasTerm target (leftVariable n) (A.substitute map) := by
    change HasTerm target (leftVariable n)
      (A.substitute (((Substitution.projection n).thenDo (Substitution.projection (n+1))).thenDo (Substitution.projection (n+2))))
    rw [← Expr.substitute_comp, ← Expr.substitute_comp, substitute_projection, substitute_projection, substitute_projection]
    exact .var _ targetForm
  have atNext : HasTerm target (middleVariable n) ((B.substitute map.lift).substitute (Substitution.termSection (leftVariable n))) := by
    have coordinates : map.lift.thenDo (Substitution.termSection (leftVariable n)) =
        (Substitution.projection (n+1)).thenDo (Substitution.projection (n+2)) :=
      funext fun address => Fin.cases rfl (fun _ => rfl) address
    rw [Expr.substitute_comp, coordinates, ← Expr.substitute_comp, substitute_projection, substitute_projection]
    exact .var _ targetForm
  have atLast : HasTerm target (rightVariable n) ((C.substitute (map.under 2)).substitute (sumArguments (leftVariable n) (middleVariable n))) := by
    have coordinates : (map.under 2).thenDo (sumArguments (leftVariable n) (middleVariable n)) = Substitution.projection (n+2) :=
      funext fun address => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) address
    rw [Expr.substitute_comp, coordinates, substitute_projection]
    exact .var _ targetForm
  let finalTuple := identityArguments (leftVariable n) (middleVariable n) (rightVariable n)
  have coordinates : (map.under 3).thenDo finalTuple = Expr.var :=
    funext fun address => Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j) address
  have restored {kind : RawBinders.Kind} (E : RawBinders.Expr HoTTRaw.signature (n+3) kind) :
      (E.substitute (map.under 3)).substitute finalTuple = E := by
    rw [Expr.substitute_comp, coordinates, Expr.substitute_identity]
  let newFirst := first.substitute typed
  let newNext := second.substitute typedOne
  let newLast := third.substitute typedTwo
  let newResult := result.substitute typedThree
  constructor
  · intro f g same
    have lifted := same.substitute typed
    rw [family_substitute] at lifted
    have evaluated := consume_congruent targetForm newFirst newNext newLast newResult atFirst atNext atLast lifted
    change TermEquality target _ _ ((D.substitute (map.under 3)).substitute finalTuple) at evaluated
    rw [restored] at evaluated
    exact evaluated
  · intro method checked
    have evaluated := consume_beta targetForm newFirst newNext newLast newResult atFirst atNext atLast
      (checked.substitute typedThree)
    change TermEquality target _ ((method.substitute (map.under 3)).substitute finalTuple)
      ((D.substitute (map.under 3)).substitute finalTuple) at evaluated
    rw [restored, restored] at evaluated
    change TermEquality target
      (consume (A.substitute map) (B.substitute map.lift) (C.substitute (map.under 2))
        (D.substitute (map.under 3)) ((abstract A B C D method).substitute map)
        (leftVariable n) (middleVariable n) (rightVariable n)) method D
    rw [abstract_substitute]
    exact evaluated

include base first second third result in
/-- Equality of functions is preserved by consumption at the exact
    three generic variables of their original dependent telescope. -/
theorem consumeVariables_congruent {f g : Term n} (same : TermEquality Γ f g (family A B C D)) :
    TermEquality (((Γ.snoc A).snoc B).snoc C) (consumeVariables A B C D f) (consumeVariables A B C D g) D :=
  (consumeVariables_laws base first second third result).1 same

include base first second third result in
/-- Abstracting a written body and consuming on the same three
    generic names computes to that literal body at its original type. -/
theorem consumeVariables_beta {branch : Term (n+3)}
    (method : HasTerm (((Γ.snoc A).snoc B).snoc C) branch D) :
    TermEquality (((Γ.snoc A).snoc B).snoc C)
      (consumeVariables A B C D (abstract A B C D branch)) branch D :=
  (consumeVariables_laws base first second third result).2 method

end GenericVariables
end SyntacticCwF.HoTTJudgments.DependentCurrying
