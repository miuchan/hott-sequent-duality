import SyntacticCwFHoTTBetaSubstitution

namespace SyntacticCwF.HoTTJudgments.DependentCurrying

open HoTTRaw (Sub Term Ty apply lambda pi signature)
open RawBinders (Arguments Expr Kind Substitution)

variable {n m : Nat}

/-- Abstract the residual second path telescope in its declaration order. -/
def family (A : Ty n) (B : Ty (n+1)) (C : Ty (n+2)) (D : Ty (n+3)) : Ty n := pi A (pi B (pi C D))

def abstract (A : Ty n) (B : Ty (n+1)) (C : Ty (n+2)) (D : Ty (n+3)) (branch : Term (n+3)) : Term n :=
  lambda A (pi B (pi C D)) (lambda B (pi C D) (lambda C D branch))

theorem family_formed {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {C : Ty (n+2)} {D : Ty (n+3)}
    (first : Formed Γ A) (second : Formed (Γ.snoc A) B) (third : Formed ((Γ.snoc A).snoc B) C)
    (result : Formed (((Γ.snoc A).snoc B).snoc C) D) : Formed Γ (family A B C D) :=
  .pi first (.pi second (.pi third result))

theorem abstract_typed {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {C : Ty (n+2)} {D : Ty (n+3)} {branch : Term (n+3)}
    (first : Formed Γ A) (second : Formed (Γ.snoc A) B) (third : Formed ((Γ.snoc A).snoc B) C)
    (result : Formed (((Γ.snoc A).snoc B).snoc C) D) (method : HasTerm (((Γ.snoc A).snoc B).snoc C) branch D) :
    HasTerm Γ (abstract A B C D branch) (family A B C D) :=
  .lambda first (.pi second (.pi third result)) (.lambda second (.pi third result) (.lambda third result method))

theorem family_substitute (A : Ty n) (B : Ty (n+1)) (C : Ty (n+2)) (D : Ty (n+3)) (map : Sub n m) :
    (family A B C D).substitute map =
      family (A.substitute map) (B.substitute map.lift) (C.substitute (map.under 2)) (D.substitute (map.under 3)) := by
  unfold family
  rw [HoTTRaw.substitute_pi, HoTTRaw.substitute_pi, HoTTRaw.substitute_pi]
  rfl

private theorem lift_section (map : Sub n m) (value : Term m) :
    map.lift.thenDo (Substitution.termSection value) = map.snoc value := by
  funext address
  refine Fin.cases rfl (fun earlier => ?_) address
  exact HoTTRaw.weaken_termSection (map earlier) value

def consume (A : Ty n) (B : Ty (n+1)) (C : Ty (n+2)) (D : Ty (n+3)) (function first second third : Term n) : Term n :=
  let one := Substitution.termSection first
  let two := sumArguments first second
  let stageOne := apply A (pi B (pi C D)) function first
  let stageTwo := apply (B.substitute one) (pi (C.substitute one.lift) (D.substitute (one.under 2))) stageOne second
  apply (C.substitute two) (D.substitute two.lift) stageTwo third

private theorem apply_substitute (A : Ty n) (B : Ty (n+1)) (fn a : Term n) (map : Sub n m) :
    (apply A B fn a).substitute map = apply (A.substitute map) (B.substitute map.lift) (fn.substitute map) (a.substitute map) :=
  Arguments.substitute_node (S := signature) .apply (.cons A (.cons B (.cons fn (.cons a .nil)))) map

private theorem section_exchange_under (count : Nat) {kind : Kind} (body : Expr signature ((n+1)+count) kind)
    (argument : Term n) (map : Sub n m) :
    (body.substitute ((Substitution.termSection argument).under count)).substitute (map.under count) =
      (body.substitute (map.lift.under count)).substitute ((Substitution.termSection (argument.substitute map)).under count) := by
  rw [Expr.substitute_comp, Expr.substitute_comp, ← Substitution.under_thenDo, ← Substitution.under_thenDo,
    Substitution.section_exchange]

private theorem sum_exchange_under (count : Nat) {kind : Kind} (body : Expr signature ((n+2)+count) kind)
    (a b : Term n) (map : Sub n m) :
    (body.substitute ((sumArguments a b).under count)).substitute (map.under count) =
      (body.substitute ((map.under 2).under count)).substitute ((sumArguments (a.substitute map) (b.substitute map)).under count) := by
  rw [Expr.substitute_comp, Expr.substitute_comp, ← Substitution.under_thenDo, ← Substitution.under_thenDo,
    sumArguments_exchange]

theorem consume_substitute (A : Ty n) (B : Ty (n+1)) (C : Ty (n+2)) (D : Ty (n+3)) (f a b c : Term n) (map : Sub n m) :
    (consume A B C D f a b c).substitute map =
      consume (A.substitute map) (B.substitute map.lift) (C.substitute (map.under 2)) (D.substitute (map.under 3))
        (f.substitute map) (a.substitute map) (b.substitute map) (c.substitute map) := by
  let one := Substitution.termSection a
  let specialized := Substitution.termSection (a.substitute map)
  have firstBody : (pi B (pi C D)).substitute map.lift =
      pi (B.substitute map.lift) (pi (C.substitute (map.under 2)) (D.substitute (map.under 3))) := by
    rw [HoTTRaw.substitute_pi, HoTTRaw.substitute_pi]
    rfl
  have secondBody : (pi (C.substitute one.lift) (D.substitute (one.under 2))).substitute map.lift =
      pi ((C.substitute (map.under 2)).substitute specialized.lift)
        ((D.substitute (map.under 3)).substitute (specialized.under 2)) := by
    have cRead : (C.substitute one.lift).substitute map.lift =
        (C.substitute (map.under 2)).substitute specialized.lift := section_exchange_under 1 C a map
    have dRead : (D.substitute (one.under 2)).substitute (map.lift.under 1) =
        (D.substitute (map.under 3)).substitute (specialized.under 2) := section_exchange_under 2 D a map
    rw [HoTTRaw.substitute_pi]
    rw [cRead, dRead]
  have secondDomain : (B.substitute one).substitute map = (B.substitute map.lift).substitute specialized :=
    section_exchange_under 0 B a map
  have thirdDomain : (C.substitute (sumArguments a b)).substitute map =
      (C.substitute (map.under 2)).substitute (sumArguments (a.substitute map) (b.substitute map)) :=
    sum_exchange_under 0 C a b map
  have thirdBody : (D.substitute (sumArguments a b).lift).substitute map.lift =
      (D.substitute (map.under 3)).substitute (sumArguments (a.substitute map) (b.substitute map)).lift :=
    sum_exchange_under 1 D a b map
  unfold consume
  rw [apply_substitute, apply_substitute, apply_substitute, firstBody, secondBody, secondDomain, thirdDomain, thirdBody]

/-- Applying to the actual dependent tuple computes the result type by
    the one simultaneous substitution naming all three fields. -/
theorem consume_typed {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {C : Ty (n+2)} {D : Ty (n+3)}
    {function a b c : Term n} (base : WellFormed Γ)
    (first : Formed Γ A) (second : Formed (Γ.snoc A) B) (third : Formed ((Γ.snoc A).snoc B) C)
    (result : Formed (((Γ.snoc A).snoc B).snoc C) D) (fn : HasTerm Γ function (family A B C D))
    (firstAt : HasTerm Γ a A) (secondAt : HasTerm Γ b (B.substitute (Substitution.termSection a)))
    (thirdAt : HasTerm Γ c (C.substitute (sumArguments a b))) :
    HasTerm Γ (consume A B C D function a b c) (D.substitute (identityArguments a b c)) := by
  let one := Substitution.termSection a
  let two := sumArguments a b
  have oneTyped := TypedSubstitution.termSection base first firstAt
  have twoTyped := oneTyped.pair second secondAt
  have oneLifted := oneTyped.lift base second
  have twoLifted := twoTyped.lift base third
  have innerOne := (Formed.pi third result).substitute oneLifted
  have stageOne := HasTerm.apply first (.pi second (.pi third result)) fn firstAt
  rw [HoTTRaw.substitute_pi, HoTTRaw.substitute_pi] at stageOne
  rw [HoTTRaw.substitute_pi] at innerOne
  have stageTwo := HasTerm.apply (second.substitute oneTyped) innerOne stageOne secondAt
  have tupleTwo : one.lift.thenDo (Substitution.termSection b) = two := lift_section one b
  have tupleTwoLifted : (one.under 2).thenDo (Substitution.termSection b).lift = two.lift :=
    (Substitution.lift_thenDo one.lift (Substitution.termSection b)).symm.trans (congrArg Substitution.lift tupleTwo)
  rw [HoTTRaw.substitute_pi, Expr.substitute_comp, Expr.substitute_comp, tupleTwo] at stageTwo
  change HasTerm Γ _ (pi (C.substitute two) (D.substitute ((one.under 2).thenDo (Substitution.termSection b).lift))) at stageTwo
  rw [tupleTwoLifted] at stageTwo
  have stageThree := HasTerm.apply (third.substitute twoTyped) (result.substitute twoLifted) stageTwo thirdAt
  have tupleThree : two.lift.thenDo (Substitution.termSection c) = identityArguments a b c := lift_section two c
  rw [Expr.substitute_comp] at stageThree
  change HasTerm Γ _ (D.substitute (two.lift.thenDo (Substitution.termSection c))) at stageThree
  rw [tupleThree] at stageThree
  exact stageThree

/-- The projection that removes exactly the three curried declarations. -/
def prefixProjection (n : Nat) : Sub n (n+3) :=
  ((Substitution.projection n).thenDo (Substitution.projection (n+1))).thenDo (Substitution.projection (n+2))

abbrev leftVariable (n : Nat) : Term (n+3) := .var (0 : Fin (n+1)).succ.succ
abbrev middleVariable (n : Nat) : Term (n+3) := .var (0 : Fin (n+2)).succ
abbrev rightVariable (n : Nat) : Term (n+3) := .var 0

def consumeVariables (A : Ty n) (B : Ty (n+1)) (C : Ty (n+2)) (D : Ty (n+3)) (function : Term n) : Term (n+3) :=
  let map := prefixProjection n
  consume (A.substitute map) (B.substitute map.lift) (C.substitute (map.under 2)) (D.substitute (map.under 3))
    (function.substitute map) (leftVariable n) (middleVariable n) (rightVariable n)

private theorem prefix_exchange (map : Sub n m) : (prefixProjection n).thenDo (map.under 3) = map.thenDo (prefixProjection m) := by
  funext position
  change ((map position).rename Fin.succ |>.rename Fin.succ |>.rename Fin.succ) =
    (map position).substitute (prefixProjection m)
  unfold prefixProjection
  rw [← Expr.substitute_comp, ← Expr.substitute_comp, substitute_projection, substitute_projection, substitute_projection]

/-- Applying to the generic suffix commutes with reindexing its earlier
    context. The newer variables stay literally the same variables. -/
theorem consumeVariables_substitute (A : Ty n) (B : Ty (n+1)) (C : Ty (n+2)) (D : Ty (n+3)) (fn : Term n) (map : Sub n m) :
    (consumeVariables A B C D fn).substitute (map.under 3) =
      consumeVariables (A.substitute map) (B.substitute map.lift) (C.substitute (map.under 2)) (D.substitute (map.under 3))
        (fn.substitute map) := by
  have fields (count : Nat) {kind : Kind} (body : Expr signature (n+count) kind) :
      (body.substitute ((prefixProjection n).under count)).substitute ((map.under 3).under count) =
        (body.substitute (map.under count)).substitute ((prefixProjection m).under count) := by
    rw [Expr.substitute_comp, Expr.substitute_comp, ← Substitution.under_thenDo, ← Substitution.under_thenDo, prefix_exchange]
  unfold consumeVariables
  rw [consume_substitute]
  have aRead : (A.substitute (prefixProjection n)).substitute (map.under 3) =
      (A.substitute map).substitute (prefixProjection m) := fields 0 A
  have bRead : (B.substitute (prefixProjection n).lift).substitute (map.under 3).lift =
      (B.substitute map.lift).substitute (prefixProjection m).lift := fields 1 B
  have fnRead : (fn.substitute (prefixProjection n)).substitute (map.under 3) =
      (fn.substitute map).substitute (prefixProjection m) := fields 0 fn
  rw [aRead, bRead, fields 2 C, fields 3 D, fnRead]
  rfl

/-- Consumption on the three generic variables in the original telescope
    recovers the original motive. This is literal readback of its tuple. -/
theorem consumeVariables_typed {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {C : Ty (n+2)} {D : Ty (n+3)} {function : Term n}
    (base : WellFormed Γ) (first : Formed Γ A) (second : Formed (Γ.snoc A) B) (third : Formed ((Γ.snoc A).snoc B) C)
    (result : Formed (((Γ.snoc A).snoc B).snoc C) D) (fn : HasTerm Γ function (family A B C D)) :
    HasTerm (((Γ.snoc A).snoc B).snoc C) (consumeVariables A B C D function) D := by
  let map := prefixProjection n
  let target := ((Γ.snoc A).snoc B).snoc C
  have targetForm : WellFormed target := .snoc (.snoc (.snoc base first) second) third
  have typed : TypedSubstitution Γ target map := ((TypedSubstitution.project first).compose (.project second)).compose (.project third)
  have typedOne := typed.lift targetForm first
  have oneForm := targetForm.snoc (first.substitute typed)
  have typedTwo := typedOne.lift oneForm second
  have twoForm := oneForm.snoc (second.substitute typedOne)
  have typedThree := typedTwo.lift twoForm third
  have aTyped : HasTerm target (leftVariable n) (A.substitute map) := by
    change HasTerm target (leftVariable n) (A.substitute (((Substitution.projection n).thenDo (Substitution.projection (n+1))).thenDo
      (Substitution.projection (n+2))))
    rw [← Expr.substitute_comp, ← Expr.substitute_comp, substitute_projection, substitute_projection, substitute_projection]
    exact .var _ targetForm
  have bTyped : HasTerm target (middleVariable n) ((B.substitute map.lift).substitute (Substitution.termSection (leftVariable n))) := by
    have coordinates : map.lift.thenDo (Substitution.termSection (leftVariable n)) =
        (Substitution.projection (n+1)).thenDo (Substitution.projection (n+2)) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [Expr.substitute_comp, coordinates, ← Expr.substitute_comp, substitute_projection, substitute_projection]
    exact .var _ targetForm
  have cTyped : HasTerm target (rightVariable n) ((C.substitute (map.under 2)).substitute (sumArguments (leftVariable n) (middleVariable n))) := by
    have coordinates : (map.under 2).thenDo (sumArguments (leftVariable n) (middleVariable n)) = Substitution.projection (n+2) :=
      funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    rw [Expr.substitute_comp, coordinates, substitute_projection]
    exact .var _ targetForm
  have pulledFn := fn.substitute typed
  rw [family_substitute] at pulledFn
  have evaluated := consume_typed targetForm (first.substitute typed) (second.substitute typedOne)
    (third.substitute typedTwo) (result.substitute typedThree) pulledFn aTyped bTyped cTyped
  have coordinates : (map.under 3).thenDo (identityArguments (leftVariable n) (middleVariable n) (rightVariable n)) = Expr.var :=
    funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j) i
  change HasTerm target _ ((D.substitute (map.under 3)).substitute (identityArguments (leftVariable n) (middleVariable n) (rightVariable n))) at evaluated
  rw [Expr.substitute_comp, coordinates, Expr.substitute_identity] at evaluated
  exact evaluated

end SyntacticCwF.HoTTJudgments.DependentCurrying
