import CubicalSimpleEquations

namespace NatCubical.SimpleFunctions

open BoundSides (Eqn Profile)

/-- Curried first-order type with the given number of Nat inputs. -/
def NatArrows : Nat → Ty
  | 0 => .nat
  | n+1 => .arrow .nat (NatArrows n)

def OpenNativeCode.variable (i : Fin v) : OpenNativeCode v d := ⟨.var i, .var i⟩

abbrev NativeTuple (n v d : Nat) := Fin n → OpenNativeCode v d

def NativeTuple.compares (chart : Profile d) (left right : NativeTuple n v d) : Bool :=
  (List.finRange n).all fun i => BoundSides.checkEqn chart (left i).code (right i).code

theorem NativeTuple.compares_iff (chart : Profile d) (left right : NativeTuple n v d) :
    left.compares chart right = true ↔ ∀ i, Eqn chart (left i).code (right i).code := by
  simp only [NativeTuple.compares, List.all_eq_true, List.mem_finRange, true_implies]
  exact forall_congr' fun i => BoundSides.checkEqn_iff chart (left i).typed (right i).typed

structure NativeCall (n v d : Nat) where
  inputs : NativeTuple n v d
  label : Fin v

abbrev NativeCallTable (n v d : Nat) := List (NativeCall n v d)

def NativeCallTable.lookup (table : NativeCallTable n v d) (chart : Profile d)
    (args : NativeTuple n v d) : Option (Fin v) :=
  (table.find? fun row => args.compares chart row.inputs).map NativeCall.label

theorem NativeCallTable.lookup_congr (table : NativeCallTable n v d) (chart : Profile d)
    {left right : NativeTuple n v d} (same : ∀ i, Eqn chart (left i).code (right i).code) :
    table.lookup chart left = table.lookup chart right := by
  have predicates : (fun row : NativeCall n v d => left.compares chart row.inputs) =
      (fun row => right.compares chart row.inputs) := by
    funext row
    apply Bool.eq_iff_iff.mpr
    rw [NativeTuple.compares_iff, NativeTuple.compares_iff]
    exact ⟨fun eq i => (same i).symm.trans (eq i), fun eq i => (same i).trans (eq i)⟩
  simp only [NativeCallTable.lookup, predicates]

def NativeCallTable.Aligned (table : NativeCallTable n v d) (chart : Profile d) : Prop :=
  ∀ a ∈ table, ∀ b ∈ table, (∀ i, Eqn chart (a.inputs i).code (b.inputs i).code) → a.label = b.label

theorem NativeCallTable.lookup_of_member (table : NativeCallTable n v d) (chart : Profile d)
    (aligned : table.Aligned chart) {row : NativeCall n v d} (member : row ∈ table)
    {args : NativeTuple n v d} (agrees : ∀ i, Eqn chart (args i).code (row.inputs i).code) :
    table.lookup chart args = some row.label := by
  let test := fun other : NativeCall n v d => args.compares chart other.inputs
  have accepted := (NativeTuple.compares_iff chart args row.inputs).mpr agrees
  have found : (table.find? test).isSome := List.find?_isSome.mpr ⟨row, member, accepted⟩
  cases choice : table.find? test with
  | none => simp [choice] at found
  | some next =>
    have acceptedNext : test next := List.find?_some (p := test) choice
    have nextMatches := (NativeTuple.compares_iff chart args next.inputs).mp acceptedNext
    have label := aligned next (List.mem_of_find?_eq_some choice) row member
      (fun i => (nextMatches i).symm.trans (agrees i))
    unfold NativeCallTable.lookup
    change (table.find? test).map NativeCall.label = some row.label
    simp only [choice, Option.map_some, label]

/-- Preserve the first matching row, allocating the supplied fresh label
    only for a new equivalence class of argument tuples. -/
def NativeCallTable.intern (table : NativeCallTable n v d) (chart : Profile d)
    (args : NativeTuple n v d) (fresh : Fin v) : NativeCallTable n v d × Fin v :=
  match table.lookup chart args with
  | some label => (table, label)
  | none => (table ++ [⟨args, fresh⟩], fresh)

private theorem NativeCallTable.lookup_append (first rest : NativeCallTable n v d) (chart : Profile d)
    (args : NativeTuple n v d) :
    (first ++ rest).lookup chart args = (first.lookup chart args).orElse (fun _ => rest.lookup chart args) := by
  unfold NativeCallTable.lookup
  rw [List.find?_append]
  cases first.find? _ <;> rfl

theorem NativeCallTable.intern_lookup (table : NativeCallTable n v d) (chart : Profile d)
    (args : NativeTuple n v d) (fresh : Fin v) :
    (table.intern chart args fresh).1.lookup chart args = some (table.intern chart args fresh).2 := by
  unfold NativeCallTable.intern
  split
  · assumption
  · rename_i absent
    rw [NativeCallTable.lookup_append, absent]
    have self := (NativeTuple.compares_iff chart args args).mpr (fun i => .refl (args i).typed)
    simp [NativeCallTable.lookup, self]

theorem NativeCallTable.intern_preserves (table : NativeCallTable n v d) (chart : Profile d)
    (args earlier : NativeTuple n v d) (fresh label : Fin v) (hit : table.lookup chart earlier = some label) :
    (table.intern chart args fresh).1.lookup chart earlier = some label := by
  unfold NativeCallTable.intern
  split
  · exact hit
  · rw [NativeCallTable.lookup_append, hit]
    rfl

theorem NativeCallTable.intern_aligned (table : NativeCallTable n v d) (chart : Profile d)
    (args : NativeTuple n v d) (fresh : Fin v) (aligned : table.Aligned chart) :
    (table.intern chart args fresh).1.Aligned chart := by
  unfold NativeCallTable.intern
  split
  · exact aligned
  · rename_i absent
    let newRow : NativeCall n v d := ⟨args, fresh⟩
    have oldNotNew (row : NativeCall n v d) (member : row ∈ table) :
        ¬ (∀ i, Eqn chart (args i).code (row.inputs i).code) := by
      intro agrees
      rw [table.lookup_of_member chart aligned member agrees] at absent
      cases absent
    change (table ++ [newRow]).Aligned chart
    intro first firstMember second secondMember same
    rw [List.mem_append, List.mem_singleton] at firstMember secondMember
    rcases firstMember with earlierFirst | rfl
    · rcases secondMember with earlierSecond | rfl
      · exact aligned first earlierFirst second earlierSecond same
      · exact (oldNotNew first earlierFirst (fun i => (same i).symm)).elim
    · rcases secondMember with earlierSecond | rfl
      · exact (oldNotNew second earlierSecond same).elim
      · rfl

private def NativeCallTable.eval (table : NativeCallTable n v d) (chart : Profile d)
    (args : NativeTuple n v d) : OpenNativeCode v d :=
  match table.lookup chart args with
  | some i => .variable i
  | none => ⟨.zero, .zero⟩

private def curryNative : {n : Nat} → (NativeTuple n v d → OpenNativeCode v d) → SymbolicValue v d (NatArrows n)
  | 0, evaluate => evaluate Fin.elim0
  | _+1, evaluate => fun input => curryNative (fun rest => evaluate (Fin.cases input rest))

private theorem curryNative_related {left right : NativeTuple n v d → OpenNativeCode v d} (chart : Profile d)
    (congruent : ∀ args other, (∀ i, Eqn chart (args i).code (other i).code) →
      Eqn chart (left args).code (right other).code) :
    SymbolicRelatedWith (singleChart d) chart (NatArrows n) (curryNative left) (curryNative right) := by
  induction n with
  | zero => exact congruent _ _ (fun i => Fin.elim0 i)
  | succ n ih =>
    intro next same x y argsSame
    change next = chart at same
    subst next
    apply ih
    intro rest other tailSame
    exact congruent _ _ (fun i => Fin.cases argsSame tailSame i)

def NativeCallTable.reflectedValue (table : NativeCallTable n v d) (chart : Profile d) :
    SymbolicValue v d (NatArrows n) := curryNative (fun args => table.eval chart args)

theorem NativeCallTable.reflectedValue_related (table : NativeCallTable n v d) (chart : Profile d) :
    SymbolicRelatedWith (singleChart d) chart (NatArrows n)
      (table.reflectedValue chart) (table.reflectedValue chart) := by
  apply curryNative_related
  intro left right eq
  have same : table.eval chart left = table.eval chart right := by
    unfold NativeCallTable.eval
    rw [table.lookup_congr chart eq]
  rw [same]
  exact .refl (table.eval chart right).typed

def applyNative : {n : Nat} → SymbolicValue v d (NatArrows n) → NativeTuple n v d → OpenNativeCode v d
  | 0, function, _ => function
  | _+1, function, args => applyNative (function (args 0)) (fun i => args i.succ)

private theorem applyNative_curry {evaluate : NativeTuple n v d → OpenNativeCode v d} (args : NativeTuple n v d) :
    applyNative (curryNative evaluate) args = evaluate args := by
  induction n with
  | zero => exact congrArg evaluate (funext fun i => Fin.elim0 i)
  | succ n ih =>
    change applyNative (curryNative (fun rest => evaluate (Fin.cases (args 0) rest))) (fun i => args i.succ) = _
    rw [ih]
    apply congrArg evaluate
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem NativeCallTable.realizes (table : NativeCallTable n v d) (chart : Profile d)
    (aligned : table.Aligned chart) {row : NativeCall n v d} (member : row ∈ table)
    {args : NativeTuple n v d} (agrees : ∀ i, Eqn chart (args i).code (row.inputs i).code) :
    applyNative (table.reflectedValue chart) args = .variable row.label := by
  unfold NativeCallTable.reflectedValue
  rw [applyNative_curry, NativeCallTable.eval, table.lookup_of_member chart aligned member agrees]

def applyFirstOrder : {n : Nat} → Term Γ d (NatArrows n) → (Fin n → Term Γ d .nat) → Term Γ d .nat
  | 0, function, _ => function
  | _+1, function, args => applyFirstOrder (.app function (args 0)) (fun i => args i.succ)

theorem evalSymbolic_applyFirstOrder (function : Term Γ d (NatArrows n)) (args : Fin n → Term Γ d .nat)
    (values : SymbolicValuation v d Γ) :
    (applyFirstOrder function args).evalSymbolic values =
      applyNative (function.evalSymbolic values) (fun i => (args i).evalSymbolic values) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (.app function (args 0)) (fun i => args i.succ)

private theorem simpleEq_weaken {chart : Profile d} {left right : Term Γ d A}
    (same : SimpleEq chart left right) : SimpleEq chart (left.weaken (B := B)) (right.weaken (B := B)) := by
  let environment : Environment Γ (B :: Γ) d := fun {_} name => .var (.there name)
  have identity (term : Term Γ d A) : term.weaken (B := B) = term.subst environment := by
    have equation := term.subst_rename Var.there (Environment.identity (Γ := B :: Γ))
    simpa only [Term.weaken, Term.subst_identity, Environment.identity, environment] using equation
  rw [identity left, identity right]
  exact same.subst environment

def NatArguments (Γ : List Ty) : Nat → List Ty
  | 0 => Γ
  | n+1 => NatArguments (.nat :: Γ) n

/-- Saturate a first-order result using fresh ordinary Nat variables. -/
def etaSaturate : {Γ : List Ty} → {n : Nat} → Term Γ d (NatArrows n) → Term (NatArguments Γ n) d .nat
  | _, 0, term => term
  | Γ, n+1, term => etaSaturate (Γ := .nat :: Γ) (n := n) (.app term.weaken (.var .here))

theorem etaSaturate_iff (chart : Profile d) (left right : Term Γ d (NatArrows n)) :
    SimpleEq chart (etaSaturate left) (etaSaturate right) ↔ SimpleEq chart left right := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih =>
    let appliedLeft : Term (.nat :: Γ) d (NatArrows n) := .app left.weaken (.var .here)
    let appliedRight : Term (.nat :: Γ) d (NatArrows n) := .app right.weaken (.var .here)
    change SimpleEq chart (etaSaturate appliedLeft) (etaSaturate appliedRight) ↔ _
    rw [ih appliedLeft appliedRight]
    constructor
    · intro equation
      exact (SimpleEq.eta left).symm.trans ((SimpleEq.lam equation).trans (SimpleEq.eta right))
    · intro equation
      exact .app (simpleEq_weaken equation) (.refl _)

theorem nativeVariable_injective {chart : Profile d} {left right : Fin v}
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) (same : Eqn chart (.var left) (.var right)) :
    left = right := Fin.ext (same.readNat valid Fin.val)

/-- A valuation realizes the selected syntax representatives of the finite
    symbolic atoms. Only the comparison chart is used by this valuation. -/
structure FiniteReflection {d : Nat} (chart : Profile d) (Γ : List Ty) (v : Nat) where
  representatives : Fin v → Term Γ d .nat
  values : SymbolicValuation v d Γ
  related : RelatedValuationsWith (singleChart d) chart values values
  computes : ∀ i, Eqn chart ((representatives i).evalSymbolic values).code (.var i)

/-- Check representatives against the selected chart-local function tables. -/
def checkReflectedRepresentatives (chart : Profile d) (values : SymbolicValuation v d Γ)
    (representatives : Fin v → Term Γ d .nat) : Bool :=
  (List.finRange v).all fun i => BoundSides.checkEqn chart ((representatives i).evalSymbolic values).code (.var i)

theorem checkReflectedRepresentatives_iff (chart : Profile d) (values : SymbolicValuation v d Γ)
    (representatives : Fin v → Term Γ d .nat) :
    checkReflectedRepresentatives chart values representatives = true ↔
      ∀ i, Eqn chart ((representatives i).evalSymbolic values).code (.var i) := by
  simp only [checkReflectedRepresentatives, List.all_eq_true, List.mem_finRange, true_implies]
  exact forall_congr' fun i => BoundSides.checkEqn_iff chart ((representatives i).evalSymbolic values).typed (.var i)

theorem FiniteReflection.eval_code {chart : Profile d} (reflection : FiniteReflection chart Γ v) (code : OpenNativeCode v d) :
    Eqn chart ((code.applyTo reflection.representatives).evalSymbolic reflection.values).code code.code := by
  change Eqn chart (BoundSides.replace (fun i => ((reflection.representatives i).evalSymbolic reflection.values).code)
    code.code) code.code
  have equation := BoundSides.replaceEnv_chart_eqn code.code code.typed
    (fun i => ((reflection.representatives i).evalSymbolic reflection.values).code) (fun i => .var i)
    chart reflection.computes
  simpa only [BoundSides.replace_identity] using equation

/-- An exact conversion comparison from a shared finite symbolic presentation.
    The right side is the source relation on the actual intrinsic terms. -/
theorem FiniteReflection.check_iff {chart : Profile d} (reflection : FiniteReflection chart Γ v)
    {left right : Term Γ d .nat} (a b : OpenNativeCode v d)
    (leftQuote : SimpleEq chart left (a.applyTo reflection.representatives))
    (rightQuote : SimpleEq chart right (b.applyTo reflection.representatives)) :
    BoundSides.checkEqn chart a.code b.code = true ↔ SimpleEq chart left right := by
  rw [BoundSides.checkEqn_iff chart a.typed b.typed]
  constructor
  · intro eq
    exact leftQuote.trans ((SimpleEq.payload eq reflection.representatives).trans rightQuote.symm)
  · intro eq
    have between := (leftQuote.symm.trans (eq.trans rightQuote)).evalSymbolic_soundWith
      (fun _ member => member) reflection.related
    exact (reflection.eval_code a).symm.trans (between.trans (reflection.eval_code b))

section NestedCalls

private abbrev exampleContext : List Ty := [NatArrows 1, .nat]

private def exampleX : Term exampleContext 1 .nat := .var (.there .here)

private def exampleF (argument : Term exampleContext 1 .nat) : Term exampleContext 1 .nat :=
  applyFirstOrder (n := 1) (.var .here) (fun _ => argument)

private def exampleArgument : Term exampleContext 1 .nat :=
  .natOp (.pred (.succ (.var (0 : Fin 1)))) (.pred (.succ (.var 0))) (fun _ => exampleX)

private def exampleRepresentatives : Fin 3 → Term exampleContext 1 .nat :=
  Fin.cases exampleX (Fin.cases (exampleF exampleX) (fun _ => exampleF (exampleF exampleX)))

private def exampleTable : NativeCallTable 1 3 1 :=
  let first := NativeCallTable.intern [] [] (fun _ => OpenNativeCode.variable 0) 1
  (first.1.intern [] (fun _ => OpenNativeCode.variable first.2) 2).1

private def exampleValues : SymbolicValuation 3 1 exampleContext :=
  fun {_} name => match name with
  | .here => exampleTable.reflectedValue []
  | .there .here => .variable 0
  | .there (.there impossible) => nomatch impossible

private def unaryVariable (i : Fin 3) : NativeTuple 1 3 1 := fun _ => .variable i

private theorem exampleDifferent :
    (unaryVariable 1).compares [] (unaryVariable 0) = false := by
  cases test : (unaryVariable 1).compares [] (unaryVariable 0)
  · rfl
  · have eq := ((NativeTuple.compares_iff _ _ _).mp test) 0
    have same : (1 : Fin 3) = 0 := nativeVariable_injective (by simp [CCHMGeometry.Consistent, BoundSides.signed]) eq
    cases same

private theorem exampleTable_shape :
    exampleTable = [⟨unaryVariable 0, 1⟩, ⟨unaryVariable 1, 2⟩] := by
  change ((NativeCallTable.intern [] [] (unaryVariable 0) 1).1.intern []
    (unaryVariable (NativeCallTable.intern [] [] (unaryVariable 0) 1).2) 2).1 = _
  have absent : NativeCallTable.lookup ([⟨unaryVariable 0, 1⟩] : NativeCallTable 1 3 1) [] (unaryVariable 1) = none := by
    simp [NativeCallTable.lookup, exampleDifferent]
  change (NativeCallTable.intern [⟨unaryVariable 0, 1⟩] [] (unaryVariable 1) 2).1 = _
  simp [NativeCallTable.intern, absent]

private theorem exampleHit (i : Fin 2) :
    applyNative (exampleTable.reflectedValue []) (unaryVariable i.castSucc) =
      OpenNativeCode.variable i.succ := by
  unfold NativeCallTable.reflectedValue
  rw [applyNative_curry, NativeCallTable.eval, exampleTable_shape]
  have self (i : Fin 3) : (unaryVariable i).compares [] (unaryVariable i) = true :=
    (NativeTuple.compares_iff _ _ _).mpr (fun _ => .refl (.var i))
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [show (0 : Fin 2).castSucc = 0 from Fin.ext (by decide), show (0 : Fin 2).succ = 1 from Fin.ext (by decide)]
    simp [NativeCallTable.lookup, self]
  · have only : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst i
    rw [show (0 : Fin 1).succ.castSucc = 1 from Fin.ext (by decide),
      show (0 : Fin 1).succ.succ = 2 from Fin.ext (by decide)]
    simp [NativeCallTable.lookup, exampleDifferent, self]

private theorem exampleFirst : (exampleF exampleX).evalSymbolic exampleValues = OpenNativeCode.variable 1 := by
  unfold exampleF
  rw [evalSymbolic_applyFirstOrder]
  exact exampleHit 0

private theorem exampleSecond : (exampleF (exampleF exampleX)).evalSymbolic exampleValues = OpenNativeCode.variable 2 := by
  change (applyFirstOrder (n := 1) (.var .here) (fun _ => exampleF exampleX)).evalSymbolic exampleValues = _
  rw [evalSymbolic_applyFirstOrder]
  have inputs : (fun _ : Fin 1 => (exampleF exampleX).evalSymbolic exampleValues) = unaryVariable 1 :=
    funext fun _ => exampleFirst
  rw [inputs]
  exact exampleHit 1

private def exampleReflection : FiniteReflection (d := 1) [] exampleContext 3 where
  representatives := exampleRepresentatives
  values := exampleValues
  related := by
    intro A name
    cases name with
    | here => exact exampleTable.reflectedValue_related []
    | there earlier =>
      cases earlier with
      | here => exact .refl (.var 0)
      | there impossible => cases impossible
  computes := by
    intro i
    refine Fin.cases (.refl (.var 0)) (fun i => ?_) i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact exampleFirst ▸ Eqn.refl (.var 1)
    · have only : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst i
      exact exampleSecond ▸ Eqn.refl (.var 2)

private theorem exampleQuote (i : Fin 3) :
    SimpleEq [] (exampleRepresentatives i) ((OpenNativeCode.variable i).applyTo exampleRepresentatives) :=
  (SimpleEq.input i exampleRepresentatives).symm

-- Independently inserted nested calls retain separate symbolic outputs.
private theorem nested_calls_separate :
    ¬ SimpleEq [] (exampleF (exampleF exampleX)) (exampleF exampleX) := by
  intro equal
  have comparison := (exampleReflection.check_iff (.variable 2) (.variable 1) (exampleQuote 2) (exampleQuote 1)).mpr equal
  have native := (BoundSides.checkEqn_iff [] (.var (2 : Fin 3)) (.var (1 : Fin 3))).mp comparison
  have same : (2 : Fin 3) = 1 := nativeVariable_injective (by simp [CCHMGeometry.Consistent, BoundSides.signed]) native
  cases same

-- A native conversion inside the innermost argument is respected by
-- both applications, even though the function is a free variable.
private theorem nested_calls_respect_native :
    SimpleEq [] (exampleF (exampleF exampleArgument)) (exampleF (exampleF exampleX)) := by
  have argument : SimpleEq [] exampleArgument exampleX :=
    (SimpleEq.payload (Eqn.predSucc (.var (0 : Fin 1))) (fun _ => exampleX)).trans
    (SimpleEq.input (0 : Fin 1) (fun _ => exampleX))
  have quote : SimpleEq [] (exampleF (exampleF exampleArgument))
      ((OpenNativeCode.variable (2 : Fin 3)).applyTo exampleRepresentatives) :=
    (SimpleEq.app (.refl _) (SimpleEq.app (.refl _) argument) :
      SimpleEq [] (exampleF (exampleF exampleArgument)) (exampleF (exampleF exampleX))).trans (exampleQuote 2)
  exact (exampleReflection.check_iff (.variable 2) (.variable 2) quote (exampleQuote 2)).mp
    ((BoundSides.checkEqn_iff [] (.var (2 : Fin 3)) (.var (2 : Fin 3))).mpr (.refl (.var 2)))

end NestedCalls

end NatCubical.SimpleFunctions
