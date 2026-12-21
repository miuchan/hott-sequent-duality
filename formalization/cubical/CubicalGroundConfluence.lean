import CubicalFunctionReduction

namespace NatCubical.SimpleFunctions

open BoundSides (Profile)

-- At higher types this is a partial equivalence relation: arbitrary
-- semantic functions need not respect equality of numerical inputs.
private def NumericallyRelated {d : Nat} : (type : Ty) → Value d type → Value d type → Prop
  | .nat, left, right => BoundSides.readClosed left.code = BoundSides.readClosed right.code
  | .arrow domain codomain, left, right =>
      ∀ {a b}, NumericallyRelated domain a b → NumericallyRelated codomain (left a) (right b)

private theorem numericalLaws (d : Nat) (type : Ty) :
    (∀ {a b : Value d type},
      NumericallyRelated type a b → NumericallyRelated type b a) ∧
    (∀ {a b c : Value d type},
      NumericallyRelated type a b → NumericallyRelated type b c → NumericallyRelated type a c) := by
  induction type with
  | nat => exact ⟨Eq.symm, Eq.trans⟩
  | arrow domain codomain input output =>
    constructor
    · intro _ _ functions a b args
      exact output.1 (functions (input.1 args))
    · intro _ _ _ first second a b args
      have self := input.2 args (input.1 args)
      exact output.2 (first self) (second args)

private theorem instantiateNat_related (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
    (left right : Fin n → ClosedNat d) (same : ∀ i, NumericallyRelated .nat (left i) (right i)) :
    NumericallyRelated .nat (instantiateNat code typed left) (instantiateNat code typed right) := by
  change BoundSides.readNat Fin.elim0
    (BoundSides.replace (fun i => (left i).code) code) =
    BoundSides.readNat Fin.elim0 (BoundSides.replace (fun i => (right i).code) code)
  rw [BoundSides.readNat_replace, BoundSides.readNat_replace]
  exact congrArg (fun environment => BoundSides.readNat environment code) (funext same)

private theorem Term.denote_numericallyRelated (term : Term Γ d A) {left right : Valuation Γ d}
    (same : ∀ {T} (name : Var Γ T), NumericallyRelated T (left name) (right name)) :
    NumericallyRelated A (term.denote left) (term.denote right) := by
  induction term with
  | var name => exact same name
  | lam body ih =>
    intro a b related
    apply ih
    intro T name
    cases name with
    | here => exact related
    | there older => exact same older
  | app function argument functionIH argumentIH =>
    exact (functionIH same) (argumentIH same)
  | natOp code typed arguments ih =>
    exact instantiateNat_related code typed _ _ (fun i => ih i same)

private theorem Term.closed_related (term : Term [] d A) :
    NumericallyRelated A (term.denote Valuation.empty) (term.denote Valuation.empty) :=
  term.denote_numericallyRelated (fun {_} name => nomatch name)

private theorem packNat_eval (value : ClosedNat d) : (packNat value).evalClosedNat = value :=
  (Evaluates.packed value).closedNat_eq.symm

private theorem numeral_readClosed (d n : Nat) :
    BoundSides.readClosed (BoundSides.numeral n : BoundSides.Expr 0 d) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem normalizeNatOn_readClosed (chart : Profile d) (value : ClosedNat d) :
    BoundSides.readClosed (normalizeNatOn chart value).code = BoundSides.readClosed value.code := by
  change BoundSides.readClosed (BoundSides.chartPreparedValue chart value.code) =
    BoundSides.readClosed value.code
  rw [BoundSides.chartPreparedValue_closed chart value.typed, numeral_readClosed]

private theorem Reduces.denote_numericallyRelated {chart : Profile d} {term result : Term [] d A}
    (run : Reduces chart term result) :
    NumericallyRelated A (term.denote Valuation.empty) (result.denote Valuation.empty) := by
  induction run with
  | refl term => exact term.closed_related
  | trans _ _ first second => exact (numericalLaws d _).2 first second
  | beta body argument =>
    rw [denote_beta]
    exact (SimpleFunctions.beta body argument).closed_related
  | @appFun functionType resultType f g a _ ih =>
    exact ih a.closed_related
  | @appArg functionType resultType a b f _ ih =>
    exact f.closed_related ih
  | natArguments code typed _ ih =>
    exact instantiateNat_related code typed _ _ ih
  | natCompute code typed values =>
    have ran := Evaluates.natOp code typed (fun i => packNat (values i)) values (fun i => .packed (values i))
    change
      BoundSides.readClosed ((Term.natOp code typed (fun i => packNat (values i))).evalClosedNat.code) =
      BoundSides.readClosed ((packNat (instantiateNat code typed values)).evalClosedNat.code)
    exact congrArg (fun value : ClosedNat d => BoundSides.readClosed value.code)
      (ran.closedNat_eq.symm.trans (packNat_eval _).symm)
  | natNormalize value =>
    change BoundSides.readClosed (packNat value).evalClosedNat.code =
      BoundSides.readClosed (packNat (normalizeNatOn chart value)).evalClosedNat.code
    rw [packNat_eval, packNat_eval, normalizeNatOn_readClosed]

/-- All finite source reductions preserve the computed numeral at closed Nat. -/
theorem Reduces.groundNumeral_eq {chart : Profile d} {term result : Term [] d .nat}
    (run : Reduces chart term result) : term.groundNumeral = result.groundNumeral :=
  run.denote_numericallyRelated

/-- Every finite reduction peak at closed Nat joins at a literal numeral. -/
theorem Reduces.ground_joinable {chart : Profile d} {term left right : Term [] d .nat}
    (first : Reduces chart term left) (second : Reduces chart term right) :
    ∃ common, Reduces chart left common ∧ Reduces chart right common := by
  refine ⟨packNat (numeralNat d term.groundNumeral), ?_, ?_⟩
  · rw [first.groundNumeral_eq]
    exact left.reduces_to_numeral chart
  · rw [second.groundNumeral_eq]
    exact right.reduces_to_numeral chart

/-- Equality of computed numerals characterizes source joinability. -/
theorem ground_joinable_iff (chart : Profile d) (left right : Term [] d .nat) :
    (∃ common, Reduces chart left common ∧ Reduces chart right common) ↔
      left.groundNumeral = right.groundNumeral := by
  constructor
  · rintro ⟨_, l, r⟩
    exact l.groundNumeral_eq.trans r.groundNumeral_eq.symm
  · intro same
    refine ⟨packNat (numeralNat d left.groundNumeral), left.reduces_to_numeral chart, ?_⟩
    rw [same]
    exact right.reduces_to_numeral chart

/-- On a consistent chart the ground checker also decides source joinability. -/
theorem checkGroundEqn_iff_joinable (chart : Profile d) (left right : Term [] d .nat)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) :
    checkGroundEqn chart left right = true ↔
      ∃ common, Reduces chart left common ∧ Reduces chart right common := by
  rw [ground_joinable_iff]
  constructor
  · intro accepted
    exact ((checkGroundEqn_iff chart left right).mp accepted).readNat valid Fin.elim0
  · intro same
    apply (checkGroundEqn_iff chart left right).mpr
    have rightEquation := right.ground_equation chart
    rw [← same] at rightEquation
    exact (left.ground_equation chart).trans rightEquation.symm

end NatCubical.SimpleFunctions
