import CubicalDependentConversion

namespace NatCubical.DependentVectors

open SimpleFunctions (Environment OpenNativeCode RelatedValuationsWith SymbolicValuation SymbolicValue Var singleChart)
open BoundSides (Profile)

def indexValue (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) (index : NatIndex Γ d) : Nat :=
  BoundSides.readNat numbers (index.evalSymbolic values).code

theorem indexValue_zero (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) :
    indexValue numbers values natZero = 0 := rfl

theorem indexValue_succ (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) (index : NatIndex Γ d) :
    indexValue numbers values (natSucc index) = indexValue numbers values index + 1 := rfl

/-- The denotation of a vector family is a function on its actual finite
    set of positions. The product's codomain is evaluated at the supplied
    symbolic Nat code. -/
def Family.eval (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) : Family Γ d → Type
  | .base type => SymbolicValue v d type
  | .vec index => Fin (indexValue numbers values index) → OpenNativeCode v d
  | .piNat body => (arg : OpenNativeCode v d) → body.eval numbers (values.extend (A := .nat) arg)

theorem Family.eval_subst (family : Family Γ d) (env : Environment Γ Δ d) (numbers : Fin v → Nat)
    (values : SymbolicValuation v d Δ) :
    (family.subst env).eval numbers values = family.eval numbers (fun {_} name => (env name).evalSymbolic values) := by
  induction family generalizing Δ with
  | base type => rfl
  | vec index => simp only [Family.subst, Family.eval, indexValue, SimpleFunctions.Term.evalSymbolic_subst]
  | piNat body ih =>
    simp only [Family.subst, Family.eval]
    apply congrArg (fun fibres : OpenNativeCode v _ → Type => (arg : OpenNativeCode v _) → fibres arg)
    funext arg
    rw [ih env.lift (values.extend (A := .nat) arg)]
    rw [SimpleFunctions.SymbolicValuation.subst_extend (A := .nat) values env arg]

theorem Family.eval_instantiate (body : Family (.nat :: Γ) d) (index : NatIndex Γ d)
    (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) :
    (body.instantiate index).eval numbers values = body.eval numbers (values.extend (index.evalSymbolic values)) := by
  unfold Family.instantiate
  rw [Family.eval_subst]
  apply congrArg (fun extended : SymbolicValuation v d (.nat :: Γ) => body.eval numbers extended)
  funext type name
  cases name <;> rfl

/-- Structural conversion on a consistent chart preserves the actual
    dependent type under any related valuations and numerical assignment. -/
theorem FamilyEq.eval_eq {chart : Profile d} {left right : Family Γ d} (same : FamilyEq chart left right)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) (numbers : Fin v → Nat)
    {a b : SymbolicValuation v d Γ} (values : RelatedValuationsWith (singleChart d) chart a b) :
    left.eval numbers a = right.eval numbers b := by
  induction same with
  | base type => rfl
  | vec indices =>
    have native := indices.evalSymbolic_soundWith (fun _ member => member) values
    have length := BoundSides.Eqn.readNat native valid numbers
    exact congrArg (fun n => Fin n → OpenNativeCode v _) length
  | piNat _ ih =>
    simp only [Family.eval]
    apply congrArg (fun fibres : OpenNativeCode v _ → Type => (arg : OpenNativeCode v _) → fibres arg)
    funext arg
    exact ih (values.extend (A := .nat) rfl (BoundSides.Eqn.refl arg.typed))

def Term.eval (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) :
    (term : Term Γ d family) → family.eval numbers values
  | .base value => value.evalSymbolic values
  | .nilOf length zero => fun i =>
    Fin.elim0 (Fin.cast ((congrArg (indexValue numbers values) zero).symm.trans (indexValue_zero numbers values)) i)
  | .cons first rest => Fin.cases (first.eval numbers values) (rest.eval numbers values)
  | .head (length := length) value => value.eval numbers values
    (Fin.cast (indexValue_succ numbers values length).symm 0)
  | .tail value => fun i => value.eval numbers values i.succ
  | .replicate _ value => fun _ => value.eval numbers values
  | .lam body => fun arg => body.eval numbers (values.extend (A := .nat) arg)
  | .appOf (body := body) function index cut =>
    cast ((body.eval_instantiate index numbers values).symm.trans
      (congrArg (Family.eval numbers values) cut)) (function.eval numbers values (index.evalSymbolic values))

/-- A checked conversion may transport the semantic value. The native
    length carried by the term is preserved by conversion on the chart. -/
def ConvertedTerm.eval {chart : Profile d} {expected : Family Γ d} (checked : ConvertedTerm chart expected)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) (numbers : Fin v → Nat)
    (values : SymbolicValuation v d Γ) (self : RelatedValuationsWith (singleChart d) chart values values) :
    expected.eval numbers values :=
  cast (checked.conversion.eval_eq valid numbers self) (checked.term.eval numbers values)

end NatCubical.DependentVectors
