import CubicalSignatureResiduePolynomialCalls
import CubicalSignaturePolynomialGuardTransfer

namespace NatCubical.Glue.Sections.SignatureResiduePolynomialCalls.Examples

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Inputs)
open SignatureVaryingInfinitary (naturalDiagram arity)
open SignaturePolynomialInfinitary (Telescope)
open SignatureResidueIndices (Formula)
open SignatureNestedPolynomialCalls (Profile Model)
open LedgerIteration

private abbrev sorts := UnboundedProfile.sorts

private def signature : InterleavedSignature sorts where
  Constructor := Nat ⊕ Unit
  declare
    | .inl _ => .result () 0
    | .inr _ => .smallProduct Nat (fun _ => ()) (fun _ => 0)
      (.smallProduct Nat (fun _ => ()) (fun _ => 0) (.result () 0))

private def selector : NatCubical.SignatureIndexPolynomials.Formula :=
  .add (.mul .index .index) (.numeral 1)

private def guards : Telescope 2 := .extend (.extend .empty none) (some ⟨0, selector⟩)

private def domains : Signature.Domains signature.lower where
  context
    | ⟨.inl _, _⟩ => .empty
    | ⟨.inr _, _⟩ => guards.context (J := sorts) () signature.lower

private def profiles (op : signature.lower.Operation) : Profile () (domains := domains) op :=
  match op with
  | ⟨.inl n, _⟩ => ⟨0, .empty, rfl, rfl, rfl, rfl, .numeral n⟩
  | ⟨.inr _, _⟩ => ⟨2, guards, rfl, rfl, rfl, rfl, .sample 0 (.numeral 2)⟩

private def Rows (op : signature.lower.Operation) : Type :=
  match op with
  | ⟨.inl _, _⟩ => PUnit
  | ⟨.inr _, _⟩ =>
    {values : (arity (J := sorts) () 2).scope.Env (naturalDiagram sorts) // guards.Fits () values}

private def records : DemandInterpretation (signature.lower.profile UnboundedProfile.chain) (naturalDiagram sorts) where
  Row := Rows
  input {op} :=
    match op with
    | ⟨.inl _, _⟩ => fun _ impossible => impossible.elim
    | ⟨.inr _, _⟩ => fun row slot => row.val slot
  output {op} :=
    match op with
    | ⟨.inl n, _⟩ => fun _ => n
    | ⟨.inr _, _⟩ => fun row => row.val (.inr 2)

private theorem functional : TargetEvaluation.Functional records := by
  intro op first next same
  rcases op with ⟨name, _⟩
  cases name with
  | inl n => rfl
  | inr _ => exact same (.inr 2)

private theorem full : FullTarget records (domains.templates UnboundedProfile.chain) where
  functional := functional
  eligible {op} input tests := by
    rcases op with ⟨name, instanceName⟩
    cases name with
    | inl _ => exact ⟨PUnit.unit, fun impossible => impossible.elim⟩
    | inr tag =>
      let context := domains.context ⟨Sum.inr tag, instanceName⟩
      have valid := (context.valid_iff_checks records functional input).mpr tests
      have converted := (guards.domain_iff (J := sorts) () records input).mp valid
      exact ⟨⟨input, converted⟩, fun _ => rfl⟩
  reverse {op} row test := by
    rcases op with ⟨name, instanceName⟩
    cases name with
    | inl _ => exact test.elim
    | inr tag =>
      let context := domains.context ⟨Sum.inr tag, instanceName⟩
      have valid := (guards.domain_iff (J := sorts) () records row.val).mpr row.property
      exact (context.valid_iff_checks records functional row.val).mp valid test

private def literal (n : Nat) : signature.lower.Operation := ⟨.inl n, PUnit.unit⟩
private def construct : signature.lower.Operation := ⟨.inr (), PUnit.unit⟩

private def model : Model () profiles records where
  numeral n := .apply (literal n) (fun impossible => impossible.elim)
  numeral_evaluates {scope} env n := by
    let args (slot : (signature.lower.head (literal n)).inputs.scope.Variable) :=
      (PEmpty.elim slot :
        Signature.Code signature.lower scope ((signature.lower.head (literal n)).inputs.scope.sort slot)
          ((signature.lower.head (literal n)).inputs.scope.cube slot))
    change DemandTerm.Eval records env ((Signature.Code.apply (literal n) args).lower UnboundedProfile.chain)
      (records.output (op := literal n) PUnit.unit)
    exact DemandTerm.Eval.call (env := env) (records := records) (op := literal n)
      (fun slot => (args slot).lower UnboundedProfile.chain) PUnit.unit (fun impossible => impossible.elim)
  observes op row := by
    rcases op with ⟨name, _⟩
    cases name <;> rfl

private def registry : HeadResolution.Registry signature where
  constructors :=
    let read : Nat → Option (Nat ⊕ Unit)
      | 0 => some (.inr ())
      | n+1 => some (.inl n)
    ⟨read, fun input output => read input = some output, fun _ _ => Iff.rfl⟩
  binders
    | .inl _ => .result
    | .inr _ => .smallProduct (.smallProduct .result)

private abbrev emptyScope := (arity (J := sorts) () 0).scope
private def emptyEnv : emptyScope.Env (naturalDiagram sorts) := fun impossible => impossible.elim
private def emptyValues : Fin 0 → Nat := fun impossible => impossible.elim0

private abbrev Template (depth : Nat) :=
  Source (J := sorts) (signature := signature) (domains := domains) () profiles 1 depth

private def square {depth : Nat} (value : Formula 1 depth) : Formula 1 depth := .mul value value
private def move {depth : Nat} (value : Formula 1 depth) : Formula 1 depth := .add (square value) (.numeral 1)

private def branch {depth : Nat} (probe onEven onOdd : Formula 1 depth) : Formula 1 depth :=
  .caseOf probe (fun r => if r.val = 0 then onEven else onOdd)

private def innerInputs (parameter localIndex : Formula 1 2) : Formula 1 2 :=
  branch (.add parameter localIndex)
    (.add (.mul parameter localIndex) (.add (square localIndex) (.numeral 5)))
    (.add (square localIndex) (.add (square parameter) (.numeral 1)))

private def inner (parameter : Formula 1 1) (wrong : Bool) : Template 1 :=
  let saved : Formula 1 2 := parameter.replace (fun position => .var position.succ)
  let localIndex : Formula 1 2 := .var 0
  let earlier := innerInputs saved localIndex
  let intended := innerInputs saved (move localIndex)
  let perturb := branch saved (.numeral 0) (branch localIndex (.numeral 0) (.numeral 1))
  let given := if wrong then Formula.add intended perturb else intended
  .call construct fun group =>
    .numeral (if group.val = 0 then given else earlier)

private def children (wrong : Bool) (group : Fin 2) : Template 1 :=
  if group.val = 0 then inner (move (.var 0)) false else inner (.var 0) wrong

private def outer (wrong : Bool) : Template 0 := .call construct (children wrong)

private def namedChildren (resolved : SignatureNestedInfinitary.Resolved registry 0 []) :
    Fin (profiles resolved.val).count → Template 1 := by
  rcases resolved with ⟨⟨name, _⟩, _⟩
  cases name with
  | inl _ => exact fun impossible => impossible.elim0
  | inr _ => exact children false

example : readHead () profiles registry 0 [] namedChildren = some (outer false) := rfl

private def outputOf {depth : Nat} (source : Template depth) (values : Fin depth → Nat) : Option Nat :=
  match source.infer () profiles model emptyEnv full with
  | .inl checked => some (checked.symbol.evaluate values)
  | .inr _ => none

private def rejectionOf {depth : Nat} (source : Template depth) : Option (List (Nat × Nat)) :=
  match source.infer () profiles model emptyEnv full with
  | .inl _ => none
  | .inr rejected => some rejected.path

/-- Both indices choose the arithmetic branch. At the linked slot
    the accepted outer result is the inner call at parameter five. -/
theorem nested_branch_value : outputOf (outer false) emptyValues = some 55 := by decide +kernel

theorem nested_branch_evaluates :
    DemandTerm.Eval records emptyEnv (((outer false).lower () profiles model emptyValues).lower UnboundedProfile.chain) (55 : Nat) := by
  have found := nested_branch_value
  unfold outputOf at found
  cases observed : (outer false).infer () profiles model emptyEnv full with
  | inr _ => rw [observed] at found; cases found
  | inl checked =>
    rw [observed] at found
    exact (Option.some.inj found) ▸ checked.evaluates emptyValues

/-- The perturbation vanishes on the specialization to zero. The
    universal check finds an actual odd-index path where it fails. -/
theorem odd_branch_counterexample : rejectionOf (outer true) = some [(1, 35), (0, 2659)] := by decide +kernel

theorem bad_branch_rejects_outer :
    ∀ result : Nat, ¬ DemandTerm.Eval records emptyEnv
      (((outer true).lower () profiles model emptyValues).lower UnboundedProfile.chain) result := by
  intro result found
  have rejected := odd_branch_counterexample
  unfold rejectionOf at rejected
  cases observed : (outer true).infer () profiles model emptyEnv full with
  | inl _ => rw [observed] at rejected; cases rejected
  | inr counterexample =>
    have only : counterexample.values = emptyValues := funext fun impossible => impossible.elim0
    exact counterexample.no_result result (only.symm ▸ found)

theorem even_slice_computes : outputOf (inner (.numeral 0) true) (fun _ => 0) = some 26 := by decide +kernel

private def variableNames : HeadResolution.Names emptyScope.Variable where
  read _ := none
  denotes _ _ := False
  exact_read := by intro _ impossible; exact impossible.elim

private def operationHead (op : signature.lower.Operation) : Nat × List Nat :=
  match op.1 with
  | .inl n => (n+1, [])
  | .inr _ => (0, [])

private def printer : RawBoundary.Writer registry variableNames where
  variableToken impossible := impossible.elim
  variableRead impossible := impossible.elim
  head := operationHead
  headRead op := by
    rcases op with ⟨name, _⟩
    cases name <;> exact ⟨rfl, rfl⟩

/-- Case refinement gives the same full guarded raw certificate
    as any other successful evaluation of the nested code. -/
theorem nested_branch_boundary :
    let code := (outer false).lower () profiles model emptyValues
    ∃ accepted : RawBoundary.Checked variableNames domains (fun test => test.Holds records emptyEnv)
      (printer.write code) () 0,
      accepted.code = code ∧ DemandTerm.Eval records emptyEnv (accepted.code.lower UnboundedProfile.chain) (55 : Nat) := by
  exact ⟨printer.certify emptyEnv full _ nested_branch_evaluates, rfl, nested_branch_evaluates⟩

end NatCubical.Glue.Sections.SignatureResiduePolynomialCalls.Examples
