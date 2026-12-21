import CubicalSignatureResidueBranchCalls
import CubicalSignaturePolynomialGuardTransfer

namespace NatCubical.Glue.Sections.SignatureResidueBranchCalls.Examples

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Inputs)
open SignatureVaryingInfinitary (naturalDiagram arity)
open SignaturePolynomialInfinitary (Telescope)
open SignatureResidueIndices (Formula)
open SignatureNestedPolynomialCalls (Profile Model)
open LedgerIteration

private abbrev sorts := UnboundedProfile.sorts

private def signature : InterleavedSignature sorts where
  Constructor := Nat ⊕ Bool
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

private def observationSlot (tag : Bool) : Nat := if tag then 3 else 2

private def profiles (op : signature.lower.Operation) : Profile () (domains := domains) op :=
  match op with
  | ⟨.inl n, _⟩ => ⟨0, .empty, rfl, rfl, rfl, rfl, .numeral n⟩
  | ⟨.inr tag, _⟩ => ⟨2, guards, rfl, rfl, rfl, rfl, .sample 0 (.numeral (observationSlot tag))⟩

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
    | ⟨.inr tag, _⟩ => fun row => row.val (.inr (observationSlot tag))

private theorem functional : TargetEvaluation.Functional records := by
  intro op first next same
  rcases op with ⟨name, _⟩
  cases name with
  | inl n => rfl
  | inr tag => exact same (.inr (observationSlot tag))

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
private def construct (tag : Bool) : signature.lower.Operation := ⟨.inr tag, PUnit.unit⟩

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
    let read : Nat → Option (Nat ⊕ Bool)
      | 0 => some (.inr false)
      | 1 => some (.inr true)
      | n+2 => some (.inl n)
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

private def parity {depth : Nat} (probe onEven onOdd : Formula 1 depth) : Formula 1 depth :=
  .caseOf probe (fun r => if r.val = 0 then onEven else onOdd)

private def inner (tag : Bool) (parameter : Formula 1 1) (perturb : Bool) : Template 1 :=
  let saved : Formula 1 2 := parameter.replace (fun slot => .var slot.succ)
  let localIndex : Formula 1 2 := .var 0
  let earlier := Formula.add saved localIndex
  let intended := Formula.add saved (move localIndex)
  let shift := parity saved (.numeral 0) (parity localIndex (.numeral 0) (.numeral 1))
  let given := if perturb then Formula.add intended shift else intended
  .call (construct tag) fun group =>
    .numeral (if group.val = 0 then given else earlier)

private def family (parameter : Formula 1 1) (wrong : Bool) : Template 1 :=
  .caseOf parameter fun r =>
    if r.val = 0 then inner false parameter true else inner true parameter wrong

private def children (wrong : Bool) (group : Fin 2) : Template 1 :=
  if group.val = 0 then family (move (.var 0)) false else family (.var 0) wrong

private def outer (wrong : Bool) : Template 0 := .call (construct false) (children wrong)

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

private def rejectionOf {depth : Nat} (source : Template depth) : Option (List Nat × List (Nat × Nat)) :=
  match source.infer () profiles model emptyEnv full with
  | .inl _ => none
  | .inr rejected => some (List.ofFn rejected.values, rejected.path)

/-- The even and odd parameters select different actual operations. -/
theorem selects_written_operations :
    (family (.var 0) false).lower (scope := emptyScope) () profiles model (fun _ => 0) =
      (inner false (.var 0) true).lower (scope := emptyScope) () profiles model (fun _ => 0) ∧
    (family (.var 0) false).lower (scope := emptyScope) () profiles model (fun _ => 1) =
      (inner true (.var 0) false).lower (scope := emptyScope) () profiles model (fun _ => 1) := ⟨rfl, rfl⟩

theorem nested_value : outputOf (outer false) emptyValues = some 15 := by decide +kernel

theorem nested_evaluates :
    DemandTerm.Eval records emptyEnv (((outer false).lower () profiles model emptyValues).lower UnboundedProfile.chain) (15 : Nat) := by
  have found := nested_value
  unfold outputOf at found
  cases observed : (outer false).infer () profiles model emptyEnv full with
  | inr _ => rw [observed] at found; cases found
  | inl checked =>
    rw [observed] at found
    exact (Option.some.inj found) ▸ checked.evaluates emptyValues

/-- This inner operation is inadmissible at an odd outer index, which
    is precisely where the successful source selects its other branch. -/
theorem detached_even_program_rejected :
    rejectionOf (inner false (.var 0) true) = some ([41], [(0, 109)]) := by decide +kernel

theorem bad_nested_path : rejectionOf (outer true) = some ([], [(1, 41), (0, 109)]) := by decide +kernel

theorem bad_outer_rejected :
    ∀ result : Nat, ¬ DemandTerm.Eval records emptyEnv
      (((outer true).lower () profiles model emptyValues).lower UnboundedProfile.chain) result := by
  intro result found
  have rejected := bad_nested_path
  unfold rejectionOf at rejected
  cases observed : (outer true).infer () profiles model emptyEnv full with
  | inl _ => rw [observed] at rejected; cases rejected
  | inr counterexample =>
    have only : counterexample.values = emptyValues := funext fun impossible => impossible.elim0
    exact counterexample.no_result result (only.symm ▸ found)

theorem even_branch_value : outputOf (family (.var 0) false) (fun _ => 0) = some 5 := by decide +kernel
theorem odd_branch_value : outputOf (family (.var 0) false) (fun _ => 1) = some 11 := by decide +kernel

private def variableNames : HeadResolution.Names emptyScope.Variable where
  read _ := none
  denotes _ _ := False
  exact_read := by intro _ impossible; exact impossible.elim

private def operationHead (op : signature.lower.Operation) : Nat × List Nat :=
  match op.1 with
  | .inl n => (n+2, [])
  | .inr false => (0, [])
  | .inr true => (1, [])

private def printer : RawBoundary.Writer registry variableNames where
  variableToken impossible := impossible.elim
  variableRead impossible := impossible.elim
  head := operationHead
  headRead op := by
    rcases op with ⟨name, _⟩
    cases name with
    | inl _ => exact ⟨rfl, rfl⟩
    | inr tag => cases tag <;> exact ⟨rfl, rfl⟩

theorem nested_boundary :
    let code := (outer false).lower () profiles model emptyValues
    ∃ accepted : RawBoundary.Checked variableNames domains (fun test => test.Holds records emptyEnv)
      (printer.write code) () 0,
      accepted.code = code ∧ DemandTerm.Eval records emptyEnv (accepted.code.lower UnboundedProfile.chain) (15 : Nat) := by
  exact ⟨printer.certify emptyEnv full _ nested_evaluates, rfl, nested_evaluates⟩

end NatCubical.Glue.Sections.SignatureResidueBranchCalls.Examples
