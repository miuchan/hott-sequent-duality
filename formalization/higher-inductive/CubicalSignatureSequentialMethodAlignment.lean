import CubicalSignatureAppendedMethodAlignment

namespace NatCubical.Glue.Sections.SignatureSequentialMethodAlignment

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureAppendedMethodAlignment (inherited inheritedSymbolic inheritedSymbolic_evaluates)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureGeneratedComputationGuards (BranchAlignment)
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {original middle terminal : Stage}

section Named

/-- A resolved name keeps its external tape and is tagged at every
actual append, including when its root was generated at an earlier stage. -/
def widenLabel : ∀ {last : Stage}, AdaptiveSequential.Chain original last → original.Label → last.Label
  | _, .nil, label => label
  | _, .snoc prior _, label => Sum.inl (widenLabel prior label)

def widenName (chain : AdaptiveSequential.Chain original terminal)
    (name : Table.HeadName (RootLabel := original.Label) (Token := Token)) :
    Table.HeadName (RootLabel := terminal.Label) (Token := Token) :=
  (widenLabel chain name.1, name.2)

theorem widenLabel_concat (first : AdaptiveSequential.Chain original middle)
    (next : AdaptiveSequential.Chain middle terminal) (label : original.Label) :
    widenLabel (first.concat next) label = widenLabel next (widenLabel first label) := by
  induction next with
  | nil => rfl
  | snoc prior step ih => exact congrArg (Sum.inl : _ → step.next.Label) ih

theorem widenName_concat (first : AdaptiveSequential.Chain original middle)
    (next : AdaptiveSequential.Chain middle terminal) (name : Table.HeadName (RootLabel := original.Label) (Token := Token)) :
    widenName (first.concat next) name = widenName next (widenName first name) :=
  Prod.ext (widenLabel_concat first next name.1) rfl

theorem embedOperation_concat (first : AdaptiveSequential.Chain original middle)
    (next : AdaptiveSequential.Chain middle terminal) (op : original.signature.Operation) :
    (first.concat next).embedOperation op = next.embedOperation (first.embedOperation op) := by
  induction next with
  | nil => rfl
  | snoc prior step ih => exact congrArg (inherited step) ih

/-- Inherited lookup, including rejection, is the original written
lookup at the exact sequence of old tags. -/
theorem named_lookup (chain : AdaptiveSequential.Chain original terminal)
    (name : Table.HeadName (RootLabel := original.Label) (Token := Token)) :
    terminal.compiled.headers.names.lookup (widenName chain name) =
      (original.compiled.headers.names.lookup name).map chain.embedOperation := by
  induction chain with
  | nil =>
    change original.compiled.headers.names.lookup name = (original.compiled.headers.names.lookup name).map id
    cases original.compiled.headers.names.lookup name <;> rfl
  | @snoc earlier prior step ih =>
    calc
      _ = (earlier.compiled.headers.names.lookup (widenName prior name)).map (inherited step) :=
        Table.lookup_old_typed earlier.table step.request.table sorts earlier.compiled.headers step.headers _
      _ = _ := (congrArg (Option.map (inherited step)) ih).trans (Option.map_map _ _ _)

/-- The named branch reference in a final method points to the same
inherited operation as the original written reference. -/
noncomputable def widenReference (chain : AdaptiveSequential.Chain original terminal)
    {name : Table.HeadName (RootLabel := original.Label) (Token := Token)}
    (reference : original.compiled.headers.names.Reference name) :
    terminal.compiled.headers.names.Reference (widenName chain name) :=
  ⟨chain.embedOperation reference.val, (terminal.compiled.headers.names.exact _ _).mp
    ((named_lookup chain name).trans
      (congrArg (Option.map chain.embedOperation) ((original.compiled.headers.names.exact _ _).mpr reference.property)))⟩

theorem widenReference_val (chain : AdaptiveSequential.Chain original terminal)
    {name : Table.HeadName (RootLabel := original.Label) (Token := Token)}
    (reference : original.compiled.headers.names.Reference name) :
    (widenReference chain reference).val = chain.embedOperation reference.val := rfl

/-- The dependent slot is transported along the equality of the entire
checked input arity at the two ends of the chain. -/
noncomputable def widenSlot (chain : AdaptiveSequential.Chain original terminal)
    (op : original.signature.Operation) (slot : Slot op) : Slot (chain.embedOperation op) :=
  Eq.ndrec (motive := fun a : Arity J => a.scope.Variable) slot (congrArg Head.inputs (chain.head_embed op))

theorem widenSlot_snoc (prior : AdaptiveSequential.Chain original middle) (step : AdaptiveSequential.Step middle)
    (op : original.signature.Operation) (slot : Slot op) :
    widenSlot (AdaptiveSequential.Chain.snoc prior step) op slot = widenSlot prior op slot := rfl

theorem widenSlot_concat (first : AdaptiveSequential.Chain original middle)
    (next : AdaptiveSequential.Chain middle terminal) (op : original.signature.Operation)
    (slot : Slot op) :
    HEq (widenSlot (first.concat next) op slot) (widenSlot next (first.embedOperation op) (widenSlot first op slot)) := by
  induction next with
  | nil => rfl
  | snoc prior step ih => exact ih

end Named

section Numeric

variable (chain : AdaptiveSequential.Chain original terminal)
  (printOriginal : Nat → original.Label) (printFinal : Nat → terminal.Label) (printToken : Nat → Token)
  {oldHead newHead : Nat} {labels : List Nat}
  (tag : printFinal newHead = widenLabel chain (printOriginal oldHead))

set_option hygiene false in
local notation "OldRegistry" => original.compiled.headers.numericRegistry printOriginal printToken

set_option hygiene false in
local notation "NewRegistry" => terminal.compiled.headers.numericRegistry printFinal printToken

include tag in
theorem check_names :
    ((NewRegistry).check newHead labels).map Subtype.val =
      ((OldRegistry).check oldHead labels).map (fun resolved => chain.embedOperation resolved.val) := by
  let name := Table.Checked.printedName printOriginal printToken oldHead labels
  have spelling : Table.Checked.printedName printFinal printToken newHead labels = widenName chain name :=
    Prod.ext tag rfl
  calc
    _ = terminal.compiled.headers.names.lookup (Table.Checked.printedName printFinal printToken newHead labels) :=
      terminal.compiled.headers.numeric_check printFinal printToken newHead labels
    _ = terminal.compiled.headers.names.lookup (widenName chain name) :=
      congrArg terminal.compiled.headers.names.lookup spelling
    _ = (original.compiled.headers.names.lookup name).map chain.embedOperation := named_lookup chain name
    _ = _ :=
      (congrArg (Option.map chain.embedOperation)
        (original.compiled.headers.numeric_check printOriginal printToken oldHead labels)).symm.trans
        (Option.map_map _ _ _)

include tag in
theorem check_rejects :
    (NewRegistry).check newHead labels = none ↔ (OldRegistry).check oldHead labels = none := by
  rw [← Option.map_eq_none_iff (f := Subtype.val), check_names chain printOriginal printFinal printToken tag,
    Option.map_eq_none_iff]

variable (old : Resolved (OldRegistry) oldHead labels)
  (read : (OldRegistry).check oldHead labels = some old)

include tag read in
theorem check_selected :
    ((NewRegistry).check newHead labels).map Subtype.val = some (chain.embedOperation old.val) := by
  rw [check_names chain printOriginal printFinal printToken tag, read]
  rfl

include tag read in
private theorem selected_denotes :
    (NewRegistry).resolves newHead labels (terminal.compiled.headers.interleaved.decode (chain.embedOperation old.val)) := by
  obtain ⟨actual, _, same⟩ := Option.map_eq_some_iff.mp
    (check_selected chain printOriginal printFinal printToken tag old read)
  exact same ▸ actual.property

private theorem precise_reference {A : Type m} {p : A → Prop} {found : Option (Subtype p)} {a : A}
    (proved : p a) (selected : found.map Subtype.val = some a) :
    found = some ⟨a, proved⟩ := by
  cases found with
  | none => cases selected
  | some actual => exact congrArg some (Subtype.ext (Option.some.inj selected))

/-- Resolve the original branch at the terminal registry. Its result
profile and every dependent input position are the old profiles. -/
noncomputable def branch : BranchAlignment (OldRegistry) (NewRegistry) oldHead labels newHead labels where
  first := old
  firstRead := read
  next := ⟨chain.embedOperation old.val, selected_denotes chain printOriginal printFinal printToken tag old read⟩
  nextRead := precise_reference _ (check_selected chain printOriginal printFinal printToken tag old read)
  profile := chain.head_embed old.val

theorem branch_next :
    (branch chain printOriginal printFinal printToken tag old read).next.val = chain.embedOperation old.val := rfl

theorem branch_slot (slot : Slot old.val) :
    (branch chain printOriginal printFinal printToken tag old read).slot slot = widenSlot chain old.val slot := rfl

end Numeric

section Rows

variable {Y Z : Diagram.{m,m,m} J}

/-- Reuse the entire dependent valuation along the actual checked
equality of the input scopes. -/
noncomputable def widenInputs (chain : AdaptiveSequential.Chain original terminal)
    (op : original.signature.Operation) (values : (original.signature.head op).inputs.scope.Env Y) :
    (terminal.signature.head (chain.embedOperation op)).inputs.scope.Env Y :=
  Eq.ndrec (motive := fun arity : Arity J => arity.scope.Env Y) values
    (congrArg Head.inputs (chain.head_embed op))

theorem widenInputs_snoc (prior : AdaptiveSequential.Chain original middle) (step : AdaptiveSequential.Step middle)
    (op : original.signature.Operation) (values : (original.signature.head op).inputs.scope.Env Y) :
    widenInputs (AdaptiveSequential.Chain.snoc prior step) op values = widenInputs prior op values := rfl

/-- The eligible actual inputs at an inherited call are identical in
the original reduct and its widened operation. -/
theorem inherited_valid (chain : AdaptiveSequential.Chain original terminal) (rows : terminal.Rows Y)
    (op : original.signature.Operation) (values : (original.signature.head op).inputs.scope.Env Y) :
    (original.written.domains.context op).Valid (chain.reduct rows) values ↔
      (terminal.written.domains.context (chain.embedOperation op)).Valid rows (widenInputs chain op values) := by
  induction chain with
  | nil => rfl
  | snoc prior step ih =>
    exact (ih (step.reduct rows)).trans
      (step.original_valid rows (prior.embedOperation op) (widenInputs prior op values))

/-- The inherited row is the same actual row of the terminal model;
each reduct only restricts the operation tag. -/
noncomputable def widenRow : ∀ {last : Stage} (chain : AdaptiveSequential.Chain original last)
    (rows : last.Rows Y) (op : original.signature.Operation),
    (chain.reduct rows).Row op → rows.Row (chain.embedOperation op)
  | _, .nil, _, _, row => row
  | _, .snoc prior step, rows, op, row => widenRow prior (step.reduct rows) op row

noncomputable def restrictRow : ∀ {last : Stage} (chain : AdaptiveSequential.Chain original last)
    (rows : last.Rows Y) (op : original.signature.Operation),
    rows.Row (chain.embedOperation op) → (chain.reduct rows).Row op
  | _, .nil, _, _, row => row
  | _, .snoc prior step, rows, op, row => restrictRow prior (step.reduct rows) op row

theorem restrict_widen_row (chain : AdaptiveSequential.Chain original terminal) (rows : terminal.Rows Y)
    (op : original.signature.Operation) (row : (chain.reduct rows).Row op) :
    restrictRow chain rows op (widenRow chain rows op row) = row := by
  induction chain with
  | nil => rfl
  | snoc prior step ih => exact ih (step.reduct rows) row

theorem widen_restrict_row (chain : AdaptiveSequential.Chain original terminal) (rows : terminal.Rows Y)
    (op : original.signature.Operation) (row : rows.Row (chain.embedOperation op)) :
    widenRow chain rows op (restrictRow chain rows op row) = row := by
  induction chain with
  | nil => rfl
  | snoc prior step ih => exact ih (step.reduct rows) row

theorem widened_row_inputs (chain : AdaptiveSequential.Chain original terminal) (rows : terminal.Rows Y)
    (op : original.signature.Operation) (row : (chain.reduct rows).Row op) :
    (fun slot => rows.input (widenRow chain rows op row) slot) =
      widenInputs chain op (fun slot => (chain.reduct rows).input row slot) := by
  induction chain with
  | nil => rfl
  | snoc prior step ih => exact ih (step.reduct rows) row

theorem widened_row_output (chain : AdaptiveSequential.Chain original terminal) (rows : terminal.Rows Y)
    (op : original.signature.Operation) (row : (chain.reduct rows).Row op) :
    HEq (rows.output (widenRow chain rows op row)) ((chain.reduct rows).output row) := by
  induction chain with
  | nil => rfl
  | snoc prior step ih => exact ih (step.reduct rows) row

/-- Restricting a map of final models acts on the same inherited row
as widening after applying the restricted map. -/
theorem widened_row_map (chain : AdaptiveSequential.Chain original terminal)
    {first : terminal.Rows Y} {next : terminal.Rows Z} {map : DiagramMap Y Z}
    (carries : DemandInterpretation.Map first next map)
    (op : original.signature.Operation) (row : (chain.reduct first).Row op) :
    widenRow chain next op ((chain.restrictMap carries).row row) =
      carries.row (widenRow chain first op row) := by
  induction chain with
  | nil => rfl
  | snoc prior step ih => exact ih (step.restrictMap carries) row

end Rows

section Symbolic

variable {scope : DemandScope.{m,m,m} J} {variables : Names VarLabel scope.Variable} {i : J.Obj} {d : Nat}

/-- Widen an actual named symbolic method through the checked stages.
No new scoped name is supplied for any existing constructor. -/
noncomputable def widenSymbolic : ∀ {last : Stage}, AdaptiveSequential.Chain original last →
    Symbolic original.compiled.headers variables i d → Symbolic last.compiled.headers variables i d
  | _, .nil, body => body
  | _, .snoc prior step, body => inheritedSymbolic step (widenSymbolic prior body)

theorem widenSymbolic_code (chain : AdaptiveSequential.Chain original terminal)
    (body : Symbolic original.compiled.headers variables i d) :
    (widenSymbolic chain body).code = chain.widenCode body.code := by
  induction chain with
  | nil => rfl
  | snoc prior step ih =>
    exact congrArg (OperationReindex.code step.request.joined.signature Sum.inl) ih

/-- The named terminal reader certifies precisely the code produced by
the existing chain's checked operation transport. -/
theorem widenSymbolic_reads (chain : AdaptiveSequential.Chain original terminal)
    (body : Symbolic original.compiled.headers variables i d) :
    DeclarativeRaw.Named.Reads variables ((widenSymbolic chain body).term.lower terminal.compiled.headers)
      (chain.widenCode body.code) :=
  widenSymbolic_code chain body ▸ (widenSymbolic chain body).read

theorem widenSymbolic_concat (first : AdaptiveSequential.Chain original middle)
    (next : AdaptiveSequential.Chain middle terminal) (body : Symbolic original.compiled.headers variables i d) :
    widenSymbolic (first.concat next) body = widenSymbolic next (widenSymbolic first body) := by
  induction next with
  | nil => rfl
  | snoc prior step ih => exact congrArg (inheritedSymbolic step) ih

/-- Named widening preserves the checked guard licensing in the
actual dependent prefix, not only the raw expression. -/
theorem widenSymbolic_licensed (chain : AdaptiveSequential.Chain original terminal)
    {arity : Arity J} {vars : Names VarLabel arity.scope.Variable}
    (context : Signature.Context original.signature arity)
    (body : Symbolic original.compiled.headers vars i d)
    (licensed : body.code.Licensed original.written.domains C (AdaptiveGuards.Writer context)) :
    (widenSymbolic chain body).code.Licensed terminal.written.domains C
      (AdaptiveGuards.Writer (chain.widenContext context)) :=
  (widenSymbolic_code chain body).symm ▸ chain.transport_licensed context body.code licensed

variable (chain : AdaptiveSequential.Chain original terminal)
  (body : Symbolic original.compiled.headers variables i d)
  {Y Z : Diagram.{m,m,m} J} (rows : terminal.Rows Y)
  (valuation : scope.Env Y) (value : (Y.carrier i).At d)

/-- Evaluate a scoped method in the reduct of the final rows, or
evaluate its exact widened syntax in the final model. -/
theorem widenSymbolic_evaluates :
    DemandTerm.Eval (chain.reduct rows) valuation (body.code.lower C) value ↔
      DemandTerm.Eval rows valuation ((widenSymbolic chain body).code.lower C) value := by
  induction chain with
  | nil => rfl
  | snoc prior step ih =>
    exact (ih (step.reduct rows)).trans
      (inheritedSymbolic_evaluates step rows (widenSymbolic prior body) valuation value)

/-- The same named method can be transported through arbitrary finite
append and then through a map of final models. -/
theorem widenSymbolic_map {target : terminal.Rows Z} {map : DiagramMap Y Z}
    (carries : DemandInterpretation.Map rows target map)
    (checked : DemandTerm.Eval (chain.reduct rows) valuation (body.code.lower C) value) :
    DemandTerm.Eval target (valuation.map map) ((widenSymbolic chain body).code.lower C)
        ((map.component i).apply value) :=
  ((widenSymbolic_evaluates chain body rows valuation value).mp checked).map carries

end Symbolic

end NatCubical.Glue.Sections.SignatureSequentialMethodAlignment
