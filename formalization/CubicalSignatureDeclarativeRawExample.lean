import CubicalSignatureDeclarativeRawModels
import CubicalSignatureVaryingInfinitary

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.Example

open Signature
open LedgerIteration ConstructorCharts
open BoundSides (CubeSub)

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain
private abbrev Functions := Nat → Nat
private abbrev one : Arity sorts := (.empty : Arity sorts).small () 0
private abbrev pair : Arity sorts := one.small () 0
private abbrev family : Arity sorts := .extend pair Functions (fun _ => ()) (fun _ => 0)

private def signature : Signature sorts where
  Constructor := Bool
  declare
    | false => .external Functions (fun _ => .decoded ⟨pair, (), 0⟩)
    | true => .decoded ⟨family, (), 1⟩

private def external (function : Functions) : signature.Operation := ⟨false, ⟨function, PUnit.unit⟩⟩
private def caller : signature.Operation := ⟨true, PUnit.unit⟩

private def only : one.scope.Variable := Sum.inr PUnit.unit

private def first : pair.scope.Variable := .inl (.inr PUnit.unit)
private def next : pair.scope.Variable := .inr PUnit.unit

private def view {scope : DemandScope.{0,0,0} sorts} (code : Code signature scope () 0) :
    Code signature scope () 0 := .project () (.restrict CubeSub.identity code)

private def viewRaw {scope : DemandScope.{0,0,0} sorts} (expr : Expr signature scope) :
    Expr signature scope := .project (i := ()) (k := ()) () (.restrict (CubeSub.identity : CubeSub 0 0) expr)

private def earlyIndex : IndexAt signature one.scope () 0 where
  parent := ()
  indexCube := 0
  restrict := CubeSub.identity
  project := ()
  expected := view (.var only)

private def pairContext : Context signature pair :=
  .extend (.extend .empty (fun _ => none)) (fun _ => some earlyIndex)

private def swappedArgs (function : Functions) :
    ∀ slot : (signature.head (external function)).inputs.scope.Variable,
      Code signature pair.scope ((signature.head (external function)).inputs.scope.sort slot)
        ((signature.head (external function)).inputs.scope.cube slot)
  | .inl (.inl impossible) => impossible.elim
  | .inl (.inr .unit) => .var next
  | .inr .unit => .var first

private def swappedRawArgs :
    pair.scope.Variable → Expr signature pair.scope
  | .inl (.inl impossible) => impossible.elim
  | .inl (.inr .unit) => .var next
  | .inr .unit => .var first

private def indexCode (function : Functions) : Code signature pair.scope () 0 :=
  .apply (external function) (swappedArgs function)

private def indexExpr (function : Functions) : Expr signature pair.scope :=
  .call (external function) swappedRawArgs

private theorem reads_index (function : Functions) : Expr.Reads (indexExpr function) (indexCode function) := by
  apply Expr.Reads.call
  rintro ((impossible | first) | next)
  · exact impossible.elim
  · cases first; exact .var _
  · cases next; exact .var _

private def familyIndex (function : Functions) : IndexAt signature pair.scope () 0 :=
  ⟨(), 0, (), CubeSub.identity, indexCode function⟩

private def familyContext : Context signature family :=
  .extend pairContext (fun function => some (familyIndex function))

private def domains : Domains signature where
  context
    | ⟨false, _⟩ => pairContext
    | ⟨true, _⟩ => familyContext

private abbrev Test := DemandTest (signature.profile chain) pair.scope
private def olderGuard : Test := .equal ((view (.var next)).lower chain) ((view (.var first)).lower chain)
private def needed : Test := .equal ((view (.var first)).lower chain) ((view (.var next)).lower chain)

private theorem prior_available : PrefixAssumptions chain pairContext olderGuard :=
  ⟨.inr ⟨PUnit.unit, rfl⟩, rfl⟩

private theorem checked_guard (function : Functions) (guard : (domains.context (external function)).Guard) :
    ((domains.context (external function)).test chain guard).substitutePositive
      (fun slot => (swappedArgs function slot).lower chain) = needed := by
  rcases guard with ((impossible | absent) | actual)
  · exact impossible.elim
  · cases absent.property
  · rcases actual with ⟨actual, _⟩
    cases actual
    rfl

private def firstVariable :
    ∀ {i d}, DemandTerm (signature.profile chain) pair.scope i d → Option pair.scope.Variable
  | _, _, .var name => some name
  | _, _, .restrict _ child => firstVariable child
  | _, _, .project _ child => firstVariable child
  | _, _, .call _ _ => none

private def lhsVariable : Test → Option pair.scope.Variable
  | .equal lhs _ => firstVariable lhs
  | .defined _ => none

theorem reversed_guard_is_not_literal :
    ¬ PrefixAssumptions chain pairContext needed := by
  rintro ⟨guard, read⟩
  have written : pairContext.test chain guard = olderGuard := by
    rcases guard with ((impossible | absent) | actual)
    · exact impossible.elim
    · cases absent.property
    · rcases actual with ⟨actual, _⟩
      cases actual
      rfl
  have unequal : (some next : Option pair.scope.Variable) = some first :=
    congrArg lhsVariable (written.symm.trans read)
  cases (Option.some.inj unequal)

/-- The index calls a particular actual external instance on reversed
    arguments. Its guard follows by symmetry in the earlier prefix. -/
theorem checked_prefix_index (function : Functions) :
    (indexCode function).Licensed domains chain
      (DemandTest.Entails (domains.templates chain) (PrefixAssumptions chain pairContext)) := by
  apply Code.Licensed.apply
  · rintro ((impossible | first) | next)
    · exact impossible.elim
    · cases first; exact .var _
    · cases next; exact .var _
  · intro guard
    rw [checked_guard]
    exact .symmetric (.hyp prior_available)

private def root_guards {i d} : Code signature pair.scope i d → Prop
  | .apply op args => ∀ guard, PrefixAssumptions chain pairContext
      (((domains.context op).test chain guard).substitutePositive (fun slot => (args slot).lower chain))
  | _ => True

private theorem licensed_root_guards {i d} {code : Code signature pair.scope i d}
    (license : code.Licensed domains chain (PrefixAssumptions chain pairContext)) : root_guards code := by
  cases license with
  | var _ => trivial
  | restrict _ _ => trivial
  | project _ _ => trivial
  | apply op args _ admits => exact admits

/-- The literal-premise rule already fails at this actual typed call. -/
theorem literal_prefix_rejects (function : Functions) :
    ¬ (indexCode function).Licensed domains chain (PrefixAssumptions chain pairContext) := by
  intro license
  let guard : (domains.context (external function)).Guard := .inr ⟨PUnit.unit, rfl⟩
  have demanded := licensed_root_guards license guard
  exact reversed_guard_is_not_literal ((checked_guard function guard) ▸ demanded)

private theorem pair_prefix : PrefixTyped chain domains pairContext := by
  constructor
  · exact ⟨True.intro, fun absent => by cases absent.property⟩
  · intro _
    exact .project () (.restrict CubeSub.identity (.var only))

private theorem all_prefixes (op : signature.Operation) : PrefixTyped chain domains (domains.context op) := by
  rcases op with ⟨label, args⟩
  cases label
  · exact pair_prefix
  · exact ⟨pair_prefix, fun actual => checked_prefix_index actual.val⟩

private def rawPair : Telescope signature pair :=
  .extend (.extend .empty (fun _ => none)) (fun _ => some ⟨(), 0, (), CubeSub.identity, viewRaw (.var only)⟩)

private def rawFamily : Telescope signature family :=
  .extend rawPair (fun function => some ⟨(), 0, (), CubeSub.identity, indexExpr function⟩)

private theorem reads_pair : Telescope.Reads rawPair pairContext :=
  .extend (.extend .empty fun _ => rfl) fun _ => rfl

private theorem reads_family : Telescope.Reads rawFamily familyContext := by
  apply Telescope.Reads.extend reads_pair
  intro function
  exact congrArg (fun expr => some (Index.mk () 0 () CubeSub.identity expr))
    (Expr.reads_iff_erasure.mp (reads_index function))

private theorem read_arguments (op : signature.Operation) :
    let args : Telescope signature (signature.head op).inputs := match op with
      | ⟨false, _⟩ => rawPair
      | ⟨true, _⟩ => rawFamily
    Telescope.Reads args (domains.context op) :=
  match op with
  | ⟨false, _⟩ => reads_pair
  | ⟨true, _⟩ => reads_family

private def select (side : Bool) : Functions :=
  if side then fun n => n*n+1 else id

private def argument (function : Functions) : family.scope.Variable := .inr function

private def argumentCode (function : Functions) : Code signature family.scope () 0 :=
  .var (argument function)

inductive IndexLaw : sorts.Obj → Nat → Type
  | atFunction (function : Functions) : IndexLaw () 0

private def rawSource : Source signature where
  arguments
    | ⟨false, _⟩ => rawPair
    | ⟨true, _⟩ => rawFamily
  IndexLaw := IndexLaw
  index {_ _} law := by
    cases law with
    | atFunction function => exact ⟨caller, CubeSub.close false, (), .var (argument function)⟩
  Cell := PUnit
  cell _ := caller
  dimension _ := 0
  endpoint _ side := .var (argument (select side))

private def accepted : rawSource.Certificate chain where
  domains := domains
  reads := read_arguments
  prefixes := all_prefixes
  index {_ _} law := by
    cases law with
    | atFunction function => exact ⟨argumentCode function, .var (argument function), .var (argument function)⟩
  dimension _ := rfl
  face _ side := ⟨argumentCode (select side), .var (argument (select side)), .var (argument (select side))⟩

/-- Arbitrary function-valued indices are kept in both the external
    constructor instances and the infinitary argument/law tables. -/
theorem arbitrary_function_source_certified : rawSource.Admissible chain :=
  (rawSource.certificate_iff).mp ⟨accepted⟩

theorem exact_raw_round_trip : Source.erase accepted.lower = rawSource :=
  accepted.erase_lower

private abbrev labels := SignatureVaryingInfinitary.naturalDiagram sorts
private abbrev seed := domains.seed chain labels
private noncomputable abbrev theory := (accepted.lower.lower chain).canonicalTheory seed
private noncomputable abbrev canonical := ConsequentLaws.canonicalAt accepted.lower chain labels
private noncomputable abbrev inclusion := ConsequentLaws.seedInclusion accepted.lower chain labels
private noncomputable abbrev records := accepted.lower.model chain labels

private theorem complete : FullTarget records (domains.templates chain) :=
  theory.canonical_full seed

private noncomputable def pairEnv : pair.scope.Env canonical := fun slot =>
  ((inclusion.component (pair.scope.sort slot)).apply (d := pair.scope.cube slot) (3 : Nat))

private theorem pair_valid : pairContext.Valid records pairEnv := by
  refine ⟨⟨True.intro, fun absent => by cases absent.property⟩, ?_⟩
  intro actual
  rcases actual with ⟨actual, _⟩
  cases actual
  exact .project () (.restrict CubeSub.identity (.var only))

private theorem each_index_total (function : Functions) :
    ∃ value, DemandTerm.Eval records pairEnv ((indexCode function).lower chain) value :=
  index_total pairContext (checked_prefix_index function) complete pairEnv pair_valid

private noncomputable def valueAt (function : Functions) := Classical.choose (each_index_total function)

private noncomputable def entireEnv : family.scope.Env canonical
  | .inl slot => pairEnv slot
  | .inr function => valueAt function

private theorem entire_valid : familyContext.Valid records entireEnv := by
  refine ⟨pair_valid, ?_⟩
  intro actual
  have output : (canonical.arrow ()).apply
      ((canonical.carrier ()).restrict (valueAt actual.val) CubeSub.identity) = valueAt actual.val :=
    (canonical.identity _).trans ((canonical.carrier ()).identity _)
  change DemandTerm.Eval records pairEnv ((indexCode actual.val).lower chain)
    ((canonical.arrow ()).apply ((canonical.carrier ()).restrict (valueAt actual.val) CubeSub.identity))
  exact output.symm ▸ Classical.choose_spec (each_index_total actual.val)

private theorem actual_row_exists :
    ∃ row : records.Row caller, ∀ slot, records.input row slot = entireEnv slot :=
  complete.eligible (op := caller) entireEnv ((familyContext.valid_iff_checks records complete.functional entireEnv).mp entire_valid)

private noncomputable def actualRow := Classical.choose actual_row_exists

/-- The regenerated program computes both unaltered raw endpoints on a
    real constructor row carrying the entire function-indexed table. -/
theorem actual_raw_endpoints (side : Bool) :
    let law := Presentation.Law.endpoint (written := accepted.lower) PUnit.unit side
    let eq := accepted.lower.equation law
    Expr.Reads (rawSource.endpoint PUnit.unit side) eq.result ∧
      DemandTerm.Eval records (fun slot => records.input actualRow slot) (eq.result.lower chain)
        ((eq.lower chain).observe (records.output actualRow)) :=
  accepted.canonical_source_computes labels (Presentation.Law.endpoint (written := accepted.lower) PUnit.unit side) actualRow

/-- Every function-indexed field has its original written computation
    at the same actual row. In particular the family is not sampled. -/
theorem actual_raw_index (function : Functions) :
    let law := Presentation.Law.index (written := accepted.lower) (.atFunction function)
    let eq := accepted.lower.equation law
    Expr.Reads ((rawSource.index (.atFunction function)).rhs) eq.result ∧
      DemandTerm.Eval records (fun slot => records.input actualRow slot) (eq.result.lower chain)
        ((eq.lower chain).observe (records.output actualRow)) :=
  accepted.canonical_source_computes labels (.index (.atFunction function)) actualRow

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.Example
