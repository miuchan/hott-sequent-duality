import CubicalSignatureRawDomains

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarationCompiler

open HeadResolution (Names Registry)
open ConstructorOperands

universe m

/-- The source writes sort tokens and cube sizes. An external binder
    selects a branch in its own host type. A small product retains all
    positions of its index type, with independently written sorts and cubes. -/
inductive Written : Type (m+1) where
  | result (sort cube : Nat)
  | small (sort cube : Nat) (next : Written)
  | product (I : Type m) (sort cube : I → Nat) (next : Written)
  | external (I : Type m) (names : Names I) (next : I → Written)

variable {J : SortCategory.{m,m}} (sortNames : Names J.Obj)

/-- Declarative reading of the written binder list at the actual
    retained prefix. Every external branch still occurs in the result. -/
inductive Reads : {prior : Arity J} → Written.{m} → (decoded : Telescope J prior) → HeadResolution.Reader decoded → Prop where
  | result {prior : Arity J} {token cube : Nat} {sort : J.Obj} :
      sortNames.denotes token sort → Reads (.result token cube) (.result (prior := prior) sort cube) .result
  | small {prior : Arity J} {token cube : Nat} {sort : J.Obj} {raw : Written.{m}}
      {next : Telescope J (prior.small sort cube)} {reader : HeadResolution.Reader next} :
      sortNames.denotes token sort → Reads raw next reader →
        Reads (.small token cube raw) (.small sort cube next) (.small reader)
  | product {prior : Arity J} {I : Type m} {tokens cubes : I → Nat} {sorts : I → J.Obj} {raw : Written.{m}}
      {next : Telescope J (.extend prior I sorts cubes)} {reader : HeadResolution.Reader next} :
      (∀ i, sortNames.denotes (tokens i) (sorts i)) → Reads raw next reader →
        Reads (.product I tokens cubes raw) (.smallProduct I sorts cubes next) (.smallProduct reader)
  | external {prior : Arity J} {I : Type m} {names : Names I} {raw : I → Written.{m}}
      {next : I → Telescope J prior} {readers : ∀ i, HeadResolution.Reader (next i)} :
      (∀ i, Reads (raw i) (next i) (readers i)) → Reads (.external I names raw) (.external I next) (.external names readers)

structure Checked (prior : Arity J) (raw : Written.{m}) where
  telescope : Telescope J prior
  reader : HeadResolution.Reader telescope
  reads : Reads sortNames raw telescope reader

/-- Pointwise evidence is supplied for an arbitrary index type.
    It is needed only at genuinely infinitary declaration nodes. -/
structure Defined {I : Type m} {A : I → Type (m+1)} (attempt : ∀ i, Option (A i)) : Type (m+1) where
  atIndex : ∀ i, (attempt i).isSome

structure Solver : Type (m+2) where
  supply : ∀ {I : Type m} {A : I → Type (m+1)} (attempt : ∀ i, Option (A i)), Option (Defined attempt)

def Solver.Complete (solver : Solver.{m}) : Prop :=
  ∀ {I : Type m} {A : I → Type (m+1)} (attempt : ∀ i, Option (A i)), Nonempty (Defined attempt) →
    ∃ proof, solver.supply attempt = some proof

variable (solver : Solver.{m})

private def checkedSort (token : Nat) : Option (ULift.{m+1,m} {sort : J.Obj // sortNames.denotes token sort}) :=
  ((sortNames.read token).attach).map fun found => ⟨⟨found.val, (sortNames.exact_read _ _).mp found.property⟩⟩

/-- The typed binder list and its argument reader are produced together
    by structural recursion on the written declaration. -/
def check : (raw : Written.{m}) → (prior : Arity J) → Option (Checked sortNames prior raw)
  | .result token cube, _ => (checkedSort sortNames token).map fun selected =>
    ⟨.result selected.down.val cube, .result, .result selected.down.property⟩
  | .small token cube raw, prior => do
    let selected ← checkedSort sortNames token
    let accepted ← check raw (prior.small selected.down.val cube)
    return ⟨.small selected.down.val cube accepted.telescope, .small accepted.reader,
      .small selected.down.property accepted.reads⟩
  | .product I tokens cubes raw, prior => do
    let attempts := fun i => checkedSort sortNames (tokens i)
    let seen ← solver.supply attempts
    let sorts := fun i => ((attempts i).get (seen.atIndex i)).down.val
    let accepted ← check raw (.extend prior I sorts cubes)
    return ⟨.smallProduct I sorts cubes accepted.telescope, .smallProduct accepted.reader,
      .product (fun i => ((attempts i).get (seen.atIndex i)).down.property) accepted.reads⟩
  | .external I names raw, prior => do
    let attempts := fun i => check (raw i) prior
    let seen ← solver.supply attempts
    let branches := fun i => (attempts i).get (seen.atIndex i)
    return ⟨.external I (fun i => (branches i).telescope), .external names (fun i => (branches i).reader),
      .external (fun i => (branches i).reads)⟩
termination_by structural raw => raw

private theorem checkedSort_found (token : Nat) (sort : J.Obj) (named : sortNames.denotes token sort) :
    checkedSort sortNames token = some ⟨⟨sort, named⟩⟩ := by
  unfold checkedSort
  rw [Option.attach_eq_some (sortNames.read token) ⟨sort, (sortNames.exact_read token sort).mpr named⟩]
  rfl

theorem check_of_reads (complete : solver.Complete) {prior : Arity J} {raw : Written.{m}}
    {declaration : Telescope J prior} {reader : HeadResolution.Reader declaration}
    (reading : Reads sortNames raw declaration reader) :
    ∃ checked, check sortNames solver raw prior = some checked ∧ checked.telescope = declaration := by
  induction reading with
  | @result prior token cube sort named =>
    rw [check, checkedSort_found sortNames token sort named]
    exact ⟨_, rfl, rfl⟩
  | @small prior token cube sort raw next _ named _ priorRead =>
    obtain ⟨sub, found, decoded⟩ := priorRead
    rw [check, checkedSort_found sortNames token sort named]
    change ∃ checked, (check sortNames solver raw (prior.small sort cube)).bind _ = some checked ∧ _
    rw [found]
    exact ⟨_, rfl, congrArg (Telescope.small sort cube) decoded⟩
  | @product prior I tokens cubes sorts raw next _ named _ priorRead =>
    let attempts := fun i => checkedSort sortNames (tokens i)
    have found i : attempts i = some ⟨⟨sorts i, named i⟩⟩ := checkedSort_found sortNames (tokens i) (sorts i) (named i)
    let defined : Defined attempts := ⟨fun i => Option.isSome_of_eq_some (found i)⟩
    obtain ⟨selected, supplied⟩ := complete attempts ⟨defined⟩
    let obtained := fun i => ((attempts i).get (selected.atIndex i)).down.val
    have profiles : obtained = sorts := funext fun i =>
      congrArg (fun value => value.down.val) (Option.get_of_eq_some (selected.atIndex i) (found i))
    obtain ⟨sub, checked, decoded⟩ := priorRead
    rw [check]
    change ∃ checked, (solver.supply attempts).bind _ = some checked ∧ _
    rw [supplied]
    have runs (actual : I → J.Obj) (agrees : actual = sorts) :
        ∃ entry, check sortNames solver raw (.extend prior I actual cubes) = some entry ∧
          Telescope.smallProduct I actual cubes entry.telescope = Telescope.smallProduct I sorts cubes next := by
      subst actual
      exact ⟨sub, checked, congrArg (Telescope.smallProduct I sorts cubes) decoded⟩
    obtain ⟨entry, seen, read⟩ := runs obtained profiles
    change ∃ checked, (check sortNames solver raw (.extend prior I obtained cubes)).bind _ = some checked ∧ _
    rw [seen]
    exact ⟨_, rfl, read⟩
  | @external prior I names source branches _ _ priorRead =>
    let attempts := fun i => check sortNames solver (source i) prior
    let defined : Defined attempts := ⟨fun i => by
      obtain ⟨_, ok, _⟩ := priorRead i
      exact Option.isSome_of_eq_some ok⟩
    obtain ⟨selected, supplied⟩ := complete attempts ⟨defined⟩
    have exactBranches (i : I) : ((attempts i).get (selected.atIndex i)).telescope = branches i := by
      obtain ⟨entry, ok, decoded⟩ := priorRead i
      exact (congrArg Checked.telescope (Option.get_of_eq_some (selected.atIndex i) ok)).trans decoded
    rw [check]
    change ∃ checked, (solver.supply attempts).bind _ = some checked ∧ _
    rw [supplied]
    exact ⟨_, rfl, congrArg (Telescope.external I) (funext exactBranches)⟩

theorem check_iff (complete : solver.Complete) (prior : Arity J) (raw : Written.{m}) :
    (∃ checked, check sortNames solver raw prior = some checked) ↔
      ∃ declaration : Telescope J prior, ∃ reader, Reads sortNames raw declaration reader := by
  constructor
  · rintro ⟨checked, _⟩
    exact ⟨checked.telescope, checked.reader, checked.reads⟩
  · rintro ⟨declaration, reader, reading⟩
    obtain ⟨checked, selected, _⟩ := check_of_reads sortNames solver complete reading
    exact ⟨checked, selected⟩

/-- Top-level constructor names form a finite written table. The
    binders of one constructor may still branch over arbitrary types. -/
structure Table where
  count : Nat
  name : Fin count → Nat
  declare : Fin count → Written.{m}

namespace Table

variable (written : Table.{m})

def Distinct : Prop := ∀ first next, written.name first = written.name next → first = next

def distinctDecision : Decidable written.Distinct :=
  Finite.all written.count _ fun first =>
    Finite.all written.count _ fun next => inferInstanceAs (Decidable (written.name first = written.name next → first = next))

private def find : (n : Nat) → (Fin n → Nat) → Nat → Option (Fin n)
  | 0, _, _ => none
  | n+1, names, token =>
    if token = names 0 then some 0 else (find n (fun i => names i.succ) token).map Fin.succ

private theorem find_iff (n : Nat) (names : Fin n → Nat)
    (injective : ∀ a b, names a = names b → a = b) (token : Nat) (index : Fin n) :
    find n names token = some index ↔ token = names index := by
  induction n with
  | zero => exact Fin.elim0 index
  | succ n prior =>
    refine Fin.cases ?_ (fun tail => ?_) index
    · by_cases first : token = names 0
      · simp [find, first]
      · simp [find, first, Option.map_eq_some_iff, Fin.succ_ne_zero]
    · by_cases first : token = names 0
      · have different : token ≠ names tail.succ := fun same =>
          (Fin.succ_ne_zero tail) (injective tail.succ 0 (same.symm.trans first))
        rw [find, ite_eq_left first]
        exact ⟨fun someSame => (Fin.succ_ne_zero tail (Option.some.inj someSame).symm).elim,
          fun same => (different same).elim⟩
      · simp only [find, ite_eq_right first, Option.map_eq_some_iff]
        constructor
        · rintro ⟨found, seen, same⟩
          have eq : found = tail := Fin.succ_inj.mp same
          subst found
          exact (prior _ (fun a b same => Fin.succ_inj.mp (injective a.succ b.succ same)) tail).mp seen
        · intro named
          exact ⟨tail, (prior _ (fun a b same => Fin.succ_inj.mp (injective a.succ b.succ same)) tail).mpr named, rfl⟩

def names (unique : written.Distinct) : Names (ULift.{m,0} (Fin written.count)) where
  read token := (find written.count written.name token).map ULift.up
  denotes token index := token = written.name index.down
  exact_read token index := by
    cases index with
    | up slot =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨found, read, same⟩
        have slotEqual := congrArg ULift.down same
        change found = slot at slotEqual
        subst found
        exact (find_iff written.count written.name unique token slot).mp read
      · intro read
        exact ⟨slot, (find_iff written.count written.name unique token slot).mpr read, rfl⟩

structure Accepted where
  distinct : written.Distinct
  declaration : ∀ index, Checked sortNames .empty (written.declare index)

namespace Accepted

variable {written sortNames} (checked : Accepted sortNames written)

def signature : InterleavedSignature J where
  Constructor := ULift.{m,0} (Fin written.count)
  declare root := (checked.declaration root.down).telescope

def registry : Registry checked.signature where
  constructors := written.names checked.distinct
  binders root := (checked.declaration root.down).reader

/-- Registry success identifies the written declaration and keeps the
    order of external choices in its generated reader. -/
theorem lookup_iff (token : Nat) (arguments : List Nat) (result : checked.signature.Operation) :
    checked.registry.lookup token arguments = some result ↔
      token = written.name result.1.down ∧ ((checked.declaration result.1.down).reader).Reads arguments result.2 :=
  checked.registry.lookup_iff token arguments result

theorem written_declaration (operation : checked.signature.lower.Operation) :
    Reads sortNames (written.declare (checked.signature.decode operation).1.down)
      (checked.signature.declare (checked.signature.decode operation).1)
      (checked.registry.binders (checked.signature.decode operation).1) :=
  (checked.declaration (checked.signature.decode operation).1.down).reads

end Accepted

/-- Reject duplicate constructor tokens and check every written
    declaration before exposing its generated registry. -/
def check : Option (Accepted sortNames written) :=
  letI := written.distinctDecision
  if unique : written.Distinct then
    (Finite.tables written.count (fun root => DeclarationCompiler.check sortNames solver (written.declare root) .empty)).map
      (fun accepted => ⟨unique, accepted⟩)
  else none

theorem check_iff (complete : solver.Complete) :
    (∃ accepted, written.check sortNames solver = some accepted) ↔
      written.Distinct ∧ ∀ root, ∃ telescope : Telescope J .empty, ∃ reader, Reads sortNames (written.declare root) telescope reader := by
  constructor
  · rintro ⟨accepted, _⟩
    exact ⟨accepted.distinct, fun root => ⟨(accepted.declaration root).telescope, (accepted.declaration root).reader,
      (accepted.declaration root).reads⟩⟩
  · rintro ⟨unique, checked⟩
    let attempt := fun root => DeclarationCompiler.check sortNames solver (written.declare root) .empty
    have defined (root : Fin written.count) : (attempt root).isSome := by
      obtain ⟨accepted, good⟩ := (DeclarationCompiler.check_iff sortNames solver complete _ _).mpr (checked root)
      exact Option.isSome_of_eq_some good
    let entries := fun root => (attempt root).get (defined root)
    have collected : Finite.tables written.count attempt = some entries :=
      (Finite.tables_eq_some written.count attempt entries).mpr (fun root => (Option.some_get (defined root)).symm)
    unfold check
    rw [dite_eq_left unique, collected]
    exact ⟨⟨unique, entries⟩, rfl⟩

theorem duplicate_rejected (duplicate : ¬ written.Distinct) : written.check sortNames solver = none := by
  simp [check, duplicate]

end Table

namespace Examples

open BoundSides (CubeSub)
open RawBoundary (RawContext RawDomains RawSignature ScopeReader LawReader)
open InfinitaryOperands (Slot)

private def sorts : Names UnboundedProfile.sorts.Obj where
  read token := if token = 42 then some () else none
  denotes token _ := token = 42
  exact_read token value := by
    cases value
    by_cases same : token = 42 <;> simp [same]

private def source : Table.{0} where
  count := 1
  name _ := 11
  declare _ := .small 42 0 (.result 42 1)

private def exampleSolver : Solver.{0} where
  supply _ := none

private def parsed : Checked sorts .empty (.small 42 0 (.result 42 1)) where
  telescope := .small () 0 (.result () 1)
  reader := .small .result
  reads := .small rfl (.result rfl)

private def heads : Table.Accepted sorts source where
  distinct left right _ := by
    apply Fin.ext
    have first : left.val < 1 := left.isLt
    have next : right.val < 1 := right.isLt
    omega
  declaration _ := parsed

theorem heads_checked : source.check sorts exampleSolver = some heads := by
  unfold Table.check
  rw [dite_eq_left heads.distinct]
  have table : Finite.tables source.count (fun root => check sorts exampleSolver (source.declare root) .empty) =
      some heads.declaration :=
    (Finite.tables_eq_some _ _ _).mpr (fun _ => rfl)
  rw [table]
  rfl

private abbrev sig := heads.signature
private abbrev registry := heads.registry

private def edge : sig.lower.Operation := by
  let label : sig.Constructor := ULift.up ⟨0, by change 0 < 1; decide⟩
  refine ⟨label, ?_⟩
  change PUnit
  exact PUnit.unit

private def slot (op : sig.lower.Operation) : Slot op := .inr PUnit.unit

private def emptyDomains : Signature.Domains sig.lower where
  context _ := .extend .empty (fun _ => none)

private def decideSort : DecidableEq UnboundedProfile.sorts.Obj :=
  show DecidableEq Unit from inferInstance

private def scopeReader : ScopeReader (registry := registry) (C := UnboundedProfile.chain) emptyDomains where
  variables _ := ⟨fun _ => none, fun _ _ => False, fun _ _ => by simp⟩
  supplier _ := ⟨decideSort, fun _ _ _ => none⟩

private def domains : RawDomains (registry := registry) where
  context _ := .extend .empty (fun _ => none)

private def selectedDomains : domains.Certificates emptyDomains scopeReader :=
  fun _ => ⟨PUnit.unit, fun _ => PUnit.unit⟩

private def lawReader : LawReader (C := UnboundedProfile.chain)
    (domains.decode emptyDomains scopeReader selectedDomains) registry where
  variables op :=
    { read := fun token => if token = 8 then some (slot op) else none
      denotes := fun token localName => token = 8 ∧ slot op = localName
      exact_read := by intro token localName; by_cases same : token = 8 <;> simp [same] }
  supplier _ := ⟨decideSort, fun _ _ _ => none⟩

private def identity : RawBoundary.Identity registry 0 where
  head := 11
  tape := []
  endpoint
    | false, _ => .restrict 0 0 CubeSub.identity (.var 8)
    | true, _ => .project () () () (.var 8)

private def rawLaws : RawBoundary.Presentation registry where
  IndexLaw _ _ := PEmpty
  index := PEmpty.elim
  Cell := PUnit
  dimension _ := 0
  boundary _ := identity

private def checkedIdentity : identity.Certified _ lawReader :=
  (identity.check _ lawReader).get (by decide)

private def fullSource : RawSignature (registry := registry) := ⟨domains, rawLaws⟩

private def checkedSource : fullSource.Certified emptyDomains scopeReader where
  arguments := selectedDomains
  domainsTyped := fun _ => ⟨True.intro, fun tag => by cases tag.property⟩
  lawReader := lawReader
  laws := ⟨fun law => PEmpty.elim law, fun _ => checkedIdentity⟩

/-- A written head token and argument binder select the checked
    identity through the generated registry. The source endpoint terms
    exercise both signed restriction and a structural sort projection. -/
theorem source_identity_checked :
    identity.check _ lawReader = some checkedIdentity ∧
      (checkedSource.lower.cell PUnit.unit) = edge := by
  constructor
  · exact (Option.some_get (by decide)).symm
  · rfl

/-- In the canonical model of the actual checked sources, each
    endpoint of every row is the original retained argument. -/
theorem endpoints_compute (base : Diagram UnboundedProfile.sorts) (side : Bool)
    (row : (checkedSource.lower.model UnboundedProfile.chain base).Row edge) :
    let presentation := checkedSource.lower
    let rows := presentation.model UnboundedProfile.chain base
    let id := presentation.identity PUnit.unit
    Presheaf.restrict _ (rows.output row) (id.face side) = rows.input row (slot edge) := by
  let presentation := checkedSource.lower
  let rows := presentation.model UnboundedProfile.chain base
  let carrier := (CanonicalDisplayed.canonical ((presentation.lower UnboundedProfile.chain).canonicalTheory
    (presentation.domains.seed UnboundedProfile.chain base)) (presentation.domains.seed UnboundedProfile.chain base))
  let env := fun slot => rows.input row slot
  have derived := presentation.canonical_endpoint UnboundedProfile.chain base checkedSource.typed PUnit.unit side row
  have licensed := ((presentation.lower UnboundedProfile.chain).canonicalTheory
    (presentation.domains.seed UnboundedProfile.chain base)).canonical_full (presentation.domains.seed UnboundedProfile.chain base)
  have exactSource : DemandTerm.Eval rows env (((presentation.identity PUnit.unit).endpoint side).lower UnboundedProfile.chain)
      (rows.input row (slot edge)) := by
    cases side
    · have readIdentity := (carrier.carrier ()).identity (rows.input row (slot edge))
      exact readIdentity ▸ DemandTerm.Eval.restrict CubeSub.identity (DemandTerm.Eval.var (records := rows)
        (scope := (sig.lower.head edge).inputs.scope) (env := env) (slot edge))
    · have readIdentity := carrier.identity (rows.input row (slot edge))
      exact readIdentity ▸ DemandTerm.Eval.project (UnboundedProfile.sorts.id ()) (DemandTerm.Eval.var (records := rows)
        (scope := (sig.lower.head edge).inputs.scope) (env := env) (slot edge))
  exact LedgerIteration.TargetEvaluation.unique rows env licensed.functional _ derived exactSource

end Examples

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarationCompiler
