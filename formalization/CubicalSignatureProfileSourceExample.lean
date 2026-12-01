import CubicalSignatureProfileSource
import CubicalSignatureVaryingInfinitary

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Example

open LedgerIteration ConstructorCharts
open BoundSides (CubeSub)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain
private abbrev Functions := Nat → Nat
private abbrev First : Type := PEmpty ⊕ PUnit
private abbrev Last : Type := First ⊕ Functions

inductive Name
  | selected | base | absent

private def namesAt {A : Type} (value : A) : Names Name A where
  lookup | .selected => some value | _ => none
  denotes name found := match name with | .selected => value = found | _ => False
  exact name _ := by cases name <;> simp

private def noNames : Names Name PEmpty where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def sortNames : Names Unit sorts.Obj where
  lookup _ := some ()
  denotes _ value := () = value
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def rootNames : Names Unit PUnit where
  lookup _ := some PUnit.unit
  denotes _ value := PUnit.unit = value
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def branchNames : Names Bool Bool where
  lookup value := some value
  denotes selected value := selected = value
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def sample : Functions := fun n => n*n+1
private def baseSlot : First := .inr PUnit.unit
private def indexSlot : Last := .inr sample

private def dim (externalChoice : Bool) : Nat := if externalChoice then 1 else 0

/-- The written family copies the named seed slot's profile. The
    result copies the profile of the function-indexed slot selected
    by the last binding and increases its cube degree by one. -/
private def headerAt (externalChoice : Bool) : Written Unit Name Bool PEmpty :=
  .product PUnit noNames (fun _ => .literal () (dim externalChoice)) <|
    .product Functions (namesAt baseSlot) (fun _ => .fromArgument .selected 0) <|
      .result (namesAt indexSlot) (.fromArgument .selected 1)

private def table : Table Unit Name Bool PUnit Unit where
  names := rootNames
  declare _ := .external Bool branchNames headerAt

private def firstArity (branch : Bool) : Arity sorts := (.empty : Arity sorts).small () (dim branch)
private def arity (branch : Bool) : Arity sorts := .extend (firstArity branch) Functions
  (fun _ => ()) (fun _ => dim branch)

private def decoded (branch : Bool) : Telescope sorts .empty :=
  .smallProduct PUnit (fun _ => ()) (fun _ => dim branch)
    (.smallProduct Functions (fun _ => ()) (fun _ => dim branch) (.result () (dim branch + 1)))

private def reader (branch : Bool) : ExternalReader Bool (decoded branch) :=
  .product (.product .result)

private theorem branch_reads (branch : Bool) :
    Written.Reads sortNames (headerAt branch) (Prefix.empty sorts) (decoded branch) (reader branch) :=
  .product (fun _ => .literal rfl)
    (.product (fun _ => .fromArgument (address := baseSlot) rfl)
      (.result (.fromArgument (address := indexSlot) rfl)))

private def headers : Table.Checked sortNames table :=
  ⟨fun _ => ⟨.external Bool decoded, .external branchNames reader, .external branch_reads⟩⟩

private noncomputable def solver : Assembly := Assembly.classical
private def sortEq : DecidableEq sorts.Obj := inferInstanceAs (DecidableEq Unit)

/-- With the arbitrary-table evidence policy, the written declaration
    table yields the generated signature and associated readers. -/
theorem actual_headers : Table.check sortNames table solver = some headers :=
  Table.check_replay sortNames table solver Assembly.classical_complete headers

private def op (branch : Bool) : headers.signature.Operation := ⟨PUnit.unit, branch, PUnit.unit⟩

/-- Head lookup itself is executable and distinguishes the two
    generated cube degrees. -/
theorem lookup_compiled_profile (branch : Bool) :
    ((headers.names.lookup ((), [branch])).map fun picked => (headers.signature.head picked).cube) =
      some (dim branch + 1) := by
  cases branch <;> rfl

theorem extra_external_token_rejected :
    headers.names.lookup ((), [false, true]) = none := rfl

theorem named_result_indices_differ :
    (headers.signature.head (op false)).cube = 1 ∧ (headers.signature.head (op true)).cube = 2 :=
  ⟨rfl, rfl⟩

theorem family_shape (branch : Bool) (index : Functions) :
    let shape := (headers.signature.head (op branch)).inputs.scope
    shape.sort (Sum.inr index) = () ∧ shape.cube (Sum.inr index) = dim branch :=
  ⟨rfl, rfl⟩

private abbrev sig := headers.signature

private def firstName (branch : Bool) : (firstArity branch).scope.Variable := .inr PUnit.unit
private def familyName (branch : Bool) : (arity branch).scope.Variable := .inr sample
private def baseName (branch : Bool) : (arity branch).scope.Variable := .inl (firstName branch)

private def fieldNames (branch : Bool) : Names Name (arity branch).scope.Variable where
  lookup | .selected => some (familyName branch) | .base => some (baseName branch) | .absent => none
  denotes name found := match name with
    | .selected => familyName branch = found
    | .base => baseName branch = found
    | .absent => False
  exact name _ := by cases name <;> simp

private theorem picked_exact {branch : Bool} (picked : headers.names.Reference ((), [branch])) :
    picked.val = op branch := by
  have look : headers.names.lookup ((), [branch]) = some (op branch) := by
    cases branch <;> rfl
  exact Option.some.inj (((headers.names.exact _ _).mpr picked.property).symm.trans look)

private theorem resolved_op (branch : Bool) : headers.names.denotes ((), [branch]) (op branch) :=
  (headers.names.exact _ _).mp (by cases branch <;> rfl)

private def namedField (branch : Bool) : DeclarativeRaw.Named.IndexDecl Name headers.names (firstArity branch) () (dim branch) :=
  ⟨(), dim branch, (), CubeSub.identity,
    .project () () () (.restrict (dim branch) (dim branch) CubeSub.identity (.var .selected))⟩

private def rawArgs (branch : Bool) : DeclarativeRaw.Named.Telescope Name headers.names (arity branch) :=
  .extend (.extend .empty noNames (fun _ => none)) (namesAt (firstName branch)) (fun _ => some (namedField branch))

private def firstContext (branch : Bool) : sig.Context (firstArity branch) :=
  .extend .empty (fun _ => none)

private def typedField (branch : Bool) : sig.IndexAt (firstArity branch).scope () (dim branch) :=
  ⟨(), dim branch, (), CubeSub.identity,
    .project () (.restrict CubeSub.identity (.var (firstName branch)))⟩

private def context (branch : Bool) : sig.Context (arity branch) :=
  .extend (firstContext branch) (fun _ => some (typedField branch))

private theorem arguments_read (branch : Bool) : DeclarativeRaw.Named.Telescope.Reads (rawArgs branch) (context branch) :=
  .extend (.extend .empty (fun _ => .absent))
    (fun _ => .present _ (.project () (.restrict CubeSub.identity (.var Name.selected (firstName branch) rfl))))

inductive ResultLaw : sorts.Obj → Nat → Type
  | higher : ResultLaw () 1

private def namedBody : DeclarativeRaw.Named.Source Name headers.names where
  arguments actual := rawArgs actual.2.1
  IndexLaw := ResultLaw
  index {_ _} law := by
    cases law with
    | higher =>
      exact ⟨((), [true]), fun ref => (picked_exact ref).symm ▸ (CubeSub.close false : CubeSub 2 1),
        fun _ => (), fun ref => (picked_exact ref).symm ▸ fieldNames true, fun _ => .var .selected⟩
  Identity := PUnit
  dimension _ := 0
  identity _ := ⟨((), [false]), fun ref => (picked_exact ref).symm ▸ fieldNames false,
    fun _ side => .var (if side then .selected else .base)⟩

private def shape : namedBody.Scoped where
  arguments actual := ⟨context actual.2.1, arguments_read actual.2.1⟩
  indices a := by
    rcases a with ⟨i, d, law⟩
    cases law with
    | higher => exact ⟨⟨op true, resolved_op true⟩, .mk (.var (familyName true)) (.var Name.selected (familyName true) rfl)⟩
  cells _ := ⟨⟨op false, resolved_op false⟩, fun
    | false => .mk (.var (baseName false)) (.var Name.base (baseName false) rfl)
    | true => .mk (.var (familyName false)) (.var Name.selected (familyName false) rfl)⟩

private def emptySupport {arity : Arity sorts} (ctx : sig.Context arity) :
    GuardTransitivity.Local.PrefixSupport chain ctx where
  basis := []
  written _ impossible := by cases impossible
  comparison _ := none

private def policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := sig) chain where
  earlier := emptySupport
  law _ := emptySupport

private def expectedBody : Table.Body sortNames table headers chain :=
  ⟨namedBody, policy⟩

private theorem headers_unique (other : Table.Checked sortNames table) : other = headers :=
  Option.some.inj ((Table.check_replay sortNames table solver Assembly.classical_complete other).symm.trans actual_headers)

private def body (other : Table.Checked sortNames table) : Table.Body sortNames table other chain :=
  (headers_unique other).symm ▸ expectedBody

private theorem checked_guards : (shape.plan policy).Conditions := by
  refine ⟨?_, ?_, fun _ => rfl, ?_⟩
  · intro _
    exact ⟨⟨True.intro, fun absent => by cases absent.property⟩, fun _ => True.intro⟩
  · rintro ⟨i, d, law⟩
    cases law
    exact True.intro
  · intro both
    cases both.2 <;> exact True.intro

private def accepted : namedBody.Accepted policy :=
  ⟨shape, checked_guards⟩

private def compiled : Table.Compiled sortNames table body :=
  ⟨headers, accepted⟩

theorem whole_source_compiles : Table.compile sortNames table solver body sortEq = some compiled :=
  Table.compile_replay sortNames table solver body sortEq Assembly.classical_complete compiled

theorem direct_round_trip :
    DeclarativeRaw.Source.erase accepted.certificate.lower = shape.direct :=
  accepted.direct_round_trip


private abbrev labelDiagram := SignatureVaryingInfinitary.naturalDiagram sorts
private abbrev presentation := accepted.certificate.lower
private abbrev seed := shape.domains.seed chain labelDiagram
private noncomputable abbrev theory := (presentation.lower chain).canonicalTheory seed
private noncomputable abbrev canonical := ConsequentLaws.canonicalAt presentation chain labelDiagram
private noncomputable abbrev inclusion := ConsequentLaws.seedInclusion presentation chain labelDiagram
private noncomputable abbrev records := presentation.model chain labelDiagram

private noncomputable def arguments (branch : Bool) : (arity branch).scope.Env canonical := fun slot =>
  (inclusion.component ((arity branch).scope.sort slot)).apply (d := (arity branch).scope.cube slot) (3 : Nat)

private theorem valid (branch : Bool) : (context branch).Valid records (arguments branch) := by
  refine ⟨⟨True.intro, fun impossible => by cases impossible.property⟩, ?_⟩
  rintro ⟨function, _⟩
  exact .project () (.restrict CubeSub.identity (.var (firstName branch)))

private theorem actual (branch : Bool) :
    ∃ row : records.Row (op branch), ∀ slot, records.input row slot = arguments branch slot := by
  have full := theory.canonical_full seed
  exact full.eligible (op := op branch) (arguments branch)
    (((context branch).valid_iff_checks records full.functional (arguments branch)).mp (valid branch))

private noncomputable def chosenRow (branch : Bool) : records.Row (op branch) :=
  Classical.choose (actual branch)

/-- The true branch produces a 2-cube, and the original named index
    expression computes its selected 1-dimensional observation. -/
theorem higher_branch_computes_named_index :
    let raw := namedBody.index ResultLaw.higher
    let selected := accepted.named.indices ⟨(), 1, ResultLaw.higher⟩
    let law := Signature.Presentation.Law.index (written := presentation) ResultLaw.higher
    let equation := presentation.equation law
    DeclarativeRaw.Named.Reads (raw.names selected.op) (raw.rhs selected.op) equation.result ∧
      DemandTerm.Eval records (fun slot => records.input (chosenRow true) slot)
        (equation.result.lower chain) ((equation.lower chain).observe (records.output (chosenRow true))) :=
  accepted.canonical_named_index labelDiagram ⟨(), 1, ResultLaw.higher⟩ (chosenRow true)

/-- The false branch produces a line with the two original named
    expressions as endpoints on the actual constructor row. -/
theorem lower_branch_computes_named_endpoints (side : Bool) :
    let raw := namedBody.identity PUnit.unit
    let selected := accepted.named.cells PUnit.unit
    let law := Signature.Presentation.Law.endpoint (written := presentation) PUnit.unit side
    let equation := presentation.equation law
    DeclarativeRaw.Named.Reads (raw.names selected.op) (raw.endpoint selected.op side) equation.result ∧
      DemandTerm.Eval records (fun slot => records.input (chosenRow false) slot)
        (equation.result.lower chain) ((equation.lower chain).observe (records.output (chosenRow false))) :=
  accepted.canonical_named_endpoint labelDiagram PUnit.unit side (chosenRow false)


end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Example
