import CubicalSignatureIndependentSource
import CubicalSignatureVaryingInfinitary

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.Example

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

private def rawOp (branch : Bool) : table.RawOperation := ⟨PUnit.unit, branch, PUnit.unit⟩
private abbrev firstLayout : Layout := .extend .empty PUnit
private abbrev actualLayout : Layout := .extend firstLayout Functions

private theorem plain_lookup (branch : Bool) : table.rawLookup ((), [branch]) = some (rawOp branch) := by
  cases branch <;> rfl

private theorem selected_raw (branch : Bool) : headers.rawOperation (op branch) = rawOp branch := by
  have lookup : headers.names.lookup ((), [branch]) = some (op branch) := by
    cases branch <;> rfl
  have mapped := headers.raw_lookup_iff ((), [branch])
  rw [lookup, plain_lookup] at mapped
  exact Option.some.inj mapped

private def placements (branch : Bool) : Layout.Fits sorts actualLayout (arity branch) :=
  .extend (.extend .empty)

private theorem placements_eq (branch : Bool) : headers.inputFit (op branch) = placements branch :=
  Subsingleton.elim _ _

private def rawEarlier : Domains (J := sorts) table firstLayout :=
  .extend .empty noNames (fun _ => none)

private def rawField (branch : Bool) : Index (J := sorts) table :=
  ⟨(), dim branch, ⟨(), dim branch, (), CubeSub.identity⟩,
    .project () () () (.restrict (dim branch) (dim branch) CubeSub.identity (.var .selected))⟩

private def rawDomains (branch : Bool) : Domains (J := sorts) table actualLayout :=
  .extend rawEarlier (namesAt baseSlot) (fun _ => some (rawField branch))

private def finalNames : Names Name actualLayout.Slot where
  lookup | .base => some (.inl baseSlot) | .selected => some indexSlot | .absent => none
  denotes name slot := match name with | .base => Sum.inl baseSlot = slot | .selected => indexSlot = slot | .absent => False
  exact n _ := by
    cases n
    · exact ⟨Option.some.inj, congrArg some⟩
    · exact ⟨Option.some.inj, congrArg some⟩
    · constructor
      · intro impossible
        cases impossible
      · exact False.elim

inductive IndexLaw : sorts.Obj → Nat → Type
  | higher : IndexLaw () 1

/-- This record is written over the raw declarations and explicit
    lexical bindings alone, before any checked header exists. -/
private def rawBody : Body (J := sorts) table where
  arguments raw := rawDomains raw.2.1
  IndexLaw := IndexLaw
  index {_ _} law := by
    cases law with
    | higher => exact ⟨((), [true]), ⟨(), 2, (), CubeSub.close false⟩, fun _ => finalNames, fun _ => .var .selected⟩
  Identity := PUnit
  identity _ := ⟨((), [false]), 0, fun _ => finalNames, fun _ side => .var (if side then .selected else .base)⟩

private def namedField (branch : Bool) :
    DeclarativeRaw.Named.IndexDecl Name headers.names (firstArity branch) () (dim branch) :=
  ⟨(), dim branch, (), CubeSub.identity,
    .project () () () (.restrict (dim branch) (dim branch) CubeSub.identity (.var .selected))⟩

private def namedArguments (branch : Bool) : DeclarativeRaw.Named.Telescope Name headers.names (arity branch) :=
  .extend (.extend .empty (Layout.Fits.bindings (J := sorts) .empty noNames) (fun _ => none))
    ((Layout.Fits.extend (J := sorts) .empty : Layout.Fits sorts firstLayout (firstArity branch)).bindings (namesAt baseSlot))
    (fun _ => some (namedField branch))

private theorem lower_earlier (branch : Bool) :
    Domains.lower headers sortEq solver (.extend .empty : Layout.Fits sorts firstLayout (firstArity branch)) rawEarlier =
      some (.extend .empty ((Layout.Fits.empty (J := sorts)).bindings noNames) (fun _ => none)) := by
  exact Domains.lower_extend_replay headers sortEq solver Assembly.classical_complete
    .empty .empty noNames (fun _ : PUnit => none) .empty rfl (fun _ => none) (fun _ => rfl)

private theorem lower_args (branch : Bool) :
    Domains.lower headers sortEq solver (placements branch) (rawDomains branch) = some (namedArguments branch) := by
  exact Domains.lower_extend_replay headers sortEq solver Assembly.classical_complete
    (.extend .empty) rawEarlier (namesAt baseSlot) (fun _ : Functions => some (rawField branch))
    (.extend .empty ((Layout.Fits.empty (J := sorts)).bindings noNames) (fun _ => none))
    (lower_earlier branch) (fun _ => some (namedField branch)) (fun _ => by cases branch <;> rfl)

private theorem every_argument (actual : sig.Operation) :
    Domains.lower headers sortEq solver (headers.inputFit actual) (rawBody.arguments (headers.rawOperation actual)) =
      some (namedArguments actual.2.1) := by
  rcases actual with ⟨root, branch, item⟩
  cases root
  cases item
  change Domains.lower headers sortEq solver (headers.inputFit (op branch)) (rawBody.arguments (headers.rawOperation (op branch))) =
    some (namedArguments branch)
  have rawEq : rawBody.arguments (headers.rawOperation (op branch)) = rawDomains branch := by
    change rawDomains (headers.rawOperation (op branch)).2.1 = rawDomains branch
    rw [selected_raw]
    rfl
  rw [placements_eq, rawEq]
  exact lower_args branch

private def allNames (branch : Bool) : Names Name (arity branch).scope.Variable :=
  (placements branch).bindings finalNames

private def firstName (branch : Bool) : (arity branch).scope.Variable := .inl (.inr PUnit.unit)
private def familyName (branch : Bool) : (arity branch).scope.Variable := .inr sample
private def firstIndex (branch : Bool) : (firstArity branch).scope.Variable := .inr PUnit.unit

private theorem name_base (branch : Bool) : (allNames branch).denotes Name.base (firstName branch) := rfl
private theorem name_family (branch : Bool) : (allNames branch).denotes Name.selected (familyName branch) := rfl

private theorem exact_op {branch : Bool} (ref : headers.names.Reference ((), [branch])) : ref.val = op branch :=
  Option.some.inj (((headers.names.exact _ _).mpr ref.property).symm.trans (by cases branch <;> rfl))

private def namesFor {branch : Bool} (ref : headers.names.Reference ((), [branch])) :
    Names Name (sig.head ref.val).inputs.scope.Variable :=
  (exact_op ref).symm ▸ allNames branch

private def namedEquation : DeclarativeRaw.Named.Equation Name headers.names () 1 where
  subject := ((), [true])
  face ref := (exact_op ref).symm ▸ (CubeSub.close false : CubeSub 2 1)
  arrow _ := ()
  names := namesFor
  rhs _ := .var .selected

private def namedCell : DeclarativeRaw.Named.Cell Name headers.names 0 where
  subject := ((), [false])
  names := namesFor
  endpoint _ side := .var (if side then .selected else .base)

private theorem raw_names_eq {b : Bool} (ref : headers.names.Reference ((), [b])) :
    (headers.inputFit ref.val).bindings finalNames = namesFor ref := by
  have eq := exact_op ref
  cases ref with
  | mk actual read =>
    change actual = op b at eq
    subst actual
    change (headers.inputFit (op b)).bindings finalNames = allNames b
    rw [placements_eq]
    rfl

private theorem lower_selected_eq : (rawBody.index IndexLaw.higher).lower headers sortEq = some namedEquation := by
  let pick : headers.names.Reference ((), [true]) := ⟨op true, (headers.names.exact _ _).mp rfl⟩
  unfold Equation.lower
  change (match headers.names.read ((), [true]) with
    | none => none
    | some selected => _) = _
  rw [headers.names.read_exact pick]
  have faces : (rawBody.index IndexLaw.higher).observe.check sortEq () 2 =
      some ⟨rfl, rfl⟩ := rfl
  change (Option.map _ ((rawBody.index IndexLaw.higher).observe.check sortEq () 2)) = _
  rw [faces]
  let translated : DeclarativeRaw.Named.Equation Name headers.names () 1 :=
    { subject := ((), [true])
      face := fun ref => congrArg (fun operation => (sig.head operation).cube) (exact_op ref).symm ▸
        (CubeSub.close false : CubeSub 2 1)
      arrow := fun _ => ()
      names := fun ref => (headers.inputFit ref.val).bindings finalNames
      rhs := fun _ => .var .selected }
  change some translated = some namedEquation
  apply congrArg some
  have locations : translated.names = namedEquation.names := funext raw_names_eq
  have signed : translated.face = namedEquation.face := by
    funext ref
    have eq := exact_op ref
    cases ref with
    | mk actual read =>
      change actual = op true at eq
      subst actual
      rfl
  let make (face : ∀ ref : headers.names.Reference ((), [true]), CubeSub (sig.head ref.val).cube 1)
      (names : ∀ ref : headers.names.Reference ((), [true]), Names Name (sig.head ref.val).inputs.scope.Variable) :
      DeclarativeRaw.Named.Equation Name headers.names () 1 :=
    ⟨((), [true]), face, fun _ => (), names, fun _ => .var Name.selected⟩
  exact (congrArg (fun face => make face translated.names) signed).trans
    (congrArg (make namedEquation.face) locations)

private theorem lower_selected_cell :
    (rawBody.identity PUnit.unit).lower headers = namedCell := by
  unfold Cell.lower namedCell
  congr 1
  exact funext raw_names_eq

private def namedBody : DeclarativeRaw.Named.Source Name headers.names where
  arguments actual := namedArguments actual.2.1
  IndexLaw := IndexLaw
  index {_ _} law := by cases law; exact namedEquation
  Identity := PUnit
  dimension _ := 0
  identity _ := namedCell

private theorem body_lowered : rawBody.lower headers sortEq solver = some namedBody := by
  have assembled := Body.lower_replay rawBody headers sortEq solver Assembly.classical_complete
    (fun actual : sig.Operation => namedArguments actual.2.1)
    (fun (a : (i : sorts.Obj) × (d : Nat) × IndexLaw i d) => namedBody.index a.2.2)
    every_argument (fun ⟨i,d,law⟩ => by cases law; exact lower_selected_eq)
  have cells : (fun name : PUnit => (rawBody.identity name).lower headers) = (fun _ => namedCell) :=
    funext fun name => by cases name; exact lower_selected_cell
  exact assembled.trans (congrArg (fun law => some ({
    arguments := fun actual => namedArguments actual.2.1
    IndexLaw := IndexLaw
    index := fun name => namedBody.index name
    Identity := PUnit
    dimension := fun _ => 0
    identity := law } : DeclarativeRaw.Named.Source Name headers.names)) cells)


private def typedField (branch : Bool) : Signature.IndexAt sig (firstArity branch).scope () (dim branch) :=
  ⟨(), dim branch, (), CubeSub.identity,
    .project () (.restrict CubeSub.identity (.var (firstIndex branch)))⟩

private def typedContext (branch : Bool) : Signature.Context sig (arity branch) :=
  .extend (.extend .empty (fun _ => none)) (fun _ => some (typedField branch))

private theorem arguments_read (branch : Bool) :
    DeclarativeRaw.Named.Telescope.Reads (namedArguments branch) (typedContext branch) :=
  .extend (.extend .empty (fun _ => .absent))
    (fun _ => .present _ (.project () (.restrict CubeSub.identity (.var Name.selected (firstIndex branch) rfl))))

private theorem denoted (branch : Bool) : headers.names.denotes ((), [branch]) (op branch) :=
  (headers.names.exact _ _).mp (by cases branch <;> rfl)

private def knownScope : namedBody.Scoped where
  arguments actual := ⟨typedContext actual.2.1, arguments_read actual.2.1⟩
  indices a := by
    rcases a with ⟨i, d, law⟩
    cases law
    exact ⟨⟨op true, denoted true⟩, .mk (.var (familyName true)) (.var Name.selected (familyName true) (name_family true))⟩
  cells _ := ⟨⟨op false, denoted false⟩, fun
    | false => .mk (.var (firstName false)) (.var Name.base (firstName false) (name_base false))
    | true => .mk (.var (familyName false)) (.var Name.selected (familyName false) (name_family false))⟩

private def policy (header : Table.Checked sortNames table) :
    DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) chain where
  earlier _ := ⟨[], (fun _ impossible => by cases impossible), fun _ => none⟩
  law _ _ := ⟨[], (fun _ impossible => by cases impossible), fun _ => none⟩

private theorem licensed_body : (knownScope.plan (policy headers)).Conditions := by
  refine ⟨?_, ?_, fun _ => rfl, ?_⟩
  · intro _
    exact ⟨⟨True.intro, fun absent => by cases absent.property⟩, fun _ => True.intro⟩
  · rintro ⟨i, d, law⟩
    cases law
    exact True.intro
  · intro both
    cases both.2 <;> exact True.intro

private def accepted : namedBody.Accepted (policy headers) := ⟨knownScope, licensed_body⟩
private def compiled : Compiled rawBody sortEq solver policy := ⟨headers, namedBody, body_lowered, accepted⟩

/-- Header and body are supplied separately before checking. The
    compiler recovers the whole checked package literally. -/
theorem checked_whole_source : check rawBody sortEq solver policy = some compiled :=
  check_replay rawBody sortEq solver policy Assembly.classical_complete compiled

theorem direct_round_trip :
    DeclarativeRaw.Source.erase compiled.result.certificate.lower = compiled.result.named.direct :=
  compiled.direct_round_trip

private abbrev labels := SignatureVaryingInfinitary.naturalDiagram sorts
private abbrev presentation := accepted.certificate.lower
private abbrev seed := knownScope.domains.seed chain labels
private noncomputable abbrev theory := (presentation.lower chain).canonicalTheory seed
private noncomputable abbrev canonical := ConsequentLaws.canonicalAt presentation chain labels
private noncomputable abbrev inclusion := ConsequentLaws.seedInclusion presentation chain labels
private noncomputable abbrev rows := presentation.model chain labels

private noncomputable def input (branch : Bool) : (arity branch).scope.Env canonical := fun slot =>
  (inclusion.component ((arity branch).scope.sort slot)).apply (d := (arity branch).scope.cube slot) (3 : Nat)

private theorem valid (branch : Bool) : (typedContext branch).Valid rows (input branch) := by
  refine ⟨⟨True.intro, fun absent => by cases absent.property⟩, ?_⟩
  rintro ⟨function, _⟩
  exact .project () (.restrict CubeSub.identity (.var (firstIndex branch)))

private theorem actual (branch : Bool) :
    ∃ row : rows.Row (op branch), ∀ slot, rows.input row slot = input branch slot := by
  have model := theory.canonical_full seed
  exact model.eligible (op := op branch) (input branch)
    (((typedContext branch).valid_iff_checks rows model.functional (input branch)).mp (valid branch))

private noncomputable def chosenRow (branch : Bool) : rows.Row (op branch) := Classical.choose (actual branch)

/-- The independently written higher law, read at its generated name,
    computes on a real constructor row at the selected face. -/
theorem higher_observation_computes :
    let law := Signature.Presentation.Law.index (written := presentation) IndexLaw.higher
    let equation := presentation.equation law
    DeclarativeRaw.Named.Reads (heads := headers.names) (allNames true) (.var Name.selected) equation.result ∧
      DemandTerm.Eval rows (fun slot => rows.input (chosenRow true) slot)
        (equation.result.lower chain) ((equation.lower chain).observe (rows.output (chosenRow true))) :=
  accepted.canonical_named_index labels ⟨(), 1, IndexLaw.higher⟩ (chosenRow true)

/-- Both original endpoint terms compute on the lower branch's actual
    row after the same independently written body has been checked. -/
theorem lower_endpoints_compute (side : Bool) :
    let law := Signature.Presentation.Law.endpoint (written := presentation) PUnit.unit side
    let equation := presentation.equation law
    DeclarativeRaw.Named.Reads (heads := headers.names) (allNames false) (.var (if side then Name.selected else Name.base)) equation.result ∧
      DemandTerm.Eval rows (fun slot => rows.input (chosenRow false) slot)
        (equation.result.lower chain) ((equation.lower chain).observe (rows.output (chosenRow false))) :=
  accepted.canonical_named_endpoint labels PUnit.unit side (chosenRow false)


/-- The independent call contains one operand for every raw source slot,
    including the entire function-indexed family. -/
private def actualRawCall : Term (J := sorts) table :=
  .call ((), [false]) fun _ slot => match slot with
    | .inl (.inl impossible) => impossible.elim
    | .inl (.inr _) => .var .base
    | .inr _ => .var .selected

private def operands : ∀ slot : (arity false).scope.Variable,
    Signature.Code sig (arity false).scope ((arity false).scope.sort slot) ((arity false).scope.cube slot)
  | .inl (.inl impossible) => impossible.elim
  | .inl (.inr .unit) => .var (firstName false)
  | .inr _ => .var (familyName false)

private def callCode : Signature.Code sig (arity false).scope () 1 :=
  .apply (op false) operands

theorem raw_call_reads :
    DeclarativeRaw.Named.Reads (allNames false) (actualRawCall.lower headers) callCode := by
  let ref : headers.names.Reference ((), [false]) := ⟨op false, denoted false⟩
  apply DeclarativeRaw.Named.Reads.call ref
  intro slot
  dsimp only [ref]
  rw [placements_eq false]
  rcases slot with ((impossible | first) | function)
  · exact impossible.elim
  · cases first
    exact .var Name.base (firstName false) (name_base false)
  · exact .var Name.selected (familyName false) (name_family false)

theorem raw_call_check :
    ∃ found,
      DeclarativeRaw.Named.check (allNames false) sortEq solver (actualRawCall.lower headers) () 1 = some found ∧
      found.code = callCode :=
  DeclarativeRaw.Named.check_of_reads (allNames false) sortEq solver Assembly.classical_complete raw_call_reads


end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.Example
