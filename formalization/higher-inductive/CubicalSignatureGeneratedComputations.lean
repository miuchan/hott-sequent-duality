import CubicalSignatureComputedBasedRows

namespace NatCubical.Glue.Sections.SignatureGeneratedComputations

open SignatureIdentityCompiler (Context)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
  {registry : HeadResolution.Registry signature}

/-- The two computations have their original lexical children. The
    enclosing scope supplies an actual parameter cube, from which the
    result degree is inferred. -/
inductive Occurrence (registry : HeadResolution.Registry signature) where
  | j (point motive method endpoint proof : SignatureCompleteTerms.Raw registry)
  | jBeta (point motive method : SignatureCompleteTerms.Raw registry)

namespace Occurrence

def raw : Occurrence registry → SignatureCompleteTerms.Raw registry
  | .j point motive method endpoint proof => .j point motive method endpoint proof
  | .jBeta point motive method => .jBeta point motive method

def read : SignatureCompleteTerms.Raw registry → Option (Occurrence registry)
  | .j point motive method endpoint proof => some (.j point motive method endpoint proof)
  | .jBeta point motive method => some (.jBeta point motive method)
  | _ => none

theorem read_raw (source : Occurrence registry) : read source.raw = some source := by
  cases source <;> rfl

theorem read_exact {term : SignatureCompleteTerms.Raw registry} {source : Occurrence registry} :
    read term = some source ↔ term = source.raw := by
  constructor
  · intro found
    cases term <;> cases found <;> rfl
  · rintro rfl
    exact read_raw source

def degree : Occurrence registry → Nat → Nat
  | .j .., d => d
  | .jBeta .., d => d + 1

end Occurrence

/-- A family may select occurrences in different lexical sources. Each
    selected node retains a typed path through the original source tree. -/
inductive Child : SignatureCompleteTerms.Raw registry → SignatureCompleteTerms.Raw registry → Type m where
  | finiteArgument {head external count operands} (position : Fin count) :
      Child (.finiteCall head external count operands) (operands position)
  | callArgument {head external operands} (operation : SignatureNestedInfinitary.Resolved registry head external)
      (resolved : registry.check head external = some operation) (slot : InfinitaryOperands.Slot operation.val) :
      Child (.call head external operands) (operands operation slot)
  | letValue {value body} : Child (.letE value body) value
  | letBody {value body} : Child (.letE value body) body
  | identityFirst {first next} : Child (.memberIdentity first next) first
  | identityNext {first next} : Child (.memberIdentity first next) next
  | reflPoint {point} : Child (.refl point) point
  | jPoint {point motive method endpoint proof} : Child (.j point motive method endpoint proof) point
  | jMotive {point motive method endpoint proof} : Child (.j point motive method endpoint proof) motive
  | jMethod {point motive method endpoint proof} : Child (.j point motive method endpoint proof) method
  | jEndpoint {point motive method endpoint proof} : Child (.j point motive method endpoint proof) endpoint
  | jProof {point motive method endpoint proof} : Child (.j point motive method endpoint proof) proof
  | betaPoint {point motive method} : Child (.jBeta point motive method) point
  | betaMotive {point motive method} : Child (.jBeta point motive method) motive
  | betaMethod {point motive method} : Child (.jBeta point motive method) method
  | externalBody {domain body} : Child (.externalProduct domain body) body
  | externalFunction {function argument} : Child (.externalApply function argument) function
  | positiveFunction {function argument} : Child (.positiveApply function argument) function
  | positiveArgument {function argument} : Child (.positiveApply function argument) argument
  | externalLargeFunction {function argument} : Child (.externalLargeApply function argument) function

inductive Position (root : SignatureCompleteTerms.Raw registry) : SignatureCompleteTerms.Raw registry → Type m where
  | here : Position root root
  | descend {parent node} : Position root parent → Child parent node → Position root node

/-- The lexical occurrence and its original tree position together make
    a canonical source address, even when two appearances have equal syntax. -/
abbrev Address (root : SignatureCompleteTerms.Raw registry) :=
  (occurrence : Occurrence registry) × Position root occurrence.raw

/-- Each retained parameter family has its original written profiles
    and their readings in the preceding actual scope. -/
inductive Parameters (sorts : Names SortLabel J.Obj) : ∀ {Scope : Type m}, Prefix J Scope → Type (m+1) where
  | stop {Scope : Type m} {prior : Prefix J Scope} (names : Names VarLabel Scope) : Parameters sorts prior
  | extend {Scope I : Type m} {prior : Prefix J Scope} (names : Names VarLabel Scope)
      (fields : I → Shape SortLabel VarLabel) (profiles : I → J.Obj × Nat)
      (reads : ∀ i, (fields i).Reads sorts names prior (profiles i))
      (tail : Parameters sorts (prior.extend profiles)) : Parameters sorts prior

namespace Parameters

def inputs : ∀ {Scope : Type m} {prior : Prefix J Scope}, Parameters (VarLabel := VarLabel) sorts prior → Arity J
  | _, prior, .stop _ => prior.arity
  | _, _, .extend _ _ _ _ tail => tail.inputs

def emit : ∀ {Scope : Type m} {prior : Prefix J Scope}, Parameters (VarLabel := VarLabel) sorts prior →
    SortLabel → Nat → Written SortLabel VarLabel Token Scope
  | _, _, .stop names, name, degree => .result names (.literal name degree)
  | _, _, .extend names fields _ _ tail, name, degree => .product _ names fields (tail.emit name degree)

def checked : ∀ {Scope : Type m} {prior : Prefix J Scope} (parameters : Parameters (VarLabel := VarLabel) sorts prior)
    {label : SortLabel} {sort : J.Obj} (_named : sorts.denotes label sort) (degree : Nat),
    Written.Checked sorts (parameters.emit (Token := Token) label degree) prior
  | _, _, .stop _, _, sort, named, degree => ⟨.result sort degree, .result, .result (.literal named)⟩
  | _, _, .extend _ _ profiles reads tail, _, _, named, degree =>
    let later : Written.Checked sorts (tail.emit (Token := Token) _ degree) _ := tail.checked named degree
    ⟨.smallProduct _ (fun i => (profiles i).1) (fun i => (profiles i).2) later.telescope,
      .product later.reader, .product reads later.reads⟩

def selected : ∀ {Scope : Type m} {prior : Prefix J Scope} (parameters : Parameters (VarLabel := VarLabel) sorts prior)
    {label : SortLabel} {sort : J.Obj} (named : sorts.denotes label sort) (degree : Nat),
    (parameters.checked (Token := Token) named degree).telescope.Instance
  | _, _, .stop _, _, _, _, _ => PUnit.unit
  | _, _, .extend _ _ _ _ tail, _, _, named, degree => tail.selected named degree

def rawChoice : ∀ {Scope : Type m} {prior : Prefix J Scope} (parameters : Parameters (VarLabel := VarLabel) sorts prior)
    (label : SortLabel) (degree : Nat), (parameters.emit (Token := Token) label degree).Choice
  | _, _, .stop _, _, _ => PUnit.unit
  | _, _, .extend _ _ _ _ tail, label, degree => tail.rawChoice label degree

variable {Scope : Type m} {prior : Prefix J Scope} (parameters : Parameters (VarLabel := VarLabel) sorts prior)
  {label : SortLabel} {sort : J.Obj} (named : sorts.denotes label sort) (degree : Nat)

theorem head_exact :
    (parameters.checked (Token := Token) named degree).telescope.head (parameters.selected named degree) =
      ⟨parameters.inputs, sort, degree⟩ := by
  induction parameters with
  | stop => rfl
  | extend _ _ _ _ _ ih => exact ih

theorem read_selected (tokens : List Token) :
    (parameters.checked named degree).reader.read tokens =
      if tokens.isEmpty then some (parameters.selected named degree) else none := by
  induction parameters with
  | stop => cases tokens <;> rfl
  | extend _ _ _ _ _ ih => exact ih

theorem selected_unique (choice : (parameters.checked (Token := Token) named degree).telescope.Instance) :
    choice = parameters.selected named degree := by
  induction parameters with
  | stop => cases choice; rfl
  | extend _ _ _ _ _ ih => exact ih choice

theorem read_raw_choice (tokens : List Token) :
    (parameters.emit label degree).readChoice tokens =
      if tokens.isEmpty then some (parameters.rawChoice label degree) else none := by
  induction parameters with
  | stop => cases tokens <;> rfl
  | extend _ _ _ _ _ ih => exact ih

end Parameters

/-- The sort interpretation and parameter profiles are supplied by the
    lexical scope. There is no operation identifier, output dimension,
    accepted constructor table or row model among the inputs. -/
structure Site (sorts : Names SortLabel J.Obj) (registry : HeadResolution.Registry signature) where
  source : Occurrence registry
  context : Context.{u}
  parameter : (d : Nat) × context.At d
  resultToken : SortLabel
  resultSort : J.Obj
  sortRead : sorts.denotes resultToken resultSort
  parameters : Parameters (VarLabel := VarLabel) sorts (Prefix.empty J)

namespace Site

variable (site : Site (VarLabel := VarLabel) sorts registry)

abbrev degree := site.source.degree site.parameter.1
abbrev emit := site.parameters.emit (Token := Token) site.resultToken site.degree
abbrev header := site.parameters.checked (Token := Token) site.sortRead site.degree
abbrev branch := site.parameters.selected (Token := Token) site.sortRead site.degree
abbrev rawBranch := site.parameters.rawChoice (Token := Token) site.resultToken site.degree

def ofNode (node : SignatureCompleteTerms.Raw registry) {source : Occurrence registry}
    (_selected : Occurrence.read node = some source) (context : Context.{u})
    (parameter : (d : Nat) × context.At d) (resultToken : SortLabel) (resultSort : J.Obj)
    (sortRead : sorts.denotes resultToken resultSort)
    (parameters : Parameters (VarLabel := VarLabel) sorts (Prefix.empty J)) : Site (VarLabel := VarLabel) sorts registry :=
  ⟨source, context, parameter, resultToken, resultSort, sortRead, parameters⟩

abbrev LocatedAt (root : SignatureCompleteTerms.Raw registry) := Position root site.source.raw

def ofNode_position {node root : SignatureCompleteTerms.Raw registry} {source : Occurrence registry}
    (selected : Occurrence.read node = some source) (address : Position root node) (context : Context.{u})
    (parameter : (d : Nat) × context.At d) (resultToken : SortLabel) (resultSort : J.Obj)
    (sortRead : sorts.denotes resultToken resultSort)
    (parameters : Parameters (VarLabel := VarLabel) sorts (Prefix.empty J)) :
    (ofNode node selected context parameter resultToken resultSort sortRead parameters).LocatedAt root :=
  (Occurrence.read_exact.mp selected) ▸ address

end Site

section SourceReadings

open SignatureBasedJReplay (CheckedJ CheckedBeta)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
  (external : SignatureExternalProducts.Host.{u}) (full : LedgerIteration.FullTarget records (domains.templates C))
  {Value : Context.{u} → Type (u + 2)} (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (adapter : SignatureCompleteTerms.Adapter Value)

namespace Site

variable (site : Site (VarLabel := VarLabel) sorts registry) (locals : List (Value site.context)) (result : Value site.context)

/-- A successful source reading retains the exact computation witness
    at the same scoped syntax node used to generate the profile. -/
def Reading : Type _ :=
  match site.source with
  | .j point motive method endpoint proof =>
    CheckedJ registry environment external full supplier adapter locals point motive method endpoint proof result
  | .jBeta point motive method =>
    CheckedBeta registry environment external full supplier adapter locals point motive method result

theorem reading_exact :
    SignatureCompleteTerms.elaborate registry environment external full supplier adapter site.context locals site.source.raw =
      some result ↔ Nonempty (site.Reading environment external full supplier adapter locals result) := by
  let source := site.source
  change SignatureCompleteTerms.elaborate registry environment external full supplier adapter site.context locals source.raw =
      some result ↔ Nonempty (match source with
    | .j point motive method endpoint proof =>
      CheckedJ registry environment external full supplier adapter locals point motive method endpoint proof result
    | .jBeta point motive method =>
      CheckedBeta registry environment external full supplier adapter locals point motive method result)
  cases source with
  | j => exact SignatureBasedJReplay.j_exact registry environment external full supplier adapter
  | jBeta => exact SignatureBasedJReplay.jBeta_exact registry environment external full supplier adapter

end Site

end SourceReadings

namespace Allocated

variable {Index : Type m} (sites : Index → Site (VarLabel := VarLabel) sorts registry)

def addressNames : Names Index Index where
  lookup position := some position
  denotes position root := position = root
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

/-- Use the actual source occurrence addresses as the fresh root names. -/
def table : Table SortLabel VarLabel Token Index Index :=
  ⟨addressNames, fun position => (sites position).emit⟩

def checked : Table.Checked sorts (table (Token := Token) sites) :=
  ⟨fun position => (sites position).header⟩

theorem check_replay (solver : Assembly.{m}) (complete : solver.Complete) :
    Table.check sorts (table (Token := Token) sites) solver = some (checked sites) :=
  Table.check_replay sorts (table sites) solver complete (checked sites)

def name (position : Index) : Table.HeadName (RootLabel := Index) (Token := Token) := (position, [])

def rawOp (position : Index) : (table (Token := Token) sites).RawOperation :=
  ⟨position, (sites position).rawBranch⟩

def op (position : Index) : (checked (Token := Token) sites).signature.Operation :=
  (checked sites).interleaved.encode ⟨position, (sites position).branch⟩

theorem op_position (position : Index) : (op (Token := Token) sites position).1 = position := rfl

/-- Every generated typed operation belongs to exactly its source
    occurrence. Retained products create no additional branches. -/
theorem op_complete (operation : (checked (Token := Token) sites).signature.Operation) :
    op sites operation.1 = operation := by
  let header := checked (Token := Token) sites
  let original := header.interleaved.decode operation
  have same : (⟨operation.1, (sites operation.1).branch⟩ : header.interleaved.Operation) = original :=
    congrArg (Sigma.mk operation.1) ((sites operation.1).parameters.selected_unique
      (sites operation.1).sortRead (sites operation.1).degree original.2).symm
  exact (congrArg header.interleaved.encode same).trans (header.interleaved.encode_decode operation)

theorem raw_lookup (position : Index) (tokens : List Token) :
    (table sites).rawLookup (position, tokens) = if tokens.isEmpty then some (rawOp sites position) else none := by
  change (((sites position).emit).readChoice tokens).map
    (fun branch => (⟨position, branch⟩ : (table (Token := Token) sites).RawOperation)) = _
  rw [Parameters.read_raw_choice]
  cases tokens <;> rfl

theorem lookup (position : Index) (tokens : List Token) :
    (checked sites).names.lookup (position, tokens) = if tokens.isEmpty then some (op sites position) else none := by
  change ((((sites position).header).reader.read tokens).map
    (fun branch => (⟨position, branch⟩ : (checked sites).interleaved.Operation))).map
      (checked sites).interleaved.encode = _
  rw [Parameters.read_selected]
  cases tokens <;> rfl

def reference (position : Index) : (checked (Token := Token) sites).names.Reference (name position) :=
  ⟨op sites position, ((checked sites).names.exact _ _).mp (lookup sites position [])⟩

def rawReference (position : Index) : (table (Token := Token) sites).RawReference (name position) :=
  ⟨rawOp sites position, raw_lookup sites position []⟩

theorem head_exact (position : Index) :
    (checked (Token := Token) sites).signature.head (op sites position) =
      ⟨(sites position).parameters.inputs, (sites position).resultSort, (sites position).degree⟩ :=
  ((checked sites).interleaved.head_lower ⟨position, (sites position).branch⟩).trans
    (Parameters.head_exact (sites position).parameters (sites position).sortRead (sites position).degree)

theorem rank (position : Index) : (sites position).degree = ((checked (Token := Token) sites).signature.head (op sites position)).cube :=
  (congrArg Head.cube (head_exact sites position)).symm

theorem original_address (position : Index) : (checked (Token := Token) sites).rawOperation (op sites position) = rawOp sites position := by
  have exactLookup := (checked (Token := Token) sites).raw_lookup_iff (name position)
  unfold name at exactLookup
  rw [lookup sites position [], raw_lookup sites position []] at exactLookup
  exact Option.some.inj exactLookup

section Prefix

variable {Old Label : Type m} {old : Table SortLabel VarLabel Token Old Label} (before : Table.Checked sorts old)

abbrev appendedHeader := Table.appendChecked old (table sites) sorts before (checked sites)

def appendedOp (position : Index) : (appendedHeader sites before).signature.Operation :=
  newTyped before (checked sites) (op sites position)

theorem appended_head_exact (position : Index) :
    (appendedHeader sites before).signature.head (appendedOp sites before position) =
      ⟨(sites position).parameters.inputs, (sites position).resultSort, (sites position).degree⟩ :=
  head_exact sites position

theorem appended_rank (position : Index) :
    (sites position).degree = ((appendedHeader sites before).signature.head (appendedOp sites before position)).cube :=
  (congrArg Head.cube (appended_head_exact sites before position)).symm

theorem appended_lookup (position : Index) (tokens : List Token) :
    (appendedHeader sites before).names.lookup (Sum.inr position, tokens) =
      if tokens.isEmpty then some (appendedOp sites before position) else none := by
  change (((sites position).header.reader.read tokens).map
    (fun branch => (⟨Sum.inr position, branch⟩ : (appendedHeader sites before).interleaved.Operation))).map
      (appendedHeader sites before).interleaved.encode = _
  rw [Parameters.read_selected]
  cases tokens <;> rfl

def appended_reference (position : Index) :
    (appendedHeader sites before).names.Reference (Table.newName (OldLabel := Label) (name position)) :=
  ⟨appendedOp sites before position, ((appendedHeader sites before).names.exact _ _).mp
    (appended_lookup sites before position [])⟩

theorem appended_address (position : Index) :
    (appendedHeader sites before).rawOperation (appendedOp sites before position) =
      Table.newRaw old (table sites) (rawOp sites position) := by
  exact (rawOperation_new before (checked sites) (op sites position)).trans
    (congrArg (Table.newRaw old (table sites)) (original_address sites position))

end Prefix

section AdaptiveAppend

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  (additions : Additions (J := J) earlier.table (table sites))

/-- The actual adaptive request generates its own header. Its additional
    body clauses are written over the tagged new and retained scopes. -/
def request : AdaptiveSequential.Request earlier :=
  ⟨Index, Index, table sites, checked sites, additions⟩

noncomputable def append : Option (AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq) :=
  (request sites earlier additions).admit.map (request sites earlier additions).next

theorem append_iff :
    (append sites earlier additions).isSome ↔
      (AdaptiveSequential.check (request sites earlier additions).written C sorts sortEq).isSome := by
  change (((request sites earlier additions).admit.map _) : Option _).isSome ↔ _
  rw [Option.isSome_map]
  exact (request sites earlier additions).admit_iff

theorem append_replay (evidence : (request sites earlier additions).Evidence) :
    append sites earlier additions = some ((request sites earlier additions).next evidence) ∧
    AdaptiveSequential.check (request sites earlier additions).written C sorts sortEq =
      some ((request sites earlier additions).next evidence).compiled := by
  refine ⟨?_, (request sites earlier additions).whole_replay evidence⟩
  unfold append
  rw [(request sites earlier additions).admit_replay evidence]
  rfl

theorem admitted_header (evidence : (request sites earlier additions).Evidence) :
    ((request sites earlier additions).next evidence).compiled.headers = appendedHeader sites earlier.compiled.headers := rfl

noncomputable def admitted_reference (evidence : (request sites earlier additions).Evidence) (position : Index) :
    ((request sites earlier additions).next evidence).compiled.headers.names.Reference
      (Table.newName (OldLabel := earlier.Label) (name position)) :=
  appended_reference sites earlier.compiled.headers position

end AdaptiveAppend

end Allocated

section LocatedAllocation

variable {root : SignatureCompleteTerms.Raw registry} (selected : Address root → Prop)
  (located : ∀ address : {address : Address root // selected address},
    { site : Site (VarLabel := VarLabel) sorts registry // site.source = address.val.1 })

/-- The selected actual paths can themselves serve as the generated
    table's roots and name tokens. Scope data is supplied at each path. -/
def selectedSites (address : {address : Address root // selected address}) : Site (VarLabel := VarLabel) sorts registry :=
  (located address).val

theorem selected_source (address : {address : Address root // selected address}) :
    (selectedSites selected located address).source.raw = address.val.1.raw :=
  congrArg Occurrence.raw (located address).property

def selected_position (address : {address : Address root // selected address}) :
    (selectedSites selected located address).LocatedAt root :=
  cast (congrArg (Position root) (selected_source selected located address).symm) address.val.2

end LocatedAllocation

end NatCubical.Glue.Sections.SignatureGeneratedComputations
