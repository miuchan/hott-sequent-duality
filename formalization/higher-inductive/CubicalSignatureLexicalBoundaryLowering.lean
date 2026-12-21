import CubicalSignatureCompleteSignature
import CubicalSignatureLexicalGuardCertification
import CubicalSignatureUnifiedHeadNames

namespace NatCubical.Glue.Sections.SignatureLexicalBoundaryLowering

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open InfinitaryOperands (Slot)
open SignatureNestedInfinitary (Resolved NodeCertificate)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureCompleteSignature (Locals fullHost)
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel}
  {sorts : Names SortLabel J.Obj} (header : Table.Checked sorts table)

set_option hygiene false in
local notation "Sig" => header.interleaved
set_option hygiene false in
local notation "TermBody" => Independent.Term (J := J) table

variable {domains : Signature.Domains (Sig).lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Sig).lower.profile C) Y}
  (registry : HeadResolution.Registry (Sig))
  (environment : InfinitaryEnvironment.{m,u} domains records)

/-- A boundary scope carries the very variables and valuation in which
its named constructor code will be checked and evaluated. -/
structure Frame (Y : Diagram.{m,m,m} J) where
  scope : DemandScope.{m,m,m} J
  names : Names VarLabel scope.Variable
  values : scope.Env Y

variable (frame : Frame (VarLabel := VarLabel) Y) {Γ : Context.{u}}

/-- The constructor host reads a lexical value at the given sort and
cube, including values which first had to be erased from a closure. -/
def Denotes (value : Value Γ) {i : J.Obj} {d : Nat} (actual : (Y.carrier i).At d) : Prop :=
  ∃ core, value.eraseCore = some core ∧ (environment.host Γ).operand core actual

/-- A boundary reading retains its raw body, independently resolved code,
and a denotation of the actual lexical value in the same valuation. -/
structure Reified (value : Value Γ) (i : J.Obj) (d : Nat) where
  term : TermBody
  code : Signature.Code (Sig).lower frame.scope i d
  read : DeclarativeRaw.Named.Reads frame.names (term.lower header) code
  actual : (Y.carrier i).At d
  evaluation : DemandTerm.Eval records frame.values (code.lower C) actual
  agrees : Denotes header environment value actual

namespace Reified

variable {header environment frame} {value : Value Γ}

/-- A source variable lowers to the actual variable of the named scope. -/
def ofVariable (token : VarLabel) (name : frame.scope.Variable)
    (named : frame.names.denotes token name)
    (agrees : Denotes header environment value (frame.values name)) :
    Reified header environment frame value (frame.scope.sort name) (frame.scope.cube name) where
  term := .var token
  code := .var name
  read := .var token name named
  actual := frame.values name
  evaluation := .var name
  agrees := agrees

end Reified

structure Local where
  value : Value Γ
  lowered : Option (Σ i : J.Obj, Σ d : Nat, Reified header environment frame value i d)

namespace Local

variable {header environment frame}

def lexical (locals : List (Local (Γ := Γ) header environment frame)) : Locals Γ :=
  locals.map Local.value

/-- The original constructor scope binds only its named variables.
An entry with no constructor-body representation remains present in
the lexical environment. -/
def BindsScope (entry : Local (Γ := Γ) header environment frame) : Prop :=
  entry.lowered = none ∨
    ∃ (token : VarLabel) (name : frame.scope.Variable) (named : frame.names.denotes token name)
      (agrees : Denotes header environment entry.value (frame.values name)),
      entry.lowered = some ⟨_, _, Reified.ofVariable token name named agrees⟩

end Local

/-- The lexical token and the independent name recover the same
generated operation. The target slot map is then the header's own fit. -/
structure HeadNames where
  name : Nat → List Nat → Table.HeadName (RootLabel := RootLabel) (Token := Token)
  exact : ∀ {head labels} (selected : Resolved registry head labels),
    header.names.denotes (name head labels) selected.val

/-- Both readers select the same generated operation directly from the
same checked written header. -/
def HeadNames.numeric (printRoot : Nat → RootLabel) (printToken : Nat → Token) :
    HeadNames header (header.numericRegistry printRoot printToken) where
  name := Table.Checked.printedName printRoot printToken
  exact := header.numeric_denotes printRoot printToken

private theorem sameReference {name : Table.HeadName (RootLabel := RootLabel) (Token := Token)}
    (first last : table.RawReference name) : first = last :=
  Subtype.ext (Option.some.inj (first.property.symm.trans last.property))

/-- Write a typed argument family at the actual raw addresses of the checked head. -/
noncomputable def callArguments
    {name : Table.HeadName (RootLabel := RootLabel) (Token := Token)}
    (ref : header.names.Reference name) (args : Slot ref.val → TermBody)
    (raw : table.RawReference name) (slot : (table.rawLayout raw.val).Slot) : TermBody :=
  let index : (table.rawLayout (header.rawReference ref).val).Slot :=
    sameReference raw (header.rawReference ref) ▸ slot
  args ((header.inputFit ref.val).encode index)

theorem call_argument
    {name : Table.HeadName (RootLabel := RootLabel) (Token := Token)}
    (ref : header.names.Reference name) (args : Slot ref.val → TermBody) (slot : Slot ref.val) :
    callArguments header ref args (header.rawReference ref) ((header.inputFit ref.val).decode slot) =
      args slot := by
  change args ((header.inputFit ref.val).encode ((header.inputFit ref.val).decode slot)) = args slot
  rw [(header.inputFit ref.val).encode_decode]

variable (external : SignatureExternalProducts.Host.{u})
  (full : LedgerIteration.FullTarget records (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)

set_option hygiene false in
local notation "Check" => (fullHost registry environment external full supplier).term

namespace Reified

variable {header registry environment frame external full supplier}

/-- Assembly preserves every child of the very operation selected by the
lexical checker, and evaluates its code using that checker's actual row. -/
noncomputable def call {head labels} (heads : HeadNames header registry)
    (selected : Resolved registry head labels)
    {attempts : SignatureNestedInfinitary.Attempts Γ selected.val}
    (cert : NodeCertificate environment attempts)
    (entry : Slot selected.val → Value Γ)
    (children : ∀ slot, Reified header environment frame (entry slot)
      (((Sig).lower.head selected.val).inputs.scope.sort slot)
      (((Sig).lower.head selected.val).inputs.scope.cube slot))
    (inputs : ∀ slot, (children slot).actual = cert.inputs slot)
    (output : Denotes header environment (.core (cert.result full))
      (records.output (cert.row full).val)) :
    Reified header environment frame (.core (cert.result full))
      (((Sig).lower.head selected.val).sort) (((Sig).lower.head selected.val).cube) where
  term := .call (heads.name head labels) (callArguments header ⟨selected.val, heads.exact selected⟩
    (fun slot => (children slot).term))
  code := .apply selected.val (fun slot => (children slot).code)
  read := .call ⟨selected.val, heads.exact selected⟩ fun slot => by
    change DeclarativeRaw.Named.Reads frame.names
      ((callArguments header ⟨selected.val, heads.exact selected⟩
        (fun slot => (children slot).term) _ _).lower header) (children slot).code
    rw [call_argument]
    exact (children slot).read
  actual := records.output (cert.row full).val
  evaluation := cert.evaluates full frame.values (fun slot => (children slot).code)
    (fun slot => inputs slot ▸ (children slot).evaluation)
  agrees := output

end Reified


local notation "LexRaw" => SignatureCompleteTerms.Raw registry
local notation "LocalEntry" => Local (Γ := Γ) header environment frame

/-- These lexical forms do not have a corresponding primitive in the
constructor-body grammar. A host can provide a certified representation
of their checked value when that value has one. -/
def Residual : LexRaw → Prop
  | .localVar _ | .letE _ _ | .finiteCall _ _ _ _ | .call _ _ _ => False
  | _ => True

/-- The reifier is allowed only for forms outside the structural
constructor fragment. Its input is the actual checked lexical value. -/
abbrev Reifier :=
  ∀ (locals : Locals Γ) (source : LexRaw) (value : Value Γ), Residual header registry source →
    Check Γ locals source = some value →
    Option (Σ i : J.Obj, Σ d : Nat, Reified header environment frame value i d)

variable (heads : HeadNames header registry)
  (reifier : Reifier (Γ := Γ) header registry environment frame external full supplier)

/-- The derivation records the original lexical variable, the original
let-bound expression, or the resolved constructor and its actual family
of checked operands. Host representations cannot override these rules. -/
inductive Produces :
    List LocalEntry → LexRaw → (value : Value Γ) → {i : J.Obj} → {d : Nat} →
      Reified header environment frame value i d → Prop where
  | localVar {locals index} (entry : LocalEntry) (found : locals[index]? = some entry)
      {i d} (lowered : Reified header environment frame entry.value i d)
      (written : entry.lowered = some ⟨i, d, lowered⟩) :
      Produces locals (.localVar index) entry.value lowered
  | letE {locals bound body value result i d k e}
      {binding : Reified header environment frame value i d}
      {lowered : Reified header environment frame result k e}
      (binds : Produces locals bound value binding)
      (proceeds : Produces (⟨value, some ⟨i, d, binding⟩⟩ :: locals) body result lowered) :
      Produces locals (.letE bound body) result lowered
  | letUnrepresented {locals bound body value result k e}
      {lowered : Reified header environment frame result k e}
      (boundRead : Check Γ (Local.lexical locals) bound = some value)
      (proceeds : Produces (⟨value, none⟩ :: locals) body result lowered) :
      Produces locals (.letE bound body) result lowered
  | finiteCall {locals head labels count} {operands : Fin count → LexRaw}
      (selected : Resolved registry head labels)
      (resolved : registry.check head labels = some selected)
      (layout : ConstructorOperands.Layout (Slot selected.val)) (size : layout.size = count)
      (cert : NodeCertificate environment fun slot =>
        (Check Γ (Local.lexical locals) (operands (size ▸ layout.number slot))).bind Value.eraseCore)
      (checked : Check Γ (Local.lexical locals) (.finiteCall head labels count operands) =
        some (.core (cert.result full)))
      {entry : Slot selected.val → Value Γ}
      (terms : ∀ slot, Reified header environment frame (entry slot)
        (((Sig).lower.head selected.val).inputs.scope.sort slot)
        (((Sig).lower.head selected.val).inputs.scope.cube slot))
      (children : ∀ slot, Produces locals (operands (size ▸ layout.number slot)) (entry slot) (terms slot))
      (inputs : ∀ slot, (terms slot).actual = cert.inputs slot)
      (output : Denotes header environment (.core (cert.result full)) (records.output (cert.row full).val)) :
      Produces locals (.finiteCall head labels count operands) (.core (cert.result full))
        (Reified.call heads selected cert entry terms inputs output)
  | call {locals head labels}
      {operands : ∀ selected : Resolved registry head labels, Slot selected.val → LexRaw}
      (selected : Resolved registry head labels) (resolved : registry.check head labels = some selected)
      (cert : NodeCertificate environment fun slot =>
        (Check Γ (Local.lexical locals) (operands selected slot)).bind Value.eraseCore)
      (supplied : supplier.node Γ (Local.lexical locals) head labels selected (operands selected) _ = some cert)
      {entry : Slot selected.val → Value Γ}
      (terms : ∀ slot, Reified header environment frame (entry slot)
        (((Sig).lower.head selected.val).inputs.scope.sort slot)
        (((Sig).lower.head selected.val).inputs.scope.cube slot))
      (children : ∀ slot, Produces locals (operands selected slot) (entry slot) (terms slot))
      (inputs : ∀ slot, (terms slot).actual = cert.inputs slot)
      (output : Denotes header environment (.core (cert.result full)) (records.output (cert.row full).val)) :
      Produces locals (.call head labels operands) (.core (cert.result full))
        (Reified.call heads selected cert entry terms inputs output)
  | residual {locals source value i d} {lowered : Reified header environment frame value i d}
      (atomic : Residual header registry source)
      (checked : Check Γ (Local.lexical locals) source = some value)
      (found : reifier (Local.lexical locals) source value atomic checked = some ⟨i, d, lowered⟩) :
      Produces locals source value lowered

namespace Produces

variable {header registry environment frame external full supplier heads reifier}

theorem elaborates {locals : List LocalEntry} {source : LexRaw} {value : Value Γ} {i d}
    {written : Reified header environment frame value i d}
    (produced : Produces header registry environment frame external full supplier heads reifier
      locals source value written) :
    Check Γ (Local.lexical locals) source = some value := by
  induction produced with
  | localVar entry found lowered written =>
    change (Local.lexical _)[_]? = some entry.value
    simp only [Local.lexical, List.getElem?_map, found, Option.map_some]
  | letE _ _ binds proceeds =>
    exact (SignatureCompleteTerms.let_iff registry environment external full supplier _ _ _ _).mpr ⟨_, binds, proceeds⟩
  | letUnrepresented boundRead _ proceeds =>
    exact (SignatureCompleteTerms.let_iff registry environment external full supplier _ _ _ _).mpr
      ⟨_, boundRead, proceeds⟩
  | finiteCall _ _ _ _ _ checked _ _ _ _ _ => exact checked
  | call selected resolved cert supplied terms _ inputs output _ =>
    change SignatureCompleteTerms.elaborate _ _ _ _ _ _ _ _ (.call _ _ _) = _
    rw [SignatureCompleteTerms.elaborate_call, resolved]
    exact congrArg (Option.map (fun proof => Value.core (proof.result full))) supplied
  | residual _ checked _ => exact checked

end Produces

/-- One exact reading of a lexical term at the sort and cube demanded by
its enclosing domain, index equation or signed boundary. -/
structure Checked (locals : List LocalEntry) (source : LexRaw) (i : J.Obj) (d : Nat) where
  value : Value Γ
  reified : Reified header environment frame value i d
  derives : Produces header registry environment frame external full supplier heads reifier
    locals source value reified

/-- Search for the structural derivation using classical choice, as the
adaptive reader does for arbitrary small families. -/
noncomputable def lower (locals : List LocalEntry) (source : LexRaw) (i : J.Obj) (d : Nat) :
    Option (Checked header registry environment frame external full supplier heads reifier locals source i d) := by
  classical
  exact if proof : Nonempty (Checked header registry environment frame external full supplier heads reifier
    locals source i d) then some (Classical.choice proof) else none

theorem lower_iff (locals : List LocalEntry) (source : LexRaw) (i : J.Obj) (d : Nat) :
    (lower header registry environment frame external full supplier heads reifier locals source i d).isSome ↔
      Nonempty (Checked header registry environment frame external full supplier heads reifier locals source i d) := by
  classical
  unfold lower
  split <;> simp_all


section Clauses

variable (Γ : Context.{u}) (locals : Locals Γ)
  (scope : DemandScope.{m,m,m} J) (names : Names VarLabel scope.Variable)

/-- A source clause uses the declaration's actual lexical values and the
variable names of its enclosing constructor prefix. -/
structure Clause where
  values : scope.Env Y
  bindings : List (Local (Γ := Γ) header environment ⟨scope, names, values⟩)
  lexical : Local.lexical bindings = locals
  variables : ∀ entry ∈ bindings, entry.BindsScope
  source : LexRaw
  reifier : Reifier (Γ := Γ) header registry environment ⟨scope, names, values⟩ external full supplier

namespace Clause

variable {header registry environment external full supplier Γ locals scope names}
  (source : Clause header registry environment external full supplier Γ locals scope names)

abbrev boundaryFrame : Frame (VarLabel := VarLabel) Y := ⟨scope, names, source.values⟩

noncomputable def check (i : J.Obj) (d : Nat) : Option
    (Checked header registry environment source.boundaryFrame external full supplier heads source.reifier
      source.bindings source.source i d) :=
  lower header registry environment source.boundaryFrame external full supplier heads source.reifier
    source.bindings source.source i d

theorem checked_lexical {i d} (proof : Checked header registry environment source.boundaryFrame external full supplier
    heads source.reifier source.bindings source.source i d) :
    Check Γ locals source.source = some proof.value := by
  exact (congrArg (fun entries => Check Γ entries source.source) source.lexical).symm.trans
    proof.derives.elaborates

end Clause

variable {scope names}

structure DomainClause (Γ : Context.{u}) (locals : Locals Γ)
    (scope : DemandScope.{m,m,m} J) (names : Names VarLabel scope.Variable) where
  parent : J.Obj
  dimension : Nat
  observation : Independent.Observation J parent dimension
  expected : Clause header registry environment external full supplier Γ locals scope names

namespace DomainClause

variable {header registry environment external full supplier Γ locals}
  (source : DomainClause header registry environment external full supplier Γ locals scope names)

noncomputable def lower : Option (Independent.Index (J := J) table) :=
  (source.expected.check heads source.parent source.dimension).map
    fun checked => ⟨source.parent, source.dimension, source.observation, checked.reified.term⟩

theorem lower_exact {target : Independent.Index (J := J) table}
    (found : source.lower heads = some target) :
    ∃ checked, source.expected.check heads source.parent source.dimension = some checked ∧
      target = ⟨source.parent, source.dimension, source.observation, checked.reified.term⟩ ∧
      Check Γ locals source.expected.source = some checked.value := by
  obtain ⟨checked, accepted, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨checked, accepted, rfl, source.expected.checked_lexical heads checked⟩

end DomainClause

variable {header registry environment external full supplier} {Γ locals}

private noncomputable def gather {I : Type m} {A : I → Type v} (read : ∀ i, Option (A i)) :
    Option (∀ i, A i) := by
  classical
  exact if found : ∀ i, (read i).isSome then some (InfinitaryOperands.Pointwise.collect read found) else none

private theorem gather_exact {I : Type m} {A : I → Type v} {read : ∀ i, Option (A i)} {entries : ∀ i, A i}
    (checked : gather read = some entries) : ∀ i, read i = some (entries i) := by
  classical
  unfold gather at checked
  split at checked
  · exact (InfinitaryOperands.Pointwise.collect_iff _ _ _).mp (Option.some.inj checked)
  · cases checked

variable (header registry environment external full supplier) in
/-- The lexical expected-index sources follow the actual typed prefix of
each raw declaration. Each optional field uses precisely that prefix's
scope and names. -/
inductive Domains :
    ∀ {layout arity}, Layout.Fits J layout arity → Type (max (m+1) (u+2)) where
  | empty : Domains (.empty : Layout.Fits J .empty .empty)
  | extend {layout arity} {I : Type m} {i : I → J.Obj} {d : I → Nat}
      {fit : Layout.Fits J layout arity} (earlier : Domains fit)
      (variables : Names VarLabel layout.Slot)
      (fields : I → Option (DomainClause header registry environment external full supplier Γ locals
        arity.scope (fit.bindings variables))) :
      Domains (Layout.Fits.extend (sort := i) (cube := d) fit)

namespace Domains

noncomputable def lower : ∀ {layout arity} {fit : Layout.Fits J layout arity},
    Domains (Γ := Γ) (locals := locals) header registry environment external full supplier fit →
    Option (Independent.Domains (J := J) table layout)
  | _, _, _, .empty => some .empty
  | _, _, _, .extend (I := I) earlier variables fields =>
    match lower earlier with
    | none => none
    | some prior =>
      let read : I → Option (Option (Independent.Index (J := J) table)) := fun slot =>
        match fields slot with
        | none => some none
        | some clause => (clause.lower heads).map some
      (gather read).map (Independent.Domains.extend prior variables)

theorem lower_fields_exact {layout arity} {I : Type m} {i : I → J.Obj} {d : I → Nat}
    {fit : Layout.Fits J layout arity}
    (earlier : Domains (Γ := Γ) (locals := locals) header registry environment external full supplier fit)
    (variables : Names VarLabel layout.Slot)
    (fields : I → Option (DomainClause header registry environment external full supplier Γ locals
        arity.scope (fit.bindings variables)))
    {target : Independent.Domains (J := J) table (.extend layout I)}
    (accepted : lower heads (.extend (i := i) (d := d) earlier variables fields) = some target) :
    ∃ prior next, target = .extend prior variables next ∧ lower heads earlier = some prior ∧
      ∀ slot, (match fields slot with
        | none => some none
        | some clause => (clause.lower heads).map some) = some (next slot) := by
  rw [lower] at accepted
  cases earlierRead : lower heads earlier with
  | none => simp [earlierRead] at accepted
  | some prior =>
    rw [earlierRead] at accepted
    obtain ⟨next, entries, rfl⟩ := Option.map_eq_some_iff.mp accepted
    exact ⟨prior, next, rfl, rfl, gather_exact entries⟩

end Domains

variable (header registry environment external full supplier) in
structure Equation (Γ : Context.{u}) (locals : Locals Γ) (i : J.Obj) (d : Nat) where
  subject : Table.HeadName (RootLabel := RootLabel) (Token := Token)
  observe : Independent.Observation J i d
  names : ∀ ref : table.RawReference subject, Names VarLabel (table.rawLayout ref.val).Slot
  rhs : ∀ ref : header.names.Reference subject,
    Clause header registry environment external full supplier Γ locals
      ((Sig).lower.head ref.val).inputs.scope ((header.inputFit ref.val).bindings (names (header.rawReference ref)))

namespace Equation

variable {i d} (source : Equation header registry environment external full supplier Γ locals i d)

noncomputable def lower : Option (Independent.Equation table i d) :=
  match header.names.read source.subject with
  | none => none
  | some ref => ((source.rhs ref).check heads i d).map fun checked =>
    ⟨source.subject, source.observe, source.names, fun _ => checked.reified.term⟩

theorem lower_exact {target : Independent.Equation table i d} (found : source.lower heads = some target) :
    ∃ ref, header.names.read source.subject = some ref ∧
      ∃ checked, (source.rhs ref).check heads i d = some checked ∧
        target = ⟨source.subject, source.observe, source.names, fun _ => checked.reified.term⟩ ∧
        Check Γ locals (source.rhs ref).source = some checked.value := by
  unfold lower at found
  cases selected : header.names.read source.subject with
  | none => simp [selected] at found
  | some ref =>
    rw [selected] at found
    obtain ⟨checked, accepted, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨ref, rfl, checked, accepted, rfl, (source.rhs ref).checked_lexical heads checked⟩

end Equation

variable (header registry environment external full supplier) in
structure Cell (Γ : Context.{u}) (locals : Locals Γ) where
  subject : Table.HeadName (RootLabel := RootLabel) (Token := Token)
  dimension : Nat
  names : ∀ ref : table.RawReference subject, Names VarLabel (table.rawLayout ref.val).Slot
  endpoint : ∀ (ref : header.names.Reference subject) (_side : Bool),
    Clause header registry environment external full supplier Γ locals
      ((Sig).lower.head ref.val).inputs.scope ((header.inputFit ref.val).bindings (names (header.rawReference ref)))

namespace Cell

variable (source : Cell header registry environment external full supplier Γ locals)

private noncomputable def checkEnds (ref : header.names.Reference source.subject) :=
  gather (fun side : ULift.{m,0} Bool =>
    (source.endpoint ref side.down).check heads ((Sig).lower.head ref.val).sort source.dimension)

noncomputable def lower : Option (Independent.Cell (J := J) table) :=
  match header.names.read source.subject with
  | none => none
  | some ref => (source.checkEnds heads ref).map fun checked =>
    ⟨source.subject, source.dimension, source.names, fun _ side => (checked ⟨side⟩).reified.term⟩

theorem lower_exact {target : Independent.Cell (J := J) table} (found : source.lower heads = some target) :
    ∃ ref, header.names.read source.subject = some ref ∧
      ∃ checked, source.checkEnds heads ref = some checked ∧
        target = ⟨source.subject, source.dimension, source.names, fun _ side => (checked ⟨side⟩).reified.term⟩ ∧
        ∀ side, (source.endpoint ref side).check heads ((Sig).lower.head ref.val).sort source.dimension =
          some (checked ⟨side⟩) ∧
          Check Γ locals (source.endpoint ref side).source = some (checked ⟨side⟩).value := by
  unfold lower at found
  cases selected : header.names.read source.subject with
  | none => simp [selected] at found
  | some ref =>
    rw [selected] at found
    obtain ⟨checked, accepted, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨ref, rfl, checked, accepted, rfl, fun side =>
      ⟨gather_exact accepted ⟨side⟩, (source.endpoint ref side).checked_lexical heads (checked ⟨side⟩)⟩⟩

end Cell

end Clauses


section Requests

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

variable {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

/-- The semantics used by a request's lexical constructor checker is
indexed by the exact joined operation table. -/
structure Runtime where
  domain : Signature.Domains (Sig).lower
  carrier : Diagram.{m,m,m} J
  rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Sig).lower.profile C) carrier
  registry : HeadResolution.Registry (Sig)
  environment : InfinitaryEnvironment.{m,u} domain rows
  external : SignatureExternalProducts.Host.{u}
  full : LedgerIteration.FullTarget rows (domain.templates C)
  supplier : SignatureCompleteTerms.Supplier registry environment Value
  heads : HeadNames header registry

variable (earlier : Stage) {New NewLabel : Type m}
  (fresh : Table SortLabel VarLabel Token New NewLabel) (freshHeader : Table.Checked sorts fresh)

noncomputable abbrev joinedHeader := Table.appendChecked earlier.table fresh sorts earlier.compiled.headers freshHeader

/-- The prefix layout of a fresh branch is computed from the exact
operation selected in the joined numbered table. -/
noncomputable def freshFit (op : fresh.RawOperation) :
    Layout.Fits J (fresh.rawLayout op)
      (((joinedHeader earlier fresh freshHeader).signature.head
        ((joinedHeader earlier fresh freshHeader).typedOperation (Table.newRaw earlier.table fresh op))).inputs) :=
  let joined := joinedHeader earlier fresh freshHeader
  let selected := Table.newRaw earlier.table fresh op
  congrArg (Table.rawLayout (Table.append earlier.table fresh)) (joined.raw_typed_inverse selected) ▸
    joined.inputFit (joined.typedOperation selected)

variable (Γ : Context.{u}) (locals : Locals Γ)

set_option hygiene false in
local notation "Joined" => joinedHeader earlier table headers

/-- A fresh lexical request keeps the original source for all three
contributions. Only the fresh raw profile is supplied independently. -/
structure RequestSource (earlier : Stage) (Γ : Context.{u}) (locals : Locals Γ) where
  Root : Type m
  Label : Type m
  table : Table SortLabel VarLabel Token Root Label
  headers : Table.Checked sorts table
  runtime : Runtime.{m,u} (C := C) (Joined)
  arguments : ∀ op : table.RawOperation,
    Domains (Γ := Γ) (locals := locals) (Joined) runtime.registry runtime.environment runtime.external
      runtime.full runtime.supplier (freshFit earlier table headers op)
  IndexLaw : J.Obj → Nat → Type m
  index : ∀ {i d}, IndexLaw i d →
    Equation (Joined) runtime.registry runtime.environment runtime.external runtime.full runtime.supplier Γ locals i d
  Identity : Type m
  identity : Identity →
    Cell (Joined) runtime.registry runtime.environment runtime.external runtime.full runtime.supplier Γ locals

namespace RequestSource

variable {earlier Γ locals} (source : RequestSource earlier Γ locals)

abbrev IndexKey := (i : J.Obj) × (d : Nat) × source.IndexLaw i d

noncomputable def checkArguments :
    Option (∀ op : source.table.RawOperation,
      Independent.Domains (J := J) (Table.append earlier.table source.table) (source.table.rawLayout op)) :=
  gather fun op => (source.arguments op).lower source.runtime.heads

noncomputable def checkIndex :
    Option (∀ key : source.IndexKey,
      Independent.Equation (J := J) (Table.append earlier.table source.table) key.1 key.2.1) :=
  gather fun key => (source.index key.2.2).lower source.runtime.heads

noncomputable def checkIdentity :
    Option (source.Identity → Independent.Cell (J := J) (Table.append earlier.table source.table)) :=
  gather fun key => (source.identity key).lower source.runtime.heads

/-- The tables supplied to adaptive checking were obtained pointwise
from the lexical constructor source of this request. -/
structure Accepted where
  arguments : ∀ op : source.table.RawOperation,
    Independent.Domains (J := J) (Table.append earlier.table source.table) (source.table.rawLayout op)
  index : ∀ key : source.IndexKey,
    Independent.Equation (J := J) (Table.append earlier.table source.table) key.1 key.2.1
  identity : source.Identity → Independent.Cell (J := J) (Table.append earlier.table source.table)
  argumentsRead : source.checkArguments = some arguments
  indexRead : source.checkIndex = some index
  identityRead : source.checkIdentity = some identity

noncomputable def accept : Option source.Accepted := do
  let arguments ← source.checkArguments.attach
  let index ← source.checkIndex.attach
  let identity ← source.checkIdentity.attach
  return ⟨arguments.val, index.val, identity.val, arguments.property, index.property, identity.property⟩

namespace Accepted

variable {source} (accepted : source.Accepted)

/-- This is the actual adaptive request consumed by the guarded append
checker, with no new choice of the constructor bodies. -/
def request : AdaptiveSequential.Request earlier where
  Root := source.Root
  Label := source.Label
  table := source.table
  headers := source.headers
  addition := {
    arguments := accepted.arguments
    IndexLaw := source.IndexLaw
    index := fun law => accepted.index ⟨_, _, law⟩
    Identity := source.Identity
    identity := accepted.identity }

theorem argument_exact (op : source.table.RawOperation) :
    (source.arguments op).lower source.runtime.heads = some (accepted.arguments op) :=
  gather_exact accepted.argumentsRead op

theorem index_exact {i d} (law : source.IndexLaw i d) :
    (source.index law).lower source.runtime.heads = some (accepted.index ⟨i, d, law⟩) :=
  gather_exact accepted.indexRead ⟨i, d, law⟩

theorem identity_exact (key : source.Identity) :
    (source.identity key).lower source.runtime.heads = some (accepted.identity key) :=
  gather_exact accepted.identityRead key

theorem replays : source.accept = some accepted := by
  unfold accept
  rw [Option.attach_eq_some _ ⟨_, accepted.argumentsRead⟩]
  change (source.checkIndex.attach.bind _) = _
  rw [Option.attach_eq_some _ ⟨_, accepted.indexRead⟩]
  change (source.checkIdentity.attach.bind _) = _
  rw [Option.attach_eq_some _ ⟨_, accepted.identityRead⟩]
  exact congrArg some (by cases accepted; rfl)

end Accepted

noncomputable def lower : Option (AdaptiveSequential.Request earlier) :=
  source.accept.map Accepted.request

theorem lower_exact {request : AdaptiveSequential.Request earlier} :
    source.lower = some request ↔ ∃ accepted : source.Accepted, accepted.request = request := by
  unfold lower
  rw [Option.map_eq_some_iff]
  exact ⟨fun ⟨accepted, _, equal⟩ => ⟨accepted, equal⟩,
    fun ⟨accepted, equal⟩ => ⟨accepted, accepted.replays, equal⟩⟩

end RequestSource

/-- A declaration's source contributes its fresh request in the actual
lexical context and after checking its own type. The resulting clauses
are tied to the lexical values supplied by that transition. -/
abbrev BinderSource :=
  ∀ (Γ : Context.{u}) (locals : Locals Γ), TypeForm Γ → (earlier : Stage) →
    Option (RequestSource earlier Γ locals)

noncomputable def lowerer {TermSyntax : Type v} :
    SignatureLexicalGuardCertification.Lowerer.{u} C sorts sortEq VarLabel Token TermSyntax
      (BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token)) :=
  fun Γ locals decl formed earlier => (decl.binder Γ locals formed earlier).bind RequestSource.lower

theorem lowerer_exact {TermSyntax : Type v} {Γ : Context.{u}} {locals : Locals Γ}
    {decl : SignatureLexicalGuardCertification.Declaration TermSyntax
      (BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token))}
    {formed : TypeForm Γ} {earlier : Stage} {request : AdaptiveSequential.Request earlier} :
    lowerer Γ locals decl formed earlier = some request ↔
      ∃ source, decl.binder Γ locals formed earlier = some source ∧
        ∃ accepted : source.Accepted, accepted.request = request := by
  rw [lowerer, Option.bind_eq_some_iff]
  exact exists_congr fun source => and_congr_right fun _ => source.lower_exact

end Requests

end NatCubical.Glue.Sections.SignatureLexicalBoundaryLowering
