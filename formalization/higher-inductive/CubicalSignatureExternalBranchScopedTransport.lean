import CubicalSignatureExternalBranchNamedTransport
import CubicalSignatureCheckedOperationTransport

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.BodyReassociation

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open Signature
open BoundSides (CubeSub)

universe m u v
variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} {oldHeader : Table.Checked sorts old} {newHeader : Table.Checked sorts new}
  {addresses : Addresses old new}

/-- A two-sided typed correspondence over an actual raw translation. -/
structure ScopedAlignment (alignment : CheckedAlignment addresses oldHeader newHeader) where
  forward : CheckedOperationTransport oldHeader.signature newHeader.signature
  forward_back : ∀ op, forward.operation (alignment.operation op) = op
  back_forward : ∀ op, alignment.operation (forward.operation op) = op

namespace ScopedAlignment

variable {alignment : CheckedAlignment addresses oldHeader newHeader}
  (move : ScopedAlignment alignment)

theorem forward_lookup (label : Table.HeadName (RootLabel := OldLabel) (Token := Token)) :
    newHeader.names.lookup (addresses.name label) = (oldHeader.names.lookup label).map move.forward.operation := by
  have together := congrArg (Option.map move.forward.operation) (alignment.lookup label)
  have cancel : move.forward.operation ∘ alignment.operation = id := funext move.forward_back
  simpa only [Option.map_map, cancel, Option.map_id, id_eq] using together.symm

def reference {label : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (found : oldHeader.names.Reference label) : newHeader.names.Reference (addresses.name label) :=
  ⟨move.forward.operation found.val, (newHeader.names.exact _ _).mp
    ((move.forward_lookup label).trans
      (congrArg (Option.map move.forward.operation) ((oldHeader.names.exact _ _).mpr found.property)))⟩

theorem back_reference {label : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (found : oldHeader.names.Reference label) : alignment.leftCheckedReference (move.reference found) = found :=
  Subtype.ext (move.back_forward found.val)

private theorem same_argument {Index : Type m} {Slots : Index → Type m} {Value : Type (m+1)}
    (args : ∀ ref, Slots ref → Value) {first next : Index} {u : Slots first} {v : Slots next}
    (references : first = next) (slots : HEq u v) : args first u = args next v := by
  cases references
  cases slots
  rfl

private theorem readsApplication
    {scope : DemandScope.{m,m,m} J} {variables : Names VarLabel scope.Variable}
    {label : Table.HeadName (RootLabel := NewLabel) (Token := Token)}
    (reference : newHeader.names.Reference label) {head : Head J}
    (same : newHeader.signature.head reference.val = head)
    (children : ∀ (ref : newHeader.names.Reference label),
      (newHeader.signature.head ref.val).inputs.scope.Variable → DeclarativeRaw.Named.Raw VarLabel newHeader.names)
    (typed : CheckedOperationTransport.Arguments head (Code newHeader.signature scope))
    (reads : ∀ slot : head.inputs.scope.Variable, DeclarativeRaw.Named.Reads variables
      (children reference (cast (congrArg (fun head => head.inputs.scope.Variable) same.symm) slot))
      (typed slot)) :
    DeclarativeRaw.Named.Reads variables (.call label children)
      (CheckedOperationTransport.codeApplication reference.val same typed) := by
  cases same
  exact .call reference reads

/-- Name resolution preserves every actual operand certificate, with
    the translated code on the exact reindexed typed operation. -/
theorem reads {scope : DemandScope.{m,m,m} J} {variables : Names VarLabel scope.Variable} {i d}
    {raw : DeclarativeRaw.Named.Raw VarLabel oldHeader.names} {typed : Code oldHeader.signature scope i d}
    (given : DeclarativeRaw.Named.Reads variables raw typed) :
    DeclarativeRaw.Named.Reads variables (alignment.namedTerm raw) (move.forward.code typed) := by
  induction given with
  | var token name accepts => exact .var token name accepts
  | restrict face _ ih => exact .restrict face ih
  | project arrow _ ih => exact .project arrow ih
  | @call label args ref children visits ih =>
    let chosen := move.reference ref
    let headEq := move.forward.head_eq ref.val
    refine readsApplication chosen headEq _ _ ?_
    intro slot
    let next := cast (congrArg (fun head => head.inputs.scope.Variable) headEq.symm) slot
    let earlier := alignment.leftCheckedSlot chosen.val next
    have sameArgument : args (alignment.leftCheckedReference chosen) earlier = args ref slot :=
      same_argument args (move.back_reference ref) ((cast_heq _ next).trans (cast_heq _ slot))
    change DeclarativeRaw.Named.Reads variables
      (alignment.namedTerm (args (alignment.leftCheckedReference chosen) earlier)) _
    rw [sameArgument]
    exact ih slot


theorem index_read {arity : Arity J} {sort cube}
    {names : Names VarLabel arity.scope.Variable}
    {raw : Option (DeclarativeRaw.Named.IndexDecl VarLabel oldHeader.names arity sort cube)}
    {typed : Option (IndexAt oldHeader.signature arity.scope sort cube)}
    (given : DeclarativeRaw.Named.Telescope.FieldRead names raw typed) :
    DeclarativeRaw.Named.Telescope.FieldRead names (raw.map alignment.namedIndex)
      (typed.map move.forward.index) := by
  cases given with
  | absent => exact .absent
  | present raw found => exact .present (alignment.namedIndex raw) (move.reads found)

theorem telescope_reads {arity : Arity J}
    {raw : DeclarativeRaw.Named.Telescope VarLabel oldHeader.names arity}
    {typed : Signature.Context oldHeader.signature arity} (given : raw.Reads typed) :
    (alignment.namedTelescope raw).Reads (move.forward.context typed) := by
  induction given with
  | empty => exact .empty
  | extend _ each ih => exact .extend ih (fun place => move.index_read (each place))

private theorem align_telescope {first next : Arity J} (same : first = next)
    {raw : DeclarativeRaw.Named.Telescope VarLabel newHeader.names first}
    {typed : Signature.Context newHeader.signature first} (given : raw.Reads typed) :
    (cast (congrArg (DeclarativeRaw.Named.Telescope VarLabel newHeader.names) same) raw).Reads
      (cast (congrArg (Signature.Context newHeader.signature) same) typed) := by
  cases same
  exact given

def checkedArgument {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped)
    (op : newHeader.signature.Operation) : DeclarativeRaw.Named.Telescope.Checked
      ((alignment.namedSource source).arguments op) :=
  let before := original.arguments (alignment.operation op)
  let same := congrArg Head.inputs (alignment.head op)
  ⟨cast (congrArg (Signature.Context newHeader.signature) same) (move.forward.context before.context),
    align_telescope same (move.telescope_reads before.reads)⟩

private theorem dependent_heq {A : Sort u} {B : A → Sort v} (value : ∀ x, B x)
    {old new : A} (same : old = new) : HEq (value old) (value new) := by
  cases same
  rfl

private theorem bindings_forward {label : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (variables : ∀ ref : oldHeader.names.Reference label,
      Names VarLabel (oldHeader.signature.head ref.val).inputs.scope.Variable)
    (ref : oldHeader.names.Reference label) :
    alignment.namedBindings variables (move.reference ref) =
      cast (congrArg (fun head => Names VarLabel head.inputs.scope.Variable) (move.forward.head_eq ref.val).symm)
        (variables ref) :=
  eq_of_heq ((cast_heq _ _).trans
    ((dependent_heq variables (move.back_reference ref)).trans (cast_heq _ _).symm))

private theorem align_code {before after : Head J} (same : before = after) {i d}
    {names : Names VarLabel before.inputs.scope.Variable}
    {raw : DeclarativeRaw.Named.Raw VarLabel newHeader.names} {code : Code newHeader.signature before.inputs.scope i d}
    (given : DeclarativeRaw.Named.Reads names raw code) :
    DeclarativeRaw.Named.Reads (cast (congrArg (fun head => Names VarLabel head.inputs.scope.Variable) same) names)
      raw (cast (congrArg (fun head => Code newHeader.signature head.inputs.scope i d) same) code) := by
  cases same
  exact given

private theorem align_cell_code {before after : Head J} (same : before = after) {d}
    {names : Names VarLabel before.inputs.scope.Variable}
    {raw : DeclarativeRaw.Named.Raw VarLabel newHeader.names}
    {code : Code newHeader.signature before.inputs.scope before.sort d}
    (given : DeclarativeRaw.Named.Reads names raw code) :
    DeclarativeRaw.Named.Reads (cast (congrArg (fun head => Names VarLabel head.inputs.scope.Variable) same) names)
      raw (cast (congrArg (fun head => Code newHeader.signature head.inputs.scope head.sort d) same) code) := by
  cases same
  exact given

def checkedEquation {i d} {raw : DeclarativeRaw.Named.Equation VarLabel oldHeader.names i d}
    (original : raw.Checked) : (alignment.namedEquation raw).Checked := by
  refine ⟨move.reference original.op, move.forward.targetCode original.op.val original.body.code, ?_⟩
  change DeclarativeRaw.Named.Reads (alignment.namedBindings raw.names (move.reference original.op))
    (alignment.namedTerm (raw.rhs (alignment.leftCheckedReference (move.reference original.op)))) _
  rw [move.bindings_forward, move.back_reference]
  exact align_code (move.forward.head_eq original.op.val).symm (move.reads original.body.read)

def checkedCell {d} {raw : DeclarativeRaw.Named.Cell VarLabel oldHeader.names d}
    (original : raw.Checked) : (alignment.namedCell raw).Checked := by
  refine ⟨move.reference original.op, fun side => ⟨move.forward.targetCellCode original.op.val (original.ends side).code, ?_⟩⟩
  change DeclarativeRaw.Named.Reads (alignment.namedBindings raw.names (move.reference original.op))
    (alignment.namedTerm (raw.endpoint (alignment.leftCheckedReference (move.reference original.op)) side)) _
  rw [move.bindings_forward, move.back_reference]
  exact align_cell_code (move.forward.head_eq original.op.val).symm (move.reads (original.ends side).read)

/-- All resolved judgments transport, including the exact checked
    constructor subject and both independent signed cell readings. -/
def transportScope {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped) :
    (alignment.namedSource source).Scoped where
  arguments op := move.checkedArgument original op
  indices address := move.checkedEquation (original.indices address)
  cells name := move.checkedCell (original.cells name)

theorem scope_replay {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped)
    (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete) :
    (alignment.namedSource source).scope sortEq solver = some (move.transportScope original) :=
  (alignment.namedSource source).scope_replay sortEq solver complete (move.transportScope original)

theorem body_scope_replay (body : Body (J := J) old)
    {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped)
    (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    (lowered : body.lower oldHeader sortEq solver = some source) :
    (addresses.body body).lower newHeader sortEq solver = some (alignment.namedSource source) ∧
      (alignment.namedSource source).scope sortEq solver = some (move.transportScope original) :=
  ⟨alignment.lower_body_replay sortEq solver complete body source lowered, move.scope_replay original sortEq solver complete⟩

theorem scoped_domain {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped)
    (op : newHeader.signature.Operation) :
    (move.transportScope original).domains.context op =
      cast (congrArg (Signature.Context newHeader.signature) (congrArg Head.inputs (alignment.head op)))
        (move.forward.context (original.domains.context (alignment.operation op))) :=
  rfl

theorem scoped_index_code {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped)
    (address : source.IndexAddress) :
    ((move.transportScope original).indices address).body.code =
      move.forward.targetCode (original.indices address).op.val (original.indices address).body.code :=
  rfl

theorem scoped_cell_code {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped)
    (name : source.Identity) (side : Bool) :
    (((move.transportScope original).cells name).ends side).code =
      move.forward.targetCellCode (original.cells name).op.val ((original.cells name).ends side).code :=
  rfl



theorem scoped_domain_on_forward {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names}
    (original : source.Scoped) (op : oldHeader.signature.Operation) :
    (move.transportScope original).domains.context (move.forward.operation op) =
      move.forward.targetContext op (original.domains.context op) := by
  rw [move.scoped_domain]
  have underlying := dependent_heq (fun selected : oldHeader.signature.Operation =>
    move.forward.context (original.domains.context selected)) (move.back_forward op)
  unfold CheckedOperationTransport.targetContext
  exact eq_of_heq ((cast_heq _ _).trans (underlying.trans (cast_heq _ _).symm))

theorem scoped_index_op {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped)
    (address : source.IndexAddress) :
    ((move.transportScope original).indices address).op.val = move.forward.operation (original.indices address).op.val :=
  rfl

theorem scoped_cell_op {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped)
    (name : source.Identity) :
    ((move.transportScope original).cells name).op.val = move.forward.operation (original.cells name).op.val :=
  rfl

theorem scoped_index_face {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped)
    (address : source.IndexAddress) :
    let prev := original.indices address
    let next := (move.transportScope original).indices address
    HEq (((alignment.namedSource source).index address.2.2).face next.op) ((source.index address.2.2).face prev.op) :=
  (cast_heq _ _).trans (dependent_heq ((source.index address.2.2).face) (move.back_reference (original.indices address).op))

theorem scoped_index_arrow {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped)
    (address : source.IndexAddress) :
    let prev := original.indices address
    let next := (move.transportScope original).indices address
    HEq (((alignment.namedSource source).index address.2.2).arrow next.op) ((source.index address.2.2).arrow prev.op) :=
  (cast_heq _ _).trans (dependent_heq ((source.index address.2.2).arrow) (move.back_reference (original.indices address).op))


def scopedIndexEquation {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names}
    (original : source.Scoped) (address : source.IndexAddress) : Signature.Equation oldHeader.signature address.1 address.2.1 :=
  let raw := source.index address.2.2
  let selected := original.indices address
  ⟨selected.op.val, raw.face selected.op, raw.arrow selected.op, selected.body.code⟩

private theorem equation_at_fields {i d} (op : newHeader.signature.Operation)
    {head : Head J} (same : newHeader.signature.head op = head)
    (face : CubeSub head.cube d) (project : J.Hom head.sort i)
    (code : Code newHeader.signature head.inputs.scope i d) :
    CheckedOperationTransport.equationAt op same face project code =
      ⟨op, cast (congrArg (fun head => CubeSub head.cube d) same.symm) face,
        cast (congrArg (fun head => J.Hom head.sort i) same.symm) project,
        cast (congrArg (fun head => Code newHeader.signature head.inputs.scope i d) same.symm) code⟩ := by
  cases same
  rfl

/-- The exact indexed law stored by the scope pass agrees with typed
    operation transport, including its original projection and restriction. -/
theorem scoped_index_equation {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names}
    (original : source.Scoped) (address : source.IndexAddress) :
    let before := scopedIndexEquation original address
    let named := (alignment.namedSource source).index address.2.2
    let selected := (move.transportScope original).indices address
    (⟨selected.op.val, named.face selected.op, named.arrow selected.op, selected.body.code⟩ :
      Signature.Equation newHeader.signature address.1 address.2.1) = move.forward.equation before := by
  let first := original.indices address
  let next := (move.transportScope original).indices address
  let named := (alignment.namedSource source).index address.2.2
  let sourceLaw := source.index address.2.2
  let same := (move.forward.head_eq first.op.val).symm
  have face :
      named.face next.op = cast (congrArg (fun head => CubeSub head.cube address.2.1) same) (sourceLaw.face first.op) :=
    eq_of_heq ((move.scoped_index_face original address).trans (cast_heq _ _).symm)
  have arrow :
      named.arrow next.op = cast (congrArg (fun head => J.Hom head.sort address.1) same) (sourceLaw.arrow first.op) :=
    eq_of_heq ((move.scoped_index_arrow original address).trans (cast_heq _ _).symm)
  change (⟨next.op.val, named.face next.op, named.arrow next.op, next.body.code⟩ :
    Signature.Equation newHeader.signature address.1 address.2.1) =
    CheckedOperationTransport.equationAt _ _ (sourceLaw.face first.op) (sourceLaw.arrow first.op)
      (move.forward.code first.body.code)
  refine Eq.trans ?_ (equation_at_fields (newHeader := newHeader) (move.forward.operation first.op.val)
    (move.forward.head_eq first.op.val) (sourceLaw.face first.op) (sourceLaw.arrow first.op)
    (move.forward.code first.body.code)).symm
  exact (congrArg (fun changed => Signature.Equation.mk next.op.val changed (named.arrow next.op) next.body.code)
    face).trans
    (congrArg (fun changed => Signature.Equation.mk next.op.val _ changed next.body.code) arrow)

private theorem cell_equation_at_fields {d} (op : newHeader.signature.Operation)
    {head : Head J} (same : newHeader.signature.head op = head)
    (before : head.cube = d + 1)
    (after : (newHeader.signature.head op).cube = d + 1)
    (ends : Bool → Code newHeader.signature head.inputs.scope head.sort d)
    (side : Bool) :
    HEq ((⟨after, fun side => cast (congrArg (fun head =>
       Code newHeader.signature head.inputs.scope head.sort d) same.symm) (ends side)⟩ :
       IdentityConstructor newHeader.signature op d).equation side)
      (CheckedOperationTransport.equationAt op same
        (before.symm ▸ (CubeSub.close side : CubeSub (d + 1) d)) (J.id head.sort) (ends side)) := by
  cases same
  rfl

/-- Both computed boundary equations use the exact transported code
    and the same signed closing face at the original cell degree. -/
theorem scoped_cell_endpoint_equation {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names}
    (original : source.Scoped) (name : source.Identity) (side : Bool)
    (beforeDim : (oldHeader.signature.head (original.cells name).op.val).cube = source.dimension name + 1)
    (afterDim : (newHeader.signature.head ((move.transportScope original).cells name).op.val).cube =
      source.dimension name + 1) :
    let before := original.cells name
    let after := (move.transportScope original).cells name
    let beforeCell : IdentityConstructor oldHeader.signature before.op.val (source.dimension name) :=
      ⟨beforeDim, fun flag => (before.ends flag).code⟩
    let afterCell : IdentityConstructor newHeader.signature after.op.val (source.dimension name) :=
      ⟨afterDim, fun flag => (after.ends flag).code⟩
    HEq (afterCell.equation side) (move.forward.equation (beforeCell.equation side)) :=
  cell_equation_at_fields _ (move.forward.head_eq (original.cells name).op.val) beforeDim afterDim
    (fun flag => move.forward.code (((original.cells name).ends flag).code)) side

end ScopedAlignment

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.BodyReassociation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open Independent
open Independent.BodyReassociation (ScopedAlignment)

universe m
variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  (moves : ∀ root, Change (table.declare root)) (header : Table.Checked sorts table)

noncomputable def forwardScopedAlignment : ScopedAlignment (forwardAlignment moves header) where
  forward := ⟨forwardTyped moves header, by
    intro op
    rw [typed_head_exact, backward_forward_typed]⟩
  forward_back := forward_backward_typed moves header
  back_forward := backward_forward_typed moves header

noncomputable def backwardScopedAlignment : ScopedAlignment (backwardAlignment moves header) where
  forward := ⟨backwardTyped moves header, fun op => (typed_head_exact moves header op).symm⟩
  forward_back := backward_forward_typed moves header
  back_forward := forward_backward_typed moves header

theorem forward_body_scope_replay (body : Body (J := J) table)
    {source : DeclarativeRaw.Named.Source VarLabel header.names} (original : source.Scoped)
    (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    (lowered : body.lower header sortEq solver = some source) :
    (forwardBody moves body).lower (checkedHeader moves header) sortEq solver =
      some ((forwardAlignment moves header).namedSource source) ∧
    ((forwardAlignment moves header).namedSource source).scope sortEq solver =
      some ((forwardScopedAlignment moves header).transportScope original) :=
  (forwardScopedAlignment moves header).body_scope_replay body original sortEq solver complete lowered

/-- Both lowering and the complete dependent scoping check reflect acceptance
    over the exact inverse raw translations, including infinite families. -/
theorem body_scoped_iff (body : Body (J := J) table)
    (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete) :
    (∃ source, (forwardBody moves body).lower (checkedHeader moves header) sortEq solver = some source ∧
      (source.scope sortEq solver).isSome) ↔
    (∃ source, body.lower header sortEq solver = some source ∧ (source.scope sortEq solver).isSome) := by
  constructor
  · rintro ⟨source, lowered, ready⟩
    let original := (source.scope sortEq solver).get ready
    obtain ⟨before, after⟩ := (backwardScopedAlignment moves header).body_scope_replay (forwardBody moves body)
      original sortEq solver complete lowered
    change (backwardBody moves (forwardBody moves body)).lower header sortEq solver = _ at before
    rw [backward_forward_body] at before
    exact ⟨_, before, Option.isSome_of_eq_some after⟩
  · rintro ⟨source, lowered, ready⟩
    let original := (source.scope sortEq solver).get ready
    obtain ⟨before, after⟩ := forward_body_scope_replay moves header body original sortEq solver complete lowered
    exact ⟨_, before, Option.isSome_of_eq_some after⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport
