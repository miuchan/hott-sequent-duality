import CubicalSignatureIndependentRawMergeModels

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names Raw Reads)

universe m

namespace HeaderInclusion

variable {J : SortCategory.{m,m}}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {target : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts target)
  (names : Names OldLabel Old) (root : Old → New) (label : OldLabel → NewLabel)
  (namesRead : ∀ name, target.names.lookup (label name) = (names.lookup name).map root)

/-- Restrict entire raw declarations, including their external choices and product slots. -/
def table : Table SortLabel VarLabel Token Old OldLabel :=
  ⟨names, target.declare ∘ root⟩

set_option hygiene false in
local notation "OldTable" => table (target := target) names root

def checked : Table.Checked sorts OldTable :=
  ⟨fun ctor => header.declarations (root ctor)⟩

set_option hygiene false in
local notation "Before" => checked header names root

def headName (name : Table.HeadName (RootLabel := OldLabel) (Token := Token)) :
    Table.HeadName (RootLabel := NewLabel) (Token := Token) :=
  (label name.1, name.2)

def raw (op : (OldTable).RawOperation) : target.RawOperation :=
  ⟨root op.1, op.2⟩

def rawInclusion : RawInclusion OldTable target where
  name := headName label
  apply := raw (target := target) names root
  layout _ := rfl
  lookup name := by
    change (target.names.lookup (label name.1)).bind (fun ctor =>
      ((target.declare ctor).readChoice name.2).map (Sigma.mk ctor)) =
      ((names.lookup name.1).bind (fun ctor =>
        ((target.declare (root ctor)).readChoice name.2).map (Sigma.mk ctor))).map (raw (target := target) names root)
    rw [namesRead]
    cases names.lookup name.1 with
    | none => rfl
    | some ctor =>
      change ((target.declare (root ctor)).readChoice name.2).map (Sigma.mk (root ctor)) =
        (((target.declare (root ctor)).readChoice name.2).map (Sigma.mk ctor)).map (raw (target := target) names root)
      cases (target.declare (root ctor)).readChoice name.2 <;> rfl

theorem signature : (Before).signature = OperationReindex.indexed header.signature root := rfl

def typed (op : (Before).signature.Operation) : header.signature.Operation :=
  OperationReindex.operation header.signature root op

include namesRead in
theorem typed_lookup (name : Table.HeadName (RootLabel := OldLabel) (Token := Token)) :
    header.names.lookup (headName label name) =
      ((Before).names.lookup name).map (typed header names root) := by
  change ((target.names.lookup (label name.1)).bind (fun ctor =>
    ((header.declarations ctor).reader.read name.2).map (Sigma.mk ctor))).map header.interleaved.encode =
    (((names.lookup name.1).bind (fun ctor =>
      ((header.declarations (root ctor)).reader.read name.2).map (Sigma.mk ctor))).map
        (Before).interleaved.encode).map (typed header names root)
  rw [namesRead]
  cases names.lookup name.1 with
  | none => rfl
  | some ctor =>
    change (((header.declarations (root ctor)).reader.read name.2).map (Sigma.mk (root ctor))).map
      header.interleaved.encode =
      ((((header.declarations (root ctor)).reader.read name.2).map (Sigma.mk ctor)).map
        (Before).interleaved.encode).map (typed header names root)
    cases (header.declarations (root ctor)).reader.read name.2 <;> rfl

include namesRead in
def send {name : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (ref : (Before).names.Reference name) : header.names.Reference (headName label name) :=
  ⟨typed header names root ref.val, (header.names.exact _ _).mp
    ((typed_lookup header names root label namesRead name).trans
      (congrArg (Option.map (typed header names root)) (((Before).names.exact _ _).mpr ref.property)))⟩

include namesRead in
def pull {name : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (ref : header.names.Reference (headName label name)) : (Before).names.Reference name :=
  let found := (typed_lookup header names root label namesRead name).symm.trans ((header.names.exact _ _).mpr ref.property)
  let ready : ((Before).names.lookup name).isSome := by
    simpa only [Option.isSome_map] using Option.isSome_of_eq_some found
  ⟨((Before).names.lookup name).get ready, ((Before).names.exact _ _).mp (Option.some_get ready).symm⟩

set_option hygiene false in
local notation "Send" => send header names root label namesRead
set_option hygiene false in
local notation "Pull" => pull header names root label namesRead
set_option hygiene false in
local notation "RawIn" => rawInclusion (target := target) names root label namesRead

include namesRead in
theorem pull_send {name : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (ref : (Before).names.Reference name) : Pull (Send ref) = ref :=
  Subtype.ext (Option.some.inj ((((Before).names.exact _ _).mpr (Pull (Send ref)).property).symm.trans
    (((Before).names.exact _ _).mpr ref.property)))

include namesRead in
theorem send_pull {name : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (ref : header.names.Reference (headName label name)) : Send (Pull ref) = ref :=
  Subtype.ext (Option.some.inj (((header.names.exact _ _).mpr (Send (Pull ref)).property).symm.trans
    ((header.names.exact _ _).mpr ref.property)))

include namesRead in
def slot {name : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (ref : header.names.Reference (headName label name)) (position : (header.signature.head ref.val).inputs.scope.Variable) :
    ((Before).signature.head (Pull ref).val).inputs.scope.Variable :=
  cast (congrArg (fun selected : header.names.Reference (headName label name) =>
    (header.signature.head selected.val).inputs.scope.Variable)
    (send_pull header names root label namesRead ref).symm) position

include namesRead in
theorem slot_send {name : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (ref : (Before).names.Reference name) (position : ((Before).signature.head ref.val).inputs.scope.Variable) :
    HEq (slot header names root label namesRead (Send ref) position) position :=
  cast_heq _ _

include namesRead in
def namedTerm : Raw VarLabel (Before).names → Raw VarLabel header.names
  | .var name => .var name
  | .restrict d e face body => .restrict d e face (namedTerm body)
  | .project i k arrow body => .project i k arrow (namedTerm body)
  | .call name children => .call (headName label name) fun ref position =>
    namedTerm (children (Pull ref) (slot header names root label namesRead ref position))
termination_by structural written => written

private theorem apply_same {A : Sort _} {B : A → Sort _} {D : Sort _}
    (f : ∀ a, B a → D) {a b : A} {first : B a} {next : B b}
    (same : a = b) (values : HEq first next) : f a first = f b next := by
  cases same
  exact congrArg (f a) (eq_of_heq values)

include namesRead in
theorem named_argument {name : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (children : ∀ ref : (Before).names.Reference name,
      ((Before).signature.head ref.val).inputs.scope.Variable → Raw VarLabel (Before).names)
    (ref : (Before).names.Reference name) (position : ((Before).signature.head ref.val).inputs.scope.Variable) :
    children (Pull (Send ref)) (slot header names root label namesRead (Send ref) position) = children ref position :=
  apply_same children (pull_send header names root label namesRead ref)
    (slot_send header names root label namesRead ref position)

include namesRead in
theorem named_reads {scope : DemandScope.{m,m,m} J} {vars : Names VarLabel scope.Variable} {i d}
    {written : Raw VarLabel (Before).names} {decoded : Code (Before).signature scope i d}
    (reading : Reads vars written decoded) :
    Reads vars (namedTerm header names root label namesRead written)
      (OperationReindex.code header.signature root decoded) := by
  induction reading with
  | var name position known => exact .var name position known
  | restrict face _ ih => exact .restrict face ih
  | project arrow _ ih => exact .project arrow ih
  | @call name args ref codes visits ih =>
    change Reads vars (.call (headName label name) _) (.apply (typed header names root ref.val) _)
    apply Reads.call (Send ref)
    intro position
    erw [named_argument header names root label namesRead args ref position]
    exact ih position

private theorem decode_same {layout next : Layout.{m}} {arity : Arity J}
    (first : Layout.Fits J layout arity) (second : Layout.Fits J next arity)
    (same : layout = next) (position : arity.scope.Variable) :
    HEq (first.decode position) (second.decode position) := by
  cases same
  rw [Subsingleton.elim first second]

include namesRead in
theorem raw_pull_send {name : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (ref : (Before).names.Reference name) :
    (RawIn).pull (header.rawReference (Send ref)) = (Before).rawReference ref := by
  apply Subtype.ext
  exact Option.some.inj (((RawIn).pull (header.rawReference (Send ref))).property.symm.trans
    ((Before).rawReference ref).property)

include namesRead in
theorem raw_argument {name : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (children : ∀ ref : (OldTable).RawReference name,
      ((OldTable).rawLayout ref.val).Slot → Term (J := J) OldTable)
    (ref : (Before).names.Reference name) (position : ((Before).signature.head ref.val).inputs.scope.Variable) :
    let chosen := header.rawReference (Send ref)
    children ((RawIn).pull chosen) ((RawIn).slot chosen ((header.inputFit (Send ref).val).decode position)) =
      children ((Before).rawReference ref) (((Before).inputFit ref.val).decode position) := by
  intro chosen
  have keeps := raw_pull_send header names root label namesRead ref
  have layouts := ((RawIn).pulledLayout chosen).trans
    (congrArg (fun ref : (OldTable).RawReference name => (OldTable).rawLayout ref.val) keeps)
  have positionEq := decode_same (header.inputFit (Send ref).val) ((Before).inputFit ref.val) layouts position
  apply apply_same children keeps
  exact (cast_heq _ _).trans positionEq

include namesRead in
/-- Lowering after a raw inclusion only changes the roots selected at names.
    In particular, every dependent argument is read from the very same raw slot. -/
theorem lower_term (written : Term (J := J) OldTable) :
    ((RawIn).term written).lower header =
      namedTerm header names root label namesRead (written.lower Before) := by
  induction written with
  | var name => rfl
  | restrict d e face body ih => exact congrArg (Raw.restrict d e face) ih
  | project i k arrow body ih => exact congrArg (Raw.project i k arrow) ih
  | call name children ih =>
    rw [RawInclusion.term, Term.lower, Term.lower, namedTerm]
    apply congrArg (Raw.call (headName label name))
    funext ref
    let oldRef := Pull ref
    have exactRef : Send oldRef = ref := send_pull header names root label namesRead ref
    rw [← exactRef]
    funext position
    have left := raw_argument header names root label namesRead children oldRef position
    let lowered : ∀ pick : (Before).names.Reference name,
        ((Before).signature.head pick.val).inputs.scope.Variable → Raw VarLabel (Before).names :=
      fun pick place => (children ((Before).rawReference pick) (((Before).inputFit pick.val).decode place)).lower Before
    have right := named_argument header names root label namesRead lowered oldRef position
    exact (congrArg (fun child => ((RawIn).term child).lower header) left).trans
      ((ih ((Before).rawReference oldRef) (((Before).inputFit oldRef.val).decode position)).trans
        (congrArg (namedTerm header names root label namesRead) right).symm)

include namesRead in
/-- A read of the independent source transports with its exact typed code. -/
theorem term_reads {scope : DemandScope.{m,m,m} J} {vars : Names VarLabel scope.Variable} {i d}
    {written : Term (J := J) OldTable} {decoded : Code (Before).signature scope i d}
    (reading : Reads vars (written.lower Before) decoded) :
    Reads vars (((RawIn).term written).lower header) (OperationReindex.code header.signature root decoded) :=
  (lower_term header names root label namesRead written).symm ▸
    named_reads header names root label namesRead reading

theorem raw_operation (op : (Before).signature.Operation) :
    header.rawOperation (typed header names root op) = raw (target := target) names root ((Before).rawOperation op) := rfl

include namesRead in
def namedIndex {arity : Arity J} {sort : J.Obj} {cube : Nat}
    (raw : DeclarativeRaw.Named.IndexDecl VarLabel (Before).names arity sort cube) :
    DeclarativeRaw.Named.IndexDecl VarLabel header.names arity sort cube :=
  ⟨raw.parent, raw.dimension, raw.arrow, raw.face, namedTerm header names root label namesRead raw.expected⟩

include namesRead in
def namedTelescope : ∀ {arity : Arity J},
    DeclarativeRaw.Named.Telescope VarLabel (Before).names arity →
      DeclarativeRaw.Named.Telescope VarLabel header.names arity
  | _, .empty => .empty
  | _, .extend earlier bindings fields => .extend (namedTelescope earlier) bindings fun slot =>
    (fields slot).map (namedIndex header names root label namesRead)

include namesRead in
private theorem readField_widen {arity : Arity J} {sort : J.Obj} {cube : Nat}
    {bindings : Names VarLabel arity.scope.Variable}
    {raw : Option (DeclarativeRaw.Named.IndexDecl VarLabel (Before).names arity sort cube)}
    {typed : Option (IndexAt (Before).signature arity.scope sort cube)}
    (reads : DeclarativeRaw.Named.Telescope.FieldRead bindings raw typed) :
    DeclarativeRaw.Named.Telescope.FieldRead bindings (raw.map (namedIndex header names root label namesRead))
      (typed.map (OperationReindex.index header.signature root)) := by
  cases reads with
  | absent => exact .absent
  | present raw proof => exact .present (namedIndex header names root label namesRead raw) (named_reads header names root label namesRead proof)

include namesRead in
theorem namedTelescope_reads {arity : Arity J}
    {raw : DeclarativeRaw.Named.Telescope VarLabel (Before).names arity} {typed : Context (Before).signature arity}
    (reads : DeclarativeRaw.Named.Telescope.Reads raw typed) :
    DeclarativeRaw.Named.Telescope.Reads (namedTelescope header names root label namesRead raw) (OperationReindex.context header.signature root typed) := by
  induction reads with
  | empty => exact .empty
  | extend _ each earlier => exact .extend earlier (fun slot => readField_widen header names root label namesRead (each slot))

variable (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

include namesRead in
theorem index_lower_commutes {arity : Arity J} (sort : J.Obj) (cube : Nat) (raw : Index (J := J) OldTable) :
    ((RawIn).index raw).lower (arity := arity) header sortEq sort cube =
      (raw.lower (arity := arity) Before sortEq sort cube).map (namedIndex header names root label namesRead) := by
  change ((raw.observe.check sortEq sort cube).map (fun read =>
    (⟨raw.parent, raw.dimension, read.project, read.restrict, ((RawIn).term raw.expected).lower header⟩ :
      DeclarativeRaw.Named.IndexDecl VarLabel header.names arity sort cube))) =
    ((raw.observe.check sortEq sort cube).map (fun read =>
      (⟨raw.parent, raw.dimension, read.project, read.restrict, raw.expected.lower Before⟩ :
        DeclarativeRaw.Named.IndexDecl VarLabel (Before).names arity sort cube))).map (namedIndex header names root label namesRead)
  rw [lower_term header names root label namesRead]
  cases raw.observe.check sortEq sort cube <;> rfl

include namesRead in
/-- Replay of an independent old telescope under a widening. All
    actual indexed fields are gathered with exactly the widened code. -/
theorem lower_telescope_replay (complete : solver.Complete)
    {layout : Layout.{m}} {arity : Arity J} (fits : Layout.Fits J layout arity)
    (raw : Domains (J := J) OldTable layout)
    (named : DeclarativeRaw.Named.Telescope VarLabel (Before).names arity)
    (reads : Domains.lower Before sortEq solver fits raw = some named) :
    Domains.lower header sortEq solver fits ((RawIn).domains raw) = some (namedTelescope header names root label namesRead named) := by
  induction fits with
  | empty =>
    cases raw
    cases Option.some.inj reads
    rfl
  | @extend layout arity I sort cube prior ih =>
    cases raw with
    | extend previous bindings fields =>
      rw [Domains.lower] at reads
      change (Domains.lower Before sortEq solver prior previous).bind _ = some named at reads
      obtain ⟨beforeNamed, beforeRead, outer⟩ := Option.bind_eq_some_iff.mp reads
      obtain ⟨values, supplied, result⟩ := Option.bind_eq_some_iff.mp outer
      have exactTable := DeclarativeRaw.Named.Assembly.collect_exact solver supplied
      have displayShape : named = .extend beforeNamed (prior.bindings bindings) values :=
        (Option.some.inj result).symm
      cases displayShape
      change Domains.lower header sortEq solver (.extend prior)
        (.extend ((RawIn).domains previous) bindings (fun slot => (fields slot).map ((RawIn).index))) = _
      apply Domains.lower_extend_replay _ _ _ complete _ _ _ _ _ (ih previous beforeNamed beforeRead)
        (fun slot => (values slot).map (namedIndex header names root label namesRead))
      intro slot
      have selected := exactTable slot
      cases field : fields slot with
      | none =>
        have agreed : values slot = none :=
          (Option.some.inj (by simpa only [field] using selected)).symm
        simp only [agreed, Option.map_none]
      | some index =>
        have actual : ((index.lower Before sortEq (sort slot) (cube slot)).map some) = some (values slot) := by
          simpa only [field] using selected
        have exactIndex : ∃ read, index.lower Before sortEq (sort slot) (cube slot) = some read ∧ some read = values slot :=
          Option.map_eq_some_iff.mp actual
        obtain ⟨read, accepted, output⟩ := exactIndex
        rw [← output]
        simp only [Option.map_some, index_lower_commutes, accepted]

include namesRead in
/-- The widened and original named scoping certificates agree exactly
    at the typed dependent context. -/
theorem checked_context (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    {arity : Arity J} {source : DeclarativeRaw.Named.Telescope VarLabel (Before).names arity}
    (original : DeclarativeRaw.Named.Telescope.Checked source)
    (widened : DeclarativeRaw.Named.Telescope.Checked (namedTelescope header names root label namesRead source)) :
    widened.context = OperationReindex.context header.signature root original.context := by
  obtain ⟨same, compiled, context⟩ := DeclarativeRaw.Named.Telescope.check_of_reads sortEq solver complete
    (namedTelescope_reads header names root label namesRead original.reads)
  exact (congrArg DeclarativeRaw.Named.Telescope.Checked.context
    (Option.some.inj ((DeclarativeRaw.Named.Telescope.check_replay sortEq solver complete widened).symm.trans compiled))).trans context


include namesRead in
/-- Any successful readings of the same raw telescope and its inclusion
    return exactly the transported dependent context. -/
theorem checked_raw_context (complete : solver.Complete) {layout : Layout.{m}} {arity : Arity J}
    (fit : Layout.Fits J layout arity) (raw : Domains (J := J) OldTable layout)
    {source : DeclarativeRaw.Named.Telescope VarLabel (Before).names arity}
    {printed : DeclarativeRaw.Named.Telescope VarLabel header.names arity}
    (first : Domains.lower Before sortEq solver fit raw = some source)
    (next : Domains.lower header sortEq solver fit ((RawIn).domains raw) = some printed)
    (old : DeclarativeRaw.Named.Telescope.Checked source) (new : DeclarativeRaw.Named.Telescope.Checked printed) :
    new.context = OperationReindex.context header.signature root old.context := by
  have same := Option.some.inj (next.symm.trans
    (lower_telescope_replay header names root label namesRead sortEq solver complete fit raw source first))
  cases same
  exact checked_context header names root label namesRead sortEq solver complete old new

private theorem bindings_same {L₁ L₂ : Layout.{m}} {A : Arity J}
    (layout : L₁ = L₂) (first : Layout.Fits J L₁ A) (next : Layout.Fits J L₂ A)
    {old : Names VarLabel L₁.Slot} {new : Names VarLabel L₂.Slot} (agree : HEq old new) :
    first.bindings old = next.bindings new := by
  cases layout
  cases agree
  rw [Subsingleton.elim first next]

private theorem dependent_heq {A : Type m} {B : A → Type m} (value : ∀ x, B x)
    {old new : A} (same : old = new) : HEq (value old) (value new) := by
  cases same
  rfl

include namesRead in
theorem raw_bindings_send {name : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (bindings : ∀ ref : (OldTable).RawReference name, Names VarLabel ((OldTable).rawLayout ref.val).Slot)
    (ref : (Before).names.Reference name) :
    (header.inputFit (Send ref).val).bindings ((RawIn).bindings bindings (header.rawReference (Send ref))) =
      ((Before).inputFit ref.val).bindings (bindings ((Before).rawReference ref)) := by
  let chosen := header.rawReference (Send ref)
  have same := raw_pull_send header names root label namesRead ref
  have layout := ((RawIn).pulledLayout chosen).trans
    (congrArg (fun ref : (OldTable).RawReference name => (OldTable).rawLayout ref.val) same)
  apply bindings_same layout
  exact (cast_heq _ _).trans (dependent_heq bindings same)

include namesRead in
/-- Both actual endpoint checks replay at one selected constructor instance. -/
noncomputable def replayCell (raw : Cell (J := J) OldTable) (old : (raw.lower Before).Checked) :
    (((RawIn).cell raw).lower header).Checked := by
  refine ⟨Send old.op, fun side => ⟨OperationReindex.code header.signature root (old.ends side).code, ?_⟩⟩
  change Reads ((header.inputFit (Send old.op).val).bindings ((RawIn).bindings raw.names
    (header.rawReference (Send old.op)))) _ _
  erw [raw_bindings_send header names root label namesRead raw.names old.op]
  change Reads _ (((RawIn).term (raw.endpoint ((RawIn).pull (header.rawReference (Send old.op))) side)).lower header) _
  erw [raw_pull_send header names root label namesRead old.op]
  exact term_reads header names root label namesRead (old.ends side).read

include namesRead sortEq in
theorem checked_cell (complete : solver.Complete) (raw : Cell (J := J) OldTable)
    (old : (raw.lower Before).Checked) (new : (((RawIn).cell raw).lower header).Checked) :
    new = replayCell header names root label namesRead raw old :=
  Option.some.inj (((((RawIn).cell raw).lower header).check_replay sortEq solver complete new).symm.trans
    ((((RawIn).cell raw).lower header).check_replay sortEq solver complete
      (replayCell header names root label namesRead raw old)))

include namesRead in
/-- The original selected observation is still a successful source
    reading at the reindexed subject, with the same signed face and arrow. -/
def replayObservation {i d} {raw : Equation (J := J) OldTable i d}
    (read : PointwiseCompiler.EquationReading Before raw) :
    PointwiseCompiler.EquationReading header ((RawIn).equation raw) :=
  ⟨Send read.subject, read.observation⟩

include namesRead in
noncomputable def replayEquation {i d} {raw : Equation (J := J) OldTable i d}
    (reading : PointwiseCompiler.EquationReading Before raw)
    (old : (PointwiseCompiler.EquationReading.print Before reading).Checked) :
    (PointwiseCompiler.EquationReading.print header
      (replayObservation header names root label namesRead reading)).Checked := by
  refine ⟨Send old.op, ⟨OperationReindex.code header.signature root old.body.code, ?_⟩⟩
  change Reads ((header.inputFit (Send old.op).val).bindings ((RawIn).bindings raw.names
    (header.rawReference (Send old.op)))) _ _
  erw [raw_bindings_send header names root label namesRead raw.names old.op]
  change Reads _ (((RawIn).term (raw.rhs ((RawIn).pull (header.rawReference (Send old.op))))).lower header) _
  erw [raw_pull_send header names root label namesRead old.op]
  exact term_reads header names root label namesRead old.body.read

include namesRead sortEq in
theorem checked_equation (complete : solver.Complete) {i d} {raw : Equation (J := J) OldTable i d}
    (reading : PointwiseCompiler.EquationReading Before raw)
    (old : (PointwiseCompiler.EquationReading.print Before reading).Checked)
    (new : (PointwiseCompiler.EquationReading.print header
      (replayObservation header names root label namesRead reading)).Checked) :
    new = replayEquation header names root label namesRead reading old := by
  let target := PointwiseCompiler.EquationReading.print header (replayObservation header names root label namesRead reading)
  exact Option.some.inj ((target.check_replay sortEq solver complete new).symm.trans
    (target.check_replay sortEq solver complete (replayEquation header names root label namesRead reading old)))

private theorem reference_unique {Label Address : Type m} (registry : Names Label Address) {name : Label}
    (a b : registry.Reference name) : a = b :=
  Subtype.ext (Option.some.inj (((registry.exact _ _).mpr a.property).symm.trans
    ((registry.exact _ _).mpr b.property)))

include namesRead sortEq in
/-- A selected indexed observation preserves its subject, signed face,
    projection, and checked result, including every constructor in that result. -/
theorem checked_index_observation (complete : solver.Complete) {i d} {raw : Equation (J := J) OldTable i d}
    (reading : PointwiseCompiler.EquationReading Before raw)
    (old : (PointwiseCompiler.EquationReading.print Before reading).Checked)
    (new : (PointwiseCompiler.EquationReading.print header
      (replayObservation header names root label namesRead reading)).Checked) :
    let before := PointwiseCompiler.EquationReading.print Before reading
    let after := PointwiseCompiler.EquationReading.print header (replayObservation header names root label namesRead reading)
    (⟨new.op.val, after.face new.op, after.arrow new.op, new.body.code⟩ : Signature.Equation header.signature i d) =
      OperationReindex.equation header.signature root
        (⟨old.op.val, before.face old.op, before.arrow old.op, old.body.code⟩ : Signature.Equation (Before).signature i d) := by
  rw [checked_equation header names root label namesRead sortEq solver complete reading old new]
  obtain ⟨selected, body⟩ := old
  have exact : selected = reading.subject := reference_unique (Before).names selected reading.subject
  cases exact
  rfl

include namesRead sortEq in
theorem checked_cell_observations (complete : solver.Complete) (raw : Cell (J := J) OldTable)
    (old : (raw.lower Before).Checked)
    (new : (((RawIn).cell raw).lower header).Checked)
    (beforeDimension : ((Before).signature.head old.op.val).cube = raw.dimension + 1)
    (afterDimension : (header.signature.head new.op.val).cube = raw.dimension + 1) :
    (⟨new.op.val, ⟨afterDimension, fun side => (new.ends side).code⟩⟩ :
      Σ op, Signature.IdentityConstructor header.signature op raw.dimension) =
      OperationReindex.cellData header.signature root
        (⟨old.op.val, ⟨beforeDimension, fun side => (old.ends side).code⟩⟩ :
          Σ op, Signature.IdentityConstructor (Before).signature op raw.dimension) := by
  cases checked_cell header names root label namesRead sortEq solver complete raw old new
  rfl

end HeaderInclusion

namespace AppendConstruction.BinaryRawMerge

open FiniteAppendTower (Stage Step)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical}
  (left right : Step earlier)

def leftLabel : earlier.Label ⊕ left.Label → earlier.Label ⊕ (left.Label ⊕ right.Label)
  | .inl name => .inl name
  | .inr name => .inr (.inl name)

def rightLabel : earlier.Label ⊕ right.Label → earlier.Label ⊕ (left.Label ⊕ right.Label)
  | .inl name => .inl name
  | .inr name => .inr (.inr name)

def leftRootMap : earlier.Root ⊕ left.Root → earlier.Root ⊕ (left.Root ⊕ right.Root)
  | .inl root => .inl root
  | .inr root => .inr (.inl root)

def rightRootMap : earlier.Root ⊕ right.Root → earlier.Root ⊕ (left.Root ⊕ right.Root)
  | .inl root => .inl root
  | .inr root => .inr (.inr root)

set_option hygiene false in
local notation "JointTable" => Table.append earlier.table (Table.append left.table right.table)

theorem left_name_lookup (name : earlier.Label ⊕ left.Label) :
    (JointTable).names.lookup (leftLabel left right name) =
      ((Table.append earlier.table left.table).names.lookup name).map (leftRootMap left right) := by
  cases name with
  | inl name =>
    change (earlier.table.names.lookup name).map Sum.inl =
      ((earlier.table.names.lookup name).map Sum.inl).map (leftRootMap left right)
    cases earlier.table.names.lookup name <;> rfl
  | inr name =>
    change ((left.table.names.lookup name).map Sum.inl).map Sum.inr =
      ((left.table.names.lookup name).map Sum.inr).map (leftRootMap left right)
    cases left.table.names.lookup name <;> rfl

theorem right_name_lookup (name : earlier.Label ⊕ right.Label) :
    (JointTable).names.lookup (rightLabel left right name) =
      ((Table.append earlier.table right.table).names.lookup name).map (rightRootMap left right) := by
  cases name with
  | inl name =>
    change (earlier.table.names.lookup name).map Sum.inl =
      ((earlier.table.names.lookup name).map Sum.inl).map (rightRootMap left right)
    cases earlier.table.names.lookup name <;> rfl
  | inr name =>
    change ((right.table.names.lookup name).map Sum.inr).map Sum.inr =
      ((right.table.names.lookup name).map Sum.inr).map (rightRootMap left right)
    cases right.table.names.lookup name <;> rfl

theorem left_table_restriction :
    Table.append earlier.table left.table =
      HeaderInclusion.table (target := JointTable) (Table.append earlier.table left.table).names (leftRootMap left right) := by
  change Table.mk _ _ = Table.mk _ _
  apply congrArg (Table.mk _)
  funext root
  cases root <;> rfl

theorem right_table_restriction :
    Table.append earlier.table right.table =
      HeaderInclusion.table (target := JointTable) (Table.append earlier.table right.table).names (rightRootMap left right) := by
  change Table.mk _ _ = Table.mk _ _
  apply congrArg (Table.mk _)
  funext root
  cases root <;> rfl

set_option hygiene false in
local notation "JointHeader" =>
  Table.appendChecked earlier.table (Table.append left.table right.table) sorts earlier.compiled.headers (jointHeaders left right)

private theorem checked_ext {O OL : Type m} {table : Table SortLabel VarLabel Token O OL}
    {a b : Table.Checked sorts table} (same : ∀ root, a.declarations root = b.declarations root) :
    a = b := by
  cases a
  cases b
  exact congrArg Table.Checked.mk (funext same)

private theorem checked_cast {O OL : Type m} {first next : Table SortLabel VarLabel Token O OL}
    (same : first = next) (checked : Table.Checked sorts first) (root : O) :
    HEq ((cast (congrArg (Table.Checked sorts) same) checked).declarations root) (checked.declarations root) := by
  cases same
  rfl

theorem left_header_restriction :
    cast (congrArg (Table.Checked sorts) (left_table_restriction left right)) left.next.compiled.headers =
      HeaderInclusion.checked JointHeader (Table.append earlier.table left.table).names (leftRootMap left right) := by
  apply checked_ext
  intro root
  apply eq_of_heq
  exact (checked_cast (left_table_restriction left right) left.next.compiled.headers root).trans (by
    cases root <;> rfl)

theorem right_header_restriction :
    cast (congrArg (Table.Checked sorts) (right_table_restriction left right)) right.next.compiled.headers =
      HeaderInclusion.checked JointHeader (Table.append earlier.table right.table).names (rightRootMap left right) := by
  apply checked_ext
  intro root
  apply eq_of_heq
  exact (checked_cast (right_table_restriction left right) right.next.compiled.headers root).trans (by
    cases root <;> rfl)

set_option hygiene false in
local notation "OfferedHeader" =>
  Table.appendChecked earlier.table (Table.append left.table right.table) sorts earlier.compiled.headers
    (PointwiseCompiler.headers (jointHeaderReads left right))

variable
  {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (OfferedHeader).signature) C}
  {overlaps : SharedPolicy.SharedSupport earlier.compiled.headers
    (PointwiseCompiler.headers (jointHeaderReads left right)) Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers)}
  {coverage : SharedPolicy.Coverage}
  (reads : (request left right policy overlaps coverage).NewReadings)
  (guards : (request left right policy overlaps coverage).Demands reads)

theorem accepted_header_exact :
    (accepted left right reads guards).next.compiled.headers = JointHeader :=
  congrArg (Table.appendChecked earlier.table (Table.append left.table right.table) sorts earlier.compiled.headers)
    (actual_fresh_headers left right reads guards)

theorem accepted_left_header_restriction :
    cast (congrArg (Table.Checked sorts) (left_table_restriction left right)) left.next.compiled.headers =
      HeaderInclusion.checked (accepted left right reads guards).next.compiled.headers
        (Table.append earlier.table left.table).names (leftRootMap left right) := by
  rw [accepted_header_exact left right reads guards]
  exact left_header_restriction left right

theorem accepted_right_header_restriction :
    cast (congrArg (Table.Checked sorts) (right_table_restriction left right)) right.next.compiled.headers =
      HeaderInclusion.checked (accepted left right reads guards).next.compiled.headers
        (Table.append earlier.table right.table).names (rightRootMap left right) := by
  rw [accepted_header_exact left right reads guards]
  exact right_header_restriction left right

end AppendConstruction.BinaryRawMerge

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
