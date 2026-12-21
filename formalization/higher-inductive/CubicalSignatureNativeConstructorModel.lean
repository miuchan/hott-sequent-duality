import CubicalSignatureNativeBoundaryApplications

namespace NatCubical.Glue.Sections.SignatureNativeBoundaryApplications

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler LedgerIteration
open DeclarativeRaw.Named (Names)
open InfinitaryOperands (Slot Inputs SlotValue)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDeclarativeApplications (PositiveCut ExternalCut)
open SignatureKaposiKovacsDeclarativeProvenance (Derives elaborate_iff)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureLexicalBoundaryLowering (Denotes)
open SignatureNestedInfinitary (Attempts NodeCertificate)

/-- A positive binder position is retained even when two written operands are identical. -/
def PositivePosition : List Argument → Type m
  | [] => PEmpty
  | .positive _ :: later => PUnit ⊕ PositivePosition later
  | .external _ :: later => PositivePosition later

def PositivePosition.source : ∀ {args : List Argument}, PositivePosition.{m} args → RawTerm
  | [], impossible => impossible.elim
  | .positive operand :: _, .inl _ => operand
  | .positive _ :: later, .inr position => @PositivePosition.source later position
  | .external _ :: later, position => @PositivePosition.source later position

universe m u

section Placement

variable {SortLabel VarLabel : Type m} {Vars : Type m} {written : Written SortLabel VarLabel Token Vars}
  {layout : Layout.{m}} {args : List Argument} (prior : layout.Slot → RawTerm)
  (actual : Operands written layout args)

set_option hygiene false in
local notation "RawSlots" => (written.layout layout actual.choice).Slot
set_option hygiene false in
local notation "Positions" => layout.Slot ⊕ PositivePosition.{m} args
set_option hygiene false in
local notation "Source" => Sum.elim prior PositivePosition.source

/-- The actual raw slots are precisely the previously occupied slots and the newly consumed positive arguments. -/
structure Placement where
  position : RawSlots → Positions
  slot : Positions → RawSlots
  position_slot : ∀ arg, position (slot arg) = arg
  slot_position : ∀ arg, slot (position arg) = arg
  source : ∀ arg, actual.arguments arg = Source (position arg)

namespace Placement

def stop (names : Names VarLabel Vars) (shape : Shape SortLabel VarLabel)
    (prior : layout.Slot → RawTerm) :
    Placement prior (⟨PUnit.unit, prior, rfl⟩ : Operands (.result names shape) layout []) where
  position := Sum.inl
  slot := Sum.elim id PEmpty.elim
  position_slot := fun | .inl _ => rfl | .inr impossible => impossible.elim
  slot_position := fun _ => rfl
  source := fun _ => rfl

private def reassociate {A B D : Type m} : (A ⊕ B) ⊕ D → A ⊕ (B ⊕ D)
  | .inl (.inl left) => .inl left
  | .inl (.inr mid) => .inr (.inl mid)
  | .inr right => .inr (.inr right)

private def reassociateBack {A B D : Type m} : A ⊕ (B ⊕ D) → (A ⊕ B) ⊕ D
  | .inl left => .inl (.inl left)
  | .inr (.inl mid) => .inl (.inr mid)
  | .inr (.inr right) => .inr right

private theorem reassociate_retract {A B D : Type m} (point : A ⊕ (B ⊕ D)) :
    reassociate (reassociateBack point) = point := by
  rcases point with point | (point | point) <;> rfl

private theorem reassociate_section {A B D : Type m} (point : (A ⊕ B) ⊕ D) :
    reassociateBack (reassociate point) = point := by
  rcases point with (point | point) | point <;> rfl

def positive {names : Names VarLabel Vars} {fields : PUnit.{m+1} → Shape SortLabel VarLabel}
    {body : Written SortLabel VarLabel Token (Vars ⊕ PUnit.{m+1})} (source : RawTerm)
    {tail : Operands body (.extend layout PUnit) args}
    (positions : Placement (layout := .extend layout PUnit) (Sum.elim prior (fun _ => source)) tail) :
    Placement prior (⟨tail.choice, tail.arguments, tail.branchRead⟩ :
      Operands (.product PUnit names fields body) layout (.positive source :: args)) where
  position slot := reassociate (positions.position slot)
  slot arg := positions.slot (reassociateBack arg)
  position_slot arg := (congrArg reassociate (positions.position_slot _)).trans (reassociate_retract arg)
  slot_position slot := (congrArg positions.slot (reassociate_section _)).trans (positions.slot_position slot)
  source slot := (positions.source slot).trans (by
    rcases positions.position slot with (earlier | introduced) | later <;> rfl)

def external {I : Type m} {names : Names Token I} {branches : I → Written SortLabel VarLabel Token Vars}
    {token : Nat} {selected : I} {found : names.lookup (ULift.up token) = some selected}
    {tail : Operands (branches selected) layout args}
    (positions : Placement prior tail) :
    Placement prior (⟨⟨selected, tail.choice⟩, tail.arguments, by
        exact Option.bind_eq_some_iff.mpr ⟨selected, found, Option.map_eq_some_iff.mpr
          ⟨tail.choice, tail.branchRead, rfl⟩⟩⟩ :
      Operands (.external I names branches) layout (.external token :: args)) where
  position := positions.position
  slot := positions.slot
  position_slot := positions.position_slot
  slot_position := positions.slot_position
  source := positions.source

end Placement

theorem Unary.placement (unary : Unary written) {actual : Operands written layout args}
    (found : unary.read layout prior args = some actual) : Nonempty (Placement prior actual) := by
  induction unary generalizing layout args with
  | result =>
    cases args with
    | nil =>
      cases Option.some.inj found
      exact ⟨Placement.stop _ _ _⟩
    | cons => cases found
  | positive body continuation =>
    cases args with
    | nil => cases found
    | cons first rest =>
      cases first with
      | external => cases found
      | positive source =>
        obtain ⟨retained, checked, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨actual⟩ := continuation _ checked
        exact ⟨Placement.positive _ source actual⟩
  | external branches continuation =>
    cases args with
    | nil => cases found
    | cons first rest =>
      cases first with
      | positive => cases found
      | external token =>
        obtain ⟨selected, _, accepted⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨retained, checked, rfl⟩ := Option.map_eq_some_iff.mp accepted
        obtain ⟨actual⟩ := continuation selected.val _ checked
        exact ⟨Placement.external _ (found := selected.property) actual⟩

end Placement

section Schedule

/-- Actual positive positions and actual typed operation slots have both inverse maps. -/
structure Schedule (SlotType : Type m) (args : List Argument) (source : SlotType → RawTerm) where
  position : SlotType → PositivePosition.{m} args
  slot : PositivePosition.{m} args → SlotType
  position_slot : ∀ argument, position (slot argument) = argument
  slot_position : ∀ argument, slot (position argument) = argument
  source_at : ∀ argument, source argument = (position argument).source

namespace Schedule

variable {J : SortCategory.{m,m}} {SortLabel VarLabel : Type m} {Vars : Type m}
  {written : Written SortLabel VarLabel Token Vars} {args : List Argument}
  {actual : Operands written .empty args}

private theorem cast_back {A B : Type m} (same : A = B) (point : A) :
    same.symm ▸ (same ▸ point : B) = point := by
  cases same
  rfl

def ofPlacement (placed : Placement PEmpty.elim actual) {layout : Layout.{m}} {arity : Arity J}
    (fit : Layout.Fits J layout arity)
    (same : layout.Slot = (written.layout .empty actual.choice).Slot) :
    Schedule arity.scope.Variable args (fun slot => actual.arguments (same ▸ fit.decode slot)) := by
  let rawAt (slot : arity.scope.Variable) : (written.layout .empty actual.choice).Slot := same ▸ fit.decode slot
  let typedAt (slot : (written.layout .empty actual.choice).Slot) : arity.scope.Variable := fit.encode (same.symm ▸ slot)
  have roundRaw (slot : (written.layout .empty actual.choice).Slot) : rawAt (typedAt slot) = slot := by
    dsimp [rawAt, typedAt]
    rw [fit.decode_encode]
    exact cast_back same.symm slot
  have roundTyped (slot : arity.scope.Variable) : typedAt (rawAt slot) = slot := by
    dsimp [rawAt, typedAt]
    rw [cast_back same, fit.encode_decode]
  let only (picked : PEmpty.{m+1} ⊕ PositivePosition.{m} args) : PositivePosition.{m} args :=
    picked.elim PEmpty.elim id
  have injected (picked : PEmpty.{m+1} ⊕ PositivePosition.{m} args) : Sum.inr (only picked) = picked := by
    cases picked with
    | inl empty => exact empty.elim
    | inr _ => rfl
  refine ⟨fun slot => only (placed.position (rawAt slot)),
    fun argument => typedAt (placed.slot (.inr argument)), ?_, ?_, ?_⟩
  · intro argument
    rw [roundRaw, placed.position_slot]
    rfl
  · intro slot
    exact (congrArg (fun point => typedAt (placed.slot point)) (injected (placed.position (rawAt slot)))).trans
      ((congrArg typedAt (placed.slot_position (rawAt slot))).trans (roundTyped slot))
  · intro slot
    exact (placed.source (rawAt slot)).trans
      ((congrArg (Sum.elim PEmpty.elim PositivePosition.source) (injected (placed.position (rawAt slot)))).symm)

end Schedule

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Root RootLabel : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root RootLabel} {header : Table.Checked sorts table}
  {printRoot : Nat → RootLabel} {bindings : Nat → Option (Binding (table := table) printRoot)}
  {source : RawTerm} (located : Located bindings source)

noncomputable def Located.schedule :
    Schedule (Slot (located.checkedCall (header := header)).selected.val) located.arguments
      (located.checkedCall (header := header)).source :=
  let read := located.binding.unary.placement (layout := .empty) (actual := located.operands)
    PEmpty.elim located.operandsRead
  Schedule.ofPlacement (Classical.choice read) (header.inputFit (located.checkedCall (header := header)).selected.val)
    (congrArg (fun op => (table.rawLayout op).Slot) (located.checkedCall (header := header)).rawExact)

end Schedule

section Curried

variable (host : Host.{u}) (scope : Scope.{u})

private def prepend {args : List Argument} {source : RawTerm}
    {Operands : PositivePosition.{m} (.positive source :: args) → Type m}
    (first : Operands (.inl PUnit.unit)) (later : ∀ i : PositivePosition.{m} args, Operands (.inr i)) :
    ∀ i, Operands i
  | .inl ⟨⟩ => first
  | .inr i => later i

/-- A constructor's native root realizes a curried model when each actual
application preserves the remaining relation. A positive binder sees only
its own observed input and the continuation carries it to the terminal
tuple; an external binder uses the actual native checked cut. -/
def Curried : ∀ {args : List Argument} (Operand : PositivePosition.{m} args → Type m),
    (∀ i, Value scope.total → Operand i → Prop) →
    ((∀ i, Operand i) → Value scope.total → Prop) → Value scope.total → Prop
  | [], _, _, terminal, value => terminal (fun i => i.elim) value
  | .positive _ :: rest, operand, sees, terminal, value =>
    ∀ (input : Value scope.total) (first : operand (.inl PUnit.unit)) {next : Value scope.total},
      sees (.inl PUnit.unit) input first → PositiveCut host.identity value input next →
        Curried (args := rest) (fun i => operand (.inr i)) (fun i => sees (.inr i))
          (fun later => terminal (prepend first later)) next
  | .external token :: rest, operand, sees, terminal, value =>
    ∀ {next : Value scope.total}, ExternalCut host scope value token next →
      Curried (args := rest) operand sees terminal next

theorem Curried.replays {args : List Argument} {before result : Value scope.total}
    (cuts : Cuts host scope before args result)
    {Operand : PositivePosition.{m} args → Type m} {sees : ∀ i, Value scope.total → Operand i → Prop}
    {terminal : (∀ i, Operand i) → Value scope.total → Prop}
    (modeled : Curried host scope Operand sees terminal before) (observed : ∀ i, Operand i)
    (reads : ∀ i, ∃ input, Derives host scope (PositivePosition.source i) input ∧ sees i input (observed i)) :
    terminal observed result := by
  induction cuts with
  | done =>
    change terminal (fun i => i.elim) _ at modeled
    exact (show (fun i => i.elim) = observed from funext fun i => i.elim) ▸ modeled
  | @positive start arg after result source rest operand cut tail continuation =>
    obtain ⟨value, native, paired⟩ := reads (.inl PUnit.unit)
    have equal : value = arg := Option.some.inj ((elaborate_iff.mpr native).symm.trans (elaborate_iff.mpr operand))
    subst value
    have next := modeled arg (observed (.inl PUnit.unit)) paired cut
    have reached := continuation next (fun i => observed (.inr i)) (fun i => reads (.inr i))
    have same : prepend (observed (.inl PUnit.unit)) (fun i => observed (.inr i)) = observed :=
      funext fun | .inl ⟨⟩ => rfl | .inr _ => rfl
    exact same ▸ reached
  | external cut tail continuation =>
    exact continuation (modeled cut) observed reads

end Curried

section Model

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Root RootLabel : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root RootLabel} {header : Table.Checked sorts table}
  {printRoot : Nat → RootLabel} {bindings : Nat → Option (Binding (table := table) printRoot)}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains rows) (full : FullTarget rows (domains.templates C))
  (host : Host.{u}) (scope : Scope.{u}) {source : RawTerm} (located : Located bindings source)

set_option hygiene false in
local notation "Operation" => (located.checkedCall (header := header)).selected.val
set_option hygiene false in
local notation "Order" => located.schedule (header := header)

abbrev ResultCube (op : header.signature.Operation) :=
  (Y.carrier (header.signature.head op).sort).At (header.signature.head op).cube

/-- A final native result is named at a model output cube. Indexed names can
also depend on the exact tuple that was consumed. -/
abbrev Naming := Inputs Y (Operation) → ResultCube (Y := Y) (Operation) → Value scope.total → Prop

variable (name : Naming (header := header) (Y := Y) scope located)

def RowMeaning (inputs : Inputs Y (Operation)) (native : Value scope.total) : Prop :=
  ∃ row : rows.Row (Operation), (∀ slot, rows.input row slot = inputs slot) ∧ name inputs (rows.output row) native

include full in
theorem RowMeaning.observed {inputs : Inputs Y (Operation)} {native : Value scope.total}
    (denoted : RowMeaning (rows := rows) scope located name inputs native)
    (chosen : rows.Row (Operation)) (same : ∀ slot, rows.input chosen slot = inputs slot) :
    name inputs (rows.output chosen) native := by
  obtain ⟨prior, priorAt, interpreted⟩ := denoted
  exact full.functional prior chosen (fun slot => (priorAt slot).trans (same slot).symm) ▸ interpreted

/-- The model's own certified row reader provides a terminal name whenever
the consumed tuple satisfies its actual domain. -/
theorem RowMeaning.ofDomain {inputs : Inputs Y (Operation)} {native : Value scope.total}
    (domain : (domains.context (Operation)).Valid rows inputs)
    (interpreted : name inputs (rows.output (((environment.host scope.total).row (Operation) inputs domain).val)) native) :
    RowMeaning (rows := rows) scope located name inputs native :=
  ⟨_, ((environment.host scope.total).row (Operation) inputs domain).property, interpreted⟩

private noncomputable def fromPositions (positions : ∀ position, SlotValue Y (Operation) ((Order).slot position)) :
    Inputs Y (Operation) :=
  fun slot => (Order).slot_position slot ▸ positions ((Order).position slot)

private theorem slots_recover (inputs : Inputs Y (Operation)) :
    fromPositions located (fun position => inputs ((Order).slot position)) = inputs := by
  funext slot
  have preserves {A : Type m} {V : A → Type m} (read : ∀ item, V item) {first next : A} (same : first = next) :
      same ▸ read first = read next := by
    cases same
    rfl
  exact preserves inputs ((Order).slot_position slot)

/-- This is an extensional law on the native root before it is applied.
Positive transitions range over native values at each individual slot.
Terminal outputs are names of actual model rows. -/
def Modeled : Prop :=
  ∀ native, scope.locals[located.index]? = some native →
    Curried host scope (fun position => SlotValue Y (Operation) ((Order).slot position))
      (fun _ value cube => Denotes header environment value cube)
      (fun observed result => RowMeaning (rows := rows) scope located name (fromPositions located observed) result)
      native

/-- Each source operand denotes its actual typed input in the constructor's model. -/
def NativeInputs (inputs : Inputs Y (Operation)) : Prop :=
  ∀ slot, ∃ operand, Derives host scope ((located.checkedCall (header := header)).source slot) operand ∧
    Denotes header environment operand (inputs slot)

theorem Modeled.replays {inputs : Inputs Y (Operation)} {native : Value scope.total}
    (modeled : Modeled environment host scope located name)
    (accepted : Derives host scope source native)
    (operands : NativeInputs environment host scope located inputs) :
    RowMeaning (rows := rows) scope located name inputs native := by
  obtain ⟨root, rootAt, nativeCuts⟩ := Located.typed_spine host scope located accepted
  have observed : ∀ position, ∃ operand, Derives host scope (PositivePosition.source position) operand ∧
      Denotes header environment operand (inputs ((Order).slot position)) := by
    intro position
    have sourceAt := ((Order).source_at ((Order).slot position)).trans
      (congrArg PositivePosition.source ((Order).position_slot position))
    obtain ⟨operand, checked, denotes⟩ := operands ((Order).slot position)
    exact ⟨operand, sourceAt ▸ checked, denotes⟩
  have replay := Curried.replays host scope nativeCuts (modeled root rootAt)
    (fun position => inputs ((Order).slot position)) observed
  rw [slots_recover] at replay
  exact replay

variable {attempts : Attempts scope.total (Operation)} (certificate : NodeCertificate environment attempts)

/-- The actual certificate has exactly the native operand observations. This
uses its own checked attempts and host reads, rather than a supplied slot tuple. -/
theorem nativeInputs_of_certificate
    (operandReads : ∀ slot core, attempts slot = some core →
      ∃ operand, Derives host scope ((located.checkedCall (header := header)).source slot) operand ∧
        operand.eraseCore = some core) :
    NativeInputs environment host scope located certificate.inputs := by
  intro slot
  obtain ⟨core, coreAt, observes⟩ := certificate.typed slot
  obtain ⟨operand, accepted, erased⟩ := operandReads slot core coreAt
  exact ⟨operand, accepted, core, erased, observes⟩

/-- The source uses its actual root and each native cut. The symbolic
certificate uses its own selected row. Row functionality identifies
the outputs because all retained inputs agree. -/
theorem Modeled.replays_certificate {native : Value scope.total}
    (modeled : Modeled environment host scope located name)
    (accepted : Derives host scope source native)
    (operands : NativeInputs environment host scope located certificate.inputs) :
    name certificate.inputs (rows.output (certificate.row full).val) native :=
  RowMeaning.observed full scope located name (Modeled.replays environment host scope located name modeled accepted operands)
    (certificate.row full).val (certificate.row full).property

/-- Default result naming preserves the exact erased native result,
including a native value with a retained binder chart. -/
def canonicalName : Naming (header := header) (Y := Y) scope located :=
  fun _ result native => native.eraseCore = some ((environment.result scope.total (Operation)).read result)

/-- Build the terminal value from the certified row of this admissible tuple
and the ordinary result program at its actual output. -/
def canonicalAt (inputs : Inputs Y (Operation)) (domain : (domains.context (Operation)).Valid rows inputs) :
    Value scope.total :=
  .core ((environment.result scope.total (Operation)).read
    (rows.output ((environment.host scope.total).row (Operation) inputs domain).val))

theorem canonicalAt_meaning (inputs : Inputs Y (Operation)) (domain : (domains.context (Operation)).Valid rows inputs) :
    RowMeaning (rows := rows) scope located (canonicalName environment scope located) inputs
      (canonicalAt environment scope located inputs domain) :=
  RowMeaning.ofDomain environment scope located (canonicalName environment scope located) domain rfl

include full in
theorem canonicalAt_selected (inputs : Inputs Y (Operation)) (domain : (domains.context (Operation)).Valid rows inputs)
    (chosen : rows.Row (Operation)) (same : ∀ slot, rows.input chosen slot = inputs slot) :
    (canonicalAt environment scope located inputs domain).eraseCore =
      some ((environment.result scope.total (Operation)).read (rows.output chosen)) :=
  RowMeaning.observed full scope located (canonicalName environment scope located)
    (canonicalAt_meaning environment scope located inputs domain) chosen same

theorem Modeled.replays_ordinary {native : Value scope.total}
    (modeled : Modeled environment host scope located (canonicalName environment scope located))
    (accepted : Derives host scope source native)
    (operands : NativeInputs environment host scope located certificate.inputs) :
    native.eraseCore = some (certificate.result full) :=
  Modeled.replays_certificate environment full host scope located _ certificate modeled accepted operands

end Model

end NatCubical.Glue.Sections.SignatureNativeBoundaryApplications
