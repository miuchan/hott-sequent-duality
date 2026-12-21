import CubicalSignatureKaposiKovacsConstructorTelescopeBridge
import CubicalSignatureSequentialMethodAlignment

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsScopedConstructorNames

open SignatureIdentityCompiler (Context)
open SignatureCompleteSignature (Locals TypeHost)
open SignatureDeclarationTelescope (Telescope)
open SignatureLexicalTypeClosure (Value TypeAt)
open SignatureIntrinsicBoundaries (Symbolic Local)
open SignatureNestedInfinitary (Resolved)
open SignatureLexicalGuardCertification (Declaration Trace Lowerer)
open SignatureSequentialMethodAlignment (widenLabel widenLabel_concat named_lookup embedOperation_concat)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Slot)
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open DeclarativeRaw.Named (Names)

universe m u v w

noncomputable section

variable {J : SortCategory.{m,m}}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

private theorem widen_label_injective {before after : Stage} (chain : AdaptiveSequential.Chain before after) :
    ∀ {first next : before.Label}, widenLabel chain first = widenLabel chain next → first = next := by
  induction chain with
  | nil => intro first next same; exact same
  | snoc earlier step ih => intro first next same; exact ih (Sum.inl.inj same)

private theorem lookup_new_typed {Old New OldLabel NewLabel : Type m}
    (old : Table SortLabel VarLabel Token Old OldLabel) (new : Table SortLabel VarLabel Token New NewLabel)
    (before : Table.Checked sorts old) (after : Table.Checked sorts new)
    (name : Table.HeadName (RootLabel := NewLabel) (Token := Token)) :
    (Table.appendChecked old new sorts before after).names.lookup (Table.newName name) =
      (after.names.lookup name).map (newTyped before after) := by
  let joined := Table.appendChecked old new sorts before after
  change (joined.directLookup (Table.newName name)).map joined.interleaved.encode =
    ((after.directLookup name).map after.interleaved.encode).map (newTyped before after)
  change (((new.names.lookup name.1).map Sum.inr).bind (fun root =>
    (((joined.declarations root).reader.read name.2).map (Sigma.mk root)))).map _ =
    (((new.names.lookup name.1).bind (fun root =>
      ((after.declarations root).reader.read name.2).map (Sigma.mk root))).map _).map _
  cases new.names.lookup name.1 with
  | none => rfl
  | some root =>
    change (((after.declarations root).reader.read name.2).map
      (fun label => (⟨Sum.inr root, label⟩ : joined.interleaved.Operation))).map joined.interleaved.encode =
      ((((after.declarations root).reader.read name.2).map (Sigma.mk root)).map after.interleaved.encode).map
        (newTyped before after)
    cases (after.declarations root).reader.read name.2 <;> rfl

private theorem chain_raw_layout {before after : Stage} (chain : AdaptiveSequential.Chain before after)
    (operation : before.signature.Operation) :
    before.table.rawLayout (before.compiled.headers.rawOperation operation) =
      after.table.rawLayout (after.compiled.headers.rawOperation (chain.embedOperation operation)) := by
  induction chain with
  | nil => rfl
  | snoc prior step ih =>
    exact ih.trans (Table.raw_layout_old _ _ (prior.embedOperation operation))

private theorem decoded_coordinate_change {before after : Layout.{m}} {first last : Arity J}
    (layouts : before = after) (arities : first = last)
    (old : Layout.Fits J before first) (new : Layout.Fits J after last) (slot : first.scope.Variable) :
    new.decode (congrArg (fun arity => arity.scope.Variable) arities ▸ slot) =
      (congrArg Layout.Slot layouts ▸ old.decode slot) := by
  cases layouts
  cases arities
  cases Subsingleton.elim old new
  rfl

section Sources

variable {TermSyntax : Type v} {Binder : Type w} {host : TypeHost.{u,v} TermSyntax}
  {lower : Lowerer.{u} C sorts sortEq VarLabel Token TermSyntax Binder}
  {Γ : Context.{u}} {locals : Locals Γ} {seed terminal : Stage}
  {written : List (Declaration TermSyntax Binder)} {telescope : Telescope Locals Γ}
  (trace : Trace host lower Γ locals seed written telescope terminal)

/-- A declared name records its original ordinal and the label from the
    actual accepted request at that ordinal. The seed keeps its own labels. -/
abbrev ScopedLabel : Type m :=
  seed.Label ⊕ ((position : Fin written.length) × (trace.entry position).request.Label)

/-- The local name is printed in the terminal namespace by its own
    checked suffix, starting at the new side of its declaration. -/
def freshLabel (position : Fin written.length) (name : (trace.entry position).request.Label) : terminal.Label :=
  widenLabel (trace.entry position).suffix (Sum.inr name)

def printLabel : ScopedLabel trace → terminal.Label
  | .inl name => widenLabel trace.chain name
  | .inr key => freshLabel trace key.1 key.2

private theorem seed_not_fresh (position : Fin written.length) (name : (trace.entry position).request.Label)
    (old : seed.Label) : freshLabel trace position name ≠ widenLabel trace.chain old := by
  induction trace with
  | empty => exact Fin.elim0 position
  | extend formed formation request lowered evidence tail ih =>
    intro clash
    have seen := clash.trans (widenLabel_concat (.snoc .nil ⟨request, evidence⟩) tail.chain old)
    cases position using Fin.cases with
    | zero =>
      have impossible : (Sum.inr name : (request.next evidence).Label) = Sum.inl old :=
        widen_label_injective tail.chain seen
      cases impossible
    | succ position => exact ih position name (Sum.inl old) seen

private theorem fresh_positions_distinct
    {first next : Fin written.length} (different : first ≠ next)
    (left : (trace.entry first).request.Label) (right : (trace.entry next).request.Label) :
    freshLabel trace first left ≠ freshLabel trace next right := by
  induction trace with
  | empty => exact Fin.elim0 first
  | extend formed formation request lowered evidence tail ih =>
    intro same
    cases first using Fin.cases with
    | zero =>
      cases next using Fin.cases with
      | zero => exact different rfl
      | succ next => exact seed_not_fresh tail next right (Sum.inr left) same.symm
    | succ first =>
      cases next using Fin.cases with
      | zero => exact seed_not_fresh tail first left (Sum.inr right) same
      | succ next => exact ih (fun eq => different (congrArg Fin.succ eq)) left right same

/-- Different scope addresses have different terminal spellings, without
    assuming injectivity of any supplied human or external names. -/
theorem printLabel_injective {left right : ScopedLabel trace} (same : printLabel trace left = printLabel trace right) :
    left = right := by
  cases left with
  | inl left =>
    cases right with
    | inl right => exact congrArg Sum.inl (widen_label_injective trace.chain same)
    | inr right => exact (seed_not_fresh trace right.1 right.2 left same.symm).elim
  | inr left =>
    cases right with
    | inl right => exact (seed_not_fresh trace left.1 left.2 right same).elim
    | inr right =>
      obtain ⟨leftPos, leftName⟩ := left
      obtain ⟨rightPos, rightName⟩ := right
      by_cases positions : leftPos = rightPos
      · cases positions
        have tagged : (Sum.inr leftName : (trace.entry leftPos).admitted.Label) = Sum.inr rightName :=
          widen_label_injective (trace.entry leftPos).suffix same
        cases Sum.inr.inj tagged
        rfl
      · exact (fresh_positions_distinct trace positions leftName rightName same).elim

private theorem embed_operation_injective {before after : Stage} (chain : AdaptiveSequential.Chain before after)
    {left right : before.signature.Operation} (same : chain.embedOperation left = chain.embedOperation right) : left = right :=
  Option.some.inj ((chain.origin_embed left).symm.trans
    ((congrArg chain.origin same).trans (chain.origin_embed right)))

/-- No operation admitted by a declaration is identified with an
    inherited seed operation in the same checked finite trace. -/
theorem fresh_operation_not_seed (position : Fin written.length)
    (operation : (trace.entry position).request.headers.signature.Operation) (old : seed.signature.Operation) :
    (trace.entry position).operation operation ≠ trace.chain.embedOperation old := by
  induction trace with
  | empty => exact Fin.elim0 position
  | extend formed formation request lowered evidence tail ih =>
    intro clash
    have seen := clash.trans (embedOperation_concat (.snoc .nil ⟨request, evidence⟩) tail.chain old)
    cases position using Fin.cases with
    | zero =>
      have root := congrArg (fun op : (request.next evidence).signature.Operation => op.1)
        (embed_operation_injective tail.chain seen)
      change (Sum.inr operation.1 : (request.next evidence).Root) = Sum.inl old.1 at root
      cases root
    | succ position =>
      exact ih position operation ((AdaptiveSequential.Chain.snoc .nil ⟨request, evidence⟩).embedOperation old) seen

/-- Two different written declaration positions introduce disjoint
    operations, even after their own later constructor appends. -/
theorem fresh_operations_distinct {first next : Fin written.length} (different : first ≠ next)
    (left : (trace.entry first).request.headers.signature.Operation)
    (right : (trace.entry next).request.headers.signature.Operation) :
    (trace.entry first).operation left ≠ (trace.entry next).operation right := by
  induction trace with
  | empty => exact Fin.elim0 first
  | extend formed formation request lowered evidence tail ih =>
    intro same
    cases first using Fin.cases with
    | zero =>
      cases next using Fin.cases with
      | zero => exact different rfl
      | succ next =>
        exact fresh_operation_not_seed tail next right
          (newTyped _ request.headers left) same.symm
    | succ first =>
      cases next using Fin.cases with
      | zero =>
        exact fresh_operation_not_seed tail first left
          (newTyped _ request.headers right) same
      | succ next => exact ih (fun eq => different (congrArg Fin.succ eq)) left right same

/-- The generated token precisely reads a terminal constructor reference,
    including its original external tape. -/
def headNames : Names (ScopedLabel trace × List Token) terminal.signature.Operation where
  lookup key := terminal.compiled.headers.names.lookup (printLabel trace key.1, key.2)
  denotes key operation := terminal.compiled.headers.names.denotes (printLabel trace key.1, key.2) operation
  exact key operation := terminal.compiled.headers.names.exact (printLabel trace key.1, key.2) operation

theorem seed_lookup (name : seed.Label) (tape : List Token) :
    (headNames trace).lookup (Sum.inl name, tape) =
      (seed.compiled.headers.names.lookup (name, tape)).map trace.chain.embedOperation :=
  named_lookup trace.chain (name, tape)

/-- The original raw retained layout persists through its own append
    and all later checked declarations, including arbitrary slot families. -/
theorem fresh_raw_layout (position : Fin written.length)
    (operation : (trace.entry position).request.headers.signature.Operation) :
    (trace.entry position).request.table.rawLayout ((trace.entry position).request.headers.rawOperation operation) =
      terminal.table.rawLayout (terminal.compiled.headers.rawOperation ((trace.entry position).operation operation)) := by
  let field := trace.entry position
  have atAdmission := congrArg field.admitted.table.rawLayout
    (rawOperation_new field.earlier.compiled.headers field.request.headers operation)
  exact atAdmission.symm.trans (chain_raw_layout field.suffix (field.freshOperation operation))

theorem fresh_head (position : Fin written.length)
    (operation : (trace.entry position).request.headers.signature.Operation) :
    (trace.entry position).request.headers.signature.head operation =
      terminal.signature.head ((trace.entry position).operation operation) :=
  (trace.entry position).suffix.head_embed ((trace.entry position).freshOperation operation)

/-- Reading an inherited dependent input at the generated terminal
    operation recovers exactly its original raw binder key. -/
theorem fresh_slot_key_exact (position : Fin written.length)
    (operation : (trace.entry position).request.headers.signature.Operation) (slot : Slot operation) :
    (terminal.compiled.headers.inputFit ((trace.entry position).operation operation)).decode
      (congrArg (fun arity => arity.scope.Variable) (congrArg Head.inputs (fresh_head trace position operation)) ▸ slot) =
      (congrArg Layout.Slot (fresh_raw_layout trace position operation) ▸
        ((trace.entry position).request.headers.inputFit operation).decode slot) :=
  decoded_coordinate_change (fresh_raw_layout trace position operation) (congrArg Head.inputs (fresh_head trace position operation))
    ((trace.entry position).request.headers.inputFit operation)
    (terminal.compiled.headers.inputFit ((trace.entry position).operation operation)) slot

/-- Lookup on a declaration's scoped token selects the same local
    reference and external tape, and returns its actual terminal operation. -/
theorem fresh_lookup (position : Fin written.length) (name : (trace.entry position).request.Label) (tape : List Token) :
    (headNames trace).lookup (Sum.inr ⟨position, name⟩, tape) =
      ((trace.entry position).request.headers.names.lookup (name, tape)).map (trace.entry position).operation := by
  let field := trace.entry position
  change terminal.compiled.headers.names.lookup
      (widenLabel field.suffix (Sum.inr name), tape) =
    (field.request.headers.names.lookup (name, tape)).map field.operation
  rw (config := { transparency := .default }) [named_lookup field.suffix (Table.newName (name, tape))]
  have born := lookup_new_typed field.earlier.table field.request.table field.earlier.compiled.headers field.request.headers (name, tape)
  change (field.request.joined.names.lookup (Table.newName (name, tape))).map field.suffix.embedOperation = _
  rw (config := { transparency := .default }) [born, Option.map_map]
  rfl

theorem fresh_denotes (position : Fin written.length) (name : (trace.entry position).request.Label) (tape : List Token)
    (op : (trace.entry position).request.headers.signature.Operation)
    (named : (trace.entry position).request.headers.names.denotes (name, tape) op) :
    (headNames trace).denotes (Sum.inr ⟨position, name⟩, tape) ((trace.entry position).operation op) :=
  ((headNames trace).exact _ _).mp ((fresh_lookup trace position name tape).trans
    (congrArg (Option.map (trace.entry position).operation)
      (((trace.entry position).request.headers.names.exact _ _).mpr named)))


/-- A resolved original numeric call receives exactly the generated
    scoped name at this declaration, with the external tape unchanged. -/
def freshNumericReference (position : Fin written.length)
    (printRoot : Nat → (trace.entry position).request.Label) (printToken : Nat → Token)
    {head : Nat} {tokens : List Nat}
    (child : Resolved ((trace.entry position).request.headers.numericRegistry printRoot printToken) head tokens) :
    (headNames trace).Reference (Sum.inr ⟨position, printRoot head⟩, tokens.map printToken) :=
  ⟨(trace.entry position).operation child.val,
    fresh_denotes trace position (printRoot head) (tokens.map printToken) child.val
      ((trace.entry position).request.headers.numeric_denotes printRoot printToken child)⟩

theorem fresh_numeric_lookup (position : Fin written.length)
    (printRoot : Nat → (trace.entry position).request.Label) (printToken : Nat → Token)
    (head : Nat) (tokens : List Nat) :
    (headNames trace).lookup (Sum.inr ⟨position, printRoot head⟩, tokens.map printToken) =
      (((trace.entry position).request.headers.numericRegistry printRoot printToken).check head tokens).map
        (fun child => (trace.entry position).operation child.val) := by
  rw [fresh_lookup]
  let field := trace.entry position
  have original := field.request.headers.numeric_check printRoot printToken head tokens
  change (field.request.headers.names.lookup
      (Table.Checked.printedName printRoot printToken head tokens)).map field.operation = _
  rw [← original, Option.map_map]
  rfl

/-- Weaken a lexical value through the actual successive projections
    of a checked declaration telescope. -/
def carry {Γ : Context.{u}} (value : Value Γ) : (tail : Telescope Locals Γ) → Value tail.total
  | .empty => value
  | .extend step tail => carry (Value.weaken step.formation.projection value) tail

include trace in
private theorem inherit_local {slot : Nat} {value : Value Γ} (found : locals[slot]? = some value) :
    (telescope.finalLocals locals)[slot + written.length]? = some (carry value telescope) := by
  induction trace generalizing slot with
  | empty =>
    simp only [List.length_nil, Nat.add_zero, Telescope.total, Telescope.finalLocals, carry]
    exact found
  | @extend context oldLocals earlier first rest terminal formed formation request lowered evidence tail next ih =>
    have moved : (SignatureCompleteSignature.bind oldLocals formed).locals[(slot+1)]? =
        some (Value.weaken (TypeAt.here formed).atCurrent.projection value) := by
      change (Value.boundVariable (TypeAt.here formed) :: List.map
        (Value.weaken (TypeAt.here formed).atCurrent.projection) oldLocals)[slot+1]? = _
      rw [List.getElem?_cons_succ, List.getElem?_map, found]
      rfl
    have result := ih (slot := slot+1) (value := Value.weaken (TypeAt.here formed).atCurrent.projection value) moved
    have sameIndex : slot + 1 + rest.length = slot + (first :: rest).length := by
      simp only [List.length_cons]
      omega
    rw [sameIndex] at result
    exact result

/-- A declaration's original ordinal determines its ordinary de Bruijn
    slot after all the later declarations have been bound. -/
def lexicalSlot : ∀ {n : Nat}, Fin n → Nat
  | 0, no => Fin.elim0 no
  | n+1, position => Fin.cases n lexicalSlot position

theorem lexical_slot_index {n : Nat} (position : Fin n) : lexicalSlot position = n - (position.val + 1) := by
  induction n with
  | zero => exact Fin.elim0 position
  | succ n ih =>
    cases position using Fin.cases with
    | zero => simp only [lexicalSlot, Fin.cases_zero, Fin.val_zero]; omega
    | succ previous =>
      simp only [lexicalSlot, Fin.cases_succ, Fin.val_succ, ih]
      omega

theorem lexical_slot_injective {n : Nat} {first next : Fin n} (same : lexicalSlot first = lexicalSlot next) :
    first = next := by
  have firstIn := first.isLt
  have nextIn := next.isLt
  rw [lexical_slot_index, lexical_slot_index] at same
  apply Fin.ext
  omega

def lexicalValue (position : Fin written.length) : Value telescope.total := by
  induction trace with
  | empty => exact Fin.elim0 position
  | extend formed formation request lowered evidence tail ih =>
    exact Fin.cases (motive := fun _ => Value _)
      (carry (Value.boundVariable (TypeAt.here formed)) _) ih position

/-- The name's lexical position is a real lookup, with the exact generic
    binder and its actual weakenings retained by the complete telescope. -/
theorem lexical_slot_reads (position : Fin written.length) :
    (telescope.finalLocals locals)[lexicalSlot position]? = some (lexicalValue trace position) := by
  induction trace with
  | empty => exact Fin.elim0 position
  | extend formed formation request lowered evidence tail ih =>
    cases position using Fin.cases with
    | zero =>
      have first := inherit_local tail (slot := 0) (value := Value.boundVariable (TypeAt.here formed)) rfl
      simp only [Nat.zero_add] at first
      exact first
    | succ next => exact ih next

end Sources

section Native

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsConstructorTelescopeBridge (Constructor Certificate)

private theorem transport_lookup {X Y : Context.{u}} (same : X = Y) {left : Locals X} {right : Locals Y}
    (localsAgree : HEq left right) {slot : Nat} {value : Value X} (read : left[slot]? = some value) :
    ∃ moved : Value Y, right[slot]? = some moved ∧ HEq value moved := by
  cases same
  have exactly := eq_of_heq localsAgree
  subst right
  exact ⟨value, read, HEq.rfl⟩

variable {TermSyntax : Type v} {native : Host.{u}} {lexical : TypeHost.{u,v} TermSyntax}
  {translate : RawTerm → TermSyntax} {scope finish : Scope.{u}} {seed terminal : Stage}
  {written : List (Constructor (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token))}
  (accepted : Certificate native lexical translate scope seed written finish terminal)

/-- The generated ordinal slot reads the actual original KK binder in
    the final native scope, as well as in the adaptive lexical trace. -/
theorem checked_native_slot (position : Fin written.length) :
    let ordinal : Fin (written.map (Constructor.lexical translate)).length :=
      ⟨position.val, by simpa only [List.length_map] using position.isLt⟩
    ∃ moved : Value finish.total, finish.locals[lexicalSlot position]? = some moved ∧
      HEq (lexicalValue accepted.trace ordinal) moved := by
  dsimp only
  let ordinal : Fin (written.map (Constructor.lexical translate)).length :=
    ⟨position.val, by simpa only [List.length_map] using position.isLt⟩
  have slots : lexicalSlot ordinal = lexicalSlot position := by
    rw [lexical_slot_index, lexical_slot_index]
    simp only [ordinal, List.length_map]
  have read := lexical_slot_reads accepted.trace ordinal
  rw [slots] at read
  exact transport_lookup accepted.lexical_finish.1 accepted.lexical_finish.2 read

end Native

section Slots

open DeclarativeRaw.Named (Raw Reads)

variable {Root RootLabel : Type m} {table : Table SortLabel VarLabel Token Root RootLabel}
  (header : Table.Checked sorts table) (operation : header.signature.Operation)

/-- The original slot key follows its enclosing sequence of retained
    binders and retains the actual index inside each binder family. -/
abbrev SlotKey := (table.rawLayout (header.rawOperation operation)).Slot

private def identity_names (A : Type m) : Names A A where
  lookup key := some key
  denotes key slot := key = slot
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

/-- The generated reader implements the actual checked layout bijection. -/
def slotNames : Names (SlotKey header operation) (Slot operation) :=
  (header.inputFit operation).bindings (identity_names (SlotKey header operation))

theorem slot_lookup (key : SlotKey header operation) :
    (slotNames header operation).lookup key = some ((header.inputFit operation).encode key) := rfl

theorem slot_lookup_exact (key : SlotKey header operation) (slot : Slot operation) :
    (slotNames header operation).lookup key = some slot ↔ key = (header.inputFit operation).decode slot :=
  (slotNames header operation).exact key slot

theorem slot_key_injective {first next : Slot operation}
    (same : (header.inputFit operation).decode first = (header.inputFit operation).decode next) :
    first = next :=
  ((header.inputFit operation).encode_decode first).symm.trans
    ((congrArg (header.inputFit operation).encode same).trans ((header.inputFit operation).encode_decode next))

variable {Head : Type m} (heads : Names Head header.signature.Operation)

theorem slot_reads (slot : Slot operation) :
    Reads (slotNames header operation)
      (.var ((header.inputFit operation).decode slot) : Raw (SlotKey header operation) heads) (.var slot) :=
  .var _ _ rfl

variable {name : Head} (resolved : heads.Reference name)

private theorem reference_operation (actual : heads.Reference name) : actual.val = resolved.val :=
  Option.some.inj (((heads.exact name actual.val).mpr actual.property).symm.trans
    ((heads.exact name resolved.val).mpr resolved.property))

/-- Generate a named call with variables for each of the original typed
    input slots. The operation's external resolution supplies the same
    dependent arity at every occurrence of its reference. -/
def forwardingCall : Raw (SlotKey header resolved.val) heads :=
  .call name fun actual slot =>
    .var ((header.inputFit resolved.val).decode
      (Eq.ndrec (motive := fun operation : header.signature.Operation => Slot operation)
        slot (reference_operation header heads resolved actual)))

theorem forwarding_call_reads :
    Reads (slotNames header resolved.val) (forwardingCall header heads resolved)
      (.apply resolved.val (fun slot => .var slot)) := by
  apply Reads.call resolved
  intro slot
  exact slot_reads header resolved.val heads slot

end Slots

section NumericForwarding

open DeclarativeRaw.Named (Reads)

variable {TermSyntax : Type v} {Binder : Type w} {host : TypeHost.{u,v} TermSyntax}
  {lower : Lowerer.{u} C sorts sortEq VarLabel Token TermSyntax Binder}
  {Γ : Context.{u}} {locals : Locals Γ} {seed terminal : Stage}
  {written : List (Declaration TermSyntax Binder)} {telescope : Telescope Locals Γ}
  (trace : Trace host lower Γ locals seed written telescope terminal)

/-- A checked numeric constructor call has a generated named forwarding
    body with its actual dependent arguments, as a single named derivation. -/
theorem fresh_numeric_forwarding_reads (position : Fin written.length)
    (printRoot : Nat → (trace.entry position).request.Label) (printToken : Nat → Token)
    {head : Nat} {tokens : List Nat}
    (child : Resolved ((trace.entry position).request.headers.numericRegistry printRoot printToken) head tokens) :
    let selected := freshNumericReference trace position printRoot printToken child
    Reads (slotNames terminal.compiled.headers selected.val)
      (forwardingCall terminal.compiled.headers (headNames trace) selected)
      (.apply selected.val (fun slot => .var slot)) :=
  forwarding_call_reads terminal.compiled.headers (headNames trace)
    (freshNumericReference trace position printRoot printToken child)

end NumericForwarding

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsScopedConstructorNames
