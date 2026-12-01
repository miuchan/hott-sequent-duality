import CubicalSignatureNumericWrittenBody

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.NumericWrittenBody.SparseWrittenDomains

open LedgerIteration
open OrdinalRawCompiler (Position)

universe m u

def layerCount : ∀ {layout : ProfileCompiler.Layout.{m}}, NumericWrittenBody.Spine layout → Nat
  | _, .empty => 0
  | _, .extend earlier _ => layerCount earlier + 1

/-- The exact number of visible slots before each successive domain
    layer. The current layer's own binders are excluded. -/
def visibleBefore : ∀ {layout : ProfileCompiler.Layout.{m}}, NumericWrittenBody.Spine layout → Nat → Option Nat
  | _, .empty, _ => none
  | _, .extend earlier _, layer =>
    if layer = layerCount earlier then some earlier.slots.size else visibleBefore earlier layer

private def lookup {A : Type u} (key : Nat) : List (Nat × A) → Option A
  | [] => none
  | (number, value) :: tail => if key = number then some value else lookup key tail

private theorem lookup_none_of_absent {A : Type u} {key : Nat} {entries : List (Nat × A)}
    (absent : key ∉ entries.map Prod.fst) : lookup key entries = none := by
  induction entries with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨number, value⟩ := entry
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    exact (ite_eq_right absent.1).trans (ih absent.2)

private theorem lookup_of_mem {A : Type u} {key : Nat} {value : A} {entries : List (Nat × A)}
    (unique : (entries.map Prod.fst).Nodup) (found : (key, value) ∈ entries) : lookup key entries = some value := by
  induction entries with
  | nil => cases found
  | cons entry tail ih =>
    rcases entry with ⟨number, data⟩
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp found with same | later
    · cases same
      simp [lookup]
    · have different : key ≠ number :=
        fun same => unique.1 (same ▸ List.mem_map_of_mem (f := Prod.fst) later)
      exact (ite_eq_right different).trans (ih unique.2 later)

variable {Label Var Token Root : Type m}

/-- A written domain override uses a head and raw numeric addresses.
    An unlisted field is unguarded, and an unlisted layer supplies no
    aliases into the earlier telescope. -/
structure Override (Label Var Token Root : Type m) where
  subject : ProfileCompiler.Table.HeadName (Token := Token) (RootLabel := Root)
  fields : List (Nat × FieldText Label Var Token Root)
  aliases : List (Nat × List (Var × Nat))

namespace Override

variable (override : Override Label Var Token Root)

def FieldsValid {layout : ProfileCompiler.Layout.{m}} (spine : NumericWrittenBody.Spine layout) : Prop :=
  (override.fields.map Prod.fst).Nodup ∧ ∀ field ∈ override.fields, field.1 < spine.slots.size

def AliasesValid {layout : ProfileCompiler.Layout.{m}} (spine : NumericWrittenBody.Spine layout) : Prop :=
  (override.aliases.map Prod.fst).Nodup ∧ ∀ layer ∈ override.aliases,
    ∃ width, visibleBefore spine layer.1 = some width ∧ ∀ binding ∈ layer.2, binding.2 < width

def valid {layout : ProfileCompiler.Layout.{m}} (spine : NumericWrittenBody.Spine layout) : Bool :=
  decide (override.fields.map Prod.fst).Nodup &&
    override.fields.all (fun e => decide (e.1 < spine.slots.size)) &&
    decide (override.aliases.map Prod.fst).Nodup &&
    override.aliases.all (fun e =>
      (visibleBefore spine e.1).any (fun width => e.2.all (fun binding => decide (binding.2 < width))))

theorem valid_iff {layout : ProfileCompiler.Layout.{m}} (spine : NumericWrittenBody.Spine layout) :
    override.valid spine ↔ override.FieldsValid spine ∧ override.AliasesValid spine := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, FieldsValid, AliasesValid]
  constructor
  · rintro ⟨⟨⟨fields, range⟩, names⟩, all⟩
    refine ⟨⟨fields, range⟩, ⟨names, ?_⟩⟩
    intro layer selected
    have check := all layer selected
    cases read : visibleBefore spine layer.1 with
    | none => rw [read] at check; cases check
    | some limit =>
      refine ⟨limit, rfl, ?_⟩
      simpa only [read, Option.any_some, List.all_eq_true, decide_eq_true_eq] using check
  · rintro ⟨⟨fields, range⟩, names, all⟩
    refine ⟨⟨⟨fields, range⟩, names⟩, ?_⟩
    intro layer selected
    obtain ⟨limit, read, fits⟩ := all layer selected
    simpa only [read, Option.any_some, List.all_eq_true, decide_eq_true_eq] using fits

end Override

abbrev Fields (Label Var Token Root : Type m) := List (Nat × FieldText Label Var Token Root)
abbrev Aliases (Var : Type m) := List (Nat × List (Var × Nat))

/-- Expand a sparse set of guard and alias lines along the original
    product spine. Flattened slots are numbered earlier layers first. -/
def expand : ∀ {layout : ProfileCompiler.Layout.{m}}, NumericWrittenBody.Spine layout →
    Fields Label Var Token Root → Aliases Var → DomainText Label Var Token Root layout
  | _, .empty, _, _ => .empty
  | _, .extend earlier positions, fields, aliases =>
    .extend (expand earlier fields aliases) ((lookup (layerCount earlier) aliases).getD [])
      (fun slot => lookup (earlier.slots.size + (positions.number slot).val) fields)

def fieldAt : ∀ {layout : ProfileCompiler.Layout.{m}}, DomainText Label Var Token Root layout →
    layout.Slot → Option (FieldText Label Var Token Root)
  | _, .empty, slot => slot.elim
  | _, .extend earlier _ _, .inl slot => fieldAt earlier slot
  | _, .extend _ _ fields, .inr slot => fields slot

theorem fieldAt_expand {layout : ProfileCompiler.Layout.{m}} (spine : NumericWrittenBody.Spine layout)
    (fields : Fields Label Var Token Root) (aliases : Aliases Var) (slot : layout.Slot) :
    fieldAt (expand spine fields aliases) slot = lookup (spine.slots.number slot).val fields := by
  induction spine with
  | empty => exact slot.elim
  | extend earlier positions ih =>
    rcases slot with slot | slot
    · exact ih slot
    · rfl

theorem written_field_retained {layout : ProfileCompiler.Layout.{m}} (spine : NumericWrittenBody.Spine layout)
    (fields : Fields Label Var Token Root) (aliases : Aliases Var)
    (unique : (fields.map Prod.fst).Nodup) {address field}
    (found : (address, field) ∈ fields) (fits : address < spine.slots.size) :
    fieldAt (expand spine fields aliases) (spine.slots.slot ⟨address, fits⟩) = some field := by
  rw [fieldAt_expand, spine.slots.number_slot]
  exact lookup_of_mem unique found

theorem omitted_field_unguarded {layout : ProfileCompiler.Layout.{m}} (spine : NumericWrittenBody.Spine layout)
    (fields : Fields Label Var Token Root) (aliases : Aliases Var) (slot : layout.Slot)
    (absent : (spine.slots.number slot).val ∉ fields.map Prod.fst) :
    fieldAt (expand spine fields aliases) slot = none :=
  (fieldAt_expand spine fields aliases slot).trans (lookup_none_of_absent absent)

section Whole

variable {count : Nat} [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]
  (header : Header Label Var Token Root count)

private abbrev Row := Nat × Override Label Var Token Root

private def located (declaration : Override Label Var Token Root) : Option (Row (Label := Label) (Var := Var) (Token := Token) (Root := Root)) :=
  (header.lower.table.rawLookup declaration.subject).bind fun operation =>
    if declaration.valid (operationSpine header operation) then
      some ((operationLayout header).number operation |>.val, declaration)
    else none

private theorem located_iff {declaration : Override Label Var Token Root} {row : Row (Label := Label) (Var := Var) (Token := Token) (Root := Root)} :
    located header declaration = some row ↔
      ∃ operation, header.lower.table.rawLookup declaration.subject = some operation ∧
        declaration.FieldsValid (operationSpine header operation) ∧
        declaration.AliasesValid (operationSpine header operation) ∧
        row = ((operationLayout header).number operation |>.val, declaration) := by
  simp only [located, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨operation, head, step⟩
    split at step
    · rename_i certified
      obtain ⟨fields, aliases⟩ := (declaration.valid_iff _).mp certified
      exact ⟨operation, head, fields, aliases, (Option.some.inj step).symm⟩
    · cases step
  · rintro ⟨operation, head, fields, aliases, rfl⟩
    exact ⟨operation, head, ite_eq_left ((declaration.valid_iff _).mpr ⟨fields, aliases⟩)⟩

private def readAll : List (Override Label Var Token Root) → Option (List (Row (Label := Label) (Var := Var) (Token := Token) (Root := Root)))
  | [] => some []
  | declaration :: tail => (located header declaration).bind fun row => (readAll tail).map (row :: ·)

private theorem readAll_retains {declarations : List (Override Label Var Token Root)}
    {rows : List (Row (Label := Label) (Var := Var) (Token := Token) (Root := Root))}
    (prepared : readAll header declarations = some rows)
    {declaration : Override Label Var Token Root} (written : declaration ∈ declarations) :
    ∃ row ∈ rows, located header declaration = some row := by
  induction declarations generalizing rows with
  | nil => cases written
  | cons first rest next =>
    rw [readAll, Option.bind_eq_some_iff] at prepared
    obtain ⟨row, found, prepared⟩ := prepared
    obtain ⟨tail, restRead, rfl⟩ := Option.map_eq_some_iff.mp prepared
    rcases List.mem_cons.mp written with same | later
    · cases same
      exact ⟨row, List.mem_cons_self, found⟩
    · obtain ⟨place, member, selected⟩ := next restRead later
      exact ⟨place, List.mem_cons_of_mem _ member, selected⟩

private theorem readAll_reflects {declarations : List (Override Label Var Token Root)}
    {rows : List (Row (Label := Label) (Var := Var) (Token := Token) (Root := Root))}
    (prepared : readAll header declarations = some rows) {row}
    (present : row ∈ rows) :
    ∃ declaration ∈ declarations, located header declaration = some row := by
  induction declarations generalizing rows with
  | nil =>
    have empty := Option.some.inj prepared
    rw [← empty] at present
    cases present
  | cons first rest next =>
    rw [readAll, Option.bind_eq_some_iff] at prepared
    obtain ⟨head, found, prepared⟩ := prepared
    obtain ⟨tail, restRead, rfl⟩ := Option.map_eq_some_iff.mp prepared
    rcases List.mem_cons.mp present with same | later
    · cases same
      exact ⟨first, List.mem_cons_self, found⟩
    · obtain ⟨declaration, member, selected⟩ := next restRead later
      exact ⟨declaration, List.mem_cons_of_mem _ member, selected⟩

/-- Independent law occurrences and a sparse domain section. An
    ordinary domain callback is constructed from these written lines. -/
structure TextModule where
  overrides : List (Override Label Var Token Root)
  indexCount : Nat
  indexed : Position.{m} indexCount → IndexText Label Var Token Root
  cellCount : Nat
  cells : Position.{m} cellCount → CellText Label Var Token Root

namespace TextModule

variable (written : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Root))

private abbrev Rows := {rows : List (Row (Label := Label) (Var := Var) (Token := Token) (Root := Root)) //
  (rows.map Prod.fst).Nodup}

private def prepare : Option (Rows (Label := Label) (Var := Var) (Token := Token) (Root := Root)) :=
  (readAll header written.overrides).bind fun rows =>
    if valid : (rows.map Prod.fst).Nodup then some ⟨rows, valid⟩ else none

private theorem prepare_exact {rows : Rows (Label := Label) (Var := Var) (Token := Token) (Root := Root)}
    (found : written.prepare header = some rows) : readAll header written.overrides = some rows.val := by
  obtain ⟨built, located, produced⟩ := Option.bind_eq_some_iff.mp found
  split at produced
  · exact located.trans (congrArg (fun data : Rows (Label := Label) (Var := Var) (Token := Token) (Root := Root) =>
      some data.val) (Option.some.inj produced))
  · cases produced

private def build (rows : List (Row (Label := Label) (Var := Var) (Token := Token) (Root := Root))) : ModuleText header where
  arguments operation :=
    let available := lookup ((operationLayout header).number operation).val rows
    expand (operationSpine header operation) (available.map Override.fields |>.getD [])
      (available.map Override.aliases |>.getD [])
  indexCount := written.indexCount
  indexed := written.indexed
  cellCount := written.cellCount
  cells := written.cells

def elaborate : Option (ModuleText header) :=
  (written.prepare header).map fun rows => written.build header rows.val

/-- Every supplied guard is retained at exactly its original flattened
    slot; uniqueness is checked on the resolved operation addresses. -/
theorem written_guard_retained {expanded : ModuleText header}
    (found : written.elaborate header = some expanded) {line : Override Label Var Token Root}
    (member : line ∈ written.overrides) {address guard} (listed : (address, guard) ∈ line.fields) :
    ∃ (operation : header.lower.table.RawOperation) (fits : address < (operationSpine header operation).slots.size),
      header.lower.table.rawLookup line.subject = some operation ∧
        fieldAt (expanded.arguments operation) ((operationSpine header operation).slots.slot ⟨address, fits⟩) = some guard := by
  obtain ⟨rows, checked, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨row, occurs, selected⟩ := readAll_retains header (written.prepare_exact header checked) member
  obtain ⟨operation, head, validFields, _, rfl⟩ := (located_iff header).mp selected
  have picked := lookup_of_mem rows.property occurs
  have fits := validFields.2 ⟨address, guard⟩ listed
  refine ⟨operation, fits, head, ?_⟩
  change fieldAt (expand (operationSpine header operation)
      ((lookup ((operationLayout header).number operation).val rows.val).map Override.fields |>.getD [])
      ((lookup ((operationLayout header).number operation).val rows.val).map Override.aliases |>.getD []))
    ((operationSpine header operation).slots.slot ⟨address, fits⟩) = some guard
  rw [picked]
  exact written_field_retained (operationSpine header operation) line.fields line.aliases validFields.1 listed fits

/-- An operation with no explicit override has an unguarded expansion
    at every slot, including an operation with a nonempty product spine. -/
theorem omitted_operation_unguarded {expanded : ModuleText header}
    (found : written.elaborate header = some expanded) (operation : header.lower.table.RawOperation)
    (absent : ∀ line ∈ written.overrides, header.lower.table.rawLookup line.subject ≠ some operation)
    (slot : (header.lower.table.rawLayout operation).Slot) :
    fieldAt (expanded.arguments operation) slot = none := by
  obtain ⟨rows, checked, rfl⟩ := Option.map_eq_some_iff.mp found
  let numbering := operationLayout header
  have missing : (numbering.number operation).val ∉ rows.val.map Prod.fst := by
    intro found
    obtain ⟨row, occurs, key⟩ := List.mem_map.mp found
    obtain ⟨line, member, chosen⟩ := readAll_reflects header (written.prepare_exact header checked) occurs
    obtain ⟨selected, exactName, _, _, rfl⟩ := (located_iff header).mp chosen
    have same := Fin.ext (n := numbering.size) key
    have operators : selected = operation :=
      (numbering.slot_number selected).symm.trans
        ((congrArg numbering.slot same).trans (numbering.slot_number operation))
    exact absent line member (operators ▸ exactName)
  have noOverride := lookup_none_of_absent missing
  change fieldAt (expand (operationSpine header operation)
      ((lookup (numbering.number operation).val rows.val).map Override.fields |>.getD [])
      ((lookup (numbering.number operation).val rows.val).map Override.aliases |>.getD [])) slot = none
  rw [noOverride]
  exact omitted_field_unguarded (operationSpine header operation) [] [] slot (by simp)

theorem index_count_preserved {expanded : ModuleText header} (found : written.elaborate header = some expanded) :
    expanded.indexCount = written.indexCount := by
  obtain ⟨rows, _, rfl⟩ := Option.map_eq_some_iff.mp found
  rfl

theorem cell_count_preserved {expanded : ModuleText header} (found : written.elaborate header = some expanded) :
    expanded.cellCount = written.cellCount := by
  obtain ⟨rows, _, rfl⟩ := Option.map_eq_some_iff.mp found
  rfl

theorem index_preserved {expanded : ModuleText header} (found : written.elaborate header = some expanded)
    (index : Position.{m} written.indexCount) :
    expanded.indexed (cast (congrArg Position (written.index_count_preserved header found).symm) index) =
      written.indexed index := by
  obtain ⟨rows, _, rfl⟩ := Option.map_eq_some_iff.mp found
  rfl

theorem cell_preserved {expanded : ModuleText header} (found : written.elaborate header = some expanded)
    (index : Position.{m} written.cellCount) :
    expanded.cells (cast (congrArg Position (written.cell_count_preserved header found).symm) index) =
      written.cells index := by
  obtain ⟨rows, _, rfl⟩ := Option.map_eq_some_iff.mp found
  rfl

section Compile

variable [DecidableEq Label] (raw : NumericSortCompiler.Table Label) {S : DirectedStages.{m}}
  (chain : ∀ bounded laws, DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))

def resolve (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws) :
    Option (Source (J := (raw.restore bounded).category laws) header) :=
  (written.elaborate header).bind fun expanded => expanded.resolve raw bounded laws

def compile : Option (raw.Resolved (written.resolve header raw) chain) :=
  raw.compileResolved (header := header) (written.resolve header raw) chain

theorem compile_exact (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)
    {expanded : ModuleText header} (sparse : written.elaborate header = some expanded)
    {source : Source (J := (raw.restore bounded).category laws) header}
    (resolved : expanded.resolve raw bounded laws = some source) :
    let table := raw.restore bounded
    let parsed : written.resolve header raw bounded laws = some source := by
      unfold resolve
      rw [sparse, Option.bind_some]
      exact resolved
    written.compile header raw chain =
      (AppendConstruction.AdaptiveSequential.check source.lower.body (chain bounded laws)
        table.sortReader table.sortEquality).map (fun checked => ⟨bounded, laws, source, parsed, checked⟩) := by
  dsimp only
  apply raw.compileResolved_exact (header := header)

end Compile
end TextModule
end Whole

namespace Example

open ConstructorCharts

private def sorting : NumericSortCompiler.Table String where
  count := 1
  labels _ := "one"
  homCount _ _ := 1
  identity _ := 0
  compose _ _ _ _ _ := 0

private def pointDiagram (J : SortCategory.{0,0}) : Diagram.{0,0,0} J where
  carrier _ := {
    At _ := Unit
    restrict value _ := value
    identity _ := rfl
    compose _ _ _ := rfl
    congruent := by intros; rfl }
  arrow _ := ⟨fun value => value, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def chain (bounded : sorting.InBounds) (laws : (sorting.restore bounded).Laws) :
    DiagramChain DirectedStages.natural ((sorting.restore bounded).category laws) where
  stage _ := pointDiagram _
  advance _ := ⟨fun _ => ⟨fun value => value, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def header : Header String String String String 1 where
  labels _ := "tag"
  declarations _ :=
    .product 1 (fun _ => "x") (fun _ => .literal "one" 0) <|
    .product 1 (fun _ => "y") (fun _ => .literal "one" 0) <|
    .result (.literal "one" 0)

private def guard : FieldText String String String String where
  observe := ⟨⟨"one", "one", 0⟩, 0, 0, Fin.elim0⟩
  expected := .var "earlier"

private def domain (aliasAddress : Nat) : Override String String String String where
  subject := ("tag", [])
  fields := [(1, guard)]
  aliases := [(1, [("earlier", aliasAddress)])]

private def source (keys : List Nat) : TextModule (Label := String) (Var := String) (Token := String) (Root := String) where
  overrides := keys.map domain
  indexCount := 0
  indexed address := address.down.elim0
  cellCount := 0
  cells address := address.down.elim0

set_option maxRecDepth 4096 in
/-- The same-layer slot is outside the earlier scope. -/
theorem rejects_self_alias :
    (source [1]).compile header sorting chain = none := by rfl

set_option maxRecDepth 4096 in
/-- The duplicate is checked at the resolved operation address. -/
theorem rejects_duplicate_override :
    (source [0, 0]).compile header sorting chain = none := by rfl

end Example

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.NumericWrittenBody.SparseWrittenDomains
