import CubicalSignatureProfileSource

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler

open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root RootLabel Scope : Type m}

/-- The binder layout before any sort or cube profile has been read. -/
inductive Layout : Type (m+1) where
  | empty
  | extend (earlier : Layout) (I : Type m)

namespace Layout

def Slot : Layout.{m} → Type m
  | .empty => PEmpty
  | .extend earlier I => earlier.Slot ⊕ I

/-- Only the binder spine is compared; computed sorts and cube degrees
    remain in the typed arity. -/
inductive Fits (J : SortCategory.{m,m}) : Layout.{m} → Arity J → Type (m+1) where
  | empty : Fits J .empty .empty
  | extend {layout : Layout.{m}} {arity : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat} :
      Fits J layout arity → Fits J (.extend layout I) (.extend arity I sort cube)

namespace Fits

def encode : ∀ {layout : Layout.{m}} {arity : Arity J}, Fits J layout arity → layout.Slot → arity.scope.Variable
  | _, _, .empty, slot => slot.elim
  | _, _, .extend earlier, .inl slot => .inl (encode earlier slot)
  | _, _, .extend _, .inr slot => .inr slot

def decode : ∀ {layout : Layout.{m}} {arity : Arity J}, Fits J layout arity → arity.scope.Variable → layout.Slot
  | _, _, .empty, slot => slot.elim
  | _, _, .extend earlier, .inl slot => .inl (decode earlier slot)
  | _, _, .extend _, .inr slot => .inr slot

theorem decode_encode {layout : Layout.{m}} {arity : Arity J} (fits : Fits J layout arity) :
    ∀ slot, fits.decode (fits.encode slot) = slot := by
  induction fits with
  | empty => intro slot; exact slot.elim
  | extend earlier ih =>
    rintro (slot | slot)
    · exact congrArg Sum.inl (ih slot)
    · rfl

theorem encode_decode {layout : Layout.{m}} {arity : Arity J} (fits : Fits J layout arity) :
    ∀ slot, fits.encode (fits.decode slot) = slot := by
  induction fits with
  | empty => intro slot; exact slot.elim
  | extend earlier ih =>
    rintro (slot | slot)
    · exact congrArg Sum.inl (ih slot)
    · rfl

instance {layout : Layout.{m}} {arity : Arity J} : Subsingleton (Fits J layout arity) where
  allEq first next := by
    induction first with
    | empty => cases next; rfl
    | extend earlier ih =>
      cases next with
      | extend other => exact congrArg Fits.extend (ih other)

/-- Each raw lexical binding selects exactly its corresponding typed
    slot. The binding spelling and lookup relation stay in the source. -/
def bindings {layout : Layout.{m}} {arity : Arity J} (fits : Fits J layout arity)
    (names : Names VarLabel layout.Slot) : Names VarLabel arity.scope.Variable where
  lookup token := (names.lookup token).map fits.encode
  denotes token slot := names.denotes token (fits.decode slot)
  exact token slot := by
    change (names.lookup token).map fits.encode = some slot ↔ names.denotes token (fits.decode slot)
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨ref, found, rfl⟩
      rw [fits.decode_encode]
      exact (names.exact _ _).mp found
    · intro named
      exact ⟨fits.decode slot, (names.exact _ _).mpr named, fits.encode_decode slot⟩

end Fits
end Layout

namespace Written

/-- The choices made by the external arguments of an actual raw
    constructor declaration. Retained products add no external choice. -/
def Choice : ∀ {Scope : Type m}, Written SortLabel VarLabel Token Scope → Type m
  | _, .result _ _ => PUnit
  | _, .product _ _ _ body => Choice body
  | _, .external I _ branches => (tag : I) × Choice (branches tag)

def readChoice : ∀ {Scope : Type m} (raw : Written SortLabel VarLabel Token Scope), List Token → Option raw.Choice
  | _, .result _ _, [] => some PUnit.unit
  | _, .result _ _, _ :: _ => none
  | scope, .product I _ _ body, tape => @readChoice (scope ⊕ I) body tape
  | _, .external _ _ _, [] => none
  | scope, .external _ names branches, token :: tape =>
    (names.lookup token).bind fun value => (@readChoice scope (branches value) tape).map (Sigma.mk value)

def layout : ∀ {Scope : Type m} (raw : Written SortLabel VarLabel Token Scope), Layout.{m} → raw.Choice → Layout.{m}
  | _, .result _ _, earlier, _ => earlier
  | _, .product I _ _ body, earlier, choice => layout body (.extend earlier I) choice
  | _, .external _ _ branches, earlier, choice => layout (branches choice.1) earlier choice.2

end Written

/-- Erasing profiles leaves a structural correspondence between a raw
    declaration and the typed telescope with its external reader. -/
inductive Alignment :
    ∀ {Scope : Type m} (_raw : Written SortLabel VarLabel Token Scope) {prior : Arity J}
      (decl : Telescope J prior), ExternalReader Token decl → Type (m+1) where
  | result {Scope : Type m} {names : Names VarLabel Scope} {shape : Shape SortLabel VarLabel}
      {prior : Arity J} {sort cube} :
      Alignment (.result names shape) (.result (prior := prior) sort cube) .result
  | product {Scope : Type m} {I : Type m} {names : Names VarLabel Scope} {fields : I → Shape SortLabel VarLabel}
      {body : Written SortLabel VarLabel Token (Scope ⊕ I)} {prior : Arity J}
      {sort : I → J.Obj} {cube : I → Nat} {next : Telescope J (.extend prior I sort cube)}
      {reader : ExternalReader Token next} :
      Alignment body next reader →
      Alignment (.product I names fields body) (.smallProduct I sort cube next) (.product reader)
  | external {Scope : Type m} {I : Type m} {names : Names Token I} {raw : I → Written SortLabel VarLabel Token Scope}
      {prior : Arity J} {typed : I → Telescope J prior} {readers : ∀ i, ExternalReader Token (typed i)} :
      (∀ i, Alignment (raw i) (typed i) (readers i)) →
      Alignment (.external I names raw) (.external I typed) (.external names readers)

namespace Alignment

theorem of_reads (sorts : Names SortLabel J.Obj) {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope}
    {prior : Prefix J Scope} {decl} {reader}
    (reads : Written.Reads sorts raw prior decl reader) : Nonempty (Alignment raw decl reader) := by
  induction reads with
  | result _ => exact ⟨.result⟩
  | product _ _ ih => exact ⟨.product (Classical.choice ih)⟩
  | external _ ih => exact ⟨.external fun i => Classical.choice (ih i)⟩

instance {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope}
    {prior : Arity J} {decl : Telescope J prior} {reader : ExternalReader Token decl} :
    Subsingleton (Alignment raw decl reader) where
  allEq first next := by
    induction first with
    | result => cases next; rfl
    | product previous ih =>
      cases next with
      | product second => exact congrArg Alignment.product (ih second)
    | external previous ih =>
      cases next with
      | external second => exact congrArg Alignment.external (funext fun i => ih i (second i))


variable {raw : Written SortLabel VarLabel Token Scope} {prior : Arity J}
  {decl : Telescope J prior} {reader : ExternalReader Token decl}
  (alignment : Alignment raw decl reader)

def encode : ∀ {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope} {prior : Arity J}
    {decl : Telescope J prior} {reader : ExternalReader Token decl},
    Alignment raw decl reader → raw.Choice → decl.Instance
  | _, _, _, _, _, .result, choice => choice
  | scope, .product I _ _ body, prior, .smallProduct _ sort cube typed, _, .product next, choice =>
    @encode (scope ⊕ I) body (.extend prior I sort cube) typed _ next choice
  | scope, .external _ _ raw, prior, .external _ typed, _, .external next, choice =>
    ⟨choice.1, @encode scope (raw choice.1) prior (typed choice.1) _ (next choice.1) choice.2⟩

def decode : ∀ {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope} {prior : Arity J}
    {decl : Telescope J prior} {reader : ExternalReader Token decl},
    Alignment raw decl reader → decl.Instance → raw.Choice
  | _, _, _, _, _, .result, choice => choice
  | scope, .product I _ _ body, prior, .smallProduct _ sort cube typed, _, .product next, choice =>
    @decode (scope ⊕ I) body (.extend prior I sort cube) typed _ next choice
  | scope, .external _ _ raw, prior, .external _ typed, _, .external next, choice =>
    ⟨choice.1, @decode scope (raw choice.1) prior (typed choice.1) _ (next choice.1) choice.2⟩

theorem decode_encode : ∀ choice, alignment.decode (alignment.encode choice) = choice := by
  induction alignment with
  | result => intro; rfl
  | product _ ih => exact ih
  | external _ ih =>
    rintro ⟨index, tail⟩
    exact congrArg (Sigma.mk index) (ih index tail)

theorem encode_decode : ∀ choice, alignment.encode (alignment.decode choice) = choice := by
  induction alignment with
  | result => intro; rfl
  | product _ ih => exact ih
  | external _ ih =>
    rintro ⟨index, tail⟩
    exact congrArg (Sigma.mk index) (ih index tail)

/-- Branch names have exactly the same reading before and after the
    header's sort and dimension expressions are resolved. -/
theorem read_choice : ∀ tape, (reader.read tape).map alignment.decode = raw.readChoice tape := by
  induction alignment with
  | result =>
    intro tape
    cases tape <;> rfl
  | product _ ih => exact ih
  | @external Scope I names raw prior typed readers next ih =>
    intro tape
    cases tape with
    | nil => rfl
    | cons token tail =>
      change ((names.lookup token).bind fun value => ((readers value).read tail).map (Sigma.mk value)).map
        (Alignment.external (names := names) next).decode =
        (names.lookup token).bind fun value => ((raw value).readChoice tail).map (Sigma.mk value)
      cases names.lookup token with
      | none => rfl
      | some value =>
        change (((readers value).read tail).map (Sigma.mk value)).map (Alignment.external (names := names) next).decode =
          ((raw value).readChoice tail).map (Sigma.mk value)
        rw [← ih value tail]
        cases (readers value).read tail <;> rfl

def fit : ∀ {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope} {prior : Arity J}
    {decl : Telescope J prior} {reader : ExternalReader Token decl}
    (alignment : Alignment raw decl reader) (earlier : Layout.{m}) (_known : Layout.Fits J earlier prior)
    (choice : decl.Instance), Layout.Fits J (raw.layout earlier (alignment.decode choice)) (decl.head choice).inputs
  | _, _, _, _, _, .result, _, known, _ => known
  | scope, .product I _ _ body, prior, .smallProduct _ sort cube typed, _, .product next, earlier, known, choice =>
    @fit (scope ⊕ I) body (.extend prior I sort cube) typed _ next (.extend earlier I) (.extend known) choice
  | scope, .external _ _ raw, prior, .external _ typed, _, .external next, earlier, known, choice =>
    @fit scope (raw choice.1) prior (typed choice.1) _ (next choice.1) earlier known choice.2

end Alignment

namespace Table

variable (table : Table SortLabel VarLabel Token Root RootLabel)

abbrev RawOperation := (root : Root) × (table.declare root).Choice
abbrev HeadName := RootLabel × List Token

def rawLayout (op : table.RawOperation) : Layout.{m} :=
  (table.declare op.1).layout .empty op.2

def rawLookup (name : HeadName (Token := Token) (RootLabel := RootLabel)) : Option table.RawOperation :=
  (table.names.lookup name.1).bind fun root => ((table.declare root).readChoice name.2).map (Sigma.mk root)

abbrev RawReference (name : HeadName (Token := Token) (RootLabel := RootLabel)) :=
  { op : table.RawOperation // table.rawLookup name = some op }

namespace Checked

variable {table} {sorts : Names SortLabel J.Obj} (header : Table.Checked sorts table)

noncomputable def alignment (root : Root) :
    Alignment (table.declare root) (header.declarations root).telescope (header.declarations root).reader :=
  Classical.choice (Alignment.of_reads sorts (header.declarations root).reads)

private noncomputable def decodeDirect (op : header.interleaved.Operation) : table.RawOperation :=
  ⟨op.1, (header.alignment op.1).decode op.2⟩

noncomputable def rawOperation (op : header.signature.Operation) : table.RawOperation :=
  header.decodeDirect (header.interleaved.decode op)

noncomputable def typedOperation (op : table.RawOperation) : header.signature.Operation :=
  header.interleaved.encode ⟨op.1, (header.alignment op.1).encode op.2⟩

theorem raw_typed_inverse (op : table.RawOperation) : header.rawOperation (header.typedOperation op) = op := by
  unfold rawOperation typedOperation
  rw [header.interleaved.decode_encode]
  exact congrArg (Sigma.mk op.1) ((header.alignment op.1).decode_encode op.2)

theorem typed_raw_inverse (op : header.signature.Operation) : header.typedOperation (header.rawOperation op) = op := by
  unfold rawOperation typedOperation
  have equal : (⟨(header.interleaved.decode op).1,
    (header.alignment (header.interleaved.decode op).1).encode
      (header.decodeDirect (header.interleaved.decode op)).2⟩ : header.interleaved.Operation) =
      header.interleaved.decode op :=
    congrArg (Sigma.mk (header.interleaved.decode op).1)
      ((header.alignment (header.interleaved.decode op).1).encode_decode (header.interleaved.decode op).2)
  exact (congrArg header.interleaved.encode equal).trans (header.interleaved.encode_decode op)

/-- Reading a source head and then forgetting its profiles is exactly
    the lookup in the independently written declaration table. -/
theorem raw_lookup_iff (name : HeadName (Token := Token) (RootLabel := RootLabel)) :
    (header.names.lookup name).map header.rawOperation = table.rawLookup name := by
  change ((header.directLookup name).map header.interleaved.encode).map header.rawOperation = _
  rw [Option.map_map]
  have composed : (header.rawOperation ∘ header.interleaved.encode) = header.decodeDirect := by
    funext op
    unfold Function.comp rawOperation
    rw [header.interleaved.decode_encode]
  rw [composed]
  unfold directLookup rawLookup
  cases table.names.lookup name.1 with
  | none => rfl
  | some root =>
    change (((header.declarations root).reader.read name.2).map (Sigma.mk root)).map header.decodeDirect =
      ((table.declare root).readChoice name.2).map (Sigma.mk root)
    rw [← (header.alignment root).read_choice name.2]
    cases (header.declarations root).reader.read name.2 <;> rfl

noncomputable def rawReference {name : HeadName (Token := Token) (RootLabel := RootLabel)}
    (selected : header.names.Reference name) : table.RawReference name :=
  ⟨header.rawOperation selected.val, by
    rw [← header.raw_lookup_iff name, (header.names.exact _ _).mpr selected.property]
    rfl⟩

/-- All actual lexical slots are preserved between the independently
    written shape and the typed head of the resolved operation. -/
noncomputable def inputFit (op : header.signature.Operation) :
    Layout.Fits J (table.rawLayout (header.rawOperation op)) (header.signature.head op).inputs :=
  let picked := header.interleaved.decode op
  let proofHead : header.signature.head op = header.interleaved.head picked :=
    (congrArg header.signature.head (header.interleaved.encode_decode op)).symm.trans
      (header.interleaved.head_lower picked)
  (congrArg Head.inputs proofHead).symm ▸
    (header.alignment picked.1).fit .empty .empty picked.2

end Checked

end Table

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler
