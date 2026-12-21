import CubicalSignatureNativeBoundaryApplications
import CubicalSignatureGeneratedEndpointLocals
import CubicalSignatureKaposiKovacsTerminalHistory

namespace NatCubical.Glue.Sections.SignatureGeneratedHistoryBindings

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Binder Context)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsComputedAtlas (Atlas)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsScopedConstructorNames (checked_native_slot lexicalSlot lexical_slot_index)
open SignatureCompleteSignature (Locals TypeHost)
open SignatureDeclarationTelescope (Telescope)
open SignatureLexicalGuardCertification (Declaration Trace)
open SignatureIntrinsicBoundaries (BinderSource lowerer)
open SignatureCheckedConstructorSources (Builder generatedBinder selectedRoot)
open SignatureNativeBoundaryApplications (Binding Unary)
open SignatureGeneratedEndpointLocals (Origins origins)
open SignatureKaposiKovacsExternalAtlas (Branch Choices branchChart terminalAt)
open SignatureComputedBranchAddresses (Address)
open SignatureCheckedConstructorSources (singletonTable)
open SignatureLexicalTypeClosure (TypeAt)
open SignatureSequentialMethodAlignment (widenLabel)

universe m u v

noncomputable section

abbrev Token := ULift.{m,0} Nat

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

def widenRoot : ∀ {before after : Stage}, AdaptiveSequential.Chain before after → before.Root → after.Root
  | _, _, .nil, root => root
  | _, _, .snoc prior _, root => Sum.inl (widenRoot prior root)

theorem widen_declaration {before after : Stage} (chain : AdaptiveSequential.Chain before after)
    (root : before.Root) : after.table.declare (widenRoot chain root) = before.table.declare root := by
  induction chain with
  | nil => rw [widenRoot]
  | snoc prior _ ih =>
    rw [widenRoot]
    exact ih

theorem widen_registered {before after : Stage} (chain : AdaptiveSequential.Chain before after)
    {label : before.Label} {root : before.Root} (registered : before.table.names.lookup label = some root) :
    after.table.names.lookup (widenLabel chain label) = some (widenRoot chain root) := by
  induction chain with
  | nil =>
    rw [widenLabel, widenRoot]
    exact registered
  | snoc prior _ ih =>
    rw [widenLabel, widenRoot]
    change (_ : Option _).map Sum.inl = _
    exact congrArg (Option.map Sum.inl) ih

variable {Root RootLabel : Type m}

structure Registration (table : Table SortLabel VarLabel Token Root RootLabel) where
  label : RootLabel
  root : Root
  lookup : table.names.lookup label = some root
  source : Written SortLabel VarLabel Token PEmpty
  declaration : table.declare root = source
  unary : Unary source

section Trace

set_option hygiene false in
local notation "SourceBinder" =>
  BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token)

variable {TermSyntax : Type v} {lexical : TypeHost.{u,v} TermSyntax}
  {Γ : Context.{u}} {locals : Locals Γ} {seed terminal : Stage}
  {written : List (Declaration TermSyntax SourceBinder)} {telescope : Telescope Locals Γ}
  (trace : Trace lexical lowerer Γ locals seed written telescope terminal)

/-- The generated origin identifies the written binder, not a terminal
head supplied by hand. Its own admission fixes the registered root. -/
structure GeneratedAt (position : Fin written.length) where
  source : Written SortLabel VarLabel Token PEmpty
  unary : Unary source
  build : Builder.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq) source
  original : written[position].binder = generatedBinder source build

def GeneratedAt.ofAtlas {position : Fin written.length}
    {host : Host.{u}} {B : Context.{u}} {scope : Scope.{u}} {source : RawType}
    {formed : TypeForm scope.total} {recipe : Recipe host scope source formed} {chart : Map B scope.base}
    (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart PEmpty)
    (build : Builder.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq) atlas.constructorType.generate)
    (original : written[position].binder = generatedBinder atlas.constructorType.generate build) :
    GeneratedAt (written := written) position :=
  ⟨atlas.constructorType.generate, Unary.ofAtlas atlas, build, original⟩

/-- Follow the new root at its own admission and all subsequent
append tags. The original external declaration remains unchanged. -/
def recover (position : Fin written.length) (generated : GeneratedAt (written := written) position) :
    Registration terminal.table := by
  let entry := trace.entry position
  let localRoot := selectedRoot generated.source trace position generated.build generated.original
  have named : entry.admitted.table.names.lookup (Sum.inr localRoot.label) = some (Sum.inr localRoot.root) :=
    congrArg (Option.map Sum.inr) localRoot.registered
  exact {
    label := widenLabel entry.suffix (Sum.inr localRoot.label)
    root := widenRoot entry.suffix (Sum.inr localRoot.root)
    lookup := widen_registered entry.suffix named
    source := generated.source
    declaration := (widen_declaration entry.suffix (Sum.inr localRoot.root)).trans localRoot.declaration
    unary := generated.unary
  }

def recoverAll (generated : ∀ position, Option (GeneratedAt (written := written) position))
    (position : Fin written.length) : Option (Registration terminal.table) :=
  (generated position).map (recover trace position)

end Trace

section Lookup

variable {n : Nat}

/-- Strip the opened locals, then read an original declaration
ordinal in reverse lexical order. Inherited ambient entries are out of range. -/
def ordinal (n offset index : Nat) : Option (Fin n) :=
  if present : offset ≤ index ∧ index < offset + n then
    some ⟨n - (index - offset + 1), by omega⟩
  else none

theorem ordinal_iff (offset index : Nat) (position : Fin n) :
    ordinal n offset index = some position ↔ index = offset + lexicalSlot position := by
  have range := position.isLt
  rw [lexical_slot_index]
  unfold ordinal
  split
  · rename_i inside
    constructor
    · intro found
      have shown := congrArg Fin.val (Option.some.inj found)
      dsimp only at shown
      omega
    · intro origin
      apply congrArg some
      apply Fin.ext
      dsimp only
      omega
  · rename_i outside
    constructor
    · intro refused
      cases refused
    · intro found
      exact (outside (by omega)).elim

variable {table : Table SortLabel VarLabel Token Root RootLabel}
  (roots : Fin n → Option (Registration table))
  {New NewLabel : Type m} (fresh : Table SortLabel VarLabel Token New NewLabel)
  (fallback : NewLabel)

/-- Use the original ordinal as the stable numeric head. The fallback
is the fresh namespace, never an alias of an inherited constructor. -/
def printRoot (roots : Fin n → Option (Registration table)) (fallback : NewLabel)
    (head : Nat) : RootLabel ⊕ NewLabel :=
  if valid : head < n then ((roots ⟨head, valid⟩).map (fun entry => Sum.inl entry.label)).getD (.inr fallback)
  else .inr fallback

theorem printRoot_at (position : Fin n) {entry : Registration table}
    (registered : roots position = some entry) : printRoot roots fallback position.val = Sum.inl entry.label := by
  unfold printRoot
  rw [dite_eq_left position.isLt]
  exact congrArg (fun read : Option (Registration table) =>
    (read.map (fun actual => Sum.inl actual.label)).getD (.inr fallback)) registered

def bindingAt (position : Fin n) (entry : Registration table) (registered : roots position = some entry) :
    Binding (table := Table.append table fresh) (printRoot roots fallback) where
  head := position.val
  root := Sum.inl entry.root
  registered := by
    rw [printRoot_at roots fallback position registered]
    exact congrArg (Option.map Sum.inl) entry.lookup
  unary := entry.declaration.symm ▸ entry.unary

/-- Read the constructor binding at the actual index after an atlas
branch and any nested motive. The result keeps the inherited root tag. -/
def bindings (ambient depth index : Nat) : Option (Binding (table := Table.append table fresh) (printRoot roots fallback)) :=
  (ordinal n (ambient + depth) index).bind fun position =>
    (roots position).attach.map fun found => bindingAt roots fresh fallback position found.val found.property

theorem bindings_at (ambient depth : Nat) (position : Fin n) {entry : Registration table}
    (registered : roots position = some entry) :
    bindings roots fresh fallback ambient depth (ambient + depth + lexicalSlot position) =
      some (bindingAt roots fresh fallback position entry registered) := by
  unfold bindings
  rw [(ordinal_iff _ _ position).mpr rfl, Option.bind_some, Option.attach_eq_some _ ⟨entry, registered⟩, Option.map_some]

theorem bindings_exact {ambient depth index : Nat} {binding : Binding (table := Table.append table fresh) (printRoot roots fallback)}
    (found : bindings roots fresh fallback ambient depth index = some binding) :
    ∃ (position : Fin n) (entry : Registration table) (registered : roots position = some entry),
      index = ambient + depth + lexicalSlot position ∧ binding = bindingAt roots fresh fallback position entry registered := by
  obtain ⟨position, indexRead, selected⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry, _, same⟩ := Option.map_eq_some_iff.mp selected
  exact ⟨position, entry.val, entry.property, (ordinal_iff _ _ position).mp indexRead, same.symm⟩

theorem bindings_before {ambient depth index : Nat} (earlier : index < ambient + depth) :
    bindings roots fresh fallback ambient depth index = none := by
  unfold bindings ordinal
  rw [dite_eq_right (by omega)]
  rfl

end Lookup

section Openings

/-- Openings record the true number of added lexical entries. External
parameters change the context while keeping the index; motives add
their endpoint and proof entries. -/
inductive Opening (initial : Scope.{u}) : Nat → Scope.{u} → Type (u+2) where
  | here : Opening initial 0 initial
  | declaration {prior : Scope.{u}} {offset : Nat} (opened : Opening initial offset prior)
      (type : TypeForm prior.total) : Opening initial (offset + 1) (prior.bind type)
  | positive {prior : Scope.{u}} {offset : Nat} (opened : Opening initial offset prior)
      (code : Term prior.total russellUniverse.{u}) : Opening initial (offset + 1) (prior.decoded code)
  | motive {prior : Scope.{u}} {offset : Nat} (opened : Opening initial offset prior)
      (binder : Binder prior.total) : Opening initial (offset + 2) (prior.underMotive binder)
  | external {prior : Scope.{u}} {offset : Nat} (opened : Opening initial offset prior)
      (domain : Fibrant.{u+1,u} prior.base) : Opening initial offset (prior.underExternal domain)

namespace Opening

variable {initial : Scope.{u}}

def carry (value : Value initial.total) : ∀ {offset : Nat} {next : Scope.{u}}, Opening initial offset next → Value next.total
  | _, _, .here => value
  | _, _, .declaration opened type => (carry value opened).weaken (TypeAt.here type).atCurrent.projection
  | _, _, .positive opened code => (carry value opened).weaken (Russell.decodeFibrant code.name).family.projection
  | _, _, .motive opened binder => (carry value opened).weaken binder.forget
  | _, _, .external (prior := prior) opened domain =>
    (carry value opened).weaken (domain.reindex prior.parameters).family.projection

theorem lookup {offset : Nat} {next : Scope.{u}} (opened : Opening initial offset next)
    {index : Nat} {value : Value initial.total} (known : initial.locals[index]? = some value) :
    next.locals[offset + index]? = some (opened.carry value) := by
  induction opened with
  | here => simpa only [Nat.zero_add, carry] using known
  | @declaration prior offset opened type ih =>
    have source : (prior.bind type).locals[(offset + index) + 1]? = some ((opened.carry value).weaken
        (TypeAt.here type).atCurrent.projection) := by
      change (Value.boundVariable (TypeAt.here type) :: prior.locals.map
        (Value.weaken (TypeAt.here type).atCurrent.projection))[(offset + index) + 1]? = _
      rw [List.getElem?_cons_succ, List.getElem?_map, ih]
      rfl
    rw [carry, Nat.add_right_comm offset 1 index]
    exact source
  | @positive prior offset opened code ih =>
    have source : (prior.decoded code).locals[(offset + index) + 1]? = some ((opened.carry value).weaken
        (Russell.decodeFibrant code.name).family.projection) := by
      change (.core (SignatureLargeFormations.genericArgument code) :: prior.locals.map
        (Value.weaken (Russell.decodeFibrant code.name).family.projection))[(offset + index) + 1]? = _
      rw [List.getElem?_cons_succ, List.getElem?_map, ih]
      rfl
    rw [carry, Nat.add_right_comm offset 1 index]
    exact source
  | @motive prior offset opened binder ih =>
    have source := (Scope.underMotive_local prior binder (offset + index)).trans
      (congrArg (Option.map (Value.weaken binder.forget)) ih)
    rw [carry, Nat.add_right_comm offset 2 index]
    exact source
  | @external prior offset opened domain ih =>
    have source := (Scope.underExternal_local prior domain (offset + index)).trans
      (congrArg (Option.map (Value.weaken (domain.reindex prior.parameters).family.projection)) ih)
    rw [carry]
    exact source

def append {middle endScope : Scope.{u}} {first second : Nat} (before : Opening initial first middle)
    (rest : Opening middle second endScope) : Opening initial (first + second) endScope := by
  induction rest with
  | here => exact before
  | declaration _ type ih => simpa only [Nat.add_assoc] using Opening.declaration ih type
  | positive _ code ih => simpa only [Nat.add_assoc] using Opening.positive ih code
  | motive _ binder ih => simpa only [Nat.add_assoc] using Opening.motive ih binder
  | external _ domain ih => exact Opening.external ih domain

end Opening

end Openings

section Native

variable {table : Table SortLabel VarLabel Token Root RootLabel} {n : Nat} {scope : Scope.{u}}

/-- The numeric table and its native lexical values use the same actual
declaration positions of an accepted history. -/
structure NativeHistory (table : Table SortLabel VarLabel Token Root RootLabel) (scope : Scope.{u}) (n : Nat) where
  roots : Fin n → Option (Registration table)
  value : Fin n → Value scope.total
  lookup : ∀ position, scope.locals[lexicalSlot position]? = some (value position)

namespace NativeHistory

variable (history : NativeHistory table scope n)
  {New NewLabel : Type m} (fresh : Table SortLabel VarLabel Token New NewLabel) (fallback : NewLabel)
  (host : Host.{u})

theorem binding_native {ambient depth : Nat} {next : Scope.{u}}
    (opened : Opening scope (ambient + depth) next) {index : Nat}
    {binding : Binding (table := Table.append table fresh) (printRoot history.roots fallback)}
    (found : bindings history.roots fresh fallback ambient depth index = some binding) :
    ∃ (position : Fin n) (entry : Registration table)
      (registered : history.roots position = some entry),
      index = ambient + depth + lexicalSlot position ∧
      binding = bindingAt history.roots fresh fallback position entry registered ∧
      RawTerm.elaborate host next (.variable index) = some (opened.carry (history.value position)) := by
  obtain ⟨position, entry, registered, origin, exactBinding⟩ :=
    bindings_exact history.roots fresh fallback found
  refine ⟨position, entry, registered, origin, exactBinding, ?_⟩
  rw [RawTerm.elaborate, origin]
  exact opened.lookup (history.lookup position)

end NativeHistory

section Certificate

open SignatureKaposiKovacsConstructorTelescopeBridge (Certificate Constructor)

variable {TermSyntax : Type v} {native : Host.{u}} {lexical : TypeHost.{u,v} TermSyntax}
  {translate : RawTerm → TermSyntax} {initial finish : Scope.{u}} {seed terminal : Stage}
  {written : List (Constructor (VarLabel := VarLabel) (Token := Token) (C := C) (sorts := sorts) (sortEq := sortEq))}
  (accepted : Certificate native lexical translate initial seed written finish terminal)

def translatedPosition (position : Fin written.length) : Fin (written.map (Constructor.lexical translate)).length :=
  ⟨position.val, by simpa only [List.length_map] using position.isLt⟩

include accepted in
private theorem native_local_present (position : Fin written.length) : (finish.locals[lexicalSlot position]?).isSome := by
  obtain ⟨_, declared, _⟩ := checked_native_slot accepted position
  exact Option.isSome_of_eq_some declared

/-- Both the terminal constructor bindings and the actual native locals
are recovered from the same checked whole signature. -/
def NativeHistory.ofCertificate
    (generated : ∀ position : Fin written.length,
      Option (GeneratedAt (written := written.map (Constructor.lexical translate)) (translatedPosition (translate := translate) position))) :
    NativeHistory terminal.table finish written.length where
  roots position := (generated position).map (recover accepted.trace (translatedPosition (translate := translate) position))
  value position := (finish.locals[lexicalSlot position]?).get (native_local_present accepted position)
  lookup position := (Option.some_get (native_local_present accepted position)).symm

end Certificate

end Native

section Branch

variable {host : Host.{u}} {B : Context.{u}} {initial : Scope.{u}}

/-- The offset comes from the same traversal that built the retained
slot table for the endpoint. -/
def followAtlas : ∀ {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} {chart : Map B scope.base} {slots : Type m}
    {layout : Layout.{m}} {ambient : Nat}
    (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart slots) (choice : Choices.{u,m} recipe chart)
    (before : Origins layout ambient scope) (_opened : Opening initial before.count scope),
    Opening initial (SignatureGeneratedEndpointLocals.walk atlas choice before).count (terminalAt recipe chart choice).scope
  | _, _, _, _, _, _, _, _, .result _, _, _, opened => opened
  | _, _, _, _, chart, _, layout, _, .positive (code := code) (tail := recipe) _ tail, choice, before, opened =>
    followAtlas (recipe := recipe) (chart := chart) (layout := .extend layout PUnit) tail choice
      (before.positive code) (.positive opened code)
  | _, _, _, _, chart, _, layout, _, .external (domain := domain) (tail := recipe) branches, choice, before, opened =>
    let selected : (branch : Branch.{u,m} host chart domain) × Choices recipe (branchChart host chart domain branch) := choice
    followAtlas (layout := layout) (branches selected.1) selected.2 (before.external domain) (.external opened domain)
termination_by structural _ _ _ _ _ _ _ _ atlas _ _ _ => atlas

private theorem count_cast {layout next : Layout.{m}} {ambient : Nat} {scope : Scope.{u}}
    (same : layout = next) (before : Origins layout ambient scope) :
    (cast (congrArg (fun shape => Origins shape ambient scope) same) before).count = before.count := by
  cases same
  rfl

variable {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {chart : Map B scope.base}
  (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart PEmpty)
  (earlier : Stage)

set_option hygiene false in
local notation "Fresh" => singletonTable atlas.constructorType.generate

variable (header : Table.Checked sorts (Fresh))
  {operation : (Fresh).RawOperation} (branch : Address atlas operation)

theorem branch_offset_exact :
    (origins atlas earlier header branch).count =
      (SignatureGeneratedEndpointLocals.walk atlas branch.choice (Origins.start scope)).count := by
  unfold origins
  exact count_cast ((congrArg (Fresh).rawLayout branch.same).trans (branch.layout_exact earlier header).symm)
    (SignatureGeneratedEndpointLocals.walk (layout := .empty) atlas branch.choice (Origins.start scope))

def branchOpening :
    Opening scope (origins atlas earlier header branch).count (terminalAt recipe chart branch.choice).scope :=
  (branch_offset_exact atlas earlier header branch).symm ▸
    followAtlas atlas branch.choice (Origins.start scope) .here

variable {n : Nat} (history : NativeHistory earlier.table scope n)

def branchBindings (depth index : Nat) :
    Option (Binding (table := Table.append earlier.table (Fresh)) (printRoot history.roots PUnit.unit)) :=
  bindings history.roots (Fresh) PUnit.unit (origins atlas earlier header branch).count depth index

/-- An actual branch chooses the offset from its retained slots, and
additional local binders carry the original registered native value. -/
theorem branch_binding_native {depth : Nat} {next : Scope.{u}}
    (opened : Opening (terminalAt recipe chart branch.choice).scope depth next) {index : Nat}
    {binding : Binding (table := Table.append earlier.table (Fresh)) (printRoot history.roots PUnit.unit)}
    (found : branchBindings atlas earlier header branch history depth index = some binding) :
    let total := (branchOpening atlas earlier header branch).append opened
    ∃ (position : Fin n) (entry : Registration earlier.table)
      (registered : history.roots position = some entry),
      index = (origins atlas earlier header branch).count + depth + lexicalSlot position ∧
      binding = bindingAt history.roots (Fresh) PUnit.unit position entry registered ∧
      RawTerm.elaborate host next (.variable index) = some (total.carry (history.value position)) :=
  history.binding_native (Fresh) PUnit.unit host ((branchOpening atlas earlier header branch).append opened) found

end Branch

end
end NatCubical.Glue.Sections.SignatureGeneratedHistoryBindings
