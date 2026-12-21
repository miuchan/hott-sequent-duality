import CubicalSignatureGeneratedClauseCells

namespace NatCubical.Glue.Sections.SignatureGeneratedEndpointLocals

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsComputedAtlas (Atlas)
open SignatureKaposiKovacsExternalAtlas (Branch Choices branchChart terminalAt)
open SignatureComputedBranchAddresses (Address)
open SignatureCheckedConstructorSources (singletonTable)
open SignatureLexicalBoundaryLowering (HeadNames joinedHeader)
open SignatureIntrinsicBoundaries (Cell Compiles Extension Local Related ScopeBindings Symbolic)
open SignatureGeneratedClauseCells (LocalScope scopeNames)
open SignatureUnifiedSurface (InfinitaryEnvironment)

universe m u

noncomputable section

/-- The raw retained input layout and original lexical indices of one
native scope. The initial ambient suffix contributes no constructor slots. -/
structure Origins (layout : Layout.{m}) (ambient : Nat) (scope : Scope.{u}) where
  entries : List (Option layout.Slot)
  count : Nat
  length_exact : entries.length = scope.locals.length
  ambient_exact : entries.drop count = List.replicate ambient none
  index : layout.Slot → Nat
  position : ∀ slot, entries[index slot]? = some (some slot)
  position_exact : ∀ {atIndex : Nat} {slot : layout.Slot},
    entries[atIndex]? = some (some slot) → atIndex = index slot
  core : layout.Slot → Synthesized scope.total
  native : ∀ slot, scope.locals[index slot]? = some (.core (core slot))

namespace Origins

def start (scope : Scope.{u}) : Origins (.empty : Layout.{m}) scope.locals.length scope where
  entries := List.replicate scope.locals.length none
  count := 0
  length_exact := List.length_replicate
  ambient_exact := List.drop_zero
  index := PEmpty.elim
  position slot := slot.elim
  position_exact := by
    intro _ slot _
    exact slot.elim
  core := PEmpty.elim
  native slot := slot.elim

variable {layout : Layout.{m}} {ambient : Nat} {scope : Scope.{u}}
  (before : Origins layout ambient scope)

def positive (code : Term scope.total russellUniverse.{u}) :
    Origins (.extend layout PUnit.{m+1}) ambient (scope.decoded code) where
  entries := some (.inr PUnit.unit) :: before.entries.map (Option.map Sum.inl)
  count := before.count + 1
  length_exact := by
    simp only [Scope.decoded, SignatureCompleteSignature.extendDecoded, List.length_cons, List.length_map, before.length_exact]
  ambient_exact := by
    change (before.entries.map (Option.map Sum.inl)).drop before.count = List.replicate ambient none
    rw [← List.map_drop, before.ambient_exact, List.map_replicate]
    rfl
  index
    | .inl slot => before.index slot + 1
    | .inr _ => 0
  position
    | .inl slot => by
      change (before.entries.map (Option.map Sum.inl))[before.index slot]? = _
      rw [List.getElem?_map, before.position]
      rfl
    | .inr mark => by cases mark; rfl
  position_exact := by
    intro index slot read
    cases index with
    | zero =>
      change some (some (.inr PUnit.unit)) = some (some slot) at read
      cases Option.some.inj (Option.some.inj read)
      rfl
    | succ index =>
      change (before.entries.map (Option.map Sum.inl))[index]? = some (some slot) at read
      rw [List.getElem?_map] at read
      obtain ⟨entry, chosen, selected⟩ := Option.map_eq_some_iff.mp read
      obtain ⟨oldSlot, rfl, rfl⟩ := Option.map_eq_some_iff.mp selected
      exact congrArg Nat.succ (before.position_exact chosen)
  core
    | .inl slot => SignatureLexical.weaken (Russell.decodeFibrant code.name).family.projection (before.core slot)
    | .inr _ => SignatureLargeFormations.genericArgument code
  native
    | .inl slot => by
      change (scope.locals.map (Value.weaken (Russell.decodeFibrant code.name).family.projection))[before.index slot]? = _
      rw [List.getElem?_map, before.native]
      rfl
    | .inr _ => rfl

def external (domain : Fibrant.{u+1,u} scope.base) : Origins layout ambient (scope.underExternal domain) where
  entries := before.entries
  count := before.count
  length_exact := before.length_exact.trans (List.length_map _).symm
  ambient_exact := before.ambient_exact
  index := before.index
  position := before.position
  position_exact := before.position_exact
  core slot := SignatureLexical.weaken (domain.reindex scope.parameters).family.projection (before.core slot)
  native slot := by
    rw [Scope.underExternal_local, before.native]
    rfl

end Origins

section Atlas

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {host : Host.{u}} {B : Context.{u}}

/-- Traverse the checked atlas and the original branch together.
External sections change the native scope without adding a raw slot. -/
def walk : ∀ {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} {chart : Map B scope.base} {slots : Type m}
    {layout : Layout.{m}} {ambient : Nat}
    (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart slots)
    (choice : Choices.{u,m} recipe chart) (_before : Origins layout ambient scope),
    Origins (atlas.constructorType.generate.layout layout (atlas.encodeChoice choice)) ambient
      (terminalAt recipe chart choice).scope
  | _, _, _, _, _, _, _, _, .result _, _, before => before
  | _, _, _, _, chart, _, layout, _, .positive (code := code) (tail := recipe) _ tail, choice, before =>
    walk (recipe := recipe) (chart := chart) (layout := .extend layout PUnit) tail choice (before.positive code)
  | _, _, _, _, chart, _, layout, _, .external (domain := domain) (tail := recipe) branches, choice, before =>
    let selected : (branch : Branch.{u,m} host chart domain) × Choices recipe (branchChart host chart domain branch) := choice
    walk (layout := layout) (branches selected.1) selected.2 (before.external domain)
termination_by structural _ _ _ _ _ _ _ _ atlas _ _ => atlas

variable {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {chart : Map B scope.base}
  (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart PEmpty)

set_option hygiene false in
local notation "AtlasToken" => ULift.{m,0} Nat
set_option hygiene false in
local notation "Fresh" => singletonTable atlas.constructorType.generate
set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := AtlasToken) C sorts sortEq

variable (earlier : Stage) (header : Table.Checked sorts (Fresh))
  {op : (Fresh).RawOperation} (branch : Address atlas op)

set_option hygiene false in
local notation "Joined" => joinedHeader earlier (Fresh) header
set_option hygiene false in
local notation "Together" => Table.append earlier.table (Fresh)
set_option hygiene false in
local notation "Reference" => branch.reference earlier header
set_option hygiene false in
local notation "Terminal" => terminalAt recipe chart branch.choice
set_option hygiene false in
local notation "RawLayout" => (Together).rawLayout ((Joined).rawReference (Reference)).val
set_option hygiene false in
local notation "Fit" => (Joined).inputFit (Reference).val
set_option hygiene false in
local notation "NamesAt" => scopeNames atlas earlier header branch (Reference)
set_option hygiene false in
local notation "ArityAt" => ((Joined).signature.head (Reference).val).inputs

def origins : Origins (RawLayout) scope.locals.length (Terminal).scope :=
  let actual : Origins ((Fresh).rawLayout (SignatureComputedBranchAddresses.raw atlas branch.choice))
      scope.locals.length (Terminal).scope := walk (layout := .empty) atlas branch.choice (Origins.start scope)
  cast (congrArg (fun layout : Layout.{m} => Origins layout scope.locals.length (Terminal).scope)
    ((congrArg (Fresh).rawLayout branch.same).trans (branch.layout_exact earlier header).symm)) actual

abbrev slotOrigin (slot : (ArityAt).scope.Variable) : Nat :=
  (origins atlas earlier header branch).index ((Fit).decode slot)

def nativeCore (slot : (ArityAt).scope.Variable) : Synthesized (Terminal).scope.total :=
  (origins atlas earlier header branch).core ((Fit).decode slot)

theorem slotOrigin_injective : Function.Injective (slotOrigin atlas earlier header branch) := by
  intro first next same
  let source := origins atlas earlier header branch
  have moved := congrArg (fun address => source.entries[address]?) same
  have raw := Option.some.inj (Option.some.inj
    ((source.position ((Fit).decode first)).symm.trans (moved.trans (source.position ((Fit).decode next)))))
  exact ((Fit).encode_decode first).symm.trans ((congrArg (Fit).encode raw).trans ((Fit).encode_decode next))

/-- Every retained typed slot reads its exact original native local. -/
theorem native_read (slot : (ArityAt).scope.Variable) :
    (Terminal).scope.locals[slotOrigin atlas earlier header branch slot]? =
      some (.core (nativeCore atlas earlier header branch slot)) :=
  (origins atlas earlier header branch).native ((Fit).decode slot)

/-- When the existing written name table has an alias for this slot,
choose one of its checked aliases to write the same typed variable. -/
def symbolicSlot (slot : (ArityAt).scope.Variable) : Option (Local (Joined) (NamesAt)) := by
  classical
  exact if named : ∃ token, (NamesAt).denotes token slot then
    some ⟨_, _, Symbolic.ofVariable (Classical.choose named) slot (Classical.choose_spec named)⟩
  else none

theorem symbolicSlot_named (slot : (ArityAt).scope.Variable) (available : ∃ token, (NamesAt).denotes token slot) :
    ∃ (token : VarLabel) (named : (NamesAt).denotes token slot),
      symbolicSlot atlas earlier header branch slot = some ⟨_, _, Symbolic.ofVariable token slot named⟩ := by
  unfold symbolicSlot
  rw [dite_eq_left available]
  exact ⟨_, Classical.choose_spec available, rfl⟩

private def lowerEntry (selected : Option (RawLayout).Slot) : Option (Local (Joined) (NamesAt)) :=
  selected.bind fun slot => symbolicSlot atlas earlier header branch ((Fit).encode slot)

def symbolicLocals : List (Option (Local (Joined) (NamesAt))) :=
  (origins atlas earlier header branch).entries.map (lowerEntry atlas earlier header branch)

theorem symbolicLocals_bindings :
    ScopeBindings (Joined) (NamesAt) (symbolicLocals atlas earlier header branch) := by
  intro entry found
  obtain ⟨selected, _, rfl⟩ := List.mem_map.mp found
  cases selected with
  | none => exact Or.inl rfl
  | some raw =>
    let slot := (Fit).encode raw
    change symbolicSlot atlas earlier header branch slot = none ∨ _
    classical
    by_cases available : ∃ token, (NamesAt).denotes token slot
    · obtain ⟨token, named, exactRead⟩ := symbolicSlot_named atlas earlier header branch slot available
      exact Or.inr ⟨token, slot, named, exactRead⟩
    · exact Or.inl (dite_eq_right available)

theorem symbolic_read (slot : (ArityAt).scope.Variable) :
    (symbolicLocals atlas earlier header branch)[slotOrigin atlas earlier header branch slot]? =
      some (symbolicSlot atlas earlier header branch slot) := by
  rw [symbolicLocals, List.getElem?_map]
  have read := (origins atlas earlier header branch).position ((Fit).decode slot)
  refine (congrArg (Option.map (lowerEntry atlas earlier header branch)) read).trans ?_
  exact congrArg (fun typed => some (symbolicSlot atlas earlier header branch typed)) ((Fit).encode_decode slot)

/-- Ambient lexical values remain available to the native checker but
are absent from the generated constructor valuation. -/
theorem symbolic_ambient :
    (symbolicLocals atlas earlier header branch).drop (origins atlas earlier header branch).count =
      List.replicate scope.locals.length none := by
  rw [symbolicLocals, ← List.map_drop, (origins atlas earlier header branch).ambient_exact, List.map_replicate]
  rfl

theorem symbolic_lookup_exact {index : Nat} {entry : Local (Joined) (NamesAt)}
    (found : (symbolicLocals atlas earlier header branch)[index]? = some (some entry)) :
    ∃ (slot : (ArityAt).scope.Variable) (token : VarLabel) (named : (NamesAt).denotes token slot),
      index = slotOrigin atlas earlier header branch slot ∧
        entry = ⟨_, _, Symbolic.ofVariable token slot named⟩ := by
  rw [symbolicLocals, List.getElem?_map] at found
  obtain ⟨selected, atIndex, exactEntry⟩ := Option.map_eq_some_iff.mp found
  cases selected with
  | none => cases exactEntry
  | some raw =>
    let slot := (Fit).encode raw
    change symbolicSlot atlas earlier header branch slot = some entry at exactEntry
    have origin : index = slotOrigin atlas earlier header branch slot :=
      ((origins atlas earlier header branch).position_exact atIndex).trans
        (congrArg (origins atlas earlier header branch).index ((Fit).decode_encode raw).symm)
    unfold symbolicSlot at exactEntry
    split at exactEntry
    · rename_i named
      exact ⟨slot, Classical.choose named, Classical.choose_spec named, origin, (Option.some.inj exactEntry).symm⟩
    · cases exactEntry

/-- The corresponding native variable judgment reads precisely the
synthesized core produced by that retained binder. -/
theorem native_variable (slot : (ArityAt).scope.Variable) :
    RawTerm.elaborate host (Terminal).scope (.variable (slotOrigin atlas earlier header branch slot)) =
      some (.core (nativeCore atlas earlier header branch slot)) := by
  rw [RawTerm.elaborate]
  exact native_read atlas earlier header branch slot

variable (registry : HeadResolution.Registry (Joined).interleaved)

/-- Use the original reachable slots to supply the endpoint's local
scope. Extension rules can use the very same computed list. -/
def localScope (extension : Extension (Joined) (NamesAt) registry := fun _ _ {_} {_} _ => False) :
    LocalScope (Joined) (NamesAt) registry :=
  ⟨symbolicLocals atlas earlier header branch, symbolicLocals_bindings atlas earlier header branch, extension⟩

theorem localVar_available (heads : HeadNames (Joined) registry) (slot : (ArityAt).scope.Variable)
    (available : ∃ token, (NamesAt).denotes token slot) :
    let generated := localScope atlas earlier header branch registry
    ((generated.clause (Joined) (NamesAt) registry (.localVar (slotOrigin atlas earlier header branch slot))).check
      heads ((ArityAt).scope.sort slot) ((ArityAt).scope.cube slot)).isSome := by
  dsimp only
  obtain ⟨token, named, found⟩ := symbolicSlot_named atlas earlier header branch slot available
  let generated := localScope atlas earlier header branch registry
  let written := generated.clause (Joined) (NamesAt) registry (.localVar (slotOrigin atlas earlier header branch slot))
  apply (written.check_iff heads _ _).mpr
  refine ⟨⟨Symbolic.ofVariable token slot named, Compiles.localVar ?_⟩⟩
  change (symbolicLocals atlas earlier header branch)[slotOrigin atlas earlier header branch slot]? = _
  rw [symbolic_read, found]

section Cells

set_option hygiene false in
local notation "ResultCell" => atlas.constructorType.resultAt (atlas.encodeChoice branch.choice)
set_option hygiene false in
local notation "ResultHead" => (Joined).signature.head (Reference).val

variable (translate : RawTerm → SignatureCompleteTerms.Raw registry)
  (positive : 0 < (ResultCell).identityDepth)

set_option hygiene false in
local notation "Outer" => (⟨0, positive⟩ : Fin (ResultCell).identityDepth)

/-- The intrinsic cell consumes the generated lexical scope directly
on both signed faces. -/
def generatedCell : Cell (Joined) registry :=
  SignatureGeneratedClauseCells.cell atlas earlier header branch registry translate positive
    (fun _ => localScope atlas earlier header branch registry)

/-- When both original faces are represented variables of the checked
grade, the generated cell lowers with no supplied local scopes or
endpoint derivations. -/
theorem generatedCell_variables_lower (heads : HeadNames (Joined) registry)
    (translateVar : ∀ index, translate (.variable index) = .localVar index)
    (placed : ∀ side, ∃ slot : (ArityAt).scope.Variable,
      (ResultCell).endpointAt Outer side = .variable (slotOrigin atlas earlier header branch slot) ∧
        (∃ token, (NamesAt).denotes token slot) ∧
        (ArityAt).scope.sort slot = (ResultHead).sort ∧ (ArityAt).scope.cube slot = (ResultHead).cube - 1) :
    ((generatedCell atlas earlier header branch registry translate positive).lower heads).isSome := by
  apply SignatureGeneratedClauseCells.lower_available atlas earlier header branch registry translate positive
    (fun _ => localScope atlas earlier header branch registry) heads
  intro side
  obtain ⟨slot, source, named, sort, degree⟩ := placed side
  change (((localScope atlas earlier header branch registry).clause (Joined) (NamesAt) registry
    (translate ((ResultCell).endpointAt Outer side))).check heads (ResultHead).sort ((ResultHead).cube - 1)).isSome
  rw [source, translateVar, ← sort, ← degree]
  exact localVar_available atlas earlier header branch registry heads slot named

end Cells

section Observation

variable {domains : Signature.Domains (Joined).signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains rows)

/-- Read the original generic argument through the installed constructor
host at the sort and degree of its actual retained slot. -/
def readInput (slot : (ArityAt).scope.Variable) :
    Option ((Y.carrier ((ArityAt).scope.sort slot)).At ((ArityAt).scope.cube slot)) :=
  (environment.host (Terminal).scope.total).read (nativeCore atlas earlier header branch slot)

set_option hygiene false in
local notation "ReadAt" => readInput atlas earlier header branch environment

/-- All coordinates of the constructor valuation are fixed by actual
native observations, including slots which have no written alias. -/
def readValuation : Option ((ArityAt).scope.Env Y) := by
  classical
  exact if ready : ∀ slot, ((ReadAt) slot).isSome then
    some (fun slot => ((ReadAt) slot).get (ready slot))
  else none

theorem readValuation_replay (values : (ArityAt).scope.Env Y)
    (reads : ∀ slot, (ReadAt) slot = some (values slot)) :
    readValuation atlas earlier header branch environment = some values := by
  unfold readValuation
  rw [dite_eq_left (show ∀ slot, ((ReadAt) slot).isSome from fun slot => Option.isSome_of_eq_some (reads slot))]
  exact congrArg some (funext fun slot => Option.get_of_eq_some _ (reads slot))

theorem readValuation_exact {values : (ArityAt).scope.Env Y}
    (found : readValuation atlas earlier header branch environment = some values) :
    ∀ slot, (ReadAt) slot = some (values slot) := by
  unfold readValuation at found
  split at found
  · rename_i ready
    cases (Option.some.inj found).symm
    exact fun slot => (Option.some_get (ready slot)).symm
  · cases found

/-- The generated symbolic scope and the actual original native
locals realize the same values in the fixed constructor model. -/
theorem related_of_reads (values : (ArityAt).scope.Env Y)
    (reads : ∀ slot, (ReadAt) slot = some (values slot)) :
    Related (Joined) (NamesAt) environment (Terminal).scope.total values
      (symbolicLocals atlas earlier header branch) (Terminal).scope.locals := by
  intro index entry found
  obtain ⟨slot, token, named, rfl, rfl⟩ := symbolic_lookup_exact atlas earlier header branch found
  let core := nativeCore atlas earlier header branch slot
  have native := ((environment.host (Terminal).scope.total).read_exact core (values slot)).mp (reads slot)
  exact ⟨.core core, native_read atlas earlier header branch slot, values slot,
    DemandTerm.Eval.var slot, core, rfl, native⟩

theorem related_of_read {values : (ArityAt).scope.Env Y}
    (found : readValuation atlas earlier header branch environment = some values) :
    Related (Joined) (NamesAt) environment (Terminal).scope.total values
      (symbolicLocals atlas earlier header branch) (Terminal).scope.locals :=
  related_of_reads atlas earlier header branch environment values
    (readValuation_exact atlas earlier header branch environment found)

end Observation

end Atlas

end
end NatCubical.Glue.Sections.SignatureGeneratedEndpointLocals
