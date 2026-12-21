import CubicalSignatureComputedBranchAddresses

namespace NatCubical.Glue.Sections.SignatureNativeBoundaryApplications

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsComputedAtlas (Atlas)
open SignatureKaposiKovacsDeclarativeProvenance (Derives elaborate_iff)
open SignatureKaposiKovacsDeclarativeApplications (PositiveCut ExternalCut)
open SignatureNestedInfinitary (Resolved)
open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureIntrinsicBoundaries (Local Extension Symbolic Compiles)
open InfinitaryOperands (Slot)

universe m u

noncomputable section

/-- The arguments of a native application, in their written binder order. -/
inductive Argument where
  | positive (source : RawTerm)
  | external (token : Nat)

def Argument.apply (function : RawTerm) : Argument → RawTerm
  | .positive source => .positiveApply function source
  | .external token => .externalApply function token

def Argument.tape : List Argument → List Nat
  | [] => []
  | .positive _ :: rest => tape rest
  | .external token :: rest => token :: tape rest

def readSpine : RawTerm → Option (Nat × List Argument)
  | .variable index => some (index, [])
  | .positiveApply function source =>
    (readSpine function).map fun (index, args) => (index, args ++ [.positive source])
  | .externalApply function token =>
    (readSpine function).map fun (index, args) => (index, args ++ [.external token])
  | _ => none

theorem readSpine_source {written : RawTerm} {index : Nat} {args : List Argument}
    (found : readSpine written = some (index, args)) :
    args.foldl Argument.apply (.variable index) = written := by
  induction written generalizing index args with
  | «variable» origin =>
    cases Option.some.inj found
    rfl
  | positiveApply function source prior =>
    obtain ⟨⟨root, initial⟩, read, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, prior read, Argument.apply]
  | externalApply function token prior =>
    obtain ⟨⟨root, initial⟩, read, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, prior read, Argument.apply]
  | _ => cases found

theorem readSpine_fold {source : RawTerm} {index : Nat} {previous : List Argument}
    (found : readSpine source = some (index, previous)) (args : List Argument) :
    readSpine (args.foldl Argument.apply source) = some (index, previous ++ args) := by
  induction args generalizing source previous with
  | nil => simpa only [List.foldl_nil, List.append_nil] using found
  | cons arg rest continuation =>
    have step : readSpine (arg.apply source) = some (index, previous ++ [arg]) := by
      cases arg <;> simp only [Argument.apply, readSpine, found, Option.map_some]
    simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using continuation step

theorem readSpine_replays (index : Nat) (args : List Argument) :
    readSpine (args.foldl Argument.apply (.variable index)) = some (index, args) :=
  readSpine_fold (source := .variable index) (previous := []) rfl args

private theorem apply_head_smaller (head : RawTerm) (arg : Argument) :
    sizeOf head < sizeOf (arg.apply head) := by
  cases arg <;> simp only [Argument.apply, RawTerm.positiveApply.sizeOf_spec, RawTerm.externalApply.sizeOf_spec] <;>
    omega

private theorem fold_head_size (head : RawTerm) (args : List Argument) :
    sizeOf head ≤ sizeOf (args.foldl Argument.apply head) := by
  induction args generalizing head with
  | nil => exact Nat.le_refl _
  | cons arg rest continuation =>
    exact Nat.le_trans (Nat.le_of_lt (apply_head_smaller head arg)) (continuation (arg.apply head))

private theorem fold_operand_size (head operand : RawTerm) (args : List Argument)
    (found : Argument.positive operand ∈ args) :
    sizeOf operand < sizeOf (args.foldl Argument.apply head) := by
  induction args generalizing head with
  | nil => exact (List.not_mem_nil found).elim
  | cons arg rest continuation =>
    rcases List.mem_cons.mp found with rfl | later
    · have cut : sizeOf operand < sizeOf (Argument.apply head (.positive operand)) := by
        simp only [Argument.apply, RawTerm.positiveApply.sizeOf_spec]
        omega
      exact Nat.lt_of_lt_of_le cut (fold_head_size _ rest)
    · exact continuation (arg.apply head) later

abbrev Token := ULift.{m,0} Nat

variable {SortLabel VarLabel : Type m}

/-- Native positive binders contribute one argument. This shape is proved
from the checked atlas and is also preserved by moving its declaration to a joined table. -/
inductive Unary : ∀ {Vars : Type m}, Written SortLabel VarLabel Token Vars → Type (m+1) where
  | result {Vars : Type m} {names : Names VarLabel Vars} {shape} : Unary (.result names shape)
  | positive {Vars : Type m} {names : Names VarLabel Vars} {fields}
      {body : Written SortLabel VarLabel Token (Vars ⊕ PUnit.{m+1})} :
      Unary body → Unary (.product PUnit names fields body)
  | external {Vars I : Type m} {names : Names Token I} {branches : I → Written SortLabel VarLabel Token Vars} :
      (∀ branch, Unary (branches branch)) → Unary (.external I names branches)

variable {J : SortCategory.{m,m}} {sorts : Names SortLabel J.Obj} {host : Host.{u}} {B : Context.{u}}

def Unary.ofAtlas : ∀ {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} {chart : Map B scope.base} {vars : Type m}
    (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart vars), Unary atlas.constructorType.generate
  | _, _, _, _, _, _, .result _ => .result
  | _, _, _, _, _, _, .positive _ tail => .positive (ofAtlas tail)
  | _, _, _, _, _, _, .external branches => .external (fun selected => ofAtlas (branches selected))
termination_by structural _ _ _ _ _ _ atlas => atlas

variable {Vars : Type m} {written : Written SortLabel VarLabel Token Vars}

/-- Each positive argument is stored at its actual raw slot. The same
recursion reads the external branch using the checked declaration's name reader. -/
structure Operands (written : Written SortLabel VarLabel Token Vars) (layout : Layout.{m}) (args : List Argument) where
  choice : written.Choice
  arguments : (written.layout layout choice).Slot → RawTerm
  branchRead : written.readChoice ((Argument.tape args).map ULift.up) = some choice

def Unary.read : ∀ {Vars : Type m} {written : Written SortLabel VarLabel Token Vars},
    Unary written → (layout : Layout.{m}) → (layout.Slot → RawTerm) →
      (args : List Argument) → Option (Operands written layout args)
  | _, _, .result, _, prior, [] => some ⟨PUnit.unit, prior, rfl⟩
  | _, _, .result, _, _, _ :: _ => none
  | _, _, .positive body, layout, prior, .positive source :: rest =>
    (body.read (.extend layout PUnit) (Sum.elim prior (fun _ => source)) rest).map fun chosen =>
      ⟨chosen.choice, chosen.arguments, chosen.branchRead⟩
  | _, _, .positive _, _, _, _ => none
  | _, _, .external (names := names) branches, layout, prior, .external token :: rest =>
    (names.lookup (ULift.up token)).attach.bind fun selected =>
      ((branches selected.val).read layout prior rest).map fun chosen =>
        ⟨⟨selected.val, chosen.choice⟩, chosen.arguments, by
          change (names.lookup (ULift.up token)).bind
            (fun branch => (_ : Written _ _ _ _).readChoice _ |>.map (Sigma.mk branch)) = _
          exact Option.bind_eq_some_iff.mpr ⟨selected.val, selected.property,
            Option.map_eq_some_iff.mpr ⟨chosen.choice, chosen.branchRead, rfl⟩⟩⟩
  | _, _, .external _, _, _, _ => none
termination_by structural _ _ unary _ _ _ => unary

theorem Unary.read_origin (unary : Unary written) (layout : Layout.{m})
    (prior : layout.Slot → RawTerm) (args : List Argument) {chosen : Operands written layout args}
    (found : unary.read layout prior args = some chosen)
    (slot : (written.layout layout chosen.choice).Slot) :
    Argument.positive (chosen.arguments slot) ∈ args ∨
      ∃ previous, chosen.arguments slot = prior previous := by
  induction unary generalizing layout args with
  | result =>
    cases args with
    | nil =>
      cases Option.some.inj found
      exact Or.inr ⟨slot, rfl⟩
    | cons => cases found
  | positive body continuation =>
    cases args with
    | nil => cases found
    | cons next rest =>
      cases next with
      | external => cases found
      | positive source =>
        obtain ⟨retained, child, rfl⟩ := Option.map_eq_some_iff.mp found
        rcases continuation _ _ _ child slot with present | ⟨previous, exactAt⟩
        · exact Or.inl (List.mem_cons_of_mem _ present)
        · cases previous with
          | inl previous => exact Or.inr ⟨previous, exactAt⟩
          | inr introduced =>
            exact Or.inl (List.mem_cons.mpr (Or.inl (congrArg Argument.positive exactAt)))
  | external branches continuation =>
    cases args with
    | nil => cases found
    | cons next rest =>
      cases next with
      | positive => cases found
      | external token =>
        obtain ⟨branch, _, child⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨retained, checked, rfl⟩ := Option.map_eq_some_iff.mp child
        rcases continuation branch.val _ _ _ checked slot with present | previous
        · exact Or.inl (List.mem_cons_of_mem _ present)
        · exact Or.inr previous

theorem apply_head_present (host : Host.{u}) (scope : Scope.{u}) (head : RawTerm) (arg : Argument)
    {value : Value scope.total} (found : RawTerm.elaborate host scope (arg.apply head) = some value) :
    (RawTerm.elaborate host scope head).isSome := by
  cases arg with
  | positive operand =>
    obtain ⟨fn, read, _⟩ := Option.bind_eq_some_iff.mp found
    exact Option.isSome_of_eq_some read
  | external token =>
    obtain ⟨fn, read, _⟩ := Option.bind_eq_some_iff.mp found
    exact Option.isSome_of_eq_some read

theorem apply_operand_present (host : Host.{u}) (scope : Scope.{u}) (head operand : RawTerm)
    {value : Value scope.total} (found : RawTerm.elaborate host scope (.positiveApply head operand) = some value) :
    (RawTerm.elaborate host scope operand).isSome := by
  obtain ⟨fn, _, cut⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨input, read, _⟩ := Option.bind_eq_some_iff.mp cut
  exact Option.isSome_of_eq_some read

theorem native_arguments (host : Host.{u}) (scope : Scope.{u}) (head : RawTerm) (args : List Argument)
    (accepted : (RawTerm.elaborate host scope (args.foldl Argument.apply head)).isSome) :
    (RawTerm.elaborate host scope head).isSome ∧
      ∀ operand, Argument.positive operand ∈ args → (RawTerm.elaborate host scope operand).isSome := by
  induction args generalizing head with
  | nil => exact ⟨accepted, by simp⟩
  | cons arg rest continuation =>
    obtain ⟨headAt, operands⟩ := continuation (arg.apply head) accepted
    have exactHead := (Option.some_get headAt).symm
    refine ⟨apply_head_present host scope head arg exactHead, fun operand present => ?_⟩
    rcases List.mem_cons.mp present with rfl | later
    · exact apply_operand_present host scope head operand exactHead
    · exact operands operand later

section Binding

variable {Root RootLabel : Type m} {table : Table SortLabel VarLabel Token Root RootLabel}
  (header : Table.Checked sorts table) (printRoot : Nat → RootLabel)

set_option hygiene false in
local notation "Registry" => header.numericRegistry printRoot ULift.up

/-- The caller identifies a lexical constructor variable by its registered
written root. Binder kinds and all argument positions come from that root. -/
structure Binding where
  head : Nat
  root : Root
  registered : table.names.lookup (printRoot head) = some root
  unary : Unary (table.declare root)

def Binding.ofAtlas (head : Nat) (root : Root) (registered : table.names.lookup (printRoot head) = some root)
    {scope : Scope.{u}} {source : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope source formed} {chart : Map B scope.base}
    (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart PEmpty)
    (declared : table.declare root = atlas.constructorType.generate) : Binding (table := table) printRoot :=
  ⟨head, root, registered, declared.symm ▸ Unary.ofAtlas atlas⟩

variable {printRoot} (binding : Binding (table := table) printRoot) (args : List Argument)

set_option hygiene false in
local notation "Tape" => Argument.tape args

abbrev Binding.read (args : List Argument) := binding.unary.read .empty PEmpty.elim args

variable (read : Operands (table.declare binding.root) .empty args)

def Binding.raw : table.RawOperation := ⟨binding.root, read.choice⟩

theorem Binding.raw_lookup :
    table.rawLookup (Table.Checked.printedName printRoot ULift.up binding.head Tape) = some (binding.raw args read) := by
  change (table.names.lookup (printRoot binding.head)).bind
    (fun root => ((table.declare root).readChoice ((Tape).map ULift.up)).map (Sigma.mk root)) = _
  rw [binding.registered, Option.bind_some, read.branchRead]
  rfl

variable {args} in
private theorem resolved_eq (left right : Resolved (Registry) binding.head Tape) : left = right := by
  have one := ((Registry).lookup_iff _ _ _).mpr left.property
  have two := ((Registry).lookup_iff _ _ _).mpr right.property
  exact Subtype.ext ((header.interleaved.encode_decode left.val).symm.trans
    ((congrArg header.interleaved.encode (Option.some.inj (one.symm.trans two))).trans
      (header.interleaved.encode_decode right.val)))

/-- The numeric registry selects exactly the operation found by the
saturated written spine. Its actual fit translates every raw input address. -/
structure Call where
  selected : Resolved (Registry) binding.head Tape
  selectedRead : (Registry).check binding.head Tape = some selected
  rawExact : header.rawOperation selected.val = binding.raw args read

def Binding.call : Call header binding args read := by
  have exactRaw := (header.raw_lookup_iff _).trans (binding.raw_lookup args read)
  rw [← header.numeric_check printRoot ULift.up binding.head Tape, Option.map_map] at exactRaw
  let query := (Registry).check binding.head Tape
  have available : query.isSome := by
    obtain ⟨checked, selected, _⟩ := Option.map_eq_some_iff.mp exactRaw
    exact Option.isSome_of_eq_some selected
  let selected := query.get available
  have found : query = some selected := (Option.some_get available).symm
  have same : (query.map (header.rawOperation ∘ Subtype.val)) = some (binding.raw args read) := exactRaw
  rw [found, Option.map_some] at same
  exact ⟨selected, found, Option.some.inj same⟩

variable {header binding args read} (call : Call header binding args read)

abbrev Call.source (slot : Slot call.selected.val) : RawTerm :=
  read.arguments (congrArg (fun op => (table.rawLayout op).Slot) call.rawExact ▸
    (header.inputFit call.selected.val).decode slot)

def Call.children (operands : Slot call.selected.val → SignatureCompleteTerms.Raw (Registry))
    (other : Resolved (Registry) binding.head Tape) (slot : Slot other.val) :
    SignatureCompleteTerms.Raw (Registry) :=
  operands (congrArg (fun selected : Resolved (Registry) binding.head Tape => Slot selected.val)
    (resolved_eq header binding other call.selected) ▸ slot)

theorem Call.children_at (operands : Slot call.selected.val → SignatureCompleteTerms.Raw (Registry))
    (slot : Slot call.selected.val) : call.children operands call.selected slot = operands slot := rfl

def Call.term (operands : Slot call.selected.val → SignatureCompleteTerms.Raw (Registry)) :
    SignatureCompleteTerms.Raw (Registry) :=
  .call binding.head Tape (call.children operands)

/-- Lower the entire selected branch by the ordinary intrinsic call rule. -/
theorem Call.compiles {variables : DemandScope.{m,m,m} J} {names : Names VarLabel variables.Variable}
    (heads : HeadNames header (Registry)) (extra : Extension header names (Registry))
    (locals : List (Option (Local header names)))
    (operands : Slot call.selected.val → SignatureCompleteTerms.Raw (Registry))
    (terms : ∀ slot : Slot call.selected.val, Symbolic header names
      ((header.signature.head call.selected.val).inputs.scope.sort slot)
      ((header.signature.head call.selected.val).inputs.scope.cube slot))
    (checked : ∀ slot, Compiles header names (Registry) heads extra locals (operands slot) (terms slot)) :
    Compiles header names (Registry) heads extra locals (call.term operands)
      (Symbolic.call heads call.selected terms) := by
  apply Compiles.call call.selected call.selectedRead terms
  intro slot
  change Compiles header names (Registry) heads extra locals
    (call.children operands call.selected slot) (terms slot)
  rw [call.children_at]
  exact checked slot

/-- Check every actual retained slot before writing the call. -/
def Call.translateSlots
    (operand : Slot call.selected.val → Option (SignatureCompleteTerms.Raw (Registry))) :
    Option (SignatureCompleteTerms.Raw (Registry)) := by
  classical
  exact if checked : ∀ slot, (operand slot).isSome then
    some (call.term (InfinitaryOperands.Pointwise.collect _ checked)) else none

theorem Call.translateSlots_exact
    {operand : Slot call.selected.val → Option (SignatureCompleteTerms.Raw (Registry))}
    {output : SignatureCompleteTerms.Raw (Registry)} (found : call.translateSlots operand = some output) :
    ∃ children, output = call.term children ∧ ∀ slot, operand slot = some (children slot) := by
  unfold Call.translateSlots at found
  split at found
  · rename_i allowed
    exact ⟨InfinitaryOperands.Pointwise.collect _ allowed, (Option.some.inj found).symm,
      (InfinitaryOperands.Pointwise.collect_iff _ allowed _).mp rfl⟩
  · cases found

theorem Call.translateSlots_replays
    {operand : Slot call.selected.val → Option (SignatureCompleteTerms.Raw (Registry))}
    (children : Slot call.selected.val → SignatureCompleteTerms.Raw (Registry))
    (checked : ∀ slot, operand slot = some (children slot)) :
    call.translateSlots operand = some (call.term children) := by
  unfold Call.translateSlots
  rw [dite_eq_left (fun slot => Option.isSome_of_eq_some (checked slot)),
    (InfinitaryOperands.Pointwise.collect_iff _ _ children).mpr checked]

def Call.translate (operand : RawTerm → Option (SignatureCompleteTerms.Raw (Registry))) :
    Option (SignatureCompleteTerms.Raw (Registry)) :=
  call.translateSlots fun slot => operand (call.source slot)

theorem Call.translate_exact {operand : RawTerm → Option (SignatureCompleteTerms.Raw (Registry))}
    {output : SignatureCompleteTerms.Raw (Registry)} (found : call.translate operand = some output) :
    ∃ children, output = call.term children ∧ ∀ slot, operand (call.source slot) = some (children slot) :=
  call.translateSlots_exact found

theorem Call.translate_replays {operand : RawTerm → Option (SignatureCompleteTerms.Raw (Registry))}
    (children : Slot call.selected.val → SignatureCompleteTerms.Raw (Registry))
    (checked : ∀ slot, operand (call.source slot) = some (children slot)) :
    call.translate operand = some (call.term children) :=
  call.translateSlots_replays children checked

/-- A translated application retains the original variable and the
saturation proof. No slot or external token is recovered from the result. -/
structure Located (bindings : Nat → Option (Binding (table := table) printRoot)) (source : RawTerm) where
  index : Nat
  arguments : List Argument
  spineRead : readSpine source = some (index, arguments)
  binding : Binding (table := table) printRoot
  bindingRead : bindings index = some binding
  operands : Operands (table.declare binding.root) .empty arguments
  operandsRead : binding.read arguments = some operands

def locate (bindings : Nat → Option (Binding (table := table) printRoot)) (source : RawTerm) :
    Option (Located bindings source) :=
  (readSpine source).attach.bind fun spine =>
    (bindings spine.val.1).attach.bind fun binding =>
      (binding.val.read spine.val.2).attach.map fun operands =>
        ⟨spine.val.1, spine.val.2, spine.property, binding.val, binding.property, operands.val, operands.property⟩

theorem locate_replays {bindings : Nat → Option (Binding (table := table) printRoot)} {source : RawTerm}
    (located : Located bindings source) : locate bindings source = some located := by
  unfold locate
  rw [Option.attach_eq_some _ ⟨(located.index, located.arguments), located.spineRead⟩, Option.bind_some]
  change ((bindings located.index).attach.bind fun binding =>
    (binding.val.read located.arguments).attach.map fun operands => _) = _
  rw [Option.attach_eq_some _ ⟨located.binding, located.bindingRead⟩, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨located.operands, located.operandsRead⟩, Option.map_some]

variable {bindings : Nat → Option (Binding (table := table) printRoot)} {source : RawTerm}
  (located : Located bindings source)

abbrev Located.checkedCall := located.binding.call header located.arguments located.operands

theorem Located.operand_origin (slot : Slot (located.checkedCall (header := header)).selected.val) :
    Argument.positive ((located.checkedCall (header := header)).source slot) ∈ located.arguments := by
  let raw : ((table.declare located.binding.root).layout .empty located.operands.choice).Slot :=
    congrArg (fun op => (table.rawLayout op).Slot) (located.checkedCall (header := header)).rawExact ▸
      (header.inputFit (located.checkedCall (header := header)).selected.val).decode slot
  rcases located.binding.unary.read_origin .empty PEmpty.elim located.arguments located.operandsRead raw with
    source | ⟨impossible, _⟩
  · exact source
  · exact impossible.elim

theorem Located.operand_smaller (slot : Slot (located.checkedCall (header := header)).selected.val) :
    sizeOf ((located.checkedCall (header := header)).source slot) < sizeOf source := by
  exact Nat.lt_of_lt_of_le
    (fold_operand_size _ _ _ (located.operand_origin (header := header) slot))
    (Nat.le_of_eq (congrArg sizeOf (readSpine_source located.spineRead)))

/-- Open only proper native subterms at the actual retained slots. -/
def Located.translateProper
    (operand : ∀ child : RawTerm, sizeOf child < sizeOf source → Option (SignatureCompleteTerms.Raw (Registry))) :
    Option (SignatureCompleteTerms.Raw (Registry)) :=
  (located.checkedCall (header := header)).translateSlots fun slot =>
    operand ((located.checkedCall (header := header)).source slot) (located.operand_smaller (header := header) slot)

theorem Located.translateProper_exact
    {operand : ∀ child : RawTerm, sizeOf child < sizeOf source → Option (SignatureCompleteTerms.Raw (Registry))}
    {output : SignatureCompleteTerms.Raw (Registry)}
    (found : located.translateProper operand = some output) :
    ∃ children, output = (located.checkedCall (header := header)).term children ∧
      ∀ slot, operand ((located.checkedCall (header := header)).source slot)
        (located.operand_smaller (header := header) slot) = some (children slot) :=
  (located.checkedCall (header := header)).translateSlots_exact found

theorem Located.native_reads (host : Host.{u}) (scope : Scope.{u}) {value : Value scope.total}
    (accepted : Derives host scope source value) :
    (RawTerm.elaborate host scope source = some value) ∧ (scope.locals[located.index]?).isSome ∧
      ∀ slot, (RawTerm.elaborate host scope ((located.checkedCall (header := header)).source slot)).isSome := by
  have exactSource := elaborate_iff.mpr accepted
  have applied : (RawTerm.elaborate host scope
      (located.arguments.foldl Argument.apply (.variable located.index))).isSome :=
    Option.isSome_of_eq_some ((congrArg (RawTerm.elaborate host scope)
      (readSpine_source located.spineRead)).trans exactSource)
  obtain ⟨head, operands⟩ := native_arguments host scope (.variable located.index) located.arguments applied
  exact ⟨exactSource, head, fun slot => operands _ (located.operand_origin (header := header) slot)⟩

def translate (bindings : Nat → Option (Binding (table := table) printRoot))
    (operand : RawTerm → Option (SignatureCompleteTerms.Raw (Registry))) (source : RawTerm) :
    Option (SignatureCompleteTerms.Raw (Registry)) :=
  (locate bindings source).bind fun located => (located.checkedCall (header := header)).translate operand

theorem translate_replays (bindings : Nat → Option (Binding (table := table) printRoot))
    (operand : RawTerm → Option (SignatureCompleteTerms.Raw (Registry))) {source : RawTerm}
    {index : Nat} {args : List Argument} {binding : Binding (table := table) printRoot}
    {read : Operands (table.declare binding.root) .empty args}
    (sourceAt : readSpine source = some (index, args))
    (rootAt : bindings index = some binding) (readAt : binding.read args = some read) :
    translate (header := header) bindings operand source = (binding.call header args read).translate operand := by
  let located : Located bindings source := ⟨index, args, sourceAt, binding, rootAt, read, readAt⟩
  rw [translate, locate_replays located, Option.bind_some]

end Binding

section TypedSpine

variable (host : Host.{u}) (scope : Scope.{u})

/-- Exact native positive and external cuts, in their source order.
Positive arguments may use the entire checked native language. -/
inductive Cuts : Value scope.total → List Argument → Value scope.total → Prop where
  | done (value : Value scope.total) : Cuts value [] value
  | positive {start arg after result : Value scope.total} {source : RawTerm} {rest : List Argument}
      (operand : Derives host scope source arg)
      (applied : PositiveCut host.identity start arg after)
      (tail : Cuts after rest result) : Cuts start (.positive source :: rest) result
  | external {start after result : Value scope.total} {token : Nat} {rest : List Argument}
      (applied : ExternalCut host scope start token after)
      (tail : Cuts after rest result) : Cuts start (.external token :: rest) result

theorem Cuts.replays {head : RawTerm} {start result : Value scope.total} {args : List Argument}
    (cuts : Cuts host scope start args result) (first : RawTerm.elaborate host scope head = some start) :
    RawTerm.elaborate host scope (args.foldl Argument.apply head) = some result := by
  induction cuts generalizing head with
  | done => exact first
  | positive operand applied tail previous =>
    exact previous ((RawTerm.positive_apply_iff host scope _ _ _).mpr
      ⟨_, _, first, elaborate_iff.mpr operand, PositiveCut.exact.mp applied⟩)
  | external applied tail previous =>
    apply previous
    rw [Argument.apply, RawTerm.elaborate, first]
    exact ExternalCut.exact.mp applied

theorem Cuts.of_read {head : RawTerm} {start result : Value scope.total} {args : List Argument}
    (first : RawTerm.elaborate host scope head = some start)
    (found : RawTerm.elaborate host scope (args.foldl Argument.apply head) = some result) :
    Cuts host scope start args result := by
  induction args generalizing head start with
  | nil =>
    have same := Option.some.inj (first.symm.trans found)
    subst result
    exact .done start
  | cons arg rest previous =>
    have entered := (native_arguments host scope (arg.apply head) rest (Option.isSome_of_eq_some found)).1
    have checked := (Option.some_get entered).symm
    have remaining := previous checked found
    cases arg with
    | positive source =>
      obtain ⟨fn, member, readFn, readMember, applied⟩ := (RawTerm.positive_apply_iff host scope _ _ _).mp checked
      cases Option.some.inj (first.symm.trans readFn)
      exact .positive (elaborate_iff.mp readMember) (PositiveCut.exact.mpr applied) remaining
    | external token =>
      obtain ⟨fn, readFn, applied⟩ := Option.bind_eq_some_iff.mp checked
      cases Option.some.inj (first.symm.trans readFn)
      exact .external (ExternalCut.exact.mpr applied) remaining

theorem Cuts.exact {head : RawTerm} {start result : Value scope.total} {args : List Argument}
    (first : RawTerm.elaborate host scope head = some start) :
    RawTerm.elaborate host scope (args.foldl Argument.apply head) = some result ↔
      Cuts host scope start args result :=
  ⟨Cuts.of_read host scope first, fun cuts => cuts.replays host scope first⟩

/-- Recover the original constructor variable and the exact native cut sequence. -/
theorem Located.typed_spine
    {SortLabel VarLabel Root RootLabel : Type m} {table : Table SortLabel VarLabel Token Root RootLabel}
    {printRoot : Nat → RootLabel} {bindings : Nat → Option (Binding (table := table) printRoot)}
    {source : RawTerm} (located : Located bindings source) {result : Value scope.total}
    (accepted : Derives host scope source result) :
    ∃ original, scope.locals[located.index]? = some original ∧ Cuts host scope original located.arguments result := by
  have found := (congrArg (RawTerm.elaborate host scope) (readSpine_source located.spineRead)).trans
    (elaborate_iff.mpr accepted)
  have available := (native_arguments host scope (.variable located.index) located.arguments
    (Option.isSome_of_eq_some found)).1
  exact ⟨_, (Option.some_get available).symm, Cuts.of_read host scope (Option.some_get available).symm found⟩

end TypedSpine

end
end NatCubical.Glue.Sections.SignatureNativeBoundaryApplications
