import CubicalSignatureAdaptivePrincipalWindows
import CubicalSignatureBodyReassociation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

/-- An explicit change of representation of an arbitrary small
external choice space. -/
structure ChoiceIso (Old New : Type m) where
  forward : Old → New
  backward : New → Old
  back_forward : ∀ old, backward (forward old) = old
  forward_back : ∀ new, forward (backward new) = new

namespace ChoiceIso

variable {Old New Token : Type m} (change : ChoiceIso Old New)

theorem backward_injective {first next : New} (same : change.backward first = change.backward next) :
    first = next :=
  (change.forward_back first).symm.trans
    ((congrArg change.forward same).trans (change.forward_back next))

/-- The written token is the same. Its readback is represented in
the new external choice type. -/
def names (original : Names Token Old) : Names Token New where
  lookup token := (original.lookup token).map change.forward
  denotes token branch := original.denotes token (change.backward branch)
  exact token branch := by
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨old,found,rfl⟩
      exact (change.back_forward old).symm ▸ (original.exact _ _).mp found
    · intro found
      exact ⟨change.backward branch,(original.exact _ _).mpr found,change.forward_back branch⟩

end ChoiceIso

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token : Type m}

/-- Transport acts recursively at each written external binder. The
product positions and their dependent lexical fields are retained. -/
inductive Change : ∀ {Context : Type m}, Written SortLabel VarLabel Token Context → Type (m+1) where
  | result {Context : Type m} {names : Names VarLabel Context} {shape : Shape SortLabel VarLabel} :
      Change (.result names shape)
  | product {Context I : Type m} {names : Names VarLabel Context} {fields : I → Shape SortLabel VarLabel}
      {next : Written SortLabel VarLabel Token (Context ⊕ I)} :
      Change next → Change (.product I names fields next)
  | external {Context I K : Type m} {names : Names Token I} {branches : I → Written SortLabel VarLabel Token Context} :
      ChoiceIso I K → (∀ i, Change (branches i)) → Change (.external I names branches)

namespace Change

def written : ∀ {Context : Type m} {raw : Written SortLabel VarLabel Token Context},
    Change raw → Written SortLabel VarLabel Token Context
  | _, .result names shape, .result => .result names shape
  | _, .product I names fields _, .product next => .product I names fields next.written
  | _, .external _ names _, .external change branches =>
    .external _ (change.names names) fun choice => (branches (change.backward choice)).written

/-- Decode a translated raw external choice at the same written
branch, including all nested choices. -/
def backwardChoice : ∀ {Context : Type m} {raw : Written SortLabel VarLabel Token Context} (change : Change raw),
    change.written.Choice → raw.Choice

  | _, .result _ _, .result, choice => choice
  | context, .product I _ _ tail, .product next, choice =>
    @backwardChoice (context ⊕ I) tail next choice
  | context, .external _ _ branches, .external iso steps, choice =>
    let branch : (j : _) × (steps (iso.backward j)).written.Choice := choice
    ⟨iso.backward branch.1,@backwardChoice context (branches (iso.backward branch.1))
      (steps (iso.backward branch.1)) branch.2⟩

variable {Context : Type m} {raw : Written SortLabel VarLabel Token Context} (change : Change raw)

theorem backward_injective {first next : change.written.Choice} (same : change.backwardChoice first = change.backwardChoice next) :
    first = next := by
  induction change with
  | result => exact same
  | product t ih => exact ih same
  | external change branches ih =>
    rcases first with ⟨key,first⟩
    rcases next with ⟨candidate,next⟩
    have equal : key = candidate := change.backward_injective
      (congrArg (fun value => value.1) same)
    subst candidate
    exact congrArg (Sigma.mk key) (ih _ (eq_of_heq (Sigma.mk.inj same).2))

theorem backward_surjective (old : raw.Choice) :
    ∃ new, change.backwardChoice new = old := by
  induction change with
  | result => exact ⟨old,rfl⟩
  | product t ih => exact ih old
  | @external context I K names branches iso steps ih =>
    rcases old with ⟨key,entry⟩
    let lifted := iso.forward key
    let same := iso.back_forward key
    let moved := cast (congrArg (fun member => (branches member).Choice) same.symm) entry
    obtain ⟨tail,reads⟩ := ih (iso.backward lifted) moved
    exact ⟨⟨lifted,tail⟩,Sigma.ext same
      ((heq_of_eq reads).trans (cast_heq _ _))⟩

theorem layout_exact (earlier : Layout.{m}) (choice : change.written.Choice) :
    raw.layout earlier (change.backwardChoice choice) = change.written.layout earlier choice := by
  induction change generalizing earlier with
  | result => rfl
  | product next ih => exact ih _ _
  | external iso branches ih => exact ih _ _ _


private theorem branch_reader {I K : Type m} (iso : ChoiceIso I K)
    {A : I → Type m} {B : K → Type m} (lookup : Option I)
    (expected : (old : I) → Option (A old))
    (actual : (choice : K) → Option (B choice))
    (back : ∀ key, B key → A (iso.backward key))
    (atBranch : ∀ key, (actual key).map (back key) = expected (iso.backward key)) :
    (((lookup.map iso.forward).bind fun key => (actual key).map (Sigma.mk key)).map
        (fun given : Sigma B => (⟨iso.backward given.1,back given.1 given.2⟩ : Sigma A))) =
      lookup.bind (fun key => (expected key).map (Sigma.mk key)) := by
  cases lookup with
  | none => rfl
  | some key =>
    let next := iso.forward key
    have same : ((actual next).map (Sigma.mk next)).map
        (fun given : Sigma B => (⟨iso.backward given.1,back given.1 given.2⟩ : Sigma A)) =
      (expected (iso.backward next)).map (Sigma.mk (iso.backward next)) := by
      rw [Option.map_map, ← atBranch next, Option.map_map]
      rfl
    rw [iso.back_forward] at same
    exact same

/-- Reading the same token stream gives the original raw operation
when its new external choice is decoded. -/
theorem reader_exact (tokens : List Token) :
    (change.written.readChoice tokens).map change.backwardChoice = raw.readChoice tokens := by
  induction change generalizing tokens with
  | result => cases tokens <;> rfl
  | product next ih => exact ih tokens
  | @external context I K names branches iso steps ih =>
    cases tokens with
    | nil => rfl
    | cons token tail =>
      exact branch_reader iso (names.lookup token)
        (fun key => (branches key).readChoice tail)
        (fun key => (steps (iso.backward key)).written.readChoice tail)
        (fun key => (steps (iso.backward key)).backwardChoice)
        (fun key => ih (iso.backward key) tail)

section Checked

variable {sorts : Names SortLabel J.Obj} {earlier : Prefix J Context}

/-- The typed transfer preserves the actual profile and ordinary token
lookup for every external choice, including choices in nested binders. -/
structure CheckedTransfer (original : Written.Checked sorts raw earlier) where
  checked : Written.Checked sorts change.written earlier
  back : checked.telescope.Instance → original.telescope.Instance
  head : ∀ input, checked.telescope.head input = original.telescope.head (back input)
  unique : ∀ {first next}, back first = back next → first = next
  onto : ∀ input, ∃ result, back result = input
  reader : ∀ tape, (checked.reader.read tape).map back = original.reader.read tape
  alignment : ∀ (earlierAlignment : Alignment raw original.telescope original.reader)
    (newAlignment : Alignment change.written checked.telescope checked.reader) choice,
    earlierAlignment.decode (back choice) = change.backwardChoice (newAlignment.decode choice)

private theorem checked_transfer_exists (original : Written.Checked sorts raw earlier) :
    Nonempty (CheckedTransfer change original) := by
  induction change with
  | result =>

    refine ⟨⟨original,id,fun _ => rfl,fun same => same,fun input => ⟨input,rfl⟩,
      fun tape => congrFun Option.map_id (original.reader.read tape),?_⟩⟩
    intro old new choice
    cases Subsingleton.elim old new
    rfl
  | product change ih =>
    obtain ⟨typed,reader,found⟩ := original
    cases found with
    | product fields more =>
      obtain ⟨moved⟩ := ih ⟨_,_,more⟩
      refine ⟨⟨⟨.smallProduct _ _ _ moved.checked.telescope,.product moved.checked.reader,

        .product fields moved.checked.reads⟩,moved.back,moved.head,moved.unique,moved.onto,moved.reader,?_⟩⟩
      intro old new choice
      cases old with
      | product left =>
        cases new with
        | product right => exact moved.alignment left right choice
  | @external context I K names branches iso steps ih =>
    obtain ⟨typed,reader,found⟩ := original
    cases found with
    | @external _ _ _ _ _ declarations readers exactBranches =>
      let moved (key : K) := Classical.choice (ih (iso.backward key)
        ⟨declarations (iso.backward key),readers (iso.backward key),exactBranches (iso.backward key)⟩)
      let typed := Telescope.external K (fun key => (moved key).checked.telescope)
      let read := ExternalReader.external (iso.names names) (fun key => (moved key).checked.reader)
      let back (input : typed.Instance) : (Telescope.external I declarations).Instance :=
        ⟨iso.backward input.1,(moved input.1).back input.2⟩
      refine ⟨⟨⟨typed,read,.external fun key => (moved key).checked.reads⟩,back,?_,?_,?_,?_,?_⟩⟩
      · intro input
        exact (moved input.1).head input.2
      · rintro ⟨tag,choice⟩ ⟨next,other⟩ same
        have agrees : tag = next := iso.backward_injective (congrArg Sigma.fst same)
        subst next
        exact congrArg (Sigma.mk tag) ((moved tag).unique (eq_of_heq (Sigma.mk.inj same).2))
      · rintro ⟨tag,choice⟩
        let chosen := iso.forward tag
        let equal := iso.back_forward tag
        let movedChoice := cast (congrArg (fun key => (declarations key).Instance) equal.symm) choice
        obtain ⟨tail,same⟩ := (moved chosen).onto movedChoice
        exact ⟨⟨chosen,tail⟩,Sigma.ext equal ((heq_of_eq same).trans (cast_heq _ _))⟩
      · intro tape
        cases tape with
        | nil => rfl
        | cons token tail =>
          exact branch_reader iso (names.lookup token)
            (fun key => (readers key).read tail)
            (fun key => (moved key).checked.reader.read tail)
            (fun key => (moved key).back)
            (fun key => (moved key).reader tail)


      · rintro earlierAlignment newAlignment ⟨tag,choice⟩
        cases earlierAlignment with
        | external old =>
          cases newAlignment with
          | external new =>
            exact congrArg (Sigma.mk (iso.backward tag))
              ((moved tag).alignment (old (iso.backward tag)) (new tag) choice)

/-- The actual checked declaration transfer for the arbitrary small
external branch reindexing. -/
noncomputable def checkedTransfer (original : Written.Checked sorts raw earlier) : CheckedTransfer change original :=
  Classical.choice (checked_transfer_exists change original)

theorem check_replays (solver : Assembly.{m}) (complete : solver.Complete)
    (original : Written.Checked sorts raw earlier) :
    Written.check sorts solver change.written earlier = some (change.checkedTransfer original).checked :=
  Written.check_replay sorts solver complete (change.checkedTransfer original).checked

/-- Acceptance reflects along the inverse representation of each
actual external binder, with its original printed names. -/
theorem checked_back (moved : Written.Checked sorts change.written earlier) :
    Nonempty (Written.Checked sorts raw earlier) := by
  induction change with
  | result => exact ⟨moved⟩
  | product change ih =>
    obtain ⟨decl,read,found⟩ := moved
    cases found with
    | product fields rest =>
      obtain ⟨original⟩ := ih ⟨_,_,rest⟩
      exact ⟨⟨.smallProduct _ _ _ original.telescope,.product original.reader,
        .product fields original.reads⟩⟩
  | @external context I K names branches iso steps ih =>
    obtain ⟨decl,read,found⟩ := moved
    cases found with
    | @external _ _ _ _ _ declarations readers exactBranches =>
      have restore (key : I) : Nonempty (Written.Checked sorts (branches key) earlier) := by
        let chosen := iso.forward key
        have actual : Written.Reads sorts (steps (iso.backward chosen)).written earlier
            (declarations chosen) (readers chosen) := exactBranches chosen
        rw [iso.back_forward] at actual
        exact ih key ⟨_,_,actual⟩
      let recovered key := Classical.choice (restore key)
      exact ⟨⟨.external _ (fun key => (recovered key).telescope),.external names (fun key => (recovered key).reader),
        .external (fun key => (recovered key).reads)⟩⟩

theorem checker_iff (solver : Assembly.{m}) (complete : solver.Complete) :
    (Written.check sorts solver change.written earlier).isSome ↔
      (Written.check sorts solver raw earlier).isSome := by
  constructor
  · intro found
    obtain ⟨original⟩ := change.checked_back ((Written.check sorts solver change.written earlier).get found)
    exact Option.isSome_of_eq_some (Written.check_replay sorts solver complete original)
  · intro found
    exact Option.isSome_of_eq_some (change.check_replays solver complete ((Written.check sorts solver raw earlier).get found))

end Checked

end Change

section Tables

variable {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
  (moves : ∀ root, Change (table.declare root))

def rebranch : Table SortLabel VarLabel Token Root Label :=
  ⟨table.names,fun root => (moves root).written⟩

def backwardOperation (operation : (rebranch moves).RawOperation) : table.RawOperation :=
  ⟨operation.1,(moves operation.1).backwardChoice operation.2⟩

theorem backward_op_injective {first next : (rebranch moves).RawOperation}
    (same : backwardOperation moves first = backwardOperation moves next) : first = next := by
  rcases first with ⟨root,choice⟩
  rcases next with ⟨other,selected⟩
  have equal : root = other := congrArg Sigma.fst same
  subst other
  exact congrArg (Sigma.mk root) ((moves root).backward_injective (eq_of_heq (Sigma.mk.inj same).2))

private theorem backward_op_onto (operation : table.RawOperation) :
    ∃ moved, backwardOperation moves moved = operation := by
  obtain ⟨root,branch⟩ := operation
  obtain ⟨moved,stored⟩ := (moves root).backward_surjective branch
  exact ⟨⟨root,moved⟩,congrArg (Sigma.mk root) stored⟩

noncomputable def forwardOperation (operation : table.RawOperation) : (rebranch moves).RawOperation :=
  Classical.choose (backward_op_onto moves operation)

theorem backward_forward_operation (operation : table.RawOperation) :
    backwardOperation moves (forwardOperation moves operation) = operation :=
  Classical.choose_spec (backward_op_onto moves operation)

theorem forward_backward_operation (operation : (rebranch moves).RawOperation) :
    forwardOperation moves (backwardOperation moves operation) = operation :=
  backward_op_injective moves (backward_forward_operation moves (backwardOperation moves operation))

theorem raw_layout (operation : (rebranch moves).RawOperation) :
    table.rawLayout (backwardOperation moves operation) = (rebranch moves).rawLayout operation :=
  (moves operation.1).layout_exact .empty operation.2

theorem raw_lookup (name : Table.HeadName (RootLabel := Label) (Token := Token)) :
    ((rebranch moves).rawLookup name).map (backwardOperation moves) = table.rawLookup name := by
  unfold Table.rawLookup
  change ((table.names.lookup name.1).bind (fun root =>
    ((moves root).written.readChoice name.2).map (Sigma.mk root))).map (backwardOperation moves) = _
  cases table.names.lookup name.1 with
  | none => rfl
  | some root =>

    let pack (choice : (table.declare root).Choice) : table.RawOperation := ⟨root,choice⟩
    have found := congrArg (Option.map pack) ((moves root).reader_exact name.2)
    rw [Option.map_map] at found
    let newPack (choice : (moves root).written.Choice) : (rebranch moves).RawOperation := ⟨root,choice⟩
    exact (Option.map_map (backwardOperation moves) newPack ((moves root).written.readChoice name.2)).trans found


theorem raw_lookup_forward (name : Table.HeadName (RootLabel := Label) (Token := Token)) :
    (table.rawLookup name).map (forwardOperation moves) = (rebranch moves).rawLookup name := by
  rw [← raw_lookup moves name,Option.map_map]
  have inverse : forwardOperation moves ∘ backwardOperation moves = id :=
    funext (forward_backward_operation moves)
  rw [inverse,Option.map_id]
  rfl

open Independent

def forwardAddresses : BodyReassociation.Addresses table (rebranch moves) where
  name := id
  operation := backwardOperation moves
  layout := raw_layout moves
  lookup name ref := (raw_lookup moves name).symm.trans (congrArg (Option.map (backwardOperation moves)) ref.property)

noncomputable def backwardAddresses : BodyReassociation.Addresses (rebranch moves) table where
  name := id
  operation := forwardOperation moves
  layout original := (raw_layout moves (forwardOperation moves original)).symm.trans
    (congrArg table.rawLayout (backward_forward_operation moves original))
  lookup name ref := (raw_lookup_forward moves name).symm.trans (congrArg (Option.map (forwardOperation moves)) ref.property)

/-- Transport of an actual raw source retains all its written laws
and the independent signed endpoint expressions. -/
def forwardBody (body : Body (J := J) table) : Body (J := J) (rebranch moves) :=
  (forwardAddresses moves).body body

noncomputable def backwardBody (body : Body (J := J) (rebranch moves)) : Body (J := J) table :=
  (backwardAddresses moves).body body

theorem backward_forward_body (body : Body (J := J) table) :
    backwardBody moves (forwardBody moves body) = body := by
  unfold backwardBody forwardBody
  rw [BodyReassociation.Addresses.body_then]
  have same : (forwardAddresses moves).thenMap (backwardAddresses moves) = BodyReassociation.Addresses.identity table :=
    BodyReassociation.Addresses.ext_maps rfl (funext (backward_forward_operation moves))
  exact same ▸ BodyReassociation.Addresses.body_identity body

theorem forward_backward_body (body : Body (J := J) (rebranch moves)) :
    forwardBody moves (backwardBody moves body) = body := by
  unfold backwardBody forwardBody
  rw [BodyReassociation.Addresses.body_then]
  have same : (backwardAddresses moves).thenMap (forwardAddresses moves) =
      BodyReassociation.Addresses.identity (rebranch moves) :=
    BodyReassociation.Addresses.ext_maps rfl (funext (forward_backward_operation moves))
  exact same ▸ BodyReassociation.Addresses.body_identity body

section CheckedHeaders

variable {sorts : Names SortLabel J.Obj} (header : Table.Checked sorts table)

noncomputable def checkedHeader : Table.Checked sorts (rebranch moves) :=
  ⟨fun root => ((moves root).checkedTransfer (header.declarations root)).checked⟩

theorem header_replays (solver : Assembly.{m}) (complete : solver.Complete) :
    Table.check sorts (rebranch moves) solver = some (checkedHeader moves header) :=
  Table.check_replay sorts _ solver complete _

theorem header_checker_iff (solver : Assembly.{m}) (complete : solver.Complete) :
    (Table.check sorts (rebranch moves) solver).isSome ↔ (Table.check sorts table solver).isSome := by
  constructor
  · intro successful
    let given := (Table.check sorts (rebranch moves) solver).get successful
    let original : Table.Checked sorts table :=
      ⟨fun root => Classical.choice ((moves root).checked_back (given.declarations root))⟩
    exact Option.isSome_of_eq_some (Table.check_replay sorts table solver complete original)
  · intro successful
    exact Option.isSome_of_eq_some (header_replays moves ((Table.check sorts table solver).get successful) solver complete)

/-- Typed readback keeps the original head's retained input sorts,
cube degrees and result at the selected external branch. -/
theorem checked_head (root : Root) (selected : ((checkedHeader moves header).declarations root).telescope.Instance) :
    ((checkedHeader moves header).declarations root).telescope.head selected =
      (header.declarations root).telescope.head (((moves root).checkedTransfer (header.declarations root)).back selected) :=
  ((moves root).checkedTransfer (header.declarations root)).head selected

private noncomputable def backwardDirect
    (choice : (checkedHeader moves header).interleaved.Operation) : header.interleaved.Operation :=
  ⟨choice.1,((moves choice.1).checkedTransfer (header.declarations choice.1)).back choice.2⟩

/-- Retain the checked constructor root and read the actual old typed
external instance from the new checked instance. -/
noncomputable def backwardTyped (choice : (checkedHeader moves header).signature.Operation) : header.signature.Operation :=
  header.interleaved.encode (backwardDirect moves header ((checkedHeader moves header).interleaved.decode choice))

theorem typed_head_exact (choice : (checkedHeader moves header).signature.Operation) :
    (checkedHeader moves header).signature.head choice = header.signature.head (backwardTyped moves header choice) := by
  let inside := (checkedHeader moves header).interleaved.decode choice
  have target := (checkedHeader moves header).interleaved.head_lower inside
  rw [(checkedHeader moves header).interleaved.encode_decode choice] at target
  exact target.trans ((checked_head moves header inside.1 inside.2).trans
    (header.interleaved.head_lower (backwardDirect moves header inside)).symm)

/-- The actual typed-operation readback commutes with decoding the
same external representation change at the original raw address. -/
theorem typed_raw_exact (choice : (checkedHeader moves header).signature.Operation) :
    header.rawOperation (backwardTyped moves header choice) =
      backwardOperation moves ((checkedHeader moves header).rawOperation choice) := by
  unfold backwardTyped Table.Checked.rawOperation
  rw [header.interleaved.decode_encode]
  let entry := (checkedHeader moves header).interleaved.decode choice
  let moved := (moves entry.1).checkedTransfer (header.declarations entry.1)
  have exactChoice := moved.alignment (header.alignment entry.1)
    ((checkedHeader moves header).alignment entry.1) entry.2
  exact congrArg (Sigma.mk entry.1) exactChoice

theorem typed_backward_injective {first next : (checkedHeader moves header).signature.Operation}
    (same : backwardTyped moves header first = backwardTyped moves header next) : first = next := by
  have raw := congrArg header.rawOperation same
  rw [typed_raw_exact,typed_raw_exact] at raw
  have reads := backward_op_injective moves raw
  exact ((checkedHeader moves header).typed_raw_inverse first).symm.trans
    ((congrArg ((checkedHeader moves header).typedOperation) reads).trans
      ((checkedHeader moves header).typed_raw_inverse next))

theorem typed_backward_onto (given : header.signature.Operation) :
    ∃ moved, backwardTyped moves header moved = given := by
  let selected := forwardOperation moves (header.rawOperation given)
  let translated := (checkedHeader moves header).typedOperation selected
  refine ⟨translated,?_⟩
  have reads := typed_raw_exact moves header translated
  rw [(checkedHeader moves header).raw_typed_inverse selected,backward_forward_operation] at reads
  exact (header.typed_raw_inverse (backwardTyped moves header translated)).symm.trans
    ((congrArg header.typedOperation reads).trans (header.typed_raw_inverse given))


end CheckedHeaders
section RawDependencies

open Independent

set_option hygiene false in
local notation "F" => forwardAddresses moves
set_option hygiene false in
local notation "R" => rebranch moves

private theorem reference_onto {name : Table.HeadName (RootLabel := Label) (Token := Token)}
    (given : table.RawReference name) : ∃ moved : (R).RawReference name, (F).pull moved = given := by
  let moved : (R).RawReference name := (backwardAddresses moves).pull given
  exact ⟨moved,Subtype.ext (backward_forward_operation moves given.val)⟩

private theorem slot_onto {name : Table.HeadName (RootLabel := Label) (Token := Token)}
    (moved : (R).RawReference name) (slot : (table.rawLayout ((F).pull moved).val).Slot) :
    ∃ candidate, (F).slot moved candidate = slot := by
  let same := congrArg Layout.Slot (raw_layout moves moved.val)
  exact ⟨cast same slot,eq_of_heq ((cast_heq same.symm _).trans (cast_heq same slot))⟩

/-- Raw dependencies at a term are identical under the external
representation change. Every original argument is retained. -/
theorem term_support_iff (root : Root) (value : Term (J := J) table) :
    DependencyProvenance.term root ((F).term value) ↔ DependencyProvenance.term root value := by
  induction value with
  | var _ => exact Iff.rfl
  | restrict d e sub _ ih => exact ih
  | project i k step _ ih => exact ih
  | @call name children ih =>
    constructor
    · rintro ⟨moved,here | ⟨slot,below⟩⟩
      · exact ⟨(F).pull moved,.inl here⟩
      · exact ⟨(F).pull moved,.inr ⟨(F).slot moved slot,(ih ((F).pull moved) ((F).slot moved slot)).mp below⟩⟩
    · rintro ⟨given,used⟩
      obtain ⟨moved,exactRef⟩ := reference_onto moves given
      rw [← exactRef] at used
      rcases used with here | ⟨slot,below⟩
      · exact ⟨moved,.inl here⟩
      · obtain ⟨candidate,slotExact⟩ := slot_onto moves moved slot
        rw [← slotExact] at below
        exact ⟨moved,.inr ⟨candidate,(ih _ _).mpr below⟩⟩

theorem domains_support_iff (root : Root) {layout} (value : Domains (J := J) table layout) :
    DependencyProvenance.domains root ((F).domains value) ↔ DependencyProvenance.domains root value := by
  induction value with
  | empty => exact Iff.rfl
  | extend earlier names fields ih =>
    rw [BodyReassociation.Addresses.domains,DependencyProvenance.domains,DependencyProvenance.domains]
    apply or_congr ih
    apply exists_congr
    intro slot
    cases fields slot with
    | none => exact Iff.rfl
    | some field => exact term_support_iff moves root field.expected

theorem index_support_iff {i d} (root : Root) (value : Independent.Equation (J := J) table i d) :
    DependencyProvenance.rawEquation root ((F).equation value) ↔
      DependencyProvenance.rawEquation root value := by
  constructor
  · rintro ⟨moved,exact | used⟩
    · exact ⟨(F).pull moved,.inl exact⟩
    · exact ⟨(F).pull moved,.inr ((term_support_iff moves root _).mp used)⟩
  · rintro ⟨given,used⟩
    obtain ⟨moved,exactRef⟩ := reference_onto moves given
    rw [← exactRef] at used
    exact ⟨moved,used.elim Or.inl (fun body => .inr ((term_support_iff moves root _).mpr body))⟩

/-- Transport is exact separately at both signed written endpoints. -/
theorem endpoint_support_iff (root : Root) (value : Cell (J := J) table) (side : Bool) :
    DependencyProvenance.rawCellEndpoint root ((F).cell value) side ↔
      DependencyProvenance.rawCellEndpoint root value side := by
  constructor
  · rintro ⟨moved,exact | used⟩
    · exact ⟨(F).pull moved,.inl exact⟩
    · exact ⟨(F).pull moved,.inr ((term_support_iff moves root _).mp used)⟩
  · rintro ⟨given,used⟩
    obtain ⟨moved,exactRef⟩ := reference_onto moves given
    rw [← exactRef] at used
    exact ⟨moved,used.elim Or.inl (fun body => .inr ((term_support_iff moves root _).mpr body))⟩

end RawDependencies


section PrincipalWindows

open Independent
open Independent.RawPrefixRecovery
open Independent.RawPrefixRecovery.GeneratedPrefixes (Address)
open Independent.RawPrefixRecovery.ScopedDependencyAssembly (Needs Selection)

variable (body : Body (J := J) table)

def forwardAddress : Address body → Address (forwardBody moves body)
  | .root name => .root name
  | .index name => .index name
  | .cell name => .cell name

def restoreAddress : Address (forwardBody moves body) → Address body
  | .root name => .root name
  | .index name => .index name
  | .cell name => .cell name

theorem restore_forward_address (given : Address body) : restoreAddress moves body (forwardAddress moves body given) = given := by
  cases given <;> rfl

theorem forward_restore_address (given : Address (forwardBody moves body)) :
    forwardAddress moves body (restoreAddress moves body given) = given := by
  cases given <;> rfl

private theorem support_cast {a b : Layout.{m}} (same : a = b) (value : Domains (J := J) (rebranch moves) a)
    (root : Root) :
    DependencyProvenance.domains root (cast (congrArg (Domains (J := J) (rebranch moves)) same) value) ↔
      DependencyProvenance.domains root value := by
  cases same
  exact Iff.rfl

theorem domain_support_through_choice (operation : (rebranch moves).RawOperation) (root : Root) :
    DependencyProvenance.domains root ((forwardBody moves body).arguments operation) ↔
      DependencyProvenance.domains root (body.arguments (backwardOperation moves operation)) :=
  (support_cast moves (raw_layout moves operation) _ root).trans (domains_support_iff moves root _)

variable {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table) (target : Table.Checked sorts (rebranch moves))


private theorem needs_forward {first next : Address body} (edge : Needs header body first next) :
    Needs target (forwardBody moves body) (forwardAddress moves body first) (forwardAddress moves body next) := by
  cases edge with
  | @domain op root used =>
    let raw := forwardOperation moves (header.rawOperation op)
    let moved := target.typedOperation raw
    have sameRoot : moved.1 = op.1 := congrArg Sigma.fst (backward_forward_operation moves (header.rawOperation op))
    have held : DependencyProvenance.domains root ((forwardBody moves body).arguments (target.rawOperation moved)) := by
      rw [target.raw_typed_inverse raw]
      apply (domain_support_through_choice moves body raw _).mpr
      rw [backward_forward_operation]
      exact used
    exact sameRoot ▸ Needs.domain (header := target) (body := forwardBody moves body) moved held
  | @index i d name root used =>
    exact Needs.index (header := target) (body := forwardBody moves body) name
      ((index_support_iff moves root (body.index name)).mpr used)
  | @cell name side root used =>
    exact Needs.cell (header := target) (body := forwardBody moves body) name side
      ((endpoint_support_iff moves root (body.identity name) side).mpr used)

private theorem needs_restore {first next : Address (forwardBody moves body)}
    (edge : Needs target (forwardBody moves body) first next) :
    Needs header body (restoreAddress moves body first) (restoreAddress moves body next) := by
  cases edge with
  | @domain op root used =>
    let raw := backwardOperation moves (target.rawOperation op)
    let original := header.typedOperation raw
    have held : DependencyProvenance.domains root (body.arguments (header.rawOperation original)) := by
      rw [header.raw_typed_inverse raw]
      exact (domain_support_through_choice moves body (target.rawOperation op) _).mp used
    exact Needs.domain (header := header) (body := body) original held
  | @index i d name root used =>
    exact Needs.index (header := header) (body := body) name ((index_support_iff moves root (body.index name)).mp used)
  | @cell name side root used =>
    exact Needs.cell (header := header) (body := body) name side ((endpoint_support_iff moves root (body.identity name) side).mp used)

/-- The checked raw dependency graph, including domain guards,
indexed laws and signed faces, reflects and preserves every edge. -/
theorem needs_iff (child parent : Address body) :
    Needs target (forwardBody moves body) (forwardAddress moves body child) (forwardAddress moves body parent) ↔
      Needs header body child parent := by
  constructor
  · intro found
    have reads := needs_restore moves body header target found
    rwa [restore_forward_address,restore_forward_address] at reads
  · exact needs_forward moves body header target

private theorem translate_path
    {A B : Type m} {p : A → A → Prop} {q : B → B → Prop}
    (applyTo : A → B) (preserves : ∀ {first next}, p first next → q (applyTo first) (applyTo next))
    {first next} (path : Relation.TransGen p first next) :
    Relation.TransGen q (applyTo first) (applyTo next) := by
  induction path with
  | single edge => exact .single (preserves edge)
  | tail prior last ih => exact ih.tail (preserves last)

/-- The representation of external choices leaves all least
dependency windows unchanged at corresponding original addresses. -/
theorem principal_iff (start address : Address body) :
    (AdaptivePrincipalWindows.principal (header := target) (forwardAddress moves body start)).keeps
        (forwardAddress moves body address) ↔
      (AdaptivePrincipalWindows.principal (header := header) start).keeps address := by
  constructor
  · rintro (equal | path)
    · exact .inl ((restore_forward_address moves body address).symm.trans
        ((congrArg (restoreAddress moves body) equal).trans (restore_forward_address moves body start)))
    · have found := translate_path (restoreAddress moves body) (needs_restore moves body header target) path
      rw [restore_forward_address,restore_forward_address] at found
      exact .inr found
  · rintro (same | path)
    · exact .inl (congrArg (forwardAddress moves body) same)
    · exact .inr (translate_path (forwardAddress moves body) (needs_forward moves body header target) path)

end PrincipalWindows


end Tables


end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport
