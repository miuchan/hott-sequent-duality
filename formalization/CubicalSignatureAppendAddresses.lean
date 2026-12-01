import CubicalSignatureIndependentAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Table

open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} (before : Checked sorts old) (after : Checked sorts new)

local notation "Joined" => appendChecked old new sorts before after
local notation "Send" => oldTyped old new sorts before after
local notation "OldLabelType" => HeadName (RootLabel := OldLabel) (Token := Token)

theorem rawOperation_old (op : before.signature.Operation) :
    (Joined).rawOperation (Send op) = oldRaw old new (before.rawOperation op) := by
  let root := op.1
  let read := (before.interleaved.decode op).2
  have structural : (Joined).alignment (Sum.inl root) = before.alignment root := Subsingleton.elim _ _
  change (⟨Sum.inl root, ((Joined).alignment (Sum.inl root)).decode read⟩ : (append old new).RawOperation) =
    ⟨Sum.inl root, (before.alignment root).decode read⟩
  exact congrArg (fun aligning => (⟨Sum.inl root, aligning.decode read⟩ : (append old new).RawOperation)) structural

def sendReference {label : OldLabelType} (reference : before.names.Reference label) :
    (Joined).names.Reference (oldName label) :=
  ⟨Send reference.val, ((Joined).names.exact _ _).mp
    ((lookup_old_typed old new sorts before after label).trans
      (congrArg (fun result => result.map Send) ((before.names.exact _ _).mpr reference.property)))⟩

def recoverReference {label : OldLabelType} (reference : (Joined).names.Reference (oldName label)) :
    { earlier : before.names.Reference label // Send earlier.val = reference.val } :=
  let found := (lookup_old_typed old new sorts before after label).symm.trans
    (((Joined).names.exact _ _).mpr reference.property)
  let ready : (before.names.lookup label).isSome := by
    simpa only [Option.isSome_map] using Option.isSome_of_eq_some found
  let result := (before.names.lookup label).get ready
  let lookup : before.names.lookup label = some result := (Option.some_get ready).symm
  ⟨⟨result, (before.names.exact _ _).mp lookup⟩,
    Option.some.inj ((congrArg (fun opt => opt.map Send) lookup).symm.trans found)⟩

theorem recover_send {label : OldLabelType} (reference : before.names.Reference label) :
    (recoverReference before after (sendReference before after reference)).val = reference := by
  apply Subtype.ext
  exact Option.some.inj (((before.names.exact _ _).mpr
    (recoverReference before after (sendReference before after reference)).val.property).symm.trans
    ((before.names.exact _ _).mpr reference.property))

theorem send_recover {label : OldLabelType} (reference : (Joined).names.Reference (oldName label)) :
    sendReference before after (recoverReference before after reference).val = reference :=
  Subtype.ext (recoverReference before after reference).property

theorem raw_reference_old {label : OldLabelType} (reference : before.names.Reference label) :
    (Joined).rawReference (sendReference before after reference) =
      sendOld old new (before.rawReference reference) :=
  Subtype.ext (rawOperation_old before after reference.val)

/-- The written product spine is exactly the same on original operations. -/
theorem raw_layout_old (op : before.signature.Operation) :
    old.rawLayout (before.rawOperation op) = (append old new).rawLayout ((Joined).rawOperation (Send op)) :=
  (congrArg (append old new).rawLayout (rawOperation_old before after op)).symm

private theorem coordinates_retype {original enlarged : Layout.{m}} {arity : Arity J}
    (same : original = enlarged) (fits : Layout.Fits J original arity)
    (other : Layout.Fits J enlarged arity) (slot : arity.scope.Variable) :
    other.decode slot = (congrArg Layout.Slot same ▸ fits.decode slot) := by
  subst enlarged
  have equation : other = fits := Subsingleton.elim _ _
  cases equation
  rfl

theorem slot_coordinates_old (op : before.signature.Operation) (slot : (before.signature.head op).inputs.scope.Variable) :
    ((Joined).inputFit (Send op)).decode slot =
      (congrArg Layout.Slot (raw_layout_old before after op) ▸ (before.inputFit op).decode slot) :=
  coordinates_retype (raw_layout_old before after op) (before.inputFit op) ((Joined).inputFit (Send op)) slot

/-- Reindex a dependent array across the inverse on the named head
    and its slots. -/
def originalArgument {label : OldLabelType} {Result : Type (m+1)}
    (args : ∀ ref : before.names.Reference label, (before.signature.head ref.val).inputs.scope.Variable → Result)
    (reference : (Joined).names.Reference (oldName label))
    (slot : ((Joined).signature.head reference.val).inputs.scope.Variable) : Result :=
  let found := recoverReference before after reference
  let keep : (before.signature.head found.val.val).inputs.scope.Variable =
      ((Joined).signature.head reference.val).inputs.scope.Variable :=
    congrArg (fun op => ((Joined).signature.head op).inputs.scope.Variable) found.property
  args found.val (keep.symm ▸ slot)

private theorem value_at_same {A : Type m} {P : A → Type m} {B : Type (m+1)} (values : ∀ a, P a → B)
    {first next : A} (equal : first = next) (retag : P next = P first) (slot : P next) :
    values first (retag ▸ slot) = values next slot := by
  cases equal
  rfl

theorem originalArgument_send {label : OldLabelType} {Result : Type (m+1)}
    (args : ∀ ref : before.names.Reference label, (before.signature.head ref.val).inputs.scope.Variable → Result)
    (reference : before.names.Reference label) (slot : (before.signature.head reference.val).inputs.scope.Variable) :
    originalArgument before after args (sendReference before after reference) slot = args reference slot :=
  value_at_same args (recover_send before after reference) _ slot

private theorem cast_pair {A B C : Type m} (first : A = B) (next : B = C) (other : A = C) (point : A) :
    next ▸ (first ▸ point) = other ▸ point := by
  cases first
  cases next
  rfl

/-- For an old reference and any actual typed slot, the raw body
    selected after both transports is the original body at that slot. -/
theorem raw_argument_old {label : OldLabelType} {Result : Type (m+1)}
    (args : ∀ ref : old.RawReference label, (old.rawLayout ref.val).Slot → Result)
    (reference : before.names.Reference label) (slot : (before.signature.head reference.val).inputs.scope.Variable) :
    let joinedRef := (Joined).rawReference (sendReference before after reference)
    let earlier := oldReference old new joinedRef
    let keep : old.rawLayout earlier.val.val = (append old new).rawLayout joinedRef.val :=
      congrArg (append old new).rawLayout earlier.property
    args earlier.val (congrArg Layout.Slot keep.symm ▸ ((Joined).inputFit (Send reference.val)).decode slot) =
      args (before.rawReference reference) ((before.inputFit reference.val).decode slot) := by
  dsimp only
  let joinedRef := (Joined).rawReference (sendReference before after reference)
  let earlier := oldReference old new joinedRef
  let original := before.rawReference reference
  have refEq : earlier.val = original :=
    (congrArg (fun value => (oldReference old new value).val) (raw_reference_old before after reference)).trans
      (oldReference_send old new original)
  have slotEq := slot_coordinates_old before after reference.val slot
  let fromOriginal := congrArg Layout.Slot (raw_layout_old before after reference.val)
  let toEarlier : ((append old new).rawLayout joinedRef.val).Slot = (old.rawLayout earlier.val.val).Slot :=
    congrArg Layout.Slot (congrArg (append old new).rawLayout earlier.property).symm
  let direct : (old.rawLayout original.val).Slot = (old.rawLayout earlier.val.val).Slot :=
    congrArg (fun (raw : old.RawReference label) => (old.rawLayout raw.val).Slot) refEq.symm
  exact (congrArg (args earlier.val) (congrArg (fun value => toEarlier ▸ value) slotEq)).trans
    ((congrArg (args earlier.val) (cast_pair fromOriginal toEarlier direct _)).trans
      (value_at_same args refEq direct _))

private theorem same_bindings {A : Type m} (layout : A → Layout.{m}) {here there : A}
    (same : here = there) {larger : Layout.{m}} {arity : Arity J}
    (firstFit : Layout.Fits J (layout there) arity) (nextFit : Layout.Fits J larger arity)
    (retag : layout here = larger) (names : ∀ a, Names VarLabel (layout a).Slot) :
    nextFit.bindings (congrArg (fun arity => Names VarLabel arity.Slot) retag ▸ names here) =
      firstFit.bindings (names there) := by
  cases same
  cases retag
  have unique : nextFit = firstFit := Subsingleton.elim _ _
  cases unique
  rfl

/-- Transporting an old raw lexical table through the two routes gives
    the exact same typed lexical table, including its name relation. -/
theorem raw_bindings_old {label : OldLabelType}
    (names : ∀ ref : old.RawReference label, Names VarLabel (old.rawLayout ref.val).Slot)
    (reference : before.names.Reference label) :
    let joinedRef := (Joined).rawReference (sendReference before after reference)
    let earlier := oldReference old new joinedRef
    let keep : old.rawLayout earlier.val.val = (append old new).rawLayout joinedRef.val :=
      congrArg (append old new).rawLayout earlier.property
    ((Joined).inputFit (Send reference.val)).bindings
      (congrArg (fun layout => Names VarLabel layout.Slot) keep ▸ names earlier.val) =
    (before.inputFit reference.val).bindings (names (before.rawReference reference)) := by
  let joinedRef := (Joined).rawReference (sendReference before after reference)
  let original := before.rawReference reference
  have same : (oldReference old new joinedRef).val = original :=
    (congrArg (fun value => (oldReference old new value).val) (raw_reference_old before after reference)).trans
      (oldReference_send old new original)
  exact same_bindings (fun ref : old.RawReference label => old.rawLayout ref.val) same
    (before.inputFit reference.val) ((Joined).inputFit (Send reference.val))
    (congrArg (append old new).rawLayout (oldReference old new joinedRef).property) names

/-- No typed argument is repositioned at an original head. -/
theorem argument_scope {label : OldLabelType} (reference : (Joined).names.Reference (oldName label)) :
    (before.signature.head (recoverReference before after reference).val.val).inputs.scope =
      ((Joined).signature.head reference.val).inputs.scope :=
  congrArg (fun op => ((Joined).signature.head op).inputs.scope) (recoverReference before after reference).property

private theorem names_at_same {A : Type m} {P : A → Type m}
    (values : ∀ x, Names VarLabel (P x)) {first next : A} (eq : first = next)
    (retag : P first = P next) :
    (congrArg (Names VarLabel) retag ▸ values first) = values next := by
  cases eq
  rfl

def originalNames {label : OldLabelType}
    (names : ∀ r : before.names.Reference label, Names VarLabel (before.signature.head r.val).inputs.scope.Variable)
    (reference : (Joined).names.Reference (oldName label)) :
    Names VarLabel ((Joined).signature.head reference.val).inputs.scope.Variable :=
  let keep := congrArg DemandScope.Variable (argument_scope before after reference)
  congrArg (Names VarLabel) keep ▸ names (recoverReference before after reference).val

theorem originalNames_send {label : OldLabelType}
    (names : ∀ r : before.names.Reference label, Names VarLabel (before.signature.head r.val).inputs.scope.Variable)
    (reference : before.names.Reference label) :
    originalNames before after names (sendReference before after reference) = names reference :=
  names_at_same names (recover_send before after reference)
    (congrArg DemandScope.Variable (argument_scope before after (sendReference before after reference)))

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Table
