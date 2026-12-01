import CubicalSignatureOperationReindex

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open DeclarativeRaw.Named (Names)
open OperationReindex.DisjointAppend (toLeft toRight left_right right_left)

universe m

namespace BodyReassociation

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}

/-- A raw address translation specifies the exact source reference and
    common slot layout for every selected translated head. -/
structure Addresses
    (old : Table SortLabel VarLabel Token Old OldLabel)
    (new : Table SortLabel VarLabel Token New NewLabel) where
  name : Table.HeadName (RootLabel := OldLabel) (Token := Token) →
    Table.HeadName (RootLabel := NewLabel) (Token := Token)
  operation : new.RawOperation → old.RawOperation
  layout : ∀ op, old.rawLayout (operation op) = new.rawLayout op
  lookup : ∀ label (reference : new.RawReference (name label)),
    old.rawLookup label = some (operation reference.val)

namespace Addresses

variable (addresses : Addresses old new)

def pull {label : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (reference : new.RawReference (addresses.name label)) : old.RawReference label :=
  ⟨addresses.operation reference.val, addresses.lookup label reference⟩

/-- Address translation only retags the exact same written slot. -/
def slot {label : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (reference : new.RawReference (addresses.name label)) (position : (new.rawLayout reference.val).Slot) :
    (old.rawLayout (addresses.pull reference).val).Slot :=
  cast (congrArg Layout.Slot (addresses.layout reference.val).symm) position

def names {label : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (bindings : ∀ ref : old.RawReference label, Names VarLabel (old.rawLayout ref.val).Slot)
    (reference : new.RawReference (addresses.name label)) : Names VarLabel (new.rawLayout reference.val).Slot :=
  cast (congrArg (fun layout => Names VarLabel layout.Slot) (addresses.layout reference.val))
    (bindings (addresses.pull reference))

/-- Translate every call argument at its actual dependent slot. -/
def term : Term (J := J) old → Term (J := J) new
  | .var name => .var name
  | .restrict fromCube toCube sub body => .restrict fromCube toCube sub (term body)
  | .project fromSort toSort arrow body => .project fromSort toSort arrow (term body)
  | .call name children => .call (addresses.name name) fun reference position =>
    term (children (addresses.pull reference) (addresses.slot reference position))
termination_by structural value => value

def index (written : Index (J := J) old) : Index (J := J) new :=
  ⟨written.parent, written.dimension, written.observe, addresses.term written.expected⟩

def domains : ∀ {layout : Layout.{m}}, Domains (J := J) old layout → Domains (J := J) new layout
  | _, .empty => .empty
  | _, .extend earlier names fields => .extend (domains earlier) names fun place =>
    (fields place).map addresses.index

def equation {i d} (written : Equation (J := J) old i d) : Equation (J := J) new i d where
  subject := addresses.name written.subject
  observe := written.observe
  names := addresses.names written.names
  rhs ref := addresses.term (written.rhs (addresses.pull ref))

def cell (written : Cell (J := J) old) : Cell (J := J) new where
  subject := addresses.name written.subject
  dimension := written.dimension
  names := addresses.names written.names
  endpoint ref side := addresses.term (written.endpoint (addresses.pull ref) side)

/-- A whole source is translated at the written addresses. The law
    families and their actual dimensions remain the same. -/
def body (written : Body (J := J) old) : Body (J := J) new where
  arguments op := cast (congrArg (Domains (J := J) new) (addresses.layout op))
    (addresses.domains (written.arguments (addresses.operation op)))
  IndexLaw := written.IndexLaw
  index law := addresses.equation (written.index law)
  Identity := written.Identity
  identity name := addresses.cell (written.identity name)

end Addresses

section Associator

open OperationReindex.DisjointAppend (rawOperation raw_layout raw_lookup)

variable {A B D AL BL DL : Type m}
  (a : Table SortLabel VarLabel Token A AL) (b : Table SortLabel VarLabel Token B BL) (d : Table SortLabel VarLabel Token D DL)

local notation "Left" => Table.append (Table.append a b) d
local notation "Right" => Table.append a (Table.append b d)

def rightOperation : (Left).RawOperation → (Right).RawOperation
  | ⟨.inl (.inl label), choice⟩ => ⟨.inl label, choice⟩
  | ⟨.inl (.inr label), choice⟩ => ⟨.inr (.inl label), choice⟩
  | ⟨.inr label, choice⟩ => ⟨.inr (.inr label), choice⟩

theorem raw_right_left (op : (Right).RawOperation) : rightOperation a b d (rawOperation a b d op) = op := by
  rcases op with ⟨first | middle | last, value⟩ <;> rfl

theorem raw_left_right (op : (Left).RawOperation) : rawOperation a b d (rightOperation a b d op) = op := by
  rcases op with ⟨(first | middle) | last, value⟩ <;> rfl

def rightName (name : Table.HeadName (Token := Token) (RootLabel := (AL ⊕ BL) ⊕ DL)) :
    Table.HeadName (Token := Token) (RootLabel := AL ⊕ (BL ⊕ DL)) := (toRight name.1, name.2)

def leftName (name : Table.HeadName (Token := Token) (RootLabel := AL ⊕ (BL ⊕ DL))) :
    Table.HeadName (Token := Token) (RootLabel := (AL ⊕ BL) ⊕ DL) := (toLeft name.1, name.2)

theorem name_left_right (name : Table.HeadName (Token := Token) (RootLabel := (AL ⊕ BL) ⊕ DL)) :
    leftName (rightName name) = name := Prod.ext (left_right name.1) rfl

theorem name_right_left (name : Table.HeadName (Token := Token) (RootLabel := AL ⊕ (BL ⊕ DL))) :
    rightName (leftName name) = name := Prod.ext (right_left name.1) rfl

/-- The whole source moves from the left association to the right. -/
def toRightAddresses : Addresses (Left) (Right) where
  name := rightName
  operation := rawOperation a b d
  layout := raw_layout a b d
  lookup label found := by
    have matchedLookup := raw_lookup a b d (rightName label)
    change (Left).rawLookup (leftName (rightName label)) = _ at matchedLookup
    rw [name_left_right] at matchedLookup
    exact matchedLookup.trans (congrArg (fun result => result.map (rawOperation a b d)) found.property)

/-- The inverse translation recovers the original selected reference. -/
def toLeftAddresses : Addresses (Right) (Left) where
  name := leftName
  operation := rightOperation a b d
  layout op := by rcases op with ⟨(first | middle) | last, value⟩ <;> rfl
  lookup label found := by
    have matchedLookup := raw_lookup a b d label
    change (Left).rawLookup (leftName label) = _ at matchedLookup
    have pulled := congrArg (fun result => result.map (rightOperation a b d)) (matchedLookup.symm.trans found.property)
    have inverse : rightOperation a b d ∘ rawOperation a b d = id := funext (raw_right_left a b d)
    rw [Option.map_map, inverse, Option.map_id] at pulled
    exact pulled

def rightBody (body : Body (J := J) (Left)) : Body (J := J) (Right) := (toRightAddresses a b d).body body
def leftBody (body : Body (J := J) (Right)) : Body (J := J) (Left) := (toLeftAddresses a b d).body body

section CheckedHeader

open OperationReindex.DisjointAppend (checked_lookup typedOperation typed_head)

variable {sorts : Names SortLabel J.Obj} (checkedA : Table.Checked sorts a) (checkedB : Table.Checked sorts b)
  (checkedD : Table.Checked sorts d)

set_option hygiene false in
local notation "LHeader" => Table.appendChecked (Table.append a b) d sorts
  (Table.appendChecked a b sorts checkedA checkedB) checkedD
set_option hygiene false in
local notation "RHeader" => Table.appendChecked a (Table.append b d) sorts
  checkedA (Table.appendChecked b d sorts checkedB checkedD)
set_option hygiene false in
local notation "LeftOp" => typedOperation a b d checkedA checkedB checkedD

def leftCheckedReference {label : Table.HeadName (RootLabel := (AL ⊕ BL) ⊕ DL) (Token := Token)}
    (ref : (RHeader).names.Reference (rightName label)) : (LHeader).names.Reference label := by
  refine ⟨LeftOp ref.val, ((LHeader).names.exact _ _).mp ?_⟩
  have known := checked_lookup a b d checkedA checkedB checkedD (rightName label)
  change (LHeader).names.lookup (leftName (rightName label)) = _ at known
  rw [name_left_right] at known
  exact known.trans (congrArg (fun table => table.map LeftOp) (((RHeader).names.exact _ _).mpr ref.property))

theorem rawOperation_checked (op : (RHeader).signature.Operation) :
    (LHeader).rawOperation (LeftOp op) = rawOperation a b d ((RHeader).rawOperation op) := by
  rcases op with ⟨first | middle | last, external⟩ <;> rfl

theorem raw_checked_reference {label : Table.HeadName (RootLabel := (AL ⊕ BL) ⊕ DL) (Token := Token)}
    (ref : (RHeader).names.Reference (rightName label)) :
    (LHeader).rawReference (leftCheckedReference a b d checkedA checkedB checkedD ref) =
      (toRightAddresses a b d).pull ((RHeader).rawReference ref) :=
  Subtype.ext (rawOperation_checked a b d checkedA checkedB checkedD ref.val)

private theorem layout_from_checked (op : (RHeader).signature.Operation) :
    (Left).rawLayout ((LHeader).rawOperation (LeftOp op)) = (Right).rawLayout ((RHeader).rawOperation op) :=
  (congrArg (Left).rawLayout (rawOperation_checked a b d checkedA checkedB checkedD op)).trans
    (raw_layout a b d ((RHeader).rawOperation op))

def leftCheckedSlot (op : (RHeader).signature.Operation) (slot : ((RHeader).signature.head op).inputs.scope.Variable) :
    ((LHeader).signature.head (LeftOp op)).inputs.scope.Variable :=
  cast (congrArg (fun head => head.inputs.scope.Variable)
    (typed_head a b d checkedA checkedB checkedD op).symm) slot

private theorem decode_same {L₁ L₂ : Layout.{m}} {A₁ A₂ : Arity J}
    (layout : L₁ = L₂) (arity : A₁ = A₂)
    (first : Layout.Fits J L₁ A₁) (next : Layout.Fits J L₂ A₂) (slot : A₂.scope.Variable) :
    HEq (first.decode (cast (congrArg (fun arity => arity.scope.Variable) arity.symm) slot)) (next.decode slot) := by
  cases layout
  cases arity
  have exactFit : first = next := Subsingleton.elim _ _
  cases exactFit
  rfl

theorem checked_slots (op : (RHeader).signature.Operation) (slot : ((RHeader).signature.head op).inputs.scope.Variable) :
    HEq (((LHeader).inputFit (LeftOp op)).decode (leftCheckedSlot a b d checkedA checkedB checkedD op slot))
      (((RHeader).inputFit op).decode slot) :=
  decode_same (layout_from_checked a b d checkedA checkedB checkedD op)
    (congrArg (fun head => head.inputs) (typed_head a b d checkedA checkedB checkedD op))
    ((LHeader).inputFit (LeftOp op)) ((RHeader).inputFit op) slot

def namedTerm : DeclarativeRaw.Named.Raw VarLabel (LHeader).names → DeclarativeRaw.Named.Raw VarLabel (RHeader).names
  | .var name => .var name
  | .restrict d e face body => .restrict d e face (namedTerm body)
  | .project i k arrow body => .project i k arrow (namedTerm body)
  | .call name children => .call (rightName name) fun ref slot =>
    namedTerm (children (leftCheckedReference a b d checkedA checkedB checkedD ref)
      (leftCheckedSlot a b d checkedA checkedB checkedD ref.val slot))

private theorem same_argument {Index : Type m} {Slots : Index → Type m} {Value : Type (m+1)}
    (args : ∀ ref, Slots ref → Value) {first next : Index} {u : Slots first} {v : Slots next}
    (addresses : first = next) (slots : HEq u v) : args first u = args next v := by
  cases addresses
  cases slots
  rfl

/-- The printed term can be renamed before or after actual profile
    lowering. The equality uses checked name and slot resolution. -/
theorem lower_term (value : Term (J := J) (Left)) :
    ((toRightAddresses a b d).term value).lower (RHeader) =
      namedTerm a b d checkedA checkedB checkedD (value.lower (LHeader)) := by
  induction value with
  | var _ => rfl
  | restrict d e face _ ih => exact congrArg (DeclarativeRaw.Named.Raw.restrict d e face) ih
  | project i k arrow _ ih => exact congrArg (DeclarativeRaw.Named.Raw.project i k arrow) ih
  | @call name children ih =>
    apply congrArg (DeclarativeRaw.Named.Raw.call (rightName name))
    funext ref slot
    let before := leftCheckedReference a b d checkedA checkedB checkedD ref
    let original := (LHeader).rawReference before
    let next := (RHeader).rawReference ref
    let position := ((RHeader).inputFit ref.val).decode slot
    let pulled := (toRightAddresses a b d).slot next position
    let earlier := ((LHeader).inputFit before.val).decode (leftCheckedSlot a b d checkedA checkedB checkedD ref.val slot)
    have coords : HEq pulled earlier :=
      (cast_heq _ position).trans (checked_slots a b d checkedA checkedB checkedD ref.val slot).symm
    have argEq : children ((toRightAddresses a b d).pull next) pulled = children original earlier :=
      same_argument children (raw_checked_reference a b d checkedA checkedB checkedD ref).symm coords
    exact (congrArg (fun child => ((toRightAddresses a b d).term child).lower (RHeader)) argEq).trans
      (ih original earlier)

section Telescopes

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named.Assembly (collect collect_exact collect_of_exact)

variable (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

def namedIndex {arity : Arity J} {sort : J.Obj} {cube : Nat}
    (written : DeclarativeRaw.Named.IndexDecl VarLabel (LHeader).names arity sort cube) :
    DeclarativeRaw.Named.IndexDecl VarLabel (RHeader).names arity sort cube :=
  ⟨written.parent, written.dimension, written.arrow, written.face,
    namedTerm a b d checkedA checkedB checkedD written.expected⟩

def namedTelescope : ∀ {arity : Arity J}, DeclarativeRaw.Named.Telescope VarLabel (LHeader).names arity →
    DeclarativeRaw.Named.Telescope VarLabel (RHeader).names arity
  | _, .empty => .empty
  | _, .extend earlier names fields => .extend (namedTelescope earlier) names fun place =>
    (fields place).map (namedIndex a b d checkedA checkedB checkedD)

theorem lower_index {arity : Arity J} (sort : J.Obj) (cube : Nat) (written : Index (J := J) (Left)) :
    ((toRightAddresses a b d).index written).lower (arity := arity) (RHeader) sortEq sort cube =
      (written.lower (arity := arity) (LHeader) sortEq sort cube).map (namedIndex a b d checkedA checkedB checkedD) := by
  unfold Index.lower
  dsimp only [Addresses.index]
  rw [lower_term]
  cases written.observe.check sortEq sort cube <;> rfl

/-- A successfully lowered dependent table replays every computed
    index and every unoccupied field under the reassociated headers. -/
theorem lower_telescope_replay (complete : solver.Complete) {layout : Layout.{m}} {arity : Arity J}
    (fits : Layout.Fits J layout arity) (body : Domains (J := J) (Left) layout)
    (read : DeclarativeRaw.Named.Telescope VarLabel (LHeader).names arity)
    (accepted : Domains.lower (LHeader) sortEq solver fits body = some read) :
    Domains.lower (RHeader) sortEq solver fits ((toRightAddresses a b d).domains body) =
      some (namedTelescope a b d checkedA checkedB checkedD read) := by
  induction fits with
  | empty =>
    cases body
    cases Option.some.inj accepted
    rfl
  | @extend layout arity I sort cube earlier ih =>
    cases body with
    | extend before names fields =>
      rw [Domains.lower] at accepted
      change (Domains.lower (LHeader) sortEq solver earlier before).bind _ = some read at accepted
      obtain ⟨beforeRead, beforeAccepted, outer⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨values, supplied, output⟩ := Option.bind_eq_some_iff.mp outer
      have exactIndex := collect_exact solver supplied
      have acceptedShape : read = .extend beforeRead (earlier.bindings names) values := (Option.some.inj output).symm
      subst read
      apply Domains.lower_extend_replay (RHeader) sortEq solver complete earlier _ names _ _
        (ih before beforeRead beforeAccepted)
        (fun slot => (values slot).map (namedIndex a b d checkedA checkedB checkedD))
      intro slot
      have selected := exactIndex slot
      cases field : fields slot with
      | none =>
        have agreement : values slot = none := (Option.some.inj (by simpa only [field] using selected)).symm
        simp only [agreement, Option.map_none]
      | some index =>
        have observed : ((index.lower (LHeader) sortEq (sort slot) (cube slot)).map some) = some (values slot) := by
          simpa only [field] using selected
        obtain ⟨typed, observed, valuesEq⟩ := Option.map_eq_some_iff.mp observed
        rw [← valuesEq]
        simp only [Option.map_some, lower_index, observed]

end Telescopes

section Laws

def namedBindings {label : Table.HeadName (RootLabel := (AL ⊕ BL) ⊕ DL) (Token := Token)}
    (old : ∀ ref : (LHeader).names.Reference label, Names VarLabel ((LHeader).signature.head ref.val).inputs.scope.Variable)
    (ref : (RHeader).names.Reference (rightName label)) : Names VarLabel ((RHeader).signature.head ref.val).inputs.scope.Variable :=
  cast (congrArg (fun head => Names VarLabel head.inputs.scope.Variable) (typed_head a b d checkedA checkedB checkedD ref.val))
    (old (leftCheckedReference a b d checkedA checkedB checkedD ref))

private theorem bindings_agree {L₁ L₂ : Layout.{m}} {A₁ A₂ : Arity J}
    (layout : L₁ = L₂) (arity : A₁ = A₂)
    (first : Layout.Fits J L₁ A₁) (next : Layout.Fits J L₂ A₂)
    {old : Names VarLabel L₁.Slot} {new : Names VarLabel L₂.Slot} (agree : HEq old new) :
    next.bindings new = cast (congrArg (fun shape => Names VarLabel shape.scope.Variable) arity) (first.bindings old) := by
  cases layout
  cases arity
  cases agree
  cases Subsingleton.elim first next
  rfl

private theorem dependent_heq {A : Type m} {B : A → Type m} (value : ∀ x, B x)
    {old new : A} (same : old = new) : HEq (value old) (value new) := by
  cases same
  rfl

private theorem reassociated_bindings {label : Table.HeadName (RootLabel := (AL ⊕ BL) ⊕ DL) (Token := Token)}
    (names : ∀ ref : (Left).RawReference label, Names VarLabel ((Left).rawLayout ref.val).Slot)
    (ref : (RHeader).names.Reference (rightName label)) :
    ((RHeader).inputFit ref.val).bindings ((toRightAddresses a b d).names names ((RHeader).rawReference ref)) =
      namedBindings a b d checkedA checkedB checkedD
        (fun ref => ((LHeader).inputFit ref.val).bindings (names ((LHeader).rawReference ref))) ref := by
  let found := (RHeader).rawReference ref
  have sameRef := raw_checked_reference a b d checkedA checkedB checkedD ref
  have sameNames : HEq (names ((LHeader).rawReference (leftCheckedReference a b d checkedA checkedB checkedD ref)))
      (names ((toRightAddresses a b d).pull found)) := dependent_heq names sameRef
  have retained := sameNames.trans (cast_heq
    (congrArg (fun layout => Names VarLabel layout.Slot) ((toRightAddresses a b d).layout found.val))
    (names ((toRightAddresses a b d).pull found))).symm
  exact bindings_agree (layout_from_checked a b d checkedA checkedB checkedD ref.val)
    (congrArg (fun head => head.inputs) (typed_head a b d checkedA checkedB checkedD ref.val))
    ((LHeader).inputFit (LeftOp ref.val)) ((RHeader).inputFit ref.val) retained

def namedCell {dimension : Nat} (written : DeclarativeRaw.Named.Cell VarLabel (LHeader).names dimension) :
    DeclarativeRaw.Named.Cell VarLabel (RHeader).names dimension where
  subject := rightName written.subject
  names := namedBindings a b d checkedA checkedB checkedD written.names
  endpoint ref side := namedTerm a b d checkedA checkedB checkedD
    (written.endpoint (leftCheckedReference a b d checkedA checkedB checkedD ref) side)

/-- Both endpoints of each written cell lower at the same retained
    reference and with the same variable names. -/
theorem lower_cell (written : Cell (J := J) (Left)) :
    ((toRightAddresses a b d).cell written).lower (RHeader) =
      namedCell a b d checkedA checkedB checkedD (written.lower (LHeader)) := by
  have namesEq := funext (reassociated_bindings a b d checkedA checkedB checkedD written.names)
  have endsEq : ∀ ref : (RHeader).names.Reference (rightName written.subject), ∀ side,
      (((toRightAddresses a b d).term (written.endpoint ((toRightAddresses a b d).pull ((RHeader).rawReference ref)) side))).lower (RHeader) =
        namedTerm a b d checkedA checkedB checkedD
          ((written.endpoint ((LHeader).rawReference (leftCheckedReference a b d checkedA checkedB checkedD ref)) side).lower (LHeader)) := by
    intro ref side
    rw [lower_term]
    exact congrArg (fun reference => namedTerm a b d checkedA checkedB checkedD ((written.endpoint reference side).lower (LHeader)))
      (raw_checked_reference a b d checkedA checkedB checkedD ref).symm
  exact (congrArg (fun names => DeclarativeRaw.Named.Cell.mk (rightName written.subject) names _) namesEq).trans
    (congrArg (DeclarativeRaw.Named.Cell.mk (rightName written.subject) _) (funext fun ref => funext (endsEq ref)))

open BoundSides (CubeSub)

def namedEquation {i e} (written : DeclarativeRaw.Named.Equation VarLabel (LHeader).names i e) :
    DeclarativeRaw.Named.Equation VarLabel (RHeader).names i e where
  subject := rightName written.subject
  face ref := cast (congrArg (fun head => CubeSub head.cube e) (typed_head a b d checkedA checkedB checkedD ref.val))
    (written.face (leftCheckedReference a b d checkedA checkedB checkedD ref))
  arrow ref := cast (congrArg (fun head => J.Hom head.sort i) (typed_head a b d checkedA checkedB checkedD ref.val))
    (written.arrow (leftCheckedReference a b d checkedA checkedB checkedD ref))
  names := namedBindings a b d checkedA checkedB checkedD written.names
  rhs ref := namedTerm a b d checkedA checkedB checkedD
    (written.rhs (leftCheckedReference a b d checkedA checkedB checkedD ref))

private theorem unique_reference {Label Op : Type m} (lookup : Names Label Op) {label}
    (first next : lookup.Reference label) : first = next :=
  Subtype.ext (Option.some.inj (((lookup.exact _ _).mpr first.property).symm.trans
    ((lookup.exact _ _).mpr next.property)))

private noncomputable def observedEquation {Root RootLabel : Type m}
    {table : Table SortLabel VarLabel Token Root RootLabel} {i e} (header : Table.Checked sorts table)
    (raw : Equation (J := J) table i e) (chosen : header.names.Reference raw.subject)
    (fits : raw.observe.Checked (header.signature.head chosen.val).sort (header.signature.head chosen.val).cube) :
    DeclarativeRaw.Named.Equation VarLabel header.names i e where
  subject := raw.subject
  face ref := congrArg (fun op => (header.signature.head op).cube)
    (congrArg Subtype.val (unique_reference header.names chosen ref)) ▸ fits.restrict
  arrow ref := congrArg (fun op => (header.signature.head op).sort)
    (congrArg Subtype.val (unique_reference header.names chosen ref)) ▸ fits.project
  names ref := (header.inputFit ref.val).bindings (raw.names (header.rawReference ref))
  rhs ref := (raw.rhs (header.rawReference ref)).lower header

private theorem observedEquation_lower {Root RootLabel : Type m}
    {table : Table SortLabel VarLabel Token Root RootLabel} {i e} (header : Table.Checked sorts table)
    (raw : Equation (J := J) table i e) (chosen : header.names.Reference raw.subject)
    (fits : raw.observe.Checked (header.signature.head chosen.val).sort (header.signature.head chosen.val).cube)
    (sortEq : DecidableEq J.Obj) : raw.lower header sortEq = some (observedEquation header raw chosen fits) := by
  unfold Equation.lower
  rw [header.names.read_exact chosen]
  change (raw.observe.check sortEq _ _).map _ = _
  rw [raw.observe.check_replay sortEq fits]
  rfl

private theorem face_agree {i e} {observation : Observation J i e} {si sj ci cj}
    (left : observation.Checked si ci) (right : observation.Checked sj cj) (same : ci = cj) :
    cast (congrArg (fun cube => CubeSub cube e) same) left.restrict = right.restrict := by
  cases same
  rfl

private theorem arrow_agree {i e} {observation : Observation J i e} {si sj ci cj}
    (left : observation.Checked si ci) (right : observation.Checked sj cj) (same : si = sj) :
    cast (congrArg (fun sort => J.Hom sort i) same) left.project = right.project := by
  cases same
  rfl

private theorem equation_fields {sig : Signature J} {Label : Type m} {heads : Names Label sig.Operation}
    {label : Label} {i : J.Obj} {e : Nat}
    {ft gt : ∀ ref : heads.Reference label, CubeSub (sig.head ref.val).cube e}
    {fa ga : ∀ ref : heads.Reference label, J.Hom (sig.head ref.val).sort i}
    {fn gn : ∀ ref : heads.Reference label, Names VarLabel (sig.head ref.val).inputs.scope.Variable}
    {fb gb : heads.Reference label → DeclarativeRaw.Named.Raw VarLabel heads}
    (face : ft = gt) (arrow : fa = ga) (names : fn = gn) (rhs : fb = gb) :
    (DeclarativeRaw.Named.Equation.mk label ft fa fn fb) = DeclarativeRaw.Named.Equation.mk label gt ga gn gb := by
  cases face
  cases arrow
  cases names
  cases rhs
  rfl

/-- Successful law lowering replays on the reassociated subject with
    the exact face, projection and bound right-hand expression. -/
theorem lower_equation_replay (sortEq : DecidableEq J.Obj) {i e} (raw : Equation (J := J) (Left) i e)
    (found : DeclarativeRaw.Named.Equation VarLabel (LHeader).names i e) (read : raw.lower (LHeader) sortEq = some found) :
    ((toRightAddresses a b d).equation raw).lower (RHeader) sortEq = some (namedEquation a b d checkedA checkedB checkedD found) := by
  have extract := read
  unfold Equation.lower at extract
  cases picked : (LHeader).names.read raw.subject with
  | none => rw [picked] at extract; cases extract
  | some first =>
    rw [picked] at extract
    obtain ⟨fit, _, result⟩ := Option.map_eq_some_iff.mp extract
    have located := checked_lookup a b d checkedA checkedB checkedD (rightName raw.subject)
    change (LHeader).names.lookup (leftName (rightName raw.subject)) = _ at located
    rw [name_left_right, ((LHeader).names.exact _ _).mpr first.property] at located
    obtain ⟨laterOp, hasName, _⟩ := Option.map_eq_some_iff.mp located.symm
    let later : (RHeader).names.Reference (rightName raw.subject) := ⟨laterOp, ((RHeader).names.exact _ _).mp hasName⟩
    let earlier := leftCheckedReference a b d checkedA checkedB checkedD later
    have same : first = earlier := unique_reference (LHeader).names first earlier
    subst first
    have exactFound := Option.some.inj (read.symm.trans (observedEquation_lower (LHeader) raw earlier fit sortEq))
    let hHead := typed_head a b d checkedA checkedB checkedD later.val
    let fitsAfter : raw.observe.Checked ((RHeader).signature.head later.val).sort ((RHeader).signature.head later.val).cube :=
      ⟨fit.originEq.trans (congrArg (fun head => head.sort) hHead), fit.degreeEq.trans (congrArg (fun head => head.cube) hHead)⟩
    refine (observedEquation_lower (RHeader) ((toRightAddresses a b d).equation raw) later fitsAfter sortEq).trans ?_
    rw [exactFound]
    apply congrArg some
    apply equation_fields
    · funext ref
      have same := unique_reference (RHeader).names later ref
      cases same
      exact (face_agree fit fitsAfter (congrArg (fun head => head.cube) hHead)).symm
    · funext ref
      have same := unique_reference (RHeader).names later ref
      cases same
      exact (arrow_agree fit fitsAfter (congrArg (fun head => head.sort) hHead)).symm
    · exact funext (reassociated_bindings a b d checkedA checkedB checkedD raw.names)
    · funext ref
      refine (lower_term a b d checkedA checkedB checkedD _).trans ?_
      exact congrArg (fun read => namedTerm a b d checkedA checkedB checkedD ((raw.rhs read).lower (LHeader)))
        (raw_checked_reference a b d checkedA checkedB checkedD ref).symm

end Laws

section WholeBody

open DeclarativeRaw (Assembly)

variable (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

def namedSource (source : DeclarativeRaw.Named.Source VarLabel (LHeader).names) :
    DeclarativeRaw.Named.Source VarLabel (RHeader).names where
  arguments op := cast (congrArg (DeclarativeRaw.Named.Telescope VarLabel (RHeader).names)
    (congrArg (fun head => head.inputs) (typed_head a b d checkedA checkedB checkedD op)))
    (namedTelescope a b d checkedA checkedB checkedD (source.arguments (LeftOp op)))
  IndexLaw := source.IndexLaw
  index rule := namedEquation a b d checkedA checkedB checkedD (source.index rule)
  Identity := source.Identity
  dimension := source.dimension
  identity name := namedCell a b d checkedA checkedB checkedD (source.identity name)

private theorem align_domain_transports (body : Body (J := J) (Left)) {first next : (Left).RawOperation}
    (same : first = next) {layout : Layout.{m}}
    (leftLayout : (Left).rawLayout first = layout) (rightLayout : (Left).rawLayout next = layout) :
    cast (congrArg (Domains (J := J) (Right)) leftLayout) ((toRightAddresses a b d).domains (body.arguments first)) =
      cast (congrArg (Domains (J := J) (Right)) rightLayout) ((toRightAddresses a b d).domains (body.arguments next)) := by
  cases same
  rfl

private theorem lower_telescope_retag (complete : solver.Complete) {L₁ L₂ : Layout.{m}} {A₁ A₂ : Arity J}
    (sameLayout : L₁ = L₂) (sameArity : A₁ = A₂) (first : Layout.Fits J L₁ A₁) (next : Layout.Fits J L₂ A₂)
    (body : Domains (J := J) (Left) L₁) (read : DeclarativeRaw.Named.Telescope VarLabel (LHeader).names A₁)
    (checked : Domains.lower (LHeader) sortEq solver first body = some read) :
    Domains.lower (RHeader) sortEq solver next
      (cast (congrArg (Domains (J := J) (Right)) sameLayout) ((toRightAddresses a b d).domains body)) =
      some (cast (congrArg (DeclarativeRaw.Named.Telescope VarLabel (RHeader).names) sameArity)
        (namedTelescope a b d checkedA checkedB checkedD read)) := by
  cases sameLayout
  cases sameArity
  cases Subsingleton.elim first next
  exact lower_telescope_replay a b d checkedA checkedB checkedD sortEq solver complete first body read checked

private theorem lower_body_argument (complete : solver.Complete) (body : Body (J := J) (Left))
    (op : (RHeader).signature.Operation)
    (read : DeclarativeRaw.Named.Telescope VarLabel (LHeader).names ((LHeader).signature.head (LeftOp op)).inputs)
    (checked : Domains.lower (LHeader) sortEq solver ((LHeader).inputFit (LeftOp op))
      (body.arguments ((LHeader).rawOperation (LeftOp op))) = some read) :
    Domains.lower (RHeader) sortEq solver ((RHeader).inputFit op)
      ((rightBody a b d body).arguments ((RHeader).rawOperation op)) =
      some (cast (congrArg (DeclarativeRaw.Named.Telescope VarLabel (RHeader).names)
        (congrArg (fun head => head.inputs) (typed_head a b d checkedA checkedB checkedD op)))
        (namedTelescope a b d checkedA checkedB checkedD read)) := by
  have agrees := align_domain_transports a b d body (rawOperation_checked a b d checkedA checkedB checkedD op).symm
    (raw_layout a b d ((RHeader).rawOperation op)) (layout_from_checked a b d checkedA checkedB checkedD op)
  refine (congrArg (Domains.lower (RHeader) sortEq solver ((RHeader).inputFit op)) agrees).trans ?_
  exact lower_telescope_retag a b d checkedA checkedB checkedD sortEq solver complete
    (layout_from_checked a b d checkedA checkedB checkedD op)
    (congrArg (fun head => head.inputs) (typed_head a b d checkedA checkedB checkedD op))
    ((LHeader).inputFit (LeftOp op)) ((RHeader).inputFit op) _ read checked

/-- The whole successful independent body lowering commutes with
    reassociation, including the complete telescope and law tables. -/
theorem lower_body_replay (complete : solver.Complete) (body : Body (J := J) (Left))
    (found : DeclarativeRaw.Named.Source VarLabel (LHeader).names)
    (accepted : body.lower (LHeader) sortEq solver = some found) :
    (rightBody a b d body).lower (RHeader) sortEq solver = some (namedSource a b d checkedA checkedB checkedD found) := by
  obtain ⟨args, laws, argsRead, lawsRead, exactSource⟩ := body.lower_exact (LHeader) sortEq solver accepted
  subst found
  let newArgs := fun op : (RHeader).signature.Operation =>
    cast (congrArg (DeclarativeRaw.Named.Telescope VarLabel (RHeader).names)
      (congrArg (fun head => head.inputs) (typed_head a b d checkedA checkedB checkedD op)))
      (namedTelescope a b d checkedA checkedB checkedD (args (LeftOp op)))
  let newLaws := fun address : (i : J.Obj) × (e : Nat) × body.IndexLaw i e =>
    namedEquation a b d checkedA checkedB checkedD (laws address)
  refine ((rightBody a b d body).lower_replay (RHeader) sortEq solver complete newArgs newLaws
    (fun op => lower_body_argument a b d checkedA checkedB checkedD sortEq solver complete body op _ (argsRead (LeftOp op)))
    (fun address => lower_equation_replay a b d checkedA checkedB checkedD sortEq (body.index address.2.2) _
      (lawsRead address))).trans ?_
  apply congrArg some
  have cells := funext fun name : body.Identity => lower_cell a b d checkedA checkedB checkedD (body.identity name)
  exact congrArg (fun identities => DeclarativeRaw.Named.Source.mk newArgs body.IndexLaw (fun {i e} law => newLaws ⟨i,e,law⟩)
    body.Identity (fun name => (body.identity name).dimension) identities) cells

end WholeBody

end CheckedHeader

end Associator

end BodyReassociation

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.BodyReassociation
open OperationReindex.DisjointAppend (rawOperation)
open DeclarativeRaw.Named (Names)
universe m
variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token A B D AL BL DL : Type m}
  {a : Table SortLabel VarLabel Token A AL} {b : Table SortLabel VarLabel Token B BL}
  {d : Table SortLabel VarLabel Token D DL}

namespace Addresses

def identity (table : Table SortLabel VarLabel Token A AL) : Addresses table table where
  name := id
  operation := id
  layout _ := rfl
  lookup _ ref := ref.property

def thenMap (first : Addresses a b) (next : Addresses b d) : Addresses a d where
  name := next.name ∘ first.name
  operation := first.operation ∘ next.operation
  layout op := (first.layout (next.operation op)).trans (next.layout op)
  lookup _ ref := (first.pull (next.pull ref)).property

theorem ext_maps {first next : Addresses a b}
    (sameName : first.name = next.name) (sameOperation : first.operation = next.operation) : first = next := by
  cases first
  cases next
  cases sameName
  cases sameOperation
  rfl

theorem term_identity (value : Term (J := J) a) : (identity a).term value = value := by
  induction value with
  | var _ => rfl
  | restrict d e face _ ih => exact congrArg (Term.restrict d e face) ih
  | project i k arrow _ ih => exact congrArg (Term.project i k arrow) ih
  | @call label args ih =>
    exact congrArg (Term.call label) (funext fun ref => funext (ih ref))

theorem term_then (first : Addresses a b) (next : Addresses b d) (value : Term (J := J) a) :
    next.term (first.term value) = (thenMap first next).term value := by
  induction value with
  | var _ => rfl
  | restrict d e face _ ih => exact congrArg (Term.restrict d e face) ih
  | project i k arrow _ ih => exact congrArg (Term.project i k arrow) ih
  | @call label args ih =>
    apply congrArg (Term.call (next.name (first.name label)))
    funext ref slot
    let middle := next.pull ref
    let original := first.pull middle
    have same : first.slot middle (next.slot ref slot) = (thenMap first next).slot ref slot :=
      eq_of_heq ((cast_heq _ (next.slot ref slot)).trans ((cast_heq _ slot).trans (cast_heq _ slot).symm))
    exact (ih original (first.slot middle (next.slot ref slot))).trans
      (congrArg (fun input => (thenMap first next).term (args original input)) same)

theorem domains_identity {layout : Layout.{m}} (value : Domains (J := J) a layout) :
    (identity a).domains value = value := by
  induction value with
  | empty => rfl
  | extend earlier names fields ih =>
    change Domains.extend ((identity a).domains earlier) names _ = Domains.extend earlier names fields
    rw [ih]
    apply congrArg (Domains.extend earlier names)
    funext slot
    cases fields slot with
    | none => rfl
    | some idx =>
      exact congrArg some (congrArg (Index.mk idx.parent idx.dimension idx.observe) (term_identity idx.expected))

theorem domains_then (first : Addresses a b) (next : Addresses b d)
    {layout : Layout.{m}} (value : Domains (J := J) a layout) :
    next.domains (first.domains value) = (thenMap first next).domains value := by
  induction value with
  | empty => rfl
  | extend earlier names fields ih =>
    change Domains.extend (next.domains (first.domains earlier)) names _ =
      Domains.extend ((thenMap first next).domains earlier) names _
    rw [ih]
    apply congrArg (Domains.extend _ names)
    funext slot
    cases found : fields slot with
    | none => simp only [found, Option.map_none]
    | some idx =>
      simpa only [found, Option.map_some, index] using
        congrArg some (congrArg (Index.mk idx.parent idx.dimension idx.observe) (term_then first next idx.expected))

theorem names_then (first : Addresses a b) (next : Addresses b d)
    {label : Table.HeadName (RootLabel := AL) (Token := Token)}
    (bindings : ∀ ref : a.RawReference label, Names VarLabel (a.rawLayout ref.val).Slot)
    (ref : d.RawReference (next.name (first.name label))) :
    next.names (first.names bindings) ref = (thenMap first next).names bindings ref :=
  eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))

theorem equation_identity {i e} (value : Equation (J := J) a i e) : (identity a).equation value = value := by
  cases value with
  | mk label observed names rhs =>
    exact congrArg (Equation.mk label observed names) (funext fun ref => term_identity (rhs ref))

theorem equation_then {i e} (first : Addresses a b) (next : Addresses b d) (value : Equation (J := J) a i e) :
    next.equation (first.equation value) = (thenMap first next).equation value := by
  cases value with
  | mk label observed names rhs =>
    have namesEq := funext (names_then first next names)
    have rhsEq := funext fun ref : d.RawReference (next.name (first.name label)) =>
      term_then first next (rhs (first.pull (next.pull ref)))
    exact (congrArg (fun names => Equation.mk (next.name (first.name label)) observed names _) namesEq).trans
      (congrArg (Equation.mk (next.name (first.name label)) observed _) rhsEq)

theorem cell_identity (value : Cell (J := J) a) : (identity a).cell value = value := by
  cases value with
  | mk label dimension names body =>
    exact congrArg (Cell.mk label dimension names) (funext fun ref => funext fun side => term_identity (body ref side))

theorem cell_then (first : Addresses a b) (next : Addresses b d) (value : Cell (J := J) a) :
    next.cell (first.cell value) = (thenMap first next).cell value := by
  cases value with
  | mk label dimension names body =>
    have namesEq := funext (names_then first next names)
    have endsEq := funext fun ref : d.RawReference (next.name (first.name label)) =>
      funext fun side => term_then first next (body (first.pull (next.pull ref)) side)
    exact (congrArg (fun names => Cell.mk (next.name (first.name label)) dimension names _) namesEq).trans
      (congrArg (Cell.mk (next.name (first.name label)) dimension _) endsEq)

private theorem domains_transport (next : Addresses b d) {before after : Layout.{m}} (same : before = after)
    (telescope : Domains (J := J) b before) :
    next.domains (cast (congrArg (Domains (J := J) b) same) telescope) =
      cast (congrArg (Domains (J := J) d) same) (next.domains telescope) := by
  cases same
  rfl

theorem body_identity (value : Body (J := J) a) : (identity a).body value = value := by
  cases value with
  | mk args I indexed H identityCells =>
    have domainsEq := funext fun op => domains_identity (args op)
    have indexEq : (fun {i : J.Obj} {e : Nat} (law : I i e) => (identity a).equation (indexed law)) = @indexed :=
      funext fun i => funext fun e => funext fun law => equation_identity (indexed law)
    have cellsEq := funext fun name => cell_identity (identityCells name)
    unfold body
    dsimp only [identity, id_eq]
    exact (congrArg (fun args => Body.mk args I _ H _) domainsEq).trans
      ((congrArg (fun laws => Body.mk args I laws H _) indexEq).trans
       (congrArg (Body.mk args I indexed H) cellsEq))

theorem body_then (first : Addresses a b) (next : Addresses b d) (value : Body (J := J) a) :
    next.body (first.body value) = (thenMap first next).body value := by
  cases value with
  | mk args I indexed H identityCells =>
    have domainsEq : ∀ op, (next.body (first.body ⟨args, I, indexed, H, identityCells⟩)).arguments op =
        ((thenMap first next).body ⟨args, I, indexed, H, identityCells⟩).arguments op := by
      intro op
      let inner := first.layout (next.operation op)
      let outer := next.layout op
      dsimp only [body]
      rw [domains_transport next inner, domains_then first next]
      exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
    have indexEq :
      (fun {i : J.Obj} {e : Nat} (law : I i e) => next.equation (first.equation (indexed law))) =
        (fun {i : J.Obj} {e : Nat} (law : I i e) => (thenMap first next).equation (indexed law)) :=
      funext fun i => funext fun e => funext fun law => equation_then first next (indexed law)
    have cellsEq := funext fun name => cell_then first next (identityCells name)
    let movedArgs := ((thenMap first next).body ⟨args, I, indexed, H, identityCells⟩).arguments
    exact (congrArg (fun args => Body.mk args I _ H _) (funext domainsEq)).trans
      ((congrArg (fun laws => Body.mk movedArgs I laws H _) indexEq).trans
        (congrArg (fun cells => Body.mk movedArgs I (fun rule => (thenMap first next).equation (indexed rule)) H cells) cellsEq))

end Addresses

variable (a b d)

private theorem left_address_roundtrip :
    Addresses.thenMap (toRightAddresses a b d) (toLeftAddresses a b d) = Addresses.identity ((a.append b).append d) :=
  Addresses.ext_maps (funext name_left_right) (funext (raw_left_right a b d))

private theorem right_address_roundtrip :
    Addresses.thenMap (toLeftAddresses a b d) (toRightAddresses a b d) = Addresses.identity (a.append (b.append d)) :=
  Addresses.ext_maps (funext name_right_left) (funext (raw_right_left a b d))

/-- Reassociation and its inverse recover every raw term and operand. -/
theorem left_right_term (value : Term (J := J) ((a.append b).append d)) :
    (toLeftAddresses a b d).term ((toRightAddresses a b d).term value) = value := by
  rw [Addresses.term_then, left_address_roundtrip, Addresses.term_identity]

theorem right_left_term (value : Term (J := J) (a.append (b.append d))) :
    (toRightAddresses a b d).term ((toLeftAddresses a b d).term value) = value := by
  rw [Addresses.term_then, right_address_roundtrip, Addresses.term_identity]

/-- The two raw transports are inverse on entire written bodies,
    including every dependent field, law and endpoint. -/
theorem left_right_body (value : Body (J := J) ((a.append b).append d)) :
    leftBody a b d (rightBody a b d value) = value := by
  unfold leftBody rightBody
  rw [Addresses.body_then, left_address_roundtrip, Addresses.body_identity]

theorem right_left_body (value : Body (J := J) (a.append (b.append d))) :
    rightBody a b d (leftBody a b d value) = value := by
  unfold leftBody rightBody
  rw [Addresses.body_then, right_address_roundtrip, Addresses.body_identity]

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.BodyReassociation
