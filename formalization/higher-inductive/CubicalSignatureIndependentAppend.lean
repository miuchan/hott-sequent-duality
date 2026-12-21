import CubicalSignatureIndependentSource
import CubicalSignaturePositiveAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler

open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  (old : Table SortLabel VarLabel Token Old OldLabel)
  (new : Table SortLabel VarLabel Token New NewLabel)

namespace Table

private def sumNames {Label L R Other : Type m} (first : Names Label L) (next : Names Other R) :
    Names (Label ⊕ Other) (L ⊕ R) where
  lookup
    | .inl name => (first.lookup name).map Sum.inl
    | .inr name => (next.lookup name).map Sum.inr
  denotes
    | .inl x, .inl y => first.denotes x y
    | .inr x, .inr y => next.denotes x y
    | _, _ => False
  exact token address := by
    cases token <;> cases address <;> simp [Option.map_eq_some_iff, ← first.exact, ← next.exact]

/-- Disjoint union creates a fresh namespace for the newly written
    constructor table and retains every earlier declaration verbatim. -/
def append : Table SortLabel VarLabel Token (Old ⊕ New) (OldLabel ⊕ NewLabel) where
  names := sumNames old.names new.names
  declare := Sum.elim old.declare new.declare

def oldName (name : HeadName (RootLabel := OldLabel) (Token := Token)) :
    HeadName (RootLabel := OldLabel ⊕ NewLabel) (Token := Token) := (.inl name.1, name.2)

def newName (name : HeadName (RootLabel := NewLabel) (Token := Token)) :
    HeadName (RootLabel := OldLabel ⊕ NewLabel) (Token := Token) := (.inr name.1, name.2)

def oldRaw (op : old.RawOperation) : (append old new).RawOperation := ⟨Sum.inl op.1, op.2⟩

def newRaw (op : new.RawOperation) : (append old new).RawOperation := ⟨Sum.inr op.1, op.2⟩

theorem old_layout (op : old.RawOperation) :
    (append old new).rawLayout (oldRaw old new op) = old.rawLayout op := rfl

theorem new_layout (op : new.RawOperation) :
    (append old new).rawLayout (newRaw old new op) = new.rawLayout op := rfl

theorem lookup_old_raw (name : HeadName (RootLabel := OldLabel) (Token := Token)) :
    (append old new).rawLookup (oldName name) = (old.rawLookup name).map (oldRaw old new) := by
  change ((old.names.lookup name.1).map (Sum.inl)).bind (fun root =>
    (((append old new).declare root).readChoice name.2).map (Sigma.mk root)) =
      ((old.names.lookup name.1).bind (fun root =>
        ((old.declare root).readChoice name.2).map (Sigma.mk root))).map (oldRaw old new)
  cases old.names.lookup name.1 with
  | none => rfl
  | some root =>
    change ((old.declare root).readChoice name.2).map (fun slot => oldRaw old new ⟨root,slot⟩) =
      (((old.declare root).readChoice name.2).map (Sigma.mk root)).map (oldRaw old new)
    rw [Option.map_map]
    rfl

theorem lookup_new_raw (name : HeadName (RootLabel := NewLabel) (Token := Token)) :
    (append old new).rawLookup (newName name) = (new.rawLookup name).map (newRaw old new) := by
  change ((new.names.lookup name.1).map (Sum.inr)).bind (fun root =>
    (((append old new).declare root).readChoice name.2).map (Sigma.mk root)) =
      ((new.names.lookup name.1).bind (fun root =>
        ((new.declare root).readChoice name.2).map (Sigma.mk root))).map (newRaw old new)
  cases new.names.lookup name.1 with
  | none => rfl
  | some root =>
    change ((new.declare root).readChoice name.2).map (fun slot => newRaw old new ⟨root,slot⟩) =
      (((new.declare root).readChoice name.2).map (Sigma.mk root)).map (newRaw old new)
    rw [Option.map_map]
    rfl

def sendOld {name : HeadName (RootLabel := OldLabel) (Token := Token)} (reference : old.RawReference name) :
    (append old new).RawReference (oldName name) :=
  ⟨oldRaw old new reference.val, (lookup_old_raw old new name).trans
    (congrArg (fun result => result.map (oldRaw old new)) reference.property)⟩

/-- Recover the exact old branch behind a reference in the old namespace. -/
def oldReference {name : HeadName (RootLabel := OldLabel) (Token := Token)}
    (reference : (append old new).RawReference (oldName name)) :
    {before : old.RawReference name // oldRaw old new before.val = reference.val} :=
  let lookup := (lookup_old_raw old new name).symm.trans reference.property
  let ready : (old.rawLookup name).isSome := by
    simpa only [Option.isSome_map] using Option.isSome_of_eq_some lookup
  let branch := (old.rawLookup name).get ready
  let earlier : old.RawReference name := ⟨branch, (Option.some_get ready).symm⟩
  ⟨earlier, Option.some.inj (((congrArg (fun opt => opt.map (oldRaw old new)) earlier.property).symm).trans lookup)⟩

theorem oldReference_send {name : HeadName (RootLabel := OldLabel) (Token := Token)} (reference : old.RawReference name) :
    (oldReference old new (sendOld old new reference)).val = reference := by
  apply Subtype.ext
  exact Option.some.inj ((oldReference old new (sendOld old new reference)).val.property.symm.trans reference.property)

variable (sorts : Names SortLabel J.Obj)

def appendChecked (before : Checked sorts old) (added : Checked sorts new) : Checked sorts (append old new) :=
  ⟨fun root => match root with
    | .inl previous => before.declarations previous
    | .inr extra => added.declarations extra⟩

/-- Checking the disjoint header table is exactly the two original
    pointwise checks, with the same supplied collection policy. -/
theorem append_check_iff (solver : DeclarativeRaw.Assembly.{m}) (complete : solver.Complete) :
    (Table.check sorts (append old new) solver).isSome ↔
      (Table.check sorts old solver).isSome ∧ (Table.check sorts new solver).isSome := by
  constructor
  · intro verified
    let all := (Table.check sorts (append old new) solver).get verified
    let first : Checked sorts old := ⟨fun root => all.declarations (Sum.inl root)⟩
    let next : Checked sorts new := ⟨fun root => all.declarations (Sum.inr root)⟩
    exact ⟨Option.isSome_of_eq_some (Table.check_replay sorts old solver complete first),
      Option.isSome_of_eq_some (Table.check_replay sorts new solver complete next)⟩
  · rintro ⟨first, next⟩
    exact Option.isSome_of_eq_some (Table.check_replay sorts (append old new) solver complete
      (appendChecked old new sorts ((Table.check sorts old solver).get first) ((Table.check sorts new solver).get next)))


theorem append_signature (before : Checked sorts old) (after : Checked sorts new) :
    (appendChecked old new sorts before after).signature =
      Signature.Append.combined after.signature before.signature := by
  change (Signature.mk (Old ⊕ New) _) = Signature.mk (Old ⊕ New) _
  apply congrArg (Signature.mk (Old ⊕ New))
  funext root
  cases root <;> rfl

def oldTyped (before : Checked sorts old) (after : Checked sorts new) (op : before.signature.Operation) :
    (appendChecked old new sorts before after).signature.Operation :=
  ⟨Sum.inl op.1, op.2⟩

theorem old_head (before : Checked sorts old) (after : Checked sorts new) (op : before.signature.Operation) :
    ((appendChecked old new sorts before after).signature.head (oldTyped old new sorts before after op)) =
      before.signature.head op := rfl

theorem lookup_old_typed (before : Checked sorts old) (after : Checked sorts new)
    (name : HeadName (RootLabel := OldLabel) (Token := Token)) :
    ((appendChecked old new sorts before after).names.lookup (oldName name)) =
      (before.names.lookup name).map (oldTyped old new sorts before after) := by
  change (((appendChecked old new sorts before after).directLookup (oldName name)).map _) =
    ((before.directLookup name).map _).map _
  change (((old.names.lookup name.1).map Sum.inl).bind (fun root =>
    (((appendChecked old new sorts before after).declarations root).reader.read name.2).map (Sigma.mk root))).map _ =
    (((old.names.lookup name.1).bind (fun root =>
      ((before.declarations root).reader.read name.2).map (Sigma.mk root))).map _).map _
  cases old.names.lookup name.1 with
  | none => rfl
  | some root =>
    change (((before.declarations root).reader.read name.2).map
      (fun label => (⟨Sum.inl root, label⟩ : (appendChecked old new sorts before after).interleaved.Operation))).map
        (appendChecked old new sorts before after).interleaved.encode =
      ((((before.declarations root).reader.read name.2).map (Sigma.mk root)).map before.interleaved.encode).map
        (oldTyped old new sorts before after)
    cases (before.declarations root).reader.read name.2 <;> rfl

end Table

namespace Independent

namespace Term

def embed : Term (J := J) old → Term (J := J) (Table.append old new)
  | .var name => .var name
  | .restrict d e face body => .restrict d e face (embed body)
  | .project i k arrow body => .project i k arrow (embed body)
  | .call name operands => .call (Table.oldName name) fun reference slot =>
    let earlier := Table.oldReference old new reference
    let fits : old.rawLayout earlier.val.val = (Table.append old new).rawLayout reference.val :=
      congrArg (Table.append old new).rawLayout earlier.property
    embed (operands earlier.val (congrArg Layout.Slot fits.symm ▸ slot))
termination_by structural raw => raw

private theorem at_same_address {A : Type m} {Slot : A → Type m} {Result : Type (m+1)}
    (arg : ∀ a, Slot a → Result) {earlier next : A} (equal : earlier = next)
    (retyped : Slot next = Slot earlier) (slot : Slot next) :
    arg earlier (retyped ▸ slot) = arg next slot := by
  cases equal
  rfl

/-- A source operand is replayed at its identical input position. -/
theorem embedded_argument
    {name : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (arg : ∀ ref : old.RawReference name, (old.rawLayout ref.val).Slot → Term (J := J) old)
    (ref : old.RawReference name) (slot : (old.rawLayout ref.val).Slot) :
    let earlier := Table.oldReference old new (Table.sendOld old new ref)
    let fits : old.rawLayout earlier.val.val = (Table.append old new).rawLayout (Table.sendOld old new ref).val :=
      congrArg (Table.append old new).rawLayout earlier.property
    embed old new (arg earlier.val (congrArg Layout.Slot fits.symm ▸ slot)) = embed old new (arg ref slot) := by
  dsimp only
  exact congrArg (embed old new) (at_same_address arg (Table.oldReference_send old new ref) _ slot)

end Term

namespace Index

def embed (written : Index (J := J) old) : Index (J := J) (Table.append old new) :=
  ⟨written.parent, written.dimension, written.observe, written.expected.embed old new⟩

end Index

namespace Domains

def embed : ∀ {layout : Layout.{m}}, Domains (J := J) old layout → Domains (J := J) (Table.append old new) layout
  | _, .empty => .empty
  | _, .extend earlier names fields =>
    .extend (embed earlier) names fun tag => (fields tag).map (Index.embed old new)

end Domains

private def widenNames {name : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (names : ∀ ref : old.RawReference name, Names VarLabel (old.rawLayout ref.val).Slot)
    (ref : (Table.append old new).RawReference (Table.oldName name)) :
    Names VarLabel ((Table.append old new).rawLayout ref.val).Slot :=
  let earlier := Table.oldReference old new ref
  let fits : old.rawLayout earlier.val.val = (Table.append old new).rawLayout ref.val :=
    congrArg (Table.append old new).rawLayout earlier.property
  congrArg (fun layout => Names VarLabel layout.Slot) fits ▸ names earlier.val

namespace Equation

def embed {i : J.Obj} {d : Nat} (written : Equation old i d) :
    Equation (Table.append old new) i d where
  subject := Table.oldName written.subject
  observe := written.observe
  names := widenNames old new written.names
  rhs ref := (written.rhs (Table.oldReference old new ref).val).embed old new

end Equation

namespace Cell

def embed (written : Cell (J := J) old) : Cell (J := J) (Table.append old new) where
  subject := Table.oldName written.subject
  dimension := written.dimension
  names := widenNames old new written.names
  endpoint ref side := (written.endpoint (Table.oldReference old new ref).val side).embed old new

end Cell

/-- A new body may use names from either table. Its domain assignments
    only act on new operations. -/
structure Additions where
  arguments : ∀ op : new.RawOperation, Domains (J := J) (Table.append old new) (new.rawLayout op)
  IndexLaw : J.Obj → Nat → Type m
  index : ∀ {i d}, IndexLaw i d → Equation (Table.append old new) i d
  Identity : Type m
  identity : Identity → Cell (J := J) (Table.append old new)

namespace Body

def append (written : Body (J := J) old) (extra : Additions (J := J) old new) :
    Body (J := J) (Table.append old new) where
  arguments
    | ⟨.inl root, args⟩ => (written.arguments ⟨root,args⟩).embed old new
    | ⟨.inr root, args⟩ => extra.arguments ⟨root,args⟩
  IndexLaw i d := written.IndexLaw i d ⊕ extra.IndexLaw i d
  index {_ _} := Sum.elim (fun rule => (written.index rule).embed old new) extra.index
  Identity := written.Identity ⊕ extra.Identity
  identity := Sum.elim (fun name => (written.identity name).embed old new) extra.identity

theorem old_argument (written : Body (J := J) old) (extra : Additions (J := J) old new) (op : old.RawOperation) :
    (append old new written extra).arguments (Table.oldRaw old new op) = (written.arguments op).embed old new := rfl

theorem old_index (written : Body (J := J) old) (extra : Additions (J := J) old new)
    {i d} (law : written.IndexLaw i d) :
    (append old new written extra).index (Sum.inl law) = (written.index law).embed old new := rfl

theorem old_cell (written : Body (J := J) old) (extra : Additions (J := J) old new) (cell : written.Identity) :
    (append old new written extra).identity (Sum.inl cell) = (written.identity cell).embed old new := rfl

end Body
end Independent

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler
