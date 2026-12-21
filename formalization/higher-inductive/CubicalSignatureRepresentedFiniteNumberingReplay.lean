import CubicalSignatureLocatedExecutionReindex

namespace NatCubical.Glue.Sections.SignatureRepresentedFiniteNumberingReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open DeclarativeRaw.Named (Names)
open ConstructorOperands (Layout)
open InfinitaryOperands (Slot)
open SignatureNestedInfinitary (Resolved)
open SignatureCompleteTerms (Raw)
open SignatureGeneratedComputations (Position)
open SignatureLocatedClosureDispatch (FiniteNumberingReader CallReference)
open SignatureLocatedFrameReindex (Frame)
open SignatureLocatedExecutionReindex (inherited NumberingsAgree)

universe m

noncomputable section

/-- Written constructor keys have an optional ordered tape of slot
names. The typed input scope is obtained separately from the head. -/
abbrev Catalogue (VarLabel : Type m) := Nat → List Nat → Option (List VarLabel)

abbrev Numbering (A : Type m) (count : Nat) := {layout : Layout A // layout.size = count}

section Tape

variable {VarLabel A : Type m} {count : Nat}

def TapeReads (names : Names VarLabel A) (written : Fin count → VarLabel)
    (numbering : Numbering A count) : Prop :=
  ∀ ordinal : Fin count, names.lookup (written ordinal) =
    some (numbering.val.slot (Fin.cast numbering.property.symm ordinal))

private theorem numbering_eq {first next : Numbering A count}
    (slots : ∀ index : Fin count, first.val.slot (Fin.cast first.property.symm index) =
      next.val.slot (Fin.cast next.property.symm index)) : first = next := by
  rcases first with ⟨⟨firstSize, firstSlot, firstNumber, firstFrom, firstTo⟩, firstSizeAt⟩
  rcases next with ⟨⟨nextSize, nextSlot, nextNumber, nextFrom, nextTo⟩, nextSizeAt⟩
  change firstSize = count at firstSizeAt
  change nextSize = count at nextSizeAt
  subst firstSize nextSize
  have sameSlots : firstSlot = nextSlot := funext slots
  subst nextSlot
  have fixed : ∀ slot, firstNumber slot = nextNumber slot := fun slot => by
    have sameSlot : firstSlot (firstNumber slot) = firstSlot (nextNumber slot) :=
      (firstFrom slot).trans (nextFrom slot).symm
    exact (firstTo (firstNumber slot)).symm.trans
      ((congrArg firstNumber sameSlot).trans (firstTo (nextNumber slot)))
  obtain rfl := funext fixed
  rfl

theorem TapeReads.unique {names : Names VarLabel A} {written : Fin count → VarLabel}
    {first next : Numbering A count} (prior : TapeReads names written first) (later : TapeReads names written next) :
    first = next :=
  numbering_eq (fun pos => Option.some.inj ((prior pos).symm.trans (later pos)))

/-- Resolve the written tape to a complete, repetition-free numbering.
The read fails unless every written slot participates in an exhaustive
typed layout. -/
def readTape (names : Names VarLabel A) (written : Fin count → VarLabel) : Option (Numbering A count) := by
  classical
  exact if found : ∃ numbering, TapeReads names written numbering then some (Classical.choose found) else none

theorem readTape_eq_some_iff (names : Names VarLabel A) (written : Fin count → VarLabel)
    (numbering : Numbering A count) :
    readTape names written = some numbering ↔ TapeReads names written numbering := by
  classical
  constructor
  · intro selected
    unfold readTape at selected
    split at selected
    · rename_i existsLayout
      exact (Option.some.inj selected) ▸ Classical.choose_spec existsLayout
    · cases selected
  · intro valid
    have available : ∃ candidate, TapeReads names written candidate := ⟨numbering, valid⟩
    unfold readTape
    rw [dite_eq_left available]
    exact congrArg some ((Classical.choose_spec available).unique valid)

theorem readTape_eq (first next : Names VarLabel A) (written : Fin count → VarLabel)
    (lookup : ∀ ordinal, first.lookup (written ordinal) = next.lookup (written ordinal)) :
    readTape first written = readTape next written := by
  have agreement (numbering : Numbering A count) :
      TapeReads first written numbering ↔ TapeReads next written numbering :=
    ⟨fun valid ordinal => (lookup ordinal).symm.trans (valid ordinal),
      fun valid ordinal => (lookup ordinal).trans (valid ordinal)⟩
  cases oldAt : readTape first written with
  | none =>
    cases newAt : readTape next written with
    | none => rfl
    | some found =>
      have replay := (readTape_eq_some_iff first written found).mpr
        ((agreement found).mpr ((readTape_eq_some_iff next written found).mp newAt))
      rw [oldAt] at replay
      cases replay
  | some found =>
    exact ((readTape_eq_some_iff next written found).mpr
      ((agreement found).mp ((readTape_eq_some_iff first written found).mp oldAt))).symm

end Tape

section Reader

variable {J : SortCategory.{m,m}} {native : InterleavedSignature J} {VarLabel : Type m}
  (registry : HeadResolution.Registry native) (catalogue : Catalogue VarLabel)

abbrev InputNames := ∀ op : native.lower.Operation, Names VarLabel (Slot op)

variable (inputNames : InputNames (native := native) (VarLabel := VarLabel))

/-- The actual reader uses the resolved native operation to type the
written tape. Missing registrations and count mismatches reject. -/
def reader : FiniteNumberingReader registry where
  read := fun {head labels} selected _ count => (catalogue head labels).bind fun tape =>
    if sized : tape.length = count then
      readTape (inputNames selected.val) (fun index => tape.get (Fin.cast sized.symm index))
    else none

variable {head : Nat} {labels : List Nat} {count : Nat} (selected : Resolved registry head labels)
  (resolved : registry.check head labels = some selected)

theorem reader_missing (absent : catalogue head labels = none) :
    (reader registry catalogue inputNames).read selected resolved count = none := by
  simp [reader, absent]

theorem reader_wrong_count {tape : List VarLabel} (chosen : catalogue head labels = some tape)
    (wrong : tape.length ≠ count) :
    (reader registry catalogue inputNames).read selected resolved count = none := by
  simp [reader, chosen, wrong]

theorem reader_read_eq_some_iff (numbering : Numbering (Slot selected.val) count) :
    (reader registry catalogue inputNames).read selected resolved count = some numbering ↔
      ∃ (tape : List VarLabel), catalogue head labels = some tape ∧
        ∃ sized : tape.length = count,
          TapeReads (inputNames selected.val) (fun index => tape.get (Fin.cast sized.symm index)) numbering := by
  unfold reader
  change ((catalogue head labels).bind fun tape =>
    if sized : tape.length = count then readTape (inputNames selected.val)
      (fun index => tape.get (Fin.cast sized.symm index)) else none) = some numbering ↔ _
  rw [Option.bind_eq_some_iff]
  apply exists_congr
  intro tape
  apply and_congr_right
  intro _
  by_cases sized : tape.length = count
  · rw [dite_eq_left sized, readTape_eq_some_iff]
    exact ⟨fun reads => ⟨sized, reads⟩, fun ⟨_, reads⟩ => reads⟩
  · rw [dite_eq_right sized]
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨equal, _⟩
      exact (sized equal).elim

/-- Distinct resolvers need agree only on the names of the actually
selected tape for this checked operation. Missing branches and all
count failures are preserved too. -/
theorem reader_query_eq (nextNames : InputNames (native := native) (VarLabel := VarLabel))
    (lookups : ∀ tape, catalogue head labels = some tape →
      ∀ ordinal : Fin tape.length,
        (inputNames selected.val).lookup (tape.get ordinal) = (nextNames selected.val).lookup (tape.get ordinal)) :
    (reader registry catalogue inputNames).read selected resolved count =
      (reader registry catalogue nextNames).read selected resolved count := by
  change ((catalogue head labels).bind fun tape =>
    if sized : tape.length = count then readTape (inputNames selected.val)
      (fun index => tape.get (Fin.cast sized.symm index)) else none) =
    ((catalogue head labels).bind fun tape =>
    if sized : tape.length = count then readTape (nextNames selected.val)
      (fun index => tape.get (Fin.cast sized.symm index)) else none)
  cases chosen : catalogue head labels with
  | none => rfl
  | some tape =>
    rw [Option.bind_some, Option.bind_some]
    by_cases sized : tape.length = count
    · rw [dite_eq_left sized, dite_eq_left sized]
      exact readTape_eq _ _ _ (fun ordinal => lookups tape chosen (Fin.cast sized.symm ordinal))
    · rw [dite_eq_right sized, dite_eq_right sized]

end Reader

section Frame

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : SignatureOutputInheritedMethodReader.Printing earlier)

set_option hygiene false in
local notation "Registry" => printing.registry earlier

variable (frame : Frame earlier (Registry)) (catalogue : Catalogue VarLabel)
  (firstNames nextNames : InputNames (native := earlier.compiled.headers.interleaved) (VarLabel := VarLabel))

/-- Only lookups of the actual written names at a resolved finite
call site are compared. Unreachable operations and unused nicknames
are unconstrained. -/
def FrameLookups : Prop :=
  ∀ {head labels count} {operands : Fin count → Raw (Registry)},
    Position frame.root (.finiteCall head labels count operands) →
    ∀ (selected : Resolved (Registry) head labels) (found : (Registry).check head labels = some selected)
      (reference : CallReference frame.joinedHeader selected),
      (inherited printing frame).read selected found = some reference →
      ∀ tape, catalogue head labels = some tape → ∀ ordinal : Fin tape.length,
        (firstNames selected.val).lookup (tape.get ordinal) = (nextNames selected.val).lookup (tape.get ordinal)

/-- Both located reads retain the exact numbering at the checked
original head and its particular tagged reference. -/
theorem numberingsAgree_of_catalogue
    (lookups : FrameLookups printing frame catalogue firstNames nextNames) :
    NumberingsAgree printing frame (reader (Registry) catalogue firstNames) (reader (Registry) catalogue nextNames) := by
  constructor
  · intro head labels count operands path old
    exact (reader_query_eq (Registry) catalogue firstNames old.selected old.found nextNames
      (lookups path old.selected old.found old.reference old.read)).symm.trans old.numbered
  · intro head labels count operands path next
    exact (reader_query_eq (Registry) catalogue firstNames next.selected next.found nextNames
      (lookups path next.selected next.found next.reference next.read)).trans next.numbered

/-- A finite-free written method makes no numbering queries. -/
theorem numberingsAgree_of_noFiniteCall (first next : FiniteNumberingReader (Registry))
    (clean : SignatureGeneratedComputations.NoFiniteCall frame.root) :
    NumberingsAgree printing frame first next := by
  constructor <;> intro head labels count operands path _ <;>
    exact ((clean.atPosition path).finiteCall).elim

section Registered

open SignatureFiniteIndexedResults (Layouts)

variable {oldDomains nextDomains : Signature.Domains earlier.compiled.headers.signature}
  (first : Layouts oldDomains)
  (later : Layouts nextDomains)

variable {head : Nat} {labels : List Nat} {count : Nat}
  (selected : Resolved (Registry) head labels) (found : (Registry).check head labels = some selected)

private theorem registered_agree_from_layout (numbering : (first.positions selected.val) = later.positions selected.val) :
    (FiniteNumberingReader.registered first (Registry)).read selected found count =
      (FiniteNumberingReader.registered later (Registry)).read selected found count := by
  exact congrArg (fun layout : Layout (Slot selected.val) =>
    if sized : layout.size = count then some (⟨layout, sized⟩ : Numbering (Slot selected.val) count)
    else none) numbering


/-- Actual finite layouts spell the same tape via the original
resolved input names, including their full typed enumeration. -/
def LayoutsSpell (tape : List VarLabel) : Prop :=
  ∃ (before : (first.positions selected.val).size = tape.length)
    (after : (later.positions selected.val).size = tape.length),
    TapeReads (firstNames selected.val) tape.get ⟨first.positions selected.val, before⟩ ∧
      TapeReads (firstNames selected.val) tape.get ⟨later.positions selected.val, after⟩

/-- The same literal tape fixes both checked layouts and decides their
actual count checks in the same way. -/
theorem registered_read_eq_of_tape (tape : List VarLabel)
    (layout : LayoutsSpell printing firstNames first later selected tape) :
    (FiniteNumberingReader.registered first (Registry)).read selected found count =
      (FiniteNumberingReader.registered later (Registry)).read selected found count := by
  obtain ⟨_, _, before, after⟩ := layout
  exact registered_agree_from_layout printing first later selected found
    (congrArg Subtype.val (before.unique after))

/-- At each actual path the two registered layouts either spell the
same declared tape or both reject the actual written count. -/
def RegisteredOnFrame : Prop :=
  ∀ {head labels count} {operands : Fin count → Raw (Registry)},
    Position frame.root (.finiteCall head labels count operands) →
    ∀ (selected : Resolved (Registry) head labels) (found : (Registry).check head labels = some selected)
      (reference : CallReference frame.joinedHeader selected),
      (inherited printing frame).read selected found = some reference →
      ((first.positions selected.val).size ≠ count ∧ (later.positions selected.val).size ≠ count) ∨
      ∃ tape, catalogue head labels = some tape ∧ LayoutsSpell printing firstNames first later selected tape

/-- Use the same registered finite kernels on both sides. Their
unrelated native operations and guard enumerations may differ. -/
theorem numberingsAgree_of_registered_tapes
    (policy : RegisteredOnFrame printing frame catalogue firstNames first later) :
    NumberingsAgree printing frame (FiniteNumberingReader.registered first (Registry))
      (FiniteNumberingReader.registered later (Registry)) := by
  have queries {head labels count} {operands : Fin count → Raw (Registry)}
      (path : Position frame.root (.finiteCall head labels count operands))
      (selected : Resolved (Registry) head labels) (found : (Registry).check head labels = some selected)
      (reference : CallReference frame.joinedHeader selected)
      (recognized : (inherited printing frame).read selected found = some reference) :
      (FiniteNumberingReader.registered first (Registry)).read selected found count =
        (FiniteNumberingReader.registered later (Registry)).read selected found count := by
    rcases policy path selected found reference recognized with ⟨before, after⟩ | ⟨tape, _, spelled⟩
    · rw [(FiniteNumberingReader.registered_eq_none_iff first (Registry) selected found count).mpr before,
        (FiniteNumberingReader.registered_eq_none_iff later (Registry) selected found count).mpr after]
    · exact registered_read_eq_of_tape printing firstNames first later selected found tape spelled
  constructor
  · intro head labels count operands path old
    exact (queries path old.selected old.found old.reference old.read).symm.trans old.numbered
  · intro head labels count operands path new
    exact (queries path new.selected new.found new.reference new.read).trans new.numbered

end Registered

end Frame

namespace ReversedTape

private def lookup (unused : Option (Fin 2)) : Nat → Option (Fin 2)
  | 0 => some 0
  | 1 => some 1
  | 2 => unused
  | _ => none

private def names (unused : Option (Fin 2)) : Names Nat (Fin 2) :=
  ⟨fun token slot => lookup unused token = some slot, lookup unused, fun _ _ => Iff.rfl⟩

private def order : Numbering (Fin 2) 2 :=
  ⟨⟨2, Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩, rfl⟩

/-- The tape deliberately reverses the native order. A nickname
outside the tape can differ without changing the selected numbering. -/
theorem reads (unused : Option (Fin 2)) :
    readTape (names unused) (([1, 0] : List Nat).get) = some order := by
  apply (readTape_eq_some_iff _ _ _).mpr
  intro ordinal
  refine Fin.cases ?_ (fun tail => Fin.cases ?_ (fun impossible => Fin.elim0 impossible) tail) ordinal <;> rfl

end ReversedTape

end

end NatCubical.Glue.Sections.SignatureRepresentedFiniteNumberingReplay
