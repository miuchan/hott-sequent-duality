import CubicalSignatureKaposiKovacsScopedOccurrences

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsMemberJCatalogue

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDeclarativeProvenance (children child_smaller)
open SignatureKaposiKovacsScopedOccurrences (Address Located StoredJ locate readMemberJAt readJNode)

universe u

noncomputable section

/-- Enumerate by original child positions. Equal raw subterms can
    occur several times and keep their separate addresses. -/
def addresses (root : RawTerm) : List Address :=
  [] :: (List.finRange (children root).length).flatMap fun slot =>
    (addresses ((children root)[slot.val]'slot.isLt)).map (List.cons slot.val)
termination_by sizeOf root
decreasing_by
  exact child_smaller (List.getElem_mem slot.isLt)

theorem root_address (root : RawTerm) : [] ∈ addresses root := by
  rw [addresses]
  exact List.mem_cons_self

theorem addresses_nodup (root : RawTerm) : (addresses root).Nodup := by
  rw [addresses, List.nodup_cons]
  constructor
  · intro found
    obtain ⟨_, _, child⟩ := List.mem_flatMap.mp found
    obtain ⟨_, _, impossible⟩ := List.mem_map.mp child
    cases impossible
  · apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_flatMap.mpr
    constructor
    · intro slot _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (addresses_nodup ((children root)[slot.val]'slot.isLt)))
      intro first next different equal
      exact different (List.cons.inj equal).2
    · apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange (children root).length))
      intro first next different x hx y hy equal
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact different (Fin.ext (List.cons.inj equal).1)
termination_by sizeOf root
decreasing_by
  exact child_smaller (List.getElem_mem slot.isLt)

theorem child_address {root child : RawTerm} {slot : Nat} {path : Address}
    (operand : (children root)[slot]? = some child) (nested : path ∈ addresses child) :
    slot :: path ∈ addresses root := by
  have bounded : slot < (children root).length := List.getElem?_eq_some_iff.mp operand |>.choose
  let selected : Fin (children root).length := ⟨slot, bounded⟩
  have same : (children root)[slot]'bounded = child :=
    Option.some.inj ((List.getElem?_eq_getElem bounded).symm.trans operand)
  rw [addresses]
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨selected, List.mem_finRange selected, List.mem_map.mpr ⟨path, ?_, rfl⟩⟩
  exact same.symm ▸ nested

/-- Every successful scoped lookup uses a position in the finite raw
    enumeration, including when a binder changed the lexical scope. -/
theorem address_of_locate {host : Host.{u}} {origin : Scope.{u}} {root : RawTerm} {path : Address}
    {node : Located origin} (located : locate host origin root path = some node) : path ∈ addresses root := by
  induction path generalizing origin root with
  | nil => exact root_address root
  | cons slot tail ih =>
    rw [locate] at located
    cases found : (children root)[slot]? with
    | none => rw [found] at located; cases located
    | some child =>
      rw [found] at located
      obtain ⟨entered, _, moved⟩ := Option.bind_eq_some_iff.mp located
      obtain ⟨reached, nested, _⟩ := Option.bind_eq_some_iff.mp moved
      exact child_address found (ih nested)

/-- The returned data are the original successful reader at this
    exact rooted address, with its whole binder and kernel payload. -/
structure Entry (host : Host.{u}) (scope : Scope.{u}) (root : RawTerm) where
  address : Address
  stored : StoredJ host scope
  checked : readMemberJAt host scope root address = some stored

variable (host : Host.{u}) (scope : Scope.{u}) (root : RawTerm)

def readEntry (address : Address) : Option (Entry host scope root) :=
  (readMemberJAt host scope root address).attach.map fun found => ⟨address, found.val, found.property⟩

def compile : List (Entry host scope root) := (addresses root).filterMap (readEntry host scope root)

def find (address : Address) : Option (Entry host scope root) :=
  (compile host scope root).find? (fun entry => entry.address == address)

variable {host scope root}

namespace Entry

variable (entry : Entry host scope root)

theorem located : locate host scope root entry.address = some entry.stored.1 := by
  obtain ⟨node, found, read⟩ := Option.bind_eq_some_iff.mp entry.checked
  obtain ⟨stored, _, same⟩ := Option.map_eq_some_iff.mp read
  exact (congrArg (fun result : StoredJ host scope => some result.1) same).subst found

theorem replays : readEntry host scope root entry.address = some entry := by
  unfold readEntry
  rw [Option.attach_eq_some _ ⟨entry.stored, entry.checked⟩]
  exact congrArg some (by cases entry; rfl)

theorem mem : entry ∈ compile host scope root := by
  apply List.mem_filterMap.mpr
  exact ⟨entry.address, address_of_locate entry.located, entry.replays⟩

theorem same_address {next : Entry host scope root} (shares : entry.address = next.address) : entry = next :=
  Option.some.inj (entry.replays.symm.trans ((congrArg (readEntry host scope root) shares).trans next.replays))

variable {entry} in
theorem read_address {address : Address} (found : readEntry host scope root address = some entry) :
    entry.address = address := by
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp found
  exact (congrArg Entry.address same).symm

end Entry

/-- Every actual successful source read is present at its original
    address. The catalogue does not introduce any unchecked entries. -/
theorem complete {address : Address} {stored : StoredJ host scope}
    (accepted : readMemberJAt host scope root address = some stored) :
    (⟨address, stored, accepted⟩ : Entry host scope root) ∈ compile host scope root :=
  Entry.mem _

theorem available {address : Address} : (∃ entry ∈ compile host scope root, entry.address = address) ↔
    ∃ stored, readMemberJAt host scope root address = some stored := by
  constructor
  · rintro ⟨entry, _, atAddress⟩
    exact ⟨entry.stored, atAddress ▸ entry.checked⟩
  · rintro ⟨stored, accepted⟩
    exact ⟨⟨address, stored, accepted⟩, complete accepted, rfl⟩

/-- The finite catalogue and the original scoped call reader return
    exactly the same entry, including failure. -/
theorem find_exact (address : Address) : find host scope root address = readEntry host scope root address := by
  cases checked : readEntry host scope root address with
  | none =>
    apply List.find?_eq_none.mpr
    intro entry _ named
    have correct : entry.address = address := eq_of_beq named
    have impossible := (congrArg (readEntry host scope root) correct).symm.trans entry.replays
    rw [checked] at impossible
    cases impossible
  | some entry =>
    have correct := Entry.read_address checked
    unfold find
    cases found : (compile host scope root).find? (fun next => next.address == address) with
    | none => exact ((List.find?_eq_none.mp found) entry entry.mem (beq_iff_eq.mpr correct)).elim
    | some next =>
      have reached : (next.address == address) = true :=
        List.find?_some (p := fun entry : Entry host scope root => entry.address == address) (a := next) found
      exact congrArg some (next.same_address ((eq_of_beq reached).trans correct.symm))

theorem find_stored (address : Address) : (find host scope root address).map Entry.stored =
    readMemberJAt host scope root address := by
  rw [find_exact, readEntry, Option.map_map]
  exact Option.attach_map_subtype_val _

private theorem filtered_addresses (candidates : List Address) :
    (candidates.filterMap (readEntry host scope root)).map Entry.address =
      candidates.filter (fun address => (readEntry host scope root address).isSome) := by
  induction candidates with
  | nil => rfl
  | cons address rest ih =>
    cases checked : readEntry host scope root address with
    | none => simp [checked, ih]
    | some entry => simp [checked, ih, Entry.read_address checked]

theorem unique_addresses : ((compile host scope root).map Entry.address).Nodup := by
  rw [compile, filtered_addresses]
  exact List.nodup_iff_pairwise_ne.mpr ((List.nodup_iff_pairwise_ne.mp (addresses_nodup root)).filter _)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsMemberJCatalogue
