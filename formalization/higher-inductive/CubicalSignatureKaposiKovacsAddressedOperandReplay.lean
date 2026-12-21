import CubicalSignatureKaposiKovacsOrderedOperandReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsAddressedOperandReplay

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsPairedProductTails (Related Replays)
open SignatureKaposiKovacsProductOperandCatalogue (operandCode)
open SignatureKaposiKovacsOrderedOperandReplay (operandSources operandSources_rename hit hit_iff read_eq_search hit_rechecks)

universe u

noncomputable section

/-- Check the original typed operand at its position in the native
    ordered traversal. The lookup still tests its actual universe code. -/
def readAt (host : Host.{u}) (scope : Scope.{u}) (expected : Map scope.total russellUniverse.{u})
    (written : RawTerm) (position : Nat) : Option (Host.ComputedProductProvenance scope) :=
  ((operandSources written)[position]?).bind (hit host scope expected)

theorem readAt_iff {host : Host.{u}} {scope : Scope.{u}} {expected : Map scope.total russellUniverse.{u}}
    {written : RawTerm} {position : Nat} {entry : Host.ComputedProductProvenance scope} :
    readAt host scope expected written position = some entry ↔
      ∃ candidate, (operandSources written)[position]? = some candidate ∧
        RawTerm.readComputedProductProvenance host scope candidate = some entry ∧ operandCode entry = expected := by
  simp only [readAt, Option.bind_eq_some_iff, hit_iff]

theorem selected_code {host : Host.{u}} {scope : Scope.{u}} {expected : Map scope.total russellUniverse.{u}}
    {written : RawTerm} {position : Nat} {entry : Host.ComputedProductProvenance scope}
    (found : readAt host scope expected written position = some entry) : operandCode entry = expected := by
  obtain ⟨_, _, _, code⟩ := readAt_iff.mp found
  exact code

/-- An accepting ordinary native search records a checked position,
    preceded by precisely the earlier unsuccessful operand checks. -/
theorem firstAddress {host : Host.{u}} {scope : Scope.{u}} {expected : Map scope.total russellUniverse.{u}}
    {written : RawTerm} {entry : Host.ComputedProductProvenance scope}
    (accepted : RawTerm.readCodeProductOperand host scope expected written = some entry) :
    ∃ position, readAt host scope expected written position = some entry ∧
      ∀ earlier < position, readAt host scope expected written earlier = none := by
  rw [read_eq_search] at accepted
  obtain ⟨earlier, candidate, later, split, found, misses⟩ := List.findSome?_eq_some_iff.mp accepted
  refine ⟨earlier.length, ?_, ?_⟩
  · rw [readAt, split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact found
  · intro position before
    rw [readAt, split, List.getElem?_append_left before]
    cases atPosition : earlier[position]? with
    | none => rfl
    | some initial =>
      exact misses initial (List.mem_of_getElem? atPosition)

section Recheck

variable {old next : Scope.{u}} (source target : Host.{u}) (move : ScopeChange old next)
  {expected : Map old.total russellUniverse.{u}} {newExpected : Map next.total russellUniverse.{u}}
  {written : RawTerm} {position : Nat} {entry : Host.ComputedProductProvenance old}

/-- Reindex the checked position along the original structural renaming.
    The previous result remains available with its complete tail at the
    transported position, even if the target search now accepts earlier. -/
theorem readAt_rechecks (names : newExpected = move.rename.change.thenMap expected)
    (reads : ∀ candidate ∈ operandSources written,
      Replays source target move candidate (term move.rename.index candidate))
    (accepted : readAt source old expected written position = some entry) :
    ∃ moved, readAt target next newExpected (term move.rename.index written) position = some moved ∧
      Related move.rename.change entry moved := by
  obtain ⟨candidate, atPosition, oldHit⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨moved, newHit, compared⟩ := hit_rechecks source target move expected newExpected names
    (reads candidate (List.mem_of_getElem? atPosition)) oldHit
  refine ⟨moved, ?_, compared⟩
  rw [readAt, operandSources_rename, List.getElem?_map, atPosition]
  exact newHit

theorem firstAddress_rechecks (names : newExpected = move.rename.change.thenMap expected)
    (reads : ∀ candidate ∈ operandSources written,
      Replays source target move candidate (term move.rename.index candidate))
    (accepted : RawTerm.readCodeProductOperand source old expected written = some entry) :
    ∃ position moved, readAt source old expected written position = some entry ∧
      readAt target next newExpected (term move.rename.index written) position = some moved ∧
      Related move.rename.change entry moved := by
  obtain ⟨position, selected, _⟩ := firstAddress accepted
  obtain ⟨moved, rechecked, related⟩ := readAt_rechecks source target move names reads selected
  exact ⟨position, moved, selected, rechecked, related⟩

end Recheck

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsAddressedOperandReplay
