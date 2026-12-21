import CubicalSignatureKaposiKovacsExternalEqualityReduction
import CubicalSignatureFiniteQueryObstruction

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsExternalEqualityReduction

open SignatureKaposiKovacsSyntax (checkSignature)
open PrincipalMatching.DecodedConstructors.DeclarationCompiler.FiniteQuery (Test)

/-- Inspect finitely many actual fibres for the first one that differs. -/
def findMismatch (bits : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | fuel + 1 => (findMismatch bits fuel).orElse fun _ => if bits fuel then none else some fuel

theorem findMismatch_none_iff (bits : Nat → Bool) (fuel : Nat) :
    findMismatch bits fuel = none ↔ ∀ i < fuel, bits i = true := by
  induction fuel with
  | zero => simp [findMismatch]
  | succ fuel ih =>
    rw [findMismatch]
    cases previous : findMismatch bits fuel with
    | none =>
      have earlier := ih.mp previous
      change (if bits fuel then none else some fuel) = none ↔ _
      cases bit : bits fuel with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
        exact fun all => Bool.noConfusion ((all fuel (Nat.lt_succ_self _)).symm.trans bit)
      | true =>
        simp only [↓reduceIte, true_iff]
        intro index bound
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ bound) with shorter | rfl
        · exact earlier index shorter
        · exact bit
    | some index =>
      change some index = none ↔ _
      constructor
      · intro impossible
        cases impossible
      intro all
      have noneBefore : findMismatch bits fuel = none :=
        ih.mpr (fun j lt => all j (Nat.lt_trans lt (Nat.lt_succ_self _)))
      rw [previous] at noneBefore
      cases noneBefore

theorem findMismatch_iff (bits : Nat → Bool) (fuel : Nat) :
    ∀ index, findMismatch bits fuel = some index ↔
      index < fuel ∧ bits index = false ∧ ∀ earlier < index, bits earlier = true := by
  induction fuel with
  | zero => simp [findMismatch]
  | succ fuel ih =>
    intro index
    rw [findMismatch]
    cases found : findMismatch bits fuel with
    | none =>
      have previous := (findMismatch_none_iff bits fuel).mp found
      change (if bits fuel then none else some fuel) = some index ↔ _
      cases bit : bits fuel with
      | false =>
        change some fuel = some index ↔ _
        constructor
        · intro same
          cases Option.some.inj same
          exact ⟨Nat.lt_succ_self _, bit, previous⟩
        · rintro ⟨range, differs, _⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ range) with before | rfl
          · exact False.elim (Bool.noConfusion ((previous index before).symm.trans differs))
          · rfl
      | true =>
        change none = some index ↔ _
        constructor
        · intro impossible
          cases impossible
        · rintro ⟨range, differs, _⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ range) with before | rfl
          · exact False.elim (Bool.noConfusion ((previous index before).symm.trans differs))
          · exact False.elim (Bool.noConfusion (bit.symm.trans differs))
    | some first =>
      have witness := (ih first).mp found
      change some first = some index ↔ _
      constructor
      · intro same
        cases Option.some.inj same
        exact ⟨Nat.lt_trans witness.1 (Nat.lt_succ_self _), witness.2⟩
      · rintro ⟨_, differs, earlier⟩
        by_cases same : first = index
        · rw [same]
        · rcases Nat.lt_or_gt_of_ne same with before | after
          · exact False.elim (Bool.noConfusion ((earlier first before).symm.trans witness.2.1))
          · exact False.elim (Bool.noConfusion ((witness.2.2 index after).symm.trans differs))

open Classical in
theorem rejected_iff_finite_witness (probes : Nat → Nat → Bool) (token : Nat) :
    ¬ (checkSignature (host probes) initial (written token)).isSome ↔
      ∃ fuel index, findMismatch (probes token) fuel = some index := by
  rw [signature_checks]
  constructor
  · intro notAll
    obtain ⟨index, failed⟩ := not_forall.mp notAll
    cases found : findMismatch (probes token) (index+1) with
    | some result => exact ⟨index+1, result, found⟩
    | none => exact False.elim (failed ((findMismatch_none_iff _ _).mp found index (Nat.lt_succ_self _)))
  · rintro ⟨fuel, index, found⟩ all
    exact Bool.noConfusion ((all index).symm.trans (((findMismatch_iff _ fuel index).mp found).2.1))

/-- A token describes bounded simulation probes. The signature is
    accepted precisely when its marked event never occurs. -/
theorem bounded_event_iff (eventBy : Nat → Nat → Bool) (token : Nat) :
    (checkSignature (host (fun code fuel => !(eventBy code fuel))) initial (written token)).isSome ↔
      ¬ ∃ fuel, eventBy token fuel = true := by
  rw [signature_checks]
  constructor
  · rintro all ⟨fuel, fires⟩
    simpa [fires] using all fuel
  · intro never fuel
    cases event : eventBy token fuel
    · rfl
    · exact (never ⟨fuel, event⟩).elim

private def past : List Nat → Nat
  | [] => 0
  | first :: rest => max (first+1) (past rest)

private theorem before_past {record : List Nat} {index : Nat} (visited : index ∈ record) :
    index < past record := by
  induction record with
  | nil => cases visited
  | cons first rest ih =>
    rcases List.mem_cons.mp visited with rfl | later
    · exact Nat.lt_of_succ_le (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih later) (Nat.le_max_right _ _)

/-- Even a positive recognizer consisting of arbitrary finite observation
    tests cannot accept exactly the opaque external instances. -/
theorem no_finite_positive_recognizer (tests : Nat → Test) :
    ¬ ∀ bits, (∃ stage, (tests stage).run bits = true) ↔
      (checkSignature (host (fun _ => bits)) initial (written 0)).isSome := by
  intro exactness
  let good : Nat → Bool := fun _ => true
  obtain ⟨stage, accepted⟩ := (exactness good).mpr ((signature_checks _ _).mpr fun _ => rfl)
  let test := tests stage
  let hidden := past (test.observed good)
  let bad : Nat → Bool := fun i => if i = hidden then false else true
  have unchanged : test.run good = test.run bad := test.same_run good bad fun index visited =>
    (ite_eq_right (Nat.ne_of_lt (before_past visited))).symm
  have wrong := (signature_checks (fun _ => bad) 0).mp ((exactness bad).mp ⟨stage, unchanged.symm.trans accepted⟩) hidden
  simp [bad] at wrong

/-- An effective external description with a known finite period. -/
structure Periodic where
  offset : Nat
  entry : Fin (offset+1) → Bool

namespace Periodic

def probes (argument : Periodic) (index : Nat) : Bool :=
  argument.entry ⟨index % (argument.offset+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- A full period suffices, and a negative result returns an actual failing numeral. -/
def mismatch (argument : Periodic) : Option Nat :=
  findMismatch argument.probes (argument.offset+1)

theorem decision_exact (argument : Periodic) :
    argument.mismatch = none ↔
      (checkSignature (host (fun _ => argument.probes)) initial (written 0)).isSome := by
  rw [signature_checks, mismatch, findMismatch_none_iff]
  exact ⟨fun all index => by
    let residue := index % (argument.offset+1)
    have range : residue < argument.offset+1 := Nat.mod_lt _ (Nat.succ_pos _)
    have same : argument.probes residue = argument.probes index := by
      unfold probes
      apply congrArg argument.entry
      exact Fin.ext (Nat.mod_eq_of_lt range)
    exact same ▸ all residue range, fun all index _ => all index⟩

end Periodic

end NatCubical.Glue.Sections.SignatureKaposiKovacsExternalEqualityReduction
