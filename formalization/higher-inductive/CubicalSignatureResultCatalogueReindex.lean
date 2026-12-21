import CubicalSignatureInferredResultSorts

namespace NatCubical.Glue.Sections.SignatureInferredResultSorts

open SignatureIdentityCompiler SignatureSurface
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {SortLabel : Type m} {sorts : Names SortLabel J.Obj}
  {X : Diagram.{m,m,m} J} {Γ Δ : Context.{u}}
  (host : Host.{u}) (motive : Map Γ russellUniverse.{u}) (catalog : List (Candidate sorts X Γ))
  (change : Map Δ Γ)
  (stable : ∀ candidate ∈ catalog,
    host.converts (change.thenMap motive) (change.thenMap candidate.code) ↔ host.converts motive candidate.code)

set_option hygiene false in
local notation "OldMatch" => Match host motive sorts X

set_option hygiene false in
local notation "NewMatch" => Match host (change.thenMap motive) sorts X

/-- Move the selected candidate at the actual position of the original
    catalogue, reflecting conversions at the same supported codes. -/
def reindexListed (matched : OldMatch) (present : matched.candidate ∈ catalog) : NewMatch :=
  matched.reindex change ((stable matched.candidate present).mpr matched.converts)

private def reindexIfListed (matched : OldMatch) : Option NewMatch := by
  classical
  exact if present : matched.candidate ∈ catalog then
    some (reindexListed host motive catalog change stable matched present) else none

set_option hygiene false in
local notation "Lift" => reindexIfListed host motive catalog change stable

private theorem reindexIfListed_some (matched : OldMatch) (present : matched.candidate ∈ catalog) :
    Lift matched = some (reindexListed host motive catalog change stable matched present) := by
  classical
  unfold reindexIfListed
  rw [dite_eq_left present]

private theorem lift_sort {matched : OldMatch} {moved : NewMatch} (found : Lift matched = some moved) :
    moved.candidate.sort = matched.candidate.sort := by
  classical
  unfold reindexIfListed at found
  split at found
  · cases Option.some.inj found
    rfl
  · cases found

private theorem candidates_cons {A : Context.{u}} (code : Map A russellUniverse.{u})
    (first : Candidate sorts X A) (rest : List (Candidate sorts X A)) :
    candidates host code (first :: rest) =
      (match host.decide code first.code with
      | .isTrue admits => ⟨first, admits⟩ :: candidates host code rest
      | .isFalse _ => candidates host code rest) := by
  have split : candidates host code (first :: rest) = candidates host code [first] ++ candidates host code rest := by
    unfold candidates
    exact List.filterMap_append (l := [first]) (l' := rest)
  rw [split]
  cases host.decide code first.code with
  | isFalse rejected =>
    have empty : candidates host code [first] = [] := by
      cases seen : candidates host code [first] with
      | nil => rfl
      | cons matched later =>
        have present : matched ∈ candidates host code [first] := seen.symm ▸ List.mem_cons_self
        have same := List.mem_singleton.mp ((candidate_exact host code [first] matched).mp present)
        exact (rejected (same ▸ matched.converts)).elim
    rw [empty]
    rfl
  | isTrue accepted =>
    let matched : Match host code sorts X := ⟨first, accepted⟩
    have present := (candidate_exact host code [first] matched).mpr (List.mem_singleton.mpr rfl)
    have short : (candidates host code [first]).length ≤ 1 := by
      unfold candidates
      exact List.length_filterMap_le _ _
    have only : candidates host code [first] = [matched] := by
      cases seen : candidates host code [first] with
      | nil => rw [seen] at present; cases present
      | cons entry later =>
        rw [seen, List.length_cons, Nat.succ_le_succ_iff] at short
        have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero short)
        rw [seen, empty] at present
        rw [empty, List.mem_singleton.mp present]
    rw [only]
    rfl

include stable in
private theorem candidates_lift (entries : List (Candidate sorts X Γ))
    (supported : ∀ candidate ∈ entries, candidate ∈ catalog) :
    candidates host (change.thenMap motive) (entries.map (fun candidate => candidate.reindex change)) =
      (candidates host motive entries).filterMap Lift := by
  induction entries with
  | nil => rfl
  | cons first rest ih =>
    have firstPresent := supported first List.mem_cons_self
    have remaining := ih (fun candidate present => supported candidate (List.mem_cons_of_mem _ present))
    simp only [List.map_cons, candidates_cons host]
    cases isRead : host.decide motive first.code with
    | isTrue accepted =>
      have target := (stable first firstPresent).mpr accepted
      cases targetDecision : host.decide (change.thenMap motive) (first.reindex change).code with
      | isTrue targetRead =>
        simp only [List.filterMap_cons, reindexIfListed_some host motive catalog change stable ⟨first, accepted⟩ firstPresent]
        rw [remaining]
        rfl
      | isFalse impossible => exact (impossible target).elim
    | isFalse rejected =>
      cases targetDecision : host.decide (change.thenMap motive) (first.reindex change).code with
      | isTrue targetRead => exact (rejected ((stable first firstPresent).mp targetRead)).elim
      | isFalse _ => exact remaining

private theorem filterMap_eq_attach_map {A : Type m} {B : Type u} (entries : List A) (read : A → Option B)
    (f : {entry // entry ∈ entries} → B) (specified : ∀ entry, read entry.val = some (f entry)) :
    entries.filterMap read = entries.attach.map f := by
  induction entries with
  | nil => rfl
  | cons first rest ih =>
    have firstAt := specified ⟨first, List.mem_cons_self⟩
    have next := ih (fun entry => f ⟨entry.val, List.mem_cons_of_mem _ entry.property⟩)
      (fun entry => specified ⟨entry.val, List.mem_cons_of_mem _ entry.property⟩)
    simp only [List.filterMap_cons, firstAt, List.attach_cons, List.map_cons, List.map_map, next]
    rfl

include stable in
/-- The filter retains exactly the same ordered matches, even when
    multiple declared names designate the same inferred sort. -/
theorem candidates_map_exact :
    candidates host (change.thenMap motive) (catalog.map (fun candidate => candidate.reindex change)) =
      (candidates host motive catalog).attach.map (fun matched =>
        reindexListed host motive catalog change stable matched.val ((candidate_exact host motive catalog matched.val).mp matched.property)) := by
  rw [candidates_lift host motive catalog change stable catalog (fun _ present => present)]
  apply filterMap_eq_attach_map
  intro matched
  exact reindexIfListed_some host motive catalog change stable matched.val
    ((candidate_exact host motive catalog matched.val).mp matched.property)

private theorem resolve_candidates {A : Context.{u}} (code : Map A russellUniverse.{u})
    (sortEq : DecidableEq J.Obj) (entries : List (Candidate sorts X A)) :
    resolve host code sortEq entries =
      (match candidates host code entries with
      | [] => none
      | first :: rest =>
        let _ := sortEq
        if ∀ remaining ∈ rest, remaining.candidate.sort = first.candidate.sort then some first else none) := by
  unfold resolve
  cases candidates host code entries <;> rfl

variable (sortEq : DecidableEq J.Obj)

include stable in
private theorem resolve_bind_exact :
    resolve host (change.thenMap motive) sortEq (catalog.map (fun candidate => candidate.reindex change)) =
      (resolve host motive sortEq catalog).bind Lift := by
  classical
  rw [resolve_candidates host (change.thenMap motive), resolve_candidates host motive,
    candidates_lift host motive catalog change stable catalog (fun _ present => present)]
  cases matchedAt : candidates host motive catalog with
  | nil => rfl
  | cons first rest =>
    have firstPresent : first.candidate ∈ catalog :=
      (candidate_exact host motive catalog first).mp (matchedAt.symm ▸ List.mem_cons_self)
    let moved := reindexListed host motive catalog change stable first firstPresent
    have firstRead : Lift first = some moved := reindexIfListed_some host motive catalog change stable first firstPresent
    simp only [List.filterMap_cons, firstRead]
    have conditions : (∀ next ∈ rest.filterMap Lift, next.candidate.sort = moved.candidate.sort) ↔
        ∀ prior ∈ rest, prior.candidate.sort = first.candidate.sort := by
      constructor
      · intro after prior present
        have oldMember : prior ∈ candidates host motive catalog := matchedAt.symm ▸ List.mem_cons_of_mem _ present
        let lifted := reindexListed host motive catalog change stable prior ((candidate_exact host motive catalog prior).mp oldMember)
        have inTarget : lifted ∈ rest.filterMap Lift := List.mem_filterMap.mpr
          ⟨prior, present, reindexIfListed_some host motive catalog change stable prior ((candidate_exact host motive catalog prior).mp oldMember)⟩
        exact after lifted inTarget
      · intro before next present
        obtain ⟨prior, priorIn, chosen⟩ := List.mem_filterMap.mp present
        exact (lift_sort host motive catalog change stable chosen).trans (before prior priorIn)
    by_cases agrees : ∀ prior ∈ rest, prior.candidate.sort = first.candidate.sort
    · rw [ite_eq_left (conditions.mpr agrees), ite_eq_left agrees, Option.bind_some, firstRead]
    · rw [ite_eq_right (fun allowed => agrees (conditions.mp allowed)), ite_eq_right agrees]
      rfl

private theorem bind_eq_attach_map {A : Type m} {B : Type u} (input : Option A) (read : A → Option B)
    (f : {value // input = some value} → B) (specified : ∀ value, read value.val = some (f value)) :
    input.bind read = input.attach.map f := by
  cases input with
  | none => rfl
  | some chosen => exact specified ⟨chosen, rfl⟩

include stable in
/-- The actual resolver commutes with reindexing as an option, retaining
    the first chosen match and transporting its actual projection. -/
theorem resolve_map_exact :
    resolve host (change.thenMap motive) sortEq (catalog.map (fun candidate => candidate.reindex change)) =
      (resolve host motive sortEq catalog).attach.map (fun chosen =>
        reindexListed host motive catalog change stable chosen.val ((output_exact host motive sortEq catalog chosen.property).1)) := by
  rw [resolve_bind_exact host motive catalog change stable sortEq]
  apply bind_eq_attach_map
  intro chosen
  exact reindexIfListed_some host motive catalog change stable chosen.val ((output_exact host motive sortEq catalog chosen.property).1)

include stable in
theorem resolve_reindex_replay {matched : OldMatch} (found : resolve host motive sortEq catalog = some matched) :
    resolve host (change.thenMap motive) sortEq (catalog.map (fun candidate => candidate.reindex change)) =
      some (reindexListed host motive catalog change stable matched ((output_exact host motive sortEq catalog found).1)) := by
  rw [resolve_bind_exact host motive catalog change stable sortEq, found, Option.bind_some]
  exact reindexIfListed_some host motive catalog change stable matched ((output_exact host motive sortEq catalog found).1)

include stable in
theorem resolve_reindex_fields {matched : OldMatch} {moved : NewMatch}
    (before : resolve host motive sortEq catalog = some matched)
    (after : resolve host (change.thenMap motive) sortEq (catalog.map (fun candidate => candidate.reindex change)) = some moved) :
    moved.candidate.token = matched.candidate.token ∧ moved.candidate.sort = matched.candidate.sort ∧
      moved.candidate.code = change.thenMap matched.candidate.code ∧
      HEq moved.candidate.project (matched.candidate.reindex change).project := by
  have same := Option.some.inj (after.symm.trans (resolve_reindex_replay host motive catalog change stable sortEq before))
  subst moved
  exact ⟨rfl, rfl, rfl, HEq.rfl⟩

include stable in
/-- The selected interpretation is the original projection composed
    with the cartesian map of the actual motive's decoded family. -/
theorem resolve_reindex_interpret {matched : OldMatch} {moved : NewMatch}
    (before : resolve host motive sortEq catalog = some matched)
    (after : resolve host (change.thenMap motive) sortEq (catalog.map (fun candidate => candidate.reindex change)) = some moved) :
    HEq moved.interpret
      (cast (congrArg (fun family : Fibrant.{u+1,u} Δ => Map family.family.total (X.carrier matched.candidate.sort))
        (Russell.decodeFibrant_reindex motive change))
        (((Russell.decodeFibrant motive).family.reindexFamilyMap change).value.thenMap matched.interpret)) := by
  have same := Option.some.inj (after.symm.trans (resolve_reindex_replay host motive catalog change stable sortEq before))
  subst moved
  exact heq_of_eq (matched.interpret_reindex change ((stable matched.candidate
    ((output_exact host motive sortEq catalog before).1)).mpr matched.converts))

include stable in
theorem resolve_reindex_none_iff :
    resolve host (change.thenMap motive) sortEq (catalog.map (fun candidate => candidate.reindex change)) = none ↔
      resolve host motive sortEq catalog = none := by
  rw [resolve_bind_exact host motive catalog change stable sortEq]
  cases found : resolve host motive sortEq catalog with
  | none =>
    rw [Option.bind_none]
    constructor <;> intro _ <;> rfl
  | some matched =>
    rw [Option.bind_some, reindexIfListed_some host motive catalog change stable matched
      ((output_exact host motive sortEq catalog found).1)]
    constructor <;> intro rejected <;> cases rejected

end

end NatCubical.Glue.Sections.SignatureInferredResultSorts
