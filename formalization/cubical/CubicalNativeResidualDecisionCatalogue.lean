import CubicalNativeResidualReceiptCatalogue
import CubicalNativeResidualGapNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualDecisionCatalogue

open ScheduledRussellProducts (Small)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch
  (Marker MarkQuery Located locateMarked locateMarked_complete markedRoots)
open NativeJudgement (CompatibleStep)
open NativeJudgement.StepSearch (Inspection)
open ResidualReceiptCatalogue (ScopedProof View)
open ResidualReceiptDiscovery (Hints)

universe u

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

abbrev Decision (site : ScopedProof) := Inspection Integrated.searchRoots.moves site.proof.proof

/-- A negative entry rules out all integrated root steps at the
    registered proof. A positive entry retains the actual checked step. -/
structure Entry {Key : Type u} (view : View Key) where
  site : ScopedProof
  code : Key
  named : view.key site = some code
  decision : Decision site

variable {Key : Type u} (view : View Key)

def register (site : ScopedProof) (reply : Decision site) : Option (Entry view) :=
  (view.key site).attach.map fun name => ⟨site, name.val, name.property, reply⟩

theorem register_named (site : ScopedProof) (reply : Decision site) {code : Key}
    (named : view.key site = some code) : register view site reply = some ⟨site, code, named, reply⟩ := by
  have attach_some {value : Option Key} {code : Key} (eq : value = some code) :
      value.attach = some ⟨code, eq⟩ := by
    cases eq
    rfl
  unfold register
  rw [attach_some named]
  rfl

variable [DecidableEq Key] (entries : List (Entry view))

structure Match (site : ScopedProof) where
  entry : Entry view
  listed : entry ∈ entries
  same : entry.site = site

def Match.reply {site : ScopedProof} (chosen : Match view entries site) : Decision site :=
  chosen.same ▸ chosen.entry.decision

private def matchEntry (site : ScopedProof) (code : Key) (named : view.key site = some code)
    (row : {row // row ∈ entries}) : Option (Match view entries site) :=
  if matchesCode : row.val.code = code then
    some ⟨row.val, row.property, view.reflects (matchesCode ▸ row.val.named) named⟩
  else none

/-- Agreement of keys identifies the full native proof, including its
    telescope. This is the equality along which the decision is moved. -/
def lookup (site : ScopedProof) : Option (Match view entries site) :=
  match named : view.key site with
  | none => none
  | some code => entries.attach.findSome? (matchEntry view entries site code named)

theorem lookup_iff (site : ScopedProof) :
    (lookup view entries site).isSome = true ↔ ∃ row ∈ entries, row.site = site := by
  constructor
  · intro ready
    obtain ⟨found, _⟩ := Option.isSome_iff_exists.mp ready
    exact ⟨found.entry, found.listed, found.same⟩
  · rintro ⟨row, listed, equal⟩
    have named : view.key site = some row.code := equal ▸ row.named
    unfold lookup
    split
    · rename_i absent
      rw [named] at absent
      contradiction
    · rename_i code read
      have same := Option.some.inj (named.symm.trans read)
      exact List.findSome?_isSome_iff.mpr ⟨⟨row, listed⟩, List.mem_attach _ _, by simp [matchEntry, same]⟩

def query : Integrated.Partial.Query := fun proof =>
  (lookup view entries (ScopedProof.ofProof (pack proof))).map (Match.reply view entries)

theorem query_iff (proof : NativeJudgement true scope a) :
    (query view entries proof).isSome = true ↔
      ∃ row ∈ entries, row.site = ScopedProof.ofProof (pack proof) := by
  change ((lookup view entries (ScopedProof.ofProof (pack proof))).map (Match.reply view entries)).isSome = true ↔ _
  rw [Option.isSome_map, lookup_iff]

/-- A second row at the same site may select a different positive step,
    but it cannot disagree about whether a step exists. -/
theorem decision_consistent {site : ScopedProof} (first next : Decision site)
    (positive : ∃ step, first = .found step) :
    ∃ step, next = .found step := by
  obtain ⟨step, _⟩ := positive
  cases next with
  | found selected => exact ⟨selected, rfl⟩
  | absent denied => exact (denied step.val step.property).elim

def overlay (checks : Integrated.Partial.Query) : Integrated.Partial.Query :=
  fun proof => (checks proof).orElse fun _ => query view entries proof

theorem overlay_retains (checks : Integrated.Partial.Query) (proof : NativeJudgement true scope a)
    {answer : Inspection Integrated.searchRoots.moves proof} (already : checks proof = some answer) :
    overlay view entries checks proof = some answer := by
  change (checks proof).orElse _ = some answer
  rw [already]
  rfl

theorem overlay_answers (checks : Integrated.Partial.Query) (proof : NativeJudgement true scope a)
    (missing : checks proof = none) :
    overlay view entries checks proof = query view entries proof := by
  change (checks proof).orElse _ = query view entries proof
  rw [missing]
  rfl

theorem overlay_none_iff (checks : Integrated.Partial.Query) (proof : NativeJudgement true scope a) :
    overlay view entries checks proof = none ↔ checks proof = none ∧ query view entries proof = none := by
  change (checks proof).orElse _ = none ↔ _
  cases checks proof <;> simp

def negative (proof : NativeJudgement true scope a)
    (terminal : ∀ next, ¬ Integrated.Full (pack proof) next) :
    Inspection Integrated.searchRoots.moves proof :=
  .absent fun next move => terminal (pack next)
    (Integrated.exact_in_full (Integrated.exact_iff_compatible.mpr (.atProof (.root move))))

def collect (checks : Integrated.Partial.Query) (sites : List ScopedProof) : List (Entry view) :=
  sites.filterMap fun site => (checks site.proof.proof).bind (register view site)

omit [DecidableEq Key] in
theorem collect_contains (checks : Integrated.Partial.Query) (sites : List ScopedProof) (site : ScopedProof)
    (present : site ∈ sites) {reply : Decision site} (answered : checks site.proof.proof = some reply)
    {code : Key} (named : view.key site = some code) :
    (⟨site, code, named, reply⟩ : Entry view) ∈ collect view checks sites := by
  apply List.mem_filterMap.mpr
  refine ⟨site, present, ?_⟩
  change (checks site.proof.proof).bind _ = _
  rw [answered, Option.bind_some, register_named view site reply named]

section Gaps

variable (hints : Hints) (checks : Integrated.Partial.Query)

/-- Positive entries at previously unanswered premises. They are
    located in the actual native tree, without deciding arbitrary
    semantic root relations. -/
def gapAnswer (proof : NativeJudgement true scope a) : Option {after // Integrated.searchRoots.moves proof after} :=
  match checks proof, hints proof with
  | none, none =>
    match query view entries proof with
    | some (.found selected) => some selected
    | _ => none
  | _, _ => none

theorem gapAnswer_exact (proof : NativeJudgement true scope a)
    {selected : {after // Integrated.searchRoots.moves proof after}}
    (found : gapAnswer view entries hints checks proof = some selected) :
    checks proof = none ∧ hints proof = none ∧ query view entries proof = some (.found selected) := by
  unfold gapAnswer at found
  dsimp only at found
  split at found
  · rename_i unchecked unoffered
    split at found
    · rename_i answer answered
      have same := Option.some.inj found
      exact ⟨unchecked, unoffered, same ▸ answered⟩
    · contradiction
  · contradiction

def gapMarker : Marker :=
  fun proof => (gapAnswer view entries hints checks proof).isSome = true

private def testGap : MarkQuery (gapMarker view entries hints checks) :=
  fun proof => if found : (gapAnswer view entries hints checks proof).isSome = true then some ⟨found⟩ else none

def locateGap (current : NativeCutProof scope) :
    Option (Located (gapMarker view entries hints checks) current.proof) :=
  locateMarked (testGap view entries hints checks) current.proof

theorem locateGap_iff (current : NativeCutProof scope) :
    (locateGap view entries hints checks current).isSome = true ↔
      ∃ target, CompatibleStep (markedRoots (gapMarker view entries hints checks)) current.proof target := by
  constructor
  · intro present
    obtain ⟨location, _⟩ := Option.isSome_iff_exists.mp present
    exact ⟨_, location.applyRoot ⟨location.marked, rfl⟩⟩
  · rintro ⟨_, move⟩
    exact locateMarked_complete (testGap view entries hints checks) (fun proof marked => by
      change (gapAnswer view entries hints checks proof).isSome = true at marked
      unfold testGap
      dsimp only
      rw [dite_eq_left marked]
      rfl) move

def GapReply {current : NativeCutProof scope}
    (position : Located (gapMarker view entries hints checks) current.proof) :=
  (gapAnswer view entries hints checks position.proof).get position.marked

theorem gap_unanswered {current : NativeCutProof scope}
    (position : Located (gapMarker view entries hints checks) current.proof) :
    ResidualGapNormalization.unanswered hints checks position.proof := by
  let selected := GapReply view entries hints checks position
  have found : gapAnswer view entries hints checks position.proof = some selected :=
    Option.eq_some_of_isSome position.marked
  obtain ⟨unchecked, unoffered, _⟩ := gapAnswer_exact view entries hints checks position.proof found
  exact ⟨unchecked, unoffered, selected.val, selected.property⟩

/-- Replay the recorded answer in the actual dependent frame. -/
def repair {current : NativeCutProof scope}
    (position : Located (gapMarker view entries hints checks) current.proof) : NativeCutProof scope :=
  pack (position.frame.rebuild (GapReply view entries hints checks position).val)

theorem repair_exact {current : NativeCutProof scope}
    (position : Located (gapMarker view entries hints checks) current.proof) :
    Integrated.Exact current (repair view entries hints checks position) := by
  apply Integrated.exact_iff_compatible.mpr
  cases current
  exact .atProof (position.applyRoot (GapReply view entries hints checks position).property)

end Gaps

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualDecisionCatalogue
