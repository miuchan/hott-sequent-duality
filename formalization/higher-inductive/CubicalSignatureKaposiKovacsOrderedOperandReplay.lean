import CubicalSignatureKaposiKovacsProductOperandCatalogue

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsOrderedOperandReplay

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsPairedProductTails (Related Replays)
open SignatureKaposiKovacsProductOperandCatalogue (operandCode related_code Catalogue)
open SignatureLexicalRecheckAssembly (ReadAgrees)

universe u

noncomputable section

/-- The order visited by the actual operand reader. Each positive cut
    examines its argument before continuing through its function. -/
def operandSources : RawTerm → List RawTerm
  | .positiveApply function input => input :: operandSources function
  | .externalApply function _ => operandSources function
  | _ => []

theorem operandSources_rename (addresses : Nat → Nat) (written : RawTerm) :
    operandSources (term addresses written) = (operandSources written).map (term addresses) := by
  induction written <;> simp_all only [term, operandSources, List.map_nil, List.map_cons]

def hit (host : Host.{u}) (scope : Scope.{u}) (expected : Map scope.total russellUniverse.{u}) (candidate : RawTerm) :
    Option (Host.ComputedProductProvenance scope) := by
  classical
  exact (RawTerm.readComputedProductProvenance host scope candidate).filter fun entry => operandCode entry = expected

theorem hit_iff {host : Host.{u}} {scope : Scope.{u}} {expected : Map scope.total russellUniverse.{u}}
    {candidate : RawTerm} {entry : Host.ComputedProductProvenance scope} :
    hit host scope expected candidate = some entry ↔
      RawTerm.readComputedProductProvenance host scope candidate = some entry ∧ operandCode entry = expected := by
  classical
  simp only [hit, Option.filter_eq_some_iff, decide_eq_true_eq]

/-- The syntax order is an exact decomposition of the existing native
    lookup, including all original misses and its first selected entry. -/
theorem read_eq_search (host : Host.{u}) (scope : Scope.{u}) (expected : Map scope.total russellUniverse.{u})
    (written : RawTerm) : RawTerm.readCodeProductOperand host scope expected written =
      (operandSources written).findSome? (hit host scope expected) := by
  induction written with
  | positiveApply function input prior _ =>
    rw [RawTerm.readCodeProductOperand, operandSources, List.findSome?_cons, prior]
    change (hit host scope expected input).orElse _ = _
    cases hit host scope expected input <;> rfl
  | externalApply function _ prior =>
    rw [RawTerm.readCodeProductOperand, operandSources, prior]
  | _ => rfl

theorem selected_code {host : Host.{u}} {scope : Scope.{u}} {expected : Map scope.total russellUniverse.{u}}
    {written : RawTerm} {entry : Host.ComputedProductProvenance scope}
    (selected : RawTerm.readCodeProductOperand host scope expected written = some entry) : operandCode entry = expected := by
  rw [read_eq_search] at selected
  obtain ⟨_, _, found⟩ := List.exists_of_findSome?_eq_some selected
  exact (hit_iff.mp found).2

variable {old next : Scope.{u}} (source target : Host.{u}) (move : ScopeChange old next)
  (written : RawTerm) (expected : Map old.total russellUniverse.{u}) (newExpected : Map next.total russellUniverse.{u})

abbrev OperandReplay (written moved : RawTerm) : Prop :=
  ReadAgrees (Related move.rename.change) (RawTerm.readCodeProductOperand source old expected written)
    (RawTerm.readCodeProductOperand target next newExpected moved)

/-- Only an earlier candidate that failed the source's exact-code
    test can preempt the rechecked original winner. Both new hits are
    actual native reads at the same declared key. -/
def ShadowReplay : Prop :=
  ∀ {earlier later : List RawTerm} {selected candidate : RawTerm}
    {before : Host.ComputedProductProvenance old} {canonical first : Host.ComputedProductProvenance next},
    operandSources written = earlier ++ selected :: later →
    (∀ other ∈ earlier, hit source old expected other = none) →
    hit source old expected selected = some before →
    candidate ∈ earlier → hit target next newExpected (term move.rename.index candidate) = some first →
    hit target next newExpected (term move.rename.index selected) = some canonical →
    Related move.rename.change before canonical → Related move.rename.change before first

/-- The original accepting address remains a matching checked address
    in the target, even when the ordered search selects an earlier one. -/
theorem hit_rechecks (names : newExpected = move.rename.change.thenMap expected)
    {candidate : RawTerm} (replay : Replays source target move candidate (term move.rename.index candidate))
    {entry : Host.ComputedProductProvenance old} (accepted : hit source old expected candidate = some entry) :
    ∃ moved, hit target next newExpected (term move.rename.index candidate) = some moved ∧
      Related move.rename.change entry moved := by
  obtain ⟨native, code⟩ := hit_iff.mp accepted
  obtain ⟨canonical, canonicalAt, related⟩ := replay entry native
  exact ⟨canonical,
    hit_iff.mpr ⟨canonicalAt, (related_code related).trans ((congrArg move.rename.change.thenMap code).trans names.symm)⟩,
    related⟩

/-- Keep the actual target search order. A target earlier hit is
    compared against the moved original selection and can retain the
    whole tail comparison. No earlier target miss is required. -/
theorem rechecks (names : newExpected = move.rename.change.thenMap expected)
    (candidates : ∀ candidate ∈ operandSources written,
      Replays source target move candidate (term move.rename.index candidate))
    (shadow : ShadowReplay source target move written expected newExpected) :
    OperandReplay source target move expected newExpected written (term move.rename.index written) := by
  intro original sourceAt
  rw [read_eq_search] at sourceAt ⊢
  obtain ⟨earlier, selected, later, split, atSelected, earlierMiss⟩ := List.findSome?_eq_some_iff.mp sourceAt
  have present : selected ∈ operandSources written := by rw [split]; simp
  obtain ⟨canonical, canonicalHit, related⟩ := hit_rechecks source target move expected newExpected names
    (candidates selected present) atSelected
  rw [operandSources_rename, split, List.map_append, List.map_cons, List.findSome?_append]
  cases targetAt : (earlier.map (term move.rename.index)).findSome? (hit target next newExpected) with
  | none =>
    rw [List.findSome?_cons, canonicalHit]
    exact ⟨canonical, rfl, related⟩
  | some first =>
    obtain ⟨raw, contains, found⟩ := List.exists_of_findSome?_eq_some targetAt
    obtain ⟨candidate, returns, rfl⟩ := List.mem_map.mp contains
    exact ⟨first, rfl, shadow split earlierMiss atSelected returns found canonicalHit related⟩

namespace ShadowReplay

/-- A deterministic catalogue of complete native entries supplies
    compatibility for both actual target candidates, at their exact key. -/
theorem ofCatalogue (names : newExpected = move.rename.change.thenMap expected) (catalogue : Catalogue next)
    (tracked : catalogue.Tracks target (fun candidate => candidate ∈ (operandSources written).map (term move.rename.index))) :
    ShadowReplay source target move written expected newExpected := by
  intro earlier later selected candidate before canonical first split _ oldAt earlierAt found canonicalHit related
  obtain ⟨_, expectedBefore⟩ := hit_iff.mp oldAt
  obtain ⟨foundAt, expectedFirst⟩ := hit_iff.mp found
  obtain ⟨canonicalAt, _⟩ := hit_iff.mp canonicalHit
  have canonicalMem : term move.rename.index selected ∈ (operandSources written).map (term move.rename.index) := by
    rw [split]
    exact List.mem_map.mpr ⟨selected, by simp, rfl⟩
  have foundMem : term move.rename.index candidate ∈ (operandSources written).map (term move.rename.index) := by
    rw [split]
    exact List.mem_map.mpr ⟨candidate, List.mem_append_left _ earlierAt, rfl⟩
  exact Catalogue.Tracks.related_of_collision catalogue tracked related canonicalMem canonicalAt foundMem foundAt
    (expectedFirst.trans (names.trans (congrArg move.rename.change.thenMap expectedBefore.symm)))

end ShadowReplay

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsOrderedOperandReplay
