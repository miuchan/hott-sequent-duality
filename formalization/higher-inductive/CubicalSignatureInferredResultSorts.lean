import CubicalSignatureGeneratedComputationSemantics

namespace NatCubical.Glue.Sections.SignatureInferredResultSorts

open SignatureIdentityCompiler SignatureSurface
open ConstructorIdentityIntegration
open SignatureGeneratedComputations (Occurrence Reading Site Parameters)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {SortLabel : Type m} {sorts : Names SortLabel J.Obj}
  {X : Diagram.{m,m,m} J} {Γ : Context.{u}}

/-- A declared result sort has a written name and a chosen realization
of its code on the scope being checked. -/
structure Candidate (sorts : Names SortLabel J.Obj) (X : Diagram.{m,m,m} J) (Γ : Context.{u}) where
  token : SortLabel
  sort : J.Obj
  declared : sorts.denotes token sort
  code : Map Γ russellUniverse.{u}
  project : Map (Russell.decodeFibrant code).family.total (X.carrier sort)

namespace Candidate

/-- A named constant sort uses the projection of the decoded
pullback as its interpretation. -/
def constant {Γ : Context.{m}}
    (token : SortLabel) (sort : J.Obj) (declared : sorts.denotes token sort)
    (ambient : Fibrant.{0,m} Russell.terminalContext) (identifies : ambient.family.total = X.carrier sort) :
    Candidate sorts X Γ where
  token := token
  sort := sort
  declared := declared
  code := MemberInput.typeCode ambient Γ
  project := identifies ▸ (MemberInput.realized (Γ := Γ) ambient).value

def reindex (candidate : Candidate sorts X Γ) {Δ : Context.{u}} (change : Map Δ Γ) :
    Candidate sorts X Δ where
  token := candidate.token
  sort := candidate.sort
  declared := candidate.declared
  code := change.thenMap candidate.code
  project := cast (congrArg (fun family : Fibrant.{u+1,u} Δ => Map family.family.total (X.carrier candidate.sort))
    (Russell.decodeFibrant_reindex candidate.code change))
    (((Russell.decodeFibrant candidate.code).family.reindexFamilyMap change).value.thenMap candidate.project)

end Candidate

variable (host : Host.{u}) (motive : Map Γ russellUniverse.{u})

structure Match (sorts : Names SortLabel J.Obj) (X : Diagram.{m,m,m} J) where
  candidate : Candidate sorts X Γ
  converts : host.converts motive candidate.code

namespace Match

variable {host motive} (matched : Match host motive sorts X)

/-- Conversion transports the declared projection to the exact
decoded family of the inferred motive. -/
def interpret : Map (Russell.decodeFibrant motive).family.total (X.carrier matched.candidate.sort) :=
  cast (congrArg (fun code => Map (Russell.decodeFibrant code).family.total (X.carrier matched.candidate.sort))
    (host.sound matched.converts).symm) matched.candidate.project

def reindex {Δ : Context.{u}} (change : Map Δ Γ)
    (preserved : host.converts (change.thenMap motive) (change.thenMap matched.candidate.code)) :
    Match host (change.thenMap motive) sorts X :=
  ⟨matched.candidate.reindex change, preserved⟩

/-- Reindexing an inferred sort projects through the actual pullback
of the originally decoded result family. -/
theorem interpret_reindex {Δ : Context.{u}} (change : Map Δ Γ)
    (preserved : host.converts (change.thenMap motive) (change.thenMap matched.candidate.code)) :
    (matched.reindex change preserved).interpret =
      cast (congrArg (fun family : Fibrant.{u+1,u} Δ =>
        Map family.family.total (X.carrier matched.candidate.sort)) (Russell.decodeFibrant_reindex motive change))
        (((Russell.decodeFibrant motive).family.reindexFamilyMap change).value.thenMap matched.interpret) := by
  rcases matched with ⟨⟨token, sort, declared, code, project⟩, agreement⟩
  have same := host.sound agreement
  dsimp only at same
  subst code
  rfl

end Match

private def readCandidate (candidate : Candidate sorts X Γ) : Option (Match host motive sorts X) :=
  match host.decide motive candidate.code with
  | .isTrue converts => some ⟨candidate, converts⟩
  | .isFalse _ => none

private theorem readCandidate_exact {candidate : Candidate sorts X Γ} {matched : Match host motive sorts X} :
    readCandidate host motive candidate = some matched ↔ matched.candidate = candidate := by
  constructor
  · intro accepted
    unfold readCandidate at accepted
    split at accepted
    · exact congrArg Match.candidate (Option.some.inj accepted).symm
    · cases accepted
  · intro same
    obtain ⟨which, converts⟩ := matched
    change which = candidate at same
    subst which
    unfold readCandidate
    cases host.decide motive candidate.code with
    | isTrue _ => rfl
    | isFalse rejected => exact (rejected converts).elim

def candidates (catalog : List (Candidate sorts X Γ)) : List (Match host motive sorts X) :=
  catalog.filterMap (readCandidate host motive)

theorem candidate_exact (catalog : List (Candidate sorts X Γ)) (matched : Match host motive sorts X) :
    matched ∈ candidates host motive catalog ↔ matched.candidate ∈ catalog := by
  rw [candidates, List.mem_filterMap]
  constructor
  · rintro ⟨candidate, member, read⟩
    exact (readCandidate_exact host motive).mp read ▸ (show candidate ∈ catalog from member)
  · intro member
    exact ⟨matched.candidate, member, (readCandidate_exact host motive).mpr rfl⟩

variable (sortEq : DecidableEq J.Obj) (catalog : List (Candidate sorts X Γ))

private def uniqueSort (readings : List (Match host motive sorts X)) : Option (Match host motive sorts X) :=
  match readings with
  | [] => none
  | first :: rest =>
    let _ := sortEq
    if ∀ next ∈ rest, next.candidate.sort = first.candidate.sort then some first else none

/-- Resolve the actual motive by the declared conversion judgement.
Several labels may name the same inferred sort. The first matching
label is retained when all matches designate that sort. -/
def resolve : Option (Match host motive sorts X) :=
  uniqueSort host motive sortEq (candidates host motive catalog)

private theorem uniqueSort_iff (readings : List (Match host motive sorts X)) :
    (uniqueSort host motive sortEq readings).isSome ↔
      ∃ chosen ∈ readings, ∀ next ∈ readings, next.candidate.sort = chosen.candidate.sort := by
  cases readings with
  | nil => simp [uniqueSort]
  | cons first rest =>
    let _ := sortEq
    simp only [uniqueSort]
    split
    · rename_i agrees
      constructor
      · intro _
        refine ⟨first, List.mem_cons_self, fun next present => ?_⟩
        rcases List.mem_cons.mp present with rfl | later
        · rfl
        · exact agrees next later
      · intro _
        rfl
    · rename_i differs
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨chosen, _, agrees⟩
        have impossible := differs fun next later =>
          (agrees next (List.mem_cons_of_mem _ later)).trans (agrees first List.mem_cons_self).symm
        exact impossible.elim

theorem resolve_iff :
    (resolve host motive sortEq catalog).isSome ↔
      ∃ chosen ∈ catalog, host.converts motive chosen.code ∧
        ∀ other ∈ catalog, host.converts motive other.code → other.sort = chosen.sort := by
  rw [resolve, uniqueSort_iff]
  constructor
  · rintro ⟨chosen, member, agrees⟩
    refine ⟨chosen.candidate, (candidate_exact host motive catalog chosen).mp member, chosen.converts, ?_⟩
    intro other present admission
    let next : Match host motive sorts X := ⟨other, admission⟩
    exact agrees next ((candidate_exact host motive catalog next).mpr present)
  · rintro ⟨chosen, member, admission, agrees⟩
    let first : Match host motive sorts X := ⟨chosen, admission⟩
    exact ⟨first, (candidate_exact host motive catalog first).mpr member,
      fun next present => agrees next.candidate ((candidate_exact host motive catalog next).mp present) next.converts⟩

private theorem uniqueSort_output (readings : List (Match host motive sorts X)) {chosen : Match host motive sorts X}
    (found : uniqueSort host motive sortEq readings = some chosen) :
    chosen ∈ readings ∧ ∀ next ∈ readings, next.candidate.sort = chosen.candidate.sort := by
  cases readings with
  | nil => cases found
  | cons first rest =>
    simp only [uniqueSort] at found
    split at found
    · rename_i agrees
      obtain rfl := Option.some.inj found
      refine ⟨List.mem_cons_self, fun next member => ?_⟩
      rcases List.mem_cons.mp member with rfl | later
      · rfl
      · exact agrees next later
    · cases found

theorem output_exact {chosen : Match host motive sorts X}
    (found : resolve host motive sortEq catalog = some chosen) :
    chosen.candidate ∈ catalog ∧
      ∀ next ∈ catalog, host.converts motive next.code → next.sort = chosen.candidate.sort := by
  obtain ⟨present, agrees⟩ := uniqueSort_output host motive sortEq (candidates host motive catalog) found
  refine ⟨(candidate_exact host motive catalog chosen).mp present, ?_⟩
  intro next member admission
  let candidate : Match host motive sorts X := ⟨next, admission⟩
  exact agrees candidate ((candidate_exact host motive catalog candidate).mpr member)

theorem resolve_singleton (candidate : Candidate sorts X Γ) (conversion : host.converts motive candidate.code) :
    resolve host motive sortEq [candidate] = some ⟨candidate, conversion⟩ := by
  have found := (readCandidate_exact host motive (candidate := candidate)
    (matched := ⟨candidate, conversion⟩)).mpr rfl
  simp only [resolve, candidates, List.filterMap_cons, List.filterMap_nil, found, uniqueSort]
  split
  · rfl
  · rename_i refused
    exact (refused fun _ present => (List.not_mem_nil present).elim).elim

theorem rejects_ambiguous {first next : Candidate sorts X Γ}
    (firstIn : first ∈ catalog) (nextIn : next ∈ catalog)
    (firstCode : host.converts motive first.code) (nextCode : host.converts motive next.code)
    (distinct : first.sort ≠ next.sort) :
    resolve host motive sortEq catalog = none := by
  cases found : resolve host motive sortEq catalog with
  | none => rfl
  | some which =>
    have impossible := (output_exact host motive sortEq catalog found).2
    exact (distinct ((impossible first firstIn firstCode).trans (impossible next nextIn nextCode).symm)).elim

section BaseChange

variable {Δ : Context.{u}} (change : Map Δ Γ)
  (stable : ∀ entry ∈ catalog, host.converts (change.thenMap motive) (change.thenMap entry.code) ↔
    host.converts motive entry.code)

include stable in
theorem resolve_reindex_iff :
    (resolve host (change.thenMap motive) sortEq (catalog.map (fun entry => entry.reindex change))).isSome ↔
      (resolve host motive sortEq catalog).isSome := by
  rw [resolve_iff, resolve_iff]
  constructor
  · rintro ⟨selected, present, reads, unique⟩
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
    refine ⟨original, member, (stable original member).mp reads, ?_⟩
    intro entry existsAt admits
    exact unique (entry.reindex change) (List.mem_map.mpr ⟨entry, existsAt, rfl⟩) ((stable entry existsAt).mpr admits)
  · rintro ⟨original, member, admits, unique⟩
    refine ⟨original.reindex change, List.mem_map.mpr ⟨original, member, rfl⟩, (stable original member).mpr admits, ?_⟩
    intro entry present reads
    obtain ⟨before, originalMember, rfl⟩ := List.mem_map.mp present
    exact unique before originalMember ((stable before originalMember).mp reads)

include stable in
theorem inferred_sort_reindex {original : Match host motive sorts X}
    {selected : Match host (change.thenMap motive) sorts X}
    (before : resolve host motive sortEq catalog = some original)
    (after : resolve host (change.thenMap motive) sortEq (catalog.map (fun entry => entry.reindex change)) = some selected) :
    selected.candidate.sort = original.candidate.sort := by
  have present := (output_exact host motive sortEq catalog before).1
  have exactSort := (output_exact host (change.thenMap motive) sortEq _ after).2
    (original.candidate.reindex change) (List.mem_map.mpr ⟨original.candidate, present, rfl⟩)
    ((stable original.candidate present).mpr original.converts)
  exact exactSort.symm

end BaseChange

section Computation

variable {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {adapter : SignatureCompleteTerms.Adapter Value} {locals : List (Value Γ)}
  {source : Occurrence registry}
  (reading : Reading environment external full supplier adapter locals source)

/-- Infer the result sort from the motive actually obtained by the
lexical checker, at its checked based scope. -/
def forReading (sortEq : DecidableEq J.Obj) (catalog : List (Candidate sorts X reading.binder.scope)) :=
  resolve host reading.motive.code sortEq catalog

variable {host}
  (result : Match host reading.motive.code sorts X)

def interpretation : Map reading.target (X.carrier result.candidate.sort) :=
  cast (congrArg (fun domain => Map domain (X.carrier result.candidate.sort)) reading.target_family.symm)
    result.interpret

/-- Put the inferred result sort into the generated computation site.
The source occurrence itself still determines the cube dimension. -/
def makeSite {VarLabel : Type m} (parameter : (d : Nat) × Γ.At d)
    (parameters : Parameters (VarLabel := VarLabel) sorts (Prefix.empty J)) :
    Site (VarLabel := VarLabel) sorts registry :=
  ⟨source, Γ, parameter, result.candidate.token, result.candidate.sort, result.candidate.declared, parameters⟩

end Computation

end NatCubical.Glue.Sections.SignatureInferredResultSorts
