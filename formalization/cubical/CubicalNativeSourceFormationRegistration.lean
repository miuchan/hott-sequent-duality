import CubicalGeneratedFormationInventory
import CubicalNativeAdaptiveResidualDecisions
import CubicalNativeScopedGlueElimination
import CubicalNativeScopedPathApplication

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.GeneratedFormation.SourceRegistration

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open RecursiveSystemTerms (pack)
open RecursiveSystemTerms.DependentNat.Unified
open ResidualReceiptCatalogue (ScopedProof)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c}

/-- A primitive comparison may decline any semantic equality test.
    The finite construction uses only supplied decisions. -/
abbrev Compare := (first next : Payload) → Option (Decidable (first = next))

private def tag : Payload → Nat
  | .given _ => 0
  | .code _ => 1
  | .pull _ => 2
  | .path _ => 3
  | .glue _ _ => 4

/-- Distinct literal payload constructors are already a negative test. -/
def compare (probe : Compare) : Compare := fun first next =>
  if same : tag first = tag next then probe first next
  else some (.isFalse (fun eq => same (congrArg tag eq)))

inductive Search (item : Payload) (entries : List Payload) where
  | found (index : Nat) (reads : entries[index]? = some item)
  | absent (missing : item ∉ entries)

def find (probe : Compare) (item : Payload) : (entries : List Payload) → Option (Search item entries)
  | [] => some (.absent List.not_mem_nil)
  | head :: tail =>
    match compare probe item head with
    | none => none
    | some (.isTrue same) => some (.found 0 (by subst head; rfl))
    | some (.isFalse different) =>
      (find probe item tail).map fun result => match result with
      | .found index reads => .found (index + 1) (by simpa only [List.getElem?_cons_succ] using reads)
      | .absent absent => .absent (fun present => (List.mem_cons.mp present).elim different absent)

theorem find_available (probe : Compare) (item : Payload) (entries : List Payload)
    (known : ∀ candidate ∈ entries, (compare probe item candidate).isSome = true) :
    (find probe item entries).isSome = true := by
  induction entries with
  | nil => rfl
  | cons head tail recurse =>
    obtain ⟨decision, chosen⟩ := Option.isSome_iff_exists.mp (known head List.mem_cons_self)
    rw [find, chosen]
    cases decision with
    | isTrue same => rfl
    | isFalse different =>
      rw [Option.isSome_map]
      exact recurse fun candidate present => known candidate (List.mem_cons_of_mem _ present)

structure Table where
  entries : List Payload
  distinct : entries.Nodup

def Table.empty : Table := ⟨[], List.nodup_nil⟩

def Table.names (table : Table) : Names := Names.ofList table.entries table.distinct

structure Extension (initial : Table) (input : List Payload) where
  result : Table
  retains : initial.entries <+: result.entries
  fromInput : ∀ item ∈ input, item ∈ result.entries
  origins : ∀ item ∈ result.entries, item ∈ initial.entries ∨ item ∈ input

def appendOne (probe : Compare) (initial : Table) (item : Payload) : Option (Extension initial [item]) :=
  (find probe item initial.entries).map fun answer =>
    match answer with
    | .found index reads =>
      ⟨initial, ⟨[], by simp⟩, fun candidate present =>
        (List.mem_singleton.mp present).symm ▸ List.mem_of_getElem? reads,
        fun _ present => .inl present⟩
    | .absent missing =>
      let result : Table := ⟨initial.entries ++ [item], by
        apply List.nodup_append.mpr
        refine ⟨initial.distinct, by simp, ?_⟩
        intro first inOld second inNew same
        subst first
        exact missing ((List.mem_singleton.mp inNew) ▸ inOld)⟩
      ⟨result, List.prefix_append _ _, fun _ present => List.mem_append_right _ present,
        fun _ present => List.mem_append.mp present⟩

def extend (probe : Compare) : (initial : Table) → (input : List Payload) → Option (Extension initial input)
  | initial, [] => some ⟨initial, ⟨[], by simp⟩, fun _ none => (List.not_mem_nil none).elim,
      fun _ present => .inl present⟩
  | initial, head :: tail => do
    let first ← appendOne probe initial head
    let rest ← extend probe first.result tail
    return ⟨rest.result, first.retains.trans rest.retains, fun item listed => by
      rcases List.mem_cons.mp listed with same | later
      · exact rest.retains.subset (first.fromInput item (List.mem_singleton.mpr same))
      · exact rest.fromInput item later,
      fun item present => by
        rcases rest.origins item present with earlier | later
        · exact (first.origins item earlier).imp id
            (fun same => List.mem_cons.mpr (.inl (List.mem_singleton.mp same)))
        · exact .inr (List.mem_cons_of_mem _ later)⟩

theorem extend_available (probe : Compare) (initial : Table) (input : List Payload)
    (known : ∀ item ∈ input, ∀ other ∈ initial.entries ++ input, (compare probe item other).isSome = true) :
    (extend probe initial input).isSome = true := by
  induction input generalizing initial with
  | nil => rfl
  | cons head tail recurse =>
    have ready : (appendOne probe initial head).isSome = true := by
      rw [appendOne, Option.isSome_map]
      exact find_available probe head initial.entries (fun other listed =>
        known head List.mem_cons_self other (List.mem_append_left _ listed))
    obtain ⟨first, added⟩ := Option.isSome_iff_exists.mp ready
    have later : (extend probe first.result tail).isSome = true := by
      apply recurse
      intro item listed other seen
      apply known item (List.mem_cons_of_mem _ listed) other
      apply List.mem_append.mpr
      rcases List.mem_append.mp seen with old | fresh
      · exact (first.origins other old).imp id (fun member =>
          List.mem_cons.mpr (.inl (List.mem_singleton.mp member)))
      · exact .inr (List.mem_cons_of_mem _ fresh)
    simp only [extend, added, Option.bind_eq_bind, Option.bind_some]
    obtain ⟨_, success⟩ := Option.isSome_iff_exists.mp later
    rw [success]
    rfl

private def checkedComparisons (probe : Compare) (entries : List Payload) : Bool :=
  entries.all fun first => entries.all fun next => (compare probe first next).isSome

structure Registry (probe : Compare) where
  table : Table
  closed : ∀ first ∈ table.entries, ∀ next ∈ table.entries, (compare probe first next).isSome = true

def Registry.resolve {probe : Compare} (registry : Registry probe) : Resolver registry.table.names :=
  fun item => (find probe item registry.table.entries).bind fun answer => match answer with
    | .found index reads => some ⟨index, reads⟩
    | .absent _ => none

theorem Registry.resolves {probe : Compare} (registry : Registry probe) {item : Payload}
    (present : item ∈ registry.table.entries) : (registry.resolve item).isSome = true := by
  obtain ⟨answer, found⟩ := Option.isSome_iff_exists.mp
    (find_available probe item registry.table.entries (registry.closed item present))
  unfold resolve
  rw [found, Option.bind_some]
  cases answer with
  | found => rfl
  | absent missing => exact (missing present).elim

theorem Registry.complete {probe : Compare} (registry : Registry probe) : registry.resolve.Complete := by
  rintro item ⟨name⟩
  exact registry.resolves (List.mem_of_getElem? name.reads)

structure Registered (probe : Compare) (initial : Table) (input : List Payload) where
  registry : Registry probe
  retains : initial.entries <+: registry.table.entries
  includes : ∀ item ∈ input, item ∈ registry.table.entries

theorem Registered.retains_name {probe : Compare} {initial : Table} {input : List Payload}
    (registered : Registered probe initial input) {index : Nat} {item : Payload}
    (old : initial.names.lookup index = some item) : registered.registry.table.names.lookup index = some item := by
  obtain ⟨suffix, entries⟩ := registered.retains
  change registered.registry.table.entries[index]? = some item
  change initial.entries[index]? = some item at old
  have bound := (List.getElem?_eq_some_iff.mp old).choose
  rw [← entries, List.getElem?_append_left (l₂ := suffix) bound]
  exact old

/-- Check comparisons only on the finite retained atoms. Successful
    construction certifies a complete resolver on its exact name table. -/
def build (probe : Compare) (initial : Table) (input : List Payload) :
    Option (Registered probe initial input) := do
  let final ← extend probe initial input
  if ready : checkedComparisons probe final.result.entries = true then
    some ⟨⟨final.result, fun first listed other present =>
      List.all_eq_true.mp (List.all_eq_true.mp ready first listed) other present⟩, final.retains, final.fromInput⟩
  else none

theorem build_available (probe : Compare) (initial : Table) (input : List Payload)
    (known : ∀ first ∈ initial.entries ++ input, ∀ next ∈ initial.entries ++ input, (compare probe first next).isSome = true) :
    (build probe initial input).isSome = true := by
  obtain ⟨final, checked⟩ := Option.isSome_iff_exists.mp (extend_available probe initial input (fun item listed =>
    known item (List.mem_append_right _ listed)))
  have ready : checkedComparisons probe final.result.entries = true := by
    apply List.all_eq_true.mpr
    intro first listed
    apply List.all_eq_true.mpr
    intro next present
    exact known first (List.mem_append.mpr (final.origins first listed)) next
      (List.mem_append.mpr (final.origins next present))
  simp only [build, checked, Option.bind_eq_bind, Option.bind_some, dite_eq_left ready, Option.isSome_some]

/-- Existing exact names can provide the primitive comparisons for a
    finite table. Unnamed payloads remain outside this comparison. -/
def compareByNames {names : Names} (resolve : Resolver names) : Compare := fun first next => do
  let left ← resolve first
  let right ← resolve next
  return decidable_of_iff (left.name = right.name) ⟨left.payload_eq right, left.name_eq right⟩

section NativeInventory

open ResidualReceiptCatalogue (ScopedProof)
open NativeCutProof (computedPathRedex declaredPathRedex glueRedex)
open DependentPaths (Ambient BoundaryMatches Endpoints Interval computedEndpoints line)

/-- Extra primitive observations demanded by the active native rules.
    For example, a Path application needs the entire applied line, not
    only the inferred pullback of its result. -/
def headFields : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
    NativeJudgement true scope a → List Payload
  | _, _, _, _, _, .pathApply form chosen _ _ => Inventory.fields (.path form chosen)
  | _, _, _, _, _, .unglue formed _ => Inventory.fields formed.tree
  | _, _, _, _, _, .apply (domain := domain) selected _ _ => .given domain :: Inventory.fields selected
  | _, _, _, _, _, .first (bodyType := family) _ _ => [.given family]
  | _, _, _, _, _, .second (domain := domain) selected _ => .given domain :: Inventory.fields selected
  | _, _, _, _, _, .convert (before := before) _ iso _ =>
    [.pull iso.forward.value, .pull iso.backward.value, .pull (Map.identityMap before.family.total)]
  | _, _, _, _, _, _ => []

def siteFields (site : ScopedProof) : List Payload :=
  Inventory.fields site.proof.proof.formation ++ headFields site.proof.proof

/-- The actual compiled proof supplies the inventory from every typed
    premise, including the two Path endpoints and the ordered Kan walls. -/
def proofFields (proof : NativeCutProof scope) : List Payload :=
  (AdaptiveResidualDecisions.premises proof.proof).flatMap siteFields

theorem siteFields_listed (proof : NativeCutProof scope) {site : ScopedProof} {payload : Payload}
    (listed : site ∈ AdaptiveResidualDecisions.premises proof.proof) (needed : payload ∈ siteFields site) :
    payload ∈ proofFields proof :=
  List.mem_flatMap_of_mem listed needed

theorem headFields_listed (proof : NativeCutProof scope) {payload : Payload} (needed : payload ∈ headFields proof.proof) :
    payload ∈ proofFields proof := by
  apply siteFields_listed proof (site := ScopedProof.ofProof proof)
  · rw [AdaptiveResidualDecisions.premises.eq_def]
    exact List.mem_cons_self
  · exact List.mem_append_right _ needed

def buildProof (probe : Compare) (initial : Table) (proof : NativeCutProof scope) :
    Option (Registered probe initial (proofFields proof)) :=
  build probe initial (proofFields proof)

theorem buildProof_available (probe : Compare) (initial : Table) (proof : NativeCutProof scope)
    (known : ∀ first ∈ initial.entries ++ proofFields proof, ∀ next ∈ initial.entries ++ proofFields proof,
      (compare probe first next).isSome = true) :
    (buildProof probe initial proof).isSome = true :=
  build_available probe initial (proofFields proof) known

theorem Registered.certificate {probe : Compare} {initial : Table} {input : List Payload}
    (registered : Registered probe initial input) (form : Derivation c A)
    (covered : ∀ primitive ∈ Inventory.fields form, primitive ∈ input) :
    Nonempty (Certificate registered.registry.table.names form) := by
  apply Inventory.certificate_of_fields
  intro item needed
  have ready := registered.registry.resolves (registered.includes item (covered item needed))
  obtain ⟨named, _⟩ := Option.isSome_iff_exists.mp ready
  exact ⟨named⟩

def exposePath (probe : Compare) (initial : Table) (proof : NativeCutProof scope) :
    Option (ScopedPathApplication.Head proof) :=
  (buildProof probe initial proof).bind fun registered =>
    ScopedPathApplication.expose registered.registry.resolve proof.proof

def exposeGlue (probe : Compare) (initial : Table) (proof : NativeCutProof scope) :
    Option (ScopedGlueElimination.Head proof) :=
  (buildProof probe initial proof).bind fun registered =>
    ScopedGlueElimination.expose registered.registry.resolve proof.proof

theorem expose_computed_available (probe : Compare) (initial : Table) {ambient : Ambient c} {value : Section ambient}
    (body : NativeJudgement false scope.dimension value) (position : Map c Interval)
    (ready : (buildProof probe initial (computedPathRedex body position)).isSome = true) :
    (exposePath probe initial (computedPathRedex body position)).isSome = true := by
  obtain ⟨registered, found⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨certificate⟩ := registered.certificate (.path body.formation (line (computedEndpoints value)))
    (fun item needed => headFields_listed (computedPathRedex body position) needed)
  simp only [exposePath, found]
  exact ScopedPathApplication.expose_computed registered.registry.resolve body position
    registered.registry.complete certificate

theorem expose_declared_available (probe : Compare) (initial : Table) {ambient : Ambient c} {value : Section ambient}
    {ends : Endpoints ambient} (boundary : ∀ side, NativeJudgement false scope (ends side))
    (body : NativeJudgement false scope.dimension value) (checked : BoundaryMatches value ends) (position : Map c Interval)
    (ready : (buildProof probe initial (declaredPathRedex boundary body checked position)).isSome = true) :
    (exposePath probe initial (declaredPathRedex boundary body checked position)).isSome = true := by
  obtain ⟨registered, found⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨certificate⟩ := registered.certificate (.path body.formation (line ends))
    (fun item needed => headFields_listed (declaredPathRedex boundary body checked position) needed)
  simp only [exposePath, found]
  exact ScopedPathApplication.expose_declared registered.registry.resolve boundary body checked position
    registered.registry.complete certificate

theorem expose_glue_available (probe : Compare) (initial : Table) (formed : DependentGlue.Formation c)
    {whole : Section formed.input.base} {side : Section formed.input.part}
    (base : NativeJudgement false scope whole) (part : NativeJudgement false (.face scope formed.input.face) side)
    (valid : DependentGlue.Compatible formed.input whole side) (chosen : base.formation = formed.base)
    (ready : (buildProof probe initial (glueRedex formed base part valid)).isSome = true) :
    (exposeGlue probe initial (glueRedex formed base part valid)).isSome = true := by
  obtain ⟨registered, found⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨certificate⟩ := registered.certificate formed.tree
    (fun item needed => headFields_listed (glueRedex formed base part valid) needed)
  simp only [exposeGlue, found]
  exact congrArg Option.isSome (ScopedGlueElimination.expose_checked registered.registry.resolve
    formed base part valid chosen registered.registry.complete certificate)

end NativeInventory

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.GeneratedFormation.SourceRegistration
