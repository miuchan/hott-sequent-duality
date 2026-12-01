import CubicalSignatureAdaptivePrefixLimits
import CubicalSignatureScopedFreshSearch

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.AdaptiveFiniteWindows

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open PointwiseCompiler (BodyReading)
open GeneratedPrefixes (Address)
open AppendConstruction
open ScopedDependencyAssembly (ScopedRaw Selection Needs Strict scopedSource scoped_raw_domain scoped_raw_index scoped_raw_cell)
open PrefixLimits (Prefix Cover)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {whole : Table SortLabel VarLabel Token Root Label}
  (header : Table.Checked sorts whole) (body : Body (J := J) whole)

set_option hygiene false in
local notation "Key" => Address body
set_option hygiene false in
local notation "Closed" => Selection header body

/-- Close a finite list of actual raw declaration addresses under the
resolved dependency relation. Cyclic dependencies use the same rule. -/
def requested (names : List (Key)) : Closed where
  keeps address := ∃ parent ∈ names, (Selection.after header body parent).keeps address
  closed edge member := by
    obtain ⟨parent,listed,path⟩ := member
    exact ⟨parent,listed,(Selection.after header body parent).closed edge path⟩

theorem requested_contains {names : List (Key)} {address : Key} (listed : address ∈ names) :
    (requested header body names).keeps address :=
  ⟨address,listed,Selection.after_contains address⟩

theorem requested_least {names : List (Key)} (part : Closed)
    (keeps : ∀ address ∈ names, part.keeps address) {key : Key}
    (found : (requested header body names).keeps key) : part.keeps key := by
  obtain ⟨given,listed,arises⟩ := found
  exact Selection.after_contained (keeps given listed) key arises

theorem requested_append (first next : List (Key)) (address : Key) :
    (requested header body (first ++ next)).keeps address ↔
      (requested header body first).keeps address ∨ (requested header body next).keeps address := by
  constructor
  · rintro ⟨parent, listed, seen⟩
    rcases List.mem_append.mp listed with one | two
    · exact .inl ⟨parent,one,seen⟩
    · exact .inr ⟨parent,two,seen⟩
  · rintro (⟨parent,listed,seen⟩ | ⟨parent,listed,seen⟩)
    · exact ⟨parent,List.mem_append_left next listed,seen⟩
    · exact ⟨parent,List.mem_append_right first listed,seen⟩

/-- Finiteness counts actual root, index-law and cell addresses. The
external choices and argument index types at one root stay unchanged. -/
def FiniteSelection (part : Closed) : Prop :=
  ∃ names : List (Key), ∀ address, part.keeps address ↔ address ∈ names

def FiniteFootprints : Prop :=
  ∀ address : Key, FiniteSelection header body (Selection.after header body address)

private theorem finite_of_bound {part : Closed} (names : List (Key)) (within : ∀ address, part.keeps address → address ∈ names) :
    FiniteSelection header body part := by
  classical
  refine ⟨names.filter (fun address => decide (part.keeps address)),?_⟩
  intro address
  constructor
  · intro kept
    exact List.mem_filter.mpr ⟨within address kept,decide_eq_true_eq.mpr kept⟩
  · intro kept
    exact decide_eq_true_eq.mp (List.mem_filter.mp kept).2

theorem finite_of_contained {part larger : Closed} (includes : ∀ address, part.keeps address → larger.keeps address)
    (finite : FiniteSelection header body larger) : FiniteSelection header body part := by
  obtain ⟨names, lists⟩ := finite
  exact finite_of_bound header body names fun name found => (lists name).mp (includes name found)

theorem requested_finite (footprints : FiniteFootprints header body) (names : List (Key)) :
    FiniteSelection header body (requested header body names) := by
  let visits (parent : Key) := Classical.choose (footprints parent)
  refine ⟨names.flatMap visits,?_⟩
  intro address
  constructor
  · rintro ⟨parent,listed,path⟩
    exact List.mem_flatMap.mpr ⟨parent,listed,(Classical.choose_spec (footprints parent) address).mp path⟩
  · intro inside
    obtain ⟨parent,listed,path⟩ := List.mem_flatMap.mp inside
    exact ⟨parent,listed,(Classical.choose_spec (footprints parent) address).mpr path⟩

variable (source : ScopedRaw header body)

set_option hygiene false in
local notation "Local(" part ")" => scopedSource source (part) sortEq
set_option hygiene false in
local notation "LocalHead(" part ")" => checkedHeader whole (part).visible header
set_option hygiene false in
local notation "Checked(" part ")" => AdaptiveGuards.Scoped.Conditions (Local(part)).checked.directShape C

/-- Exact replay for one actual independently recovered window. -/
theorem window_accepts_iff (part : Closed) :
    (AdaptiveSequential.check (Local(part)).raw C sorts sortEq).isSome ↔ Checked(part) := by
  unfold AdaptiveSequential.check
  rw [Table.check_replay sorts (table whole part.visible) Assembly.classical Assembly.classical_complete (LocalHead(part))]
  change (((Local(part)).raw.lower (LocalHead(part)) sortEq Assembly.classical).attach.bind _).isSome ↔ _
  rw [Option.attach_eq_some _ ⟨(Local(part)).named,(Local(part)).lowered⟩]
  change (((Local(part)).named.scope sortEq Assembly.classical).bind _).isSome ↔ _
  rw [(Local(part)).scope_replay whole part.visible]
  simp only [Option.bind_some]
  have meaning := AdaptiveGuards.Scoped.run_iff (Local(part)).checked.directShape C Assembly.classical Assembly.classical_complete
  cases result : AdaptiveGuards.Scoped.run (Local(part)).checked.directShape C Assembly.classical with
  | none => simpa only [result, Option.isSome_none] using meaning
  | some guards => simpa only [result, Option.isSome_some] using meaning

private def copyScope {N : Type m} {sig : Signature J} {names : Names N sig.Operation}
    {first next : DeclarativeRaw.Named.Source VarLabel names}
    (same : first = next) (found : first.Scoped) (guards : AdaptiveGuards.Scoped.Conditions found.directShape C) :
    { scope : next.Scoped // AdaptiveGuards.Scoped.Conditions scope.directShape C } := by
  cases same
  exact ⟨found,guards⟩

/-- Turn one accepted closed window into the actual certificate used
by the adaptive limit compiler, with all original source addresses. -/
noncomputable def asPrefix (part : Closed) (guards : Checked(part)) : PrefixLimits.Prefix (C := C) header body := by
  let read := Classical.choose (BodyReading.reflect (LocalHead(part)) sortEq (Local(part)).raw (Local(part)).lowered)
  have reads := Classical.choose_spec (BodyReading.reflect (LocalHead(part)) sortEq (Local(part)).raw (Local(part)).lowered)
  let scope := copyScope (C := C) reads.symm (Local(part)).checked guards
  exact ⟨part.visible,(Local(part)).raw,read,scope.val,scope.property,
    fun name => name.val,fun name => name.val,
    scoped_raw_domain source part, scoped_raw_index source part, scoped_raw_cell source part⟩

variable {N : Type m} (family : N → Closed) (guards : ∀ level, Checked(family level))

/-- Every actual address is recovered by a small family of windows. -/
def AddressesCovered : Prop := ∀ address : Key, ∃ level, (family level).keeps address

theorem actual_cover (hits : AddressesCovered header body family) :
    Cover header body (fun level => asPrefix (sortEq := sortEq) header body source (family level) (guards level)) := by
  apply PrefixLimits.Cover.of_roots
  · intro root
    exact hits (.root root)
  · intro i d name
    obtain ⟨level,retained⟩ := hits (.index name)
    exact ⟨level,⟨name,retained⟩,rfl⟩
  · intro name
    obtain ⟨level,retained⟩ := hits (.cell name)
    exact ⟨level,⟨name,retained⟩,rfl⟩

include guards in
theorem family_accepts (hits : AddressesCovered header body family) :
    (AdaptiveSequential.check body C sorts sortEq).isSome :=
  Option.isSome_of_eq_some (PrefixLimits.compiler_exact (actual_cover header body source family guards hits))

section FiniteCovers

/-- A checked finite cover stores the actual independently assembled
windows and certifies that no raw declaration address is lost. -/
structure FiniteWindows where
  Index : Type m
  windows : Index → Closed
  finite : ∀ level, FiniteSelection header body (windows level)
  guards : ∀ level, Checked(windows level)
  covered : AddressesCovered header body windows

namespace FiniteWindows

variable {header body source} (data : FiniteWindows header body source (C := C) (sortEq := sortEq))

/-- The finite criteria produce the same certificate expected by the
adaptive limit, free model, and dependent section constructions. -/
noncomputable def prefixes (level : data.Index) : PrefixLimits.Prefix (C := C) header body :=
  asPrefix header body source (data.windows level) (data.guards level)

theorem cover : Cover header body data.prefixes :=
  actual_cover header body source data.windows data.guards data.covered

include data in
theorem acceptance : (AdaptiveSequential.check body C sorts sortEq).isSome :=
  family_accepts header body source data.windows data.guards data.covered

include data in
theorem footprints : FiniteFootprints header body := by
  intro address
  obtain ⟨level,present⟩ := data.covered address
  exact finite_of_contained header body (Selection.after_contained present) (data.finite level)

end FiniteWindows

/-- Accepted source syntax reflects to every closed window; returning
to the global acceptance can be verified on finite requested lists.
The criterion applies to cyclic raw dependency graphs. -/
theorem whole_accepts_iff_requested :
    (AdaptiveSequential.check body C sorts sortEq).isSome ↔
      ∀ names : List (Key), (AdaptiveSequential.check (Local(requested header body names)).raw C sorts sortEq).isSome := by
  constructor
  · intro found names
    exact (window_accepts_iff header body source (requested header body names)).mpr
      (ScopedDependencyAssembly.conditions_restrict source C sortEq (requested header body names)
        ((ScopedDependencyAssembly.whole_check_conditions source C sortEq).mp found))
  · intro all
    let windows : List (Key) → Closed := requested header body
    have checked (request : List (Key)) : Checked(windows request) :=
      (window_accepts_iff header body source (windows request)).mp (all request)
    have covered : AddressesCovered header body windows :=
      fun address => ⟨[address],requested_contains header body (List.mem_singleton_self _)⟩
    exact family_accepts header body source windows checked covered

/-- Canonical windows are the least finite closed selections containing
their requested addresses. Concatenation is their common extension. -/
noncomputable def finiteWindowsOf
    (bounded : FiniteFootprints header body)
    (accepted : (AdaptiveSequential.check body C sorts sortEq).isSome) :
    FiniteWindows header body source (C := C) (sortEq := sortEq) where
  Index := List (Key)
  windows := requested header body
  finite := requested_finite header body bounded
  guards names := (window_accepts_iff header body source (requested header body names)).mp
    ((whole_accepts_iff_requested header body source).mp accepted names)
  covered address := ⟨[address],requested_contains header body (List.mem_singleton_self _)⟩

/-- Exact criterion for an arbitrary small independently scoped source
to admit a finite adaptive window cover. Finiteness applies to raw
declaration footprints, while the actual guard assertions can still
quantify over arbitrary small argument and external index families. -/
theorem finite_windows_iff :
    Nonempty (FiniteWindows header body source (C := C) (sortEq := sortEq)) ↔
      FiniteFootprints header body ∧ (AdaptiveSequential.check body C sorts sortEq).isSome :=
  ⟨fun ⟨data⟩ => ⟨data.footprints,data.acceptance⟩,
    fun ⟨finite,accepted⟩ => ⟨finiteWindowsOf header body source finite accepted⟩⟩

/-- In particular, one may supply the checker outcomes at the canonical
finite windows to produce the full compiled presentation. -/
noncomputable def finiteWindowsOfChecks (bounded : FiniteFootprints header body)
    (verified : ∀ names : List (Key), (AdaptiveSequential.check (Local(requested header body names)).raw C sorts sortEq).isSome) :
    FiniteWindows header body source (C := C) (sortEq := sortEq) :=
  finiteWindowsOf header body source bounded ((whole_accepts_iff_requested header body source).mpr verified)

end FiniteCovers



section Refinement

/-- The intersection of two independently selected windows retains
all and only their common original addresses. -/
def intersect (first next : Closed) : Closed where
  keeps address := first.keeps address ∧ next.keeps address
  closed edge aligned := ⟨first.closed edge aligned.1,next.closed edge aligned.2⟩

namespace FiniteWindows

variable {header body source}
  (first next : FiniteWindows header body source (C := C) (sortEq := sortEq))

/-- Any two independently checked finite window families have a
checked common refinement, given by pairwise exact intersections. -/
noncomputable def common : FiniteWindows header body source (C := C) (sortEq := sortEq) where
  Index := first.Index × next.Index
  windows level := intersect header body (first.windows level.1) (next.windows level.2)
  finite level := finite_of_contained header body (fun _ kept => kept.1) (first.finite level.1)
  guards level := ScopedDependencyAssembly.conditions_restrict source C sortEq
    (intersect header body (first.windows level.1) (next.windows level.2))
    ((ScopedDependencyAssembly.whole_check_conditions source C sortEq).mp first.acceptance)
  covered address := by
    obtain ⟨up, atUp⟩ := first.covered address
    obtain ⟨side, atSide⟩ := next.covered address
    exact ⟨⟨up,side⟩,atUp,atSide⟩

theorem common_root (level : (first.common next).Index) (root : Root)
    (inside : ((first.common next).prefixes level).visible root) :
    (first.prefixes level.1).visible root ∧ (next.prefixes level.2).visible root :=
  inside

theorem common_index (level : (first.common next).Index) {i d}
    (name : ((first.common next).prefixes level).raw.IndexLaw i d) :
    (∃ old : (first.prefixes level.1).raw.IndexLaw i d,
      (first.prefixes level.1).indexAddress old = ((first.common next).prefixes level).indexAddress name) ∧
    (∃ new : (next.prefixes level.2).raw.IndexLaw i d,
      (next.prefixes level.2).indexAddress new = ((first.common next).prefixes level).indexAddress name) :=
  ⟨⟨⟨name.val,name.property.1⟩,rfl⟩,⟨⟨name.val,name.property.2⟩,rfl⟩⟩

theorem common_cell (level : (first.common next).Index)
    (name : ((first.common next).prefixes level).raw.Identity) :
    (∃ old : (first.prefixes level.1).raw.Identity,
      (first.prefixes level.1).cellAddress old = ((first.common next).prefixes level).cellAddress name) ∧
    (∃ new : (next.prefixes level.2).raw.Identity,
      (next.prefixes level.2).cellAddress new = ((first.common next).prefixes level).cellAddress name) :=
  ⟨⟨⟨name.val,name.property.1⟩,rfl⟩,⟨⟨name.val,name.property.2⟩,rfl⟩⟩

end FiniteWindows
end Refinement

section Components

variable {Component : Type m}

private abbrev Reaches (edge : Component → Component → Prop) (start child : Component) : Prop :=
  child = start ∨ Relation.TransGen edge child start

private theorem reaches_unfold (edge : Component → Component → Prop) (start child : Component) :
    Reaches edge start child ↔
      child = start ∨ ∃ earlier, edge earlier start ∧ Reaches edge earlier child := by
  constructor
  · rintro (equal | path)
    · exact .inl equal
    · cases path with
      | single step => exact .inr ⟨child,step,.inl rfl⟩
      | tail before step => exact .inr ⟨_,step,.inr before⟩
  · rintro (equal | ⟨earlier,step,found⟩)
    · exact .inl equal
    · rcases found with rfl | path
      · exact .inr (.single step)
      · exact .inr (.tail path step)

private theorem reaches_compose (edge : Component → Component → Prop) {x y z : Component}
    (before : Reaches edge y x) (after : Reaches edge z y) : Reaches edge z x := by
  rcases before with rfl | first
  · exact after
  · rcases after with rfl | next
    · exact .inr first
    · exact .inr (first.trans next)

/-- Any finite groups with a well-founded, finitely
branching graph between them suffice. Internal raw references may
include arbitrary cycles. -/
structure FiniteComponents (Component : Type m) where
  component : Key → Component
  preceding : Component → Component → Prop
  descending : WellFounded preceding
  earlier : Component → List Component
  earlier_exact : ∀ child parent, child ∈ earlier parent ↔ preceding child parent
  membership : Component → List (Key)
  membership_exact : ∀ group address, address ∈ membership group ↔ component address = group
  actual_dependencies : ∀ {child parent}, Needs header body child parent →
    component child = component parent ∨ preceding (component child) (component parent)

namespace FiniteComponents

variable {header body} (groups : FiniteComponents header body Component)

private def enumerateStep (parent : Component)
    (earlier : (child : Component) → groups.preceding child parent → List Component) : List Component :=
  parent :: (groups.earlier parent).attach.flatMap
    (fun child => earlier child.val ((groups.earlier_exact child.val parent).mp child.property))

/-- List all declared groups reached in the inter-component graph. -/
noncomputable def enumerate (parent : Component) : List Component :=
  groups.descending.fix (enumerateStep groups) parent

private theorem enumerate_cons (parent : Component) :
    groups.enumerate parent = parent :: (groups.earlier parent).attach.flatMap (fun child => groups.enumerate child.val) :=
  WellFounded.fix_eq groups.descending (enumerateStep groups) parent

theorem enumerate_exact (parent child : Component) :
    child ∈ groups.enumerate parent ↔ Reaches groups.preceding parent child := by
  apply groups.descending.induction parent
  intro key ih
  rw [enumerate_cons, reaches_unfold groups.preceding]
  constructor
  · intro included
    rcases List.mem_cons.mp included with found | rest
    · exact .inl found
    · obtain ⟨earlier,_,there⟩ := List.mem_flatMap.mp rest
      have edge := (groups.earlier_exact earlier.val key).mp earlier.property
      exact .inr ⟨earlier.val,edge,(ih earlier.val edge).mp there⟩
  · rintro (found | ⟨earlier,edge,there⟩)
    · exact List.mem_cons.mpr (.inl found)
    · let selected : {group : Component // group ∈ groups.earlier key} :=
        ⟨earlier,(groups.earlier_exact earlier key).mpr edge⟩
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨selected,List.mem_attach _ _,(ih earlier edge).mpr there⟩))

private theorem reaches_component {parent child : Key} (needed : (Selection.after header body parent).keeps child) :
    Reaches groups.preceding (groups.component parent) (groups.component child) := by
  rcases needed with rfl | path
  · exact .inl rfl
  · have lift {x y : Key} (edge : Needs header body x y) : Reaches groups.preceding (groups.component y) (groups.component x) :=
      (groups.actual_dependencies edge).elim Or.inl (fun next => .inr (.single next))
    induction path with
    | single relation => exact lift relation
    | tail _ step ih => exact reaches_compose groups.preceding ih (lift step)

include groups in
theorem finite_footprints : FiniteFootprints header body := by
  intro address
  apply finite_of_bound header body ((groups.enumerate (groups.component address)).flatMap groups.membership)
  intro child needed
  exact List.mem_flatMap.mpr ⟨groups.component child,
    (groups.enumerate_exact _ _).mpr (groups.reaches_component needed),
    (groups.membership_exact _ _).mpr rfl⟩

end FiniteComponents

/-- Extract the checked finite cover from local checker outcomes and
a finite-component support certificate. -/
noncomputable def finiteWindowsOfComponents (groups : FiniteComponents header body Component)
    (checks : ∀ names : List (Key), (AdaptiveSequential.check (Local(requested header body names)).raw C sorts sortEq).isSome) :
    FiniteWindows header body source (C := C) (sortEq := sortEq) :=
  finiteWindowsOfChecks header body source groups.finite_footprints checks

end Components


end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.AdaptiveFiniteWindows
