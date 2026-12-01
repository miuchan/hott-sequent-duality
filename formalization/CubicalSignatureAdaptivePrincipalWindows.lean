import CubicalSignatureAdaptiveFiniteWindowSemantics

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.AdaptivePrincipalWindows

open Signature LedgerIteration ScheduledTarget
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open GeneratedPrefixes (Address)
open AppendConstruction
open ScopedDependencyAssembly (ScopedRaw Selection Needs scopedSource)
open AdaptiveFiniteWindows (asPrefix window_accepts_iff actual_cover requested intersect)
open AdaptiveFiniteWindows.WindowSemantics (guards_restrict_window compiler_iff_cover)
open PrefixLimits.CoverModels
open RawPrefixRecovery.Models (Rows)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {whole : Table SortLabel VarLabel Token Root Label}
  {header : Table.Checked sorts whole} {body : Body (J := J) whole}

set_option hygiene false in
local notation "Key" => Address body
set_option hygiene false in
local notation "Closed" => Selection header body

/-- The principal window keeps an address and its entire transitive
dependency closure in the original scoped source. -/
def principal (key : Key) : Closed := Selection.after header body key

theorem principal_self (key : Key) : (principal (header := header) key).keeps key :=
  Selection.after_contains key

theorem principal_least {target : Closed} {key : Key} (retained : target.keeps key) :
    ∀ address, (principal (header := header) key).keeps address → target.keeps address :=
  Selection.after_contained retained

theorem principal_request_iff (key address : Key) :
    (principal (header := header) key).keeps address ↔ (requested header body [key]).keeps address :=
  ⟨fun found => ⟨key,List.mem_singleton_self _,found⟩,
    fun ⟨_other,listed,found⟩ => (List.mem_singleton.mp listed) ▸ found⟩

variable (source : ScopedRaw header body)

set_option hygiene false in
local notation "ScopeAt(" part ")" => scopedSource source (part) sortEq
set_option hygiene false in
local notation "Guarded(" part ")" => AdaptiveGuards.Scoped.Conditions (ScopeAt(part)).checked.directShape C
set_option hygiene false in
local notation "CheckAt(" part ")" => (AdaptiveSequential.check (ScopeAt(part)).raw C sorts sortEq).isSome
set_option hygiene false in
local notation "Principal(" key ")" => principal (header := header) (key)

def Checks : Prop :=
  ∀ key, CheckAt(Principal(key))

theorem checks_of_whole (accepted : (AdaptiveSequential.check body C sorts sortEq).isSome) :
    Checks (C := C) (sortEq := sortEq) source := by
  intro key
  exact (window_accepts_iff header body source (Principal(key))).mpr
    (ScopedDependencyAssembly.conditions_restrict source C sortEq (Principal(key))
      ((ScopedDependencyAssembly.whole_check_conditions source C sortEq).mp accepted))

variable (checked : Checks (C := C) (sortEq := sortEq) source)

include checked in
private theorem principal_guards (key : Key) : Guarded(Principal(key)) :=
  (window_accepts_iff header body source (Principal(key))).mp (checked key)

/-- The single-address checks themselves produce the actual small
family of prefix certificates, including every original law address. -/
noncomputable def prefixAt (key : Key) : PrefixLimits.Prefix (C := C) header body :=
  asPrefix header body source (Principal(key)) (principal_guards source checked key)

theorem cover : PrefixLimits.Cover header body (prefixAt source checked) :=
  actual_cover header body source (principal (header := header)) (principal_guards source checked)
    (fun key => ⟨key,principal_self key⟩)

noncomputable def compilation : AdaptiveSequential.Compiled C sorts sortEq body :=
  PrefixLimits.compile (cover source checked)

theorem replay : AdaptiveSequential.check body C sorts sortEq = some (compilation source checked) :=
  PrefixLimits.compiler_exact (cover source checked)

theorem replay_literal (accepted : AdaptiveSequential.Compiled C sorts sortEq body)
    (actual : AdaptiveSequential.check body C sorts sortEq = some accepted) :
    compilation source checked = accepted :=
  Option.some.inj ((replay source checked).symm.trans actual)

/-- The whole adaptive checker succeeds exactly when all actual
single-address raw checks succeed. The principal windows may be infinite. -/
theorem whole_iff_principal :
    (AdaptiveSequential.check body C sorts sortEq).isSome ↔ Checks (C := C) (sortEq := sortEq) source :=
  ⟨checks_of_whole source,fun each => Option.isSome_of_eq_some (replay source each)⟩

/-- Each closed scope, whether finite or infinite, is covered by the
principal windows of its retained declarations. This gives an exact
local checker criterion for that scope. -/
theorem local_iff_principal (target : Closed) :
    CheckAt(target) ↔ ∀ address : {key : Key // target.keeps key}, CheckAt(Principal(address.val)) :=
  compiler_iff_cover source (fun address : {key : Key // target.keeps key} => Principal(address.val))
    (fun address => principal_least address.property)
    (fun key kept => ⟨⟨key,kept⟩,principal_self key⟩)

include checked in
theorem retained_window_checked (target : Closed) : CheckAt(target) :=
  (local_iff_principal source target).mpr (fun key => checked key.val)

section ReadSupport

variable (part : PrefixLimits.Prefix (C := C) header body)

set_option hygiene false in
local notation "Head" => checkedHeader whole part.visible header
set_option hygiene false in
local notation "Expand" => (fun root : {name : Root // part.visible name} => root.val)

include sortEq in
private theorem domain_visible (op : header.signature.Operation) (here : part.visible op.1) (root : Root)
    (used : DependencyProvenance.domains root (body.arguments (header.rawOperation op))) : part.visible root := by
  let localOp : (Head).signature.Operation := ⟨⟨op.1,here⟩,op.2⟩
  let data := part.domainAt (sortEq := sortEq) localOp
  have reading := (DependencyProvenance.domains_context header sortEq (header.inputFit op)
    (body.arguments (header.rawOperation op)) data.lowered data.checked.reads root).mp used
  have moved : DependencyProvenance.context root
      (OperationReindex.context header.signature (Expand) (part.scope.domains.context localOp)) :=
    (part.domain_context (sortEq := sortEq) localOp) ▸ reading
  obtain ⟨found,same,_⟩ := (DependencyProvenance.context_reindex header.signature (Expand)
    (part.scope.domains.context localOp) root).mp moved
  exact same ▸ found.property

include sortEq in
private theorem index_visible {i d} (name : part.raw.IndexLaw i d) (root : Root)
    (used : DependencyProvenance.rawEquation root (body.index (part.indexAddress name))) : part.visible root := by
  let data := part.indexAt (sortEq := sortEq) name
  have reading : DependencyProvenance.equation root (HeaderInclusion.observation data.checked) :=
    (DependencyProvenance.equation_checked_exact header sortEq (body.index (part.indexAddress name))
      data.lowered data.checked root).mp used
  let observation := HeaderInclusion.observation (part.scope.indices ⟨i,d,name⟩)
  have moved : DependencyProvenance.equation root (OperationReindex.equation header.signature (Expand) observation) :=
    (part.index_observation (sortEq := sortEq) name) ▸ reading
  obtain ⟨choice,same,_⟩ := (DependencyProvenance.equation_reindex (base := header.signature) (Expand) observation root).mp moved
  exact same ▸ choice.property

private theorem cell_visible (name : part.raw.Identity) (root : Root) (side : Bool)
    (used : DependencyProvenance.rawCellEndpoint root (body.identity (part.cellAddress name)) side) : part.visible root := by
  let data := part.cellAt name
  let given := HeaderInclusion.cellData ((body.identity (part.cellAddress name)).lower header) data.checked data.size
  have reading : DependencyProvenance.equation root (given.2.2.equation side) :=
    (DependencyProvenance.cell_endpoint_exact header (body.identity (part.cellAddress name))
      data.checked data.size root side).mp used
  let localCell := HeaderInclusion.cellData ((part.raw.identity name).lower (Head))
    (part.scope.cells name) (part.guards.2.2.1 name)
  have eq := congrArg (fun cell : HeaderInclusion.CellData header.signature =>
    DependencyProvenance.equation root (cell.2.2.equation side)) (part.cell_observation name)
  have moved : DependencyProvenance.equation root
      (OperationReindex.equation header.signature (Expand) (localCell.2.2.equation side)) :=
    Eq.mp eq reading
  obtain ⟨choice,same,_⟩ := (DependencyProvenance.equation_reindex (base := header.signature) (Expand) (localCell.2.2.equation side) root).mp moved
  exact same ▸ choice.property

/-- Every actual accepted prefix is already dependency-closed on the
original addresses it retains. This follows from the checked raw
domain, index and signed endpoint readings. -/
noncomputable def selectionOfPrefix : Closed where
  keeps
    | .root root => part.visible root
    | .index name => ∃ localName, part.indexAddress localName = name
    | .cell name => ∃ localName, part.cellAddress localName = name
  closed := by
    intro lower upper edge retained
    cases edge with
    | domain op used => exact domain_visible (sortEq := sortEq) part op retained _ used
    | index name used =>
      obtain ⟨localName,rfl⟩ := retained
      exact index_visible (sortEq := sortEq) part localName _ used
    | cell name side used =>
      obtain ⟨localName,rfl⟩ := retained
      exact cell_visible part localName _ side used

end ReadSupport


section RefineCovers

variable {N : Type m} (other : N → PrefixLimits.Prefix (C := C) header body)

set_option hygiene false in
local notation "Pair" => Key × N

/-- Intersect the least principal dependency window with the actual
closed address selection read from an independently accepted prefix. -/
noncomputable def intersectionAt (level : Pair) : Closed :=
  intersect header body (Principal(level.1)) (selectionOfPrefix (sortEq := sortEq) (other level.2))

include checked in
private theorem intersection_checks (level : Pair) :
    Guarded(intersectionAt (sortEq := sortEq) other level) :=
  guards_restrict_window source (fun _ retained => retained.1) (principal_guards source checked level.1)

noncomputable def refinedPrefix (level : Pair) : PrefixLimits.Prefix (C := C) header body :=
  asPrefix header body source (intersectionAt (sortEq := sortEq) other level)
    (intersection_checks source checked other level)

noncomputable def commonRefinement :
    AdaptiveCoverRefinement.CommonRefinement (prefixAt source checked) other (refinedPrefix source checked other) where
  firstChoice := Prod.fst
  nextChoice := Prod.snd
  visibleFirst _ _ kept := kept.1
  visibleNext _ _ kept := kept.2

variable (otherCover : PrefixLimits.Cover header body other)

include otherCover in
/-- Intersections cover all actual operation choices and all original
index and cell addresses. The cover of the other family supplies the
actual original address in its own independently checked prefix. -/
theorem refinedCover : PrefixLimits.Cover header body (refinedPrefix source checked other) := by
  constructor
  · intro op
    obtain ⟨level,⟨⟨root,visible⟩,choice⟩,reads⟩ := otherCover.operation op
    have same : root = op.1 := congrArg Sigma.fst reads
    let slot : Pair := ⟨.root op.1,level⟩
    have inside : ((refinedPrefix source checked other) slot).visible op.1 :=
      ⟨principal_self (.root op.1),same ▸ visible⟩
    exact ⟨slot,⟨⟨op.1,inside⟩,op.2⟩,rfl⟩
  · intro i d name
    obtain ⟨level,seen,reads⟩ := otherCover.index name
    exact ⟨⟨.index name,level⟩,⟨name,principal_self (.index name),⟨seen,reads⟩⟩,rfl⟩
  · intro name
    obtain ⟨level,seen,reads⟩ := otherCover.cell name
    exact ⟨⟨.cell name,level⟩,⟨name,principal_self (.cell name),⟨seen,reads⟩⟩,rfl⟩

theorem refined_replays_both :
    PrefixLimits.compile (sortEq := sortEq) (refinedCover source checked other otherCover) =
      compilation source checked ∧
    PrefixLimits.compile (sortEq := sortEq) (refinedCover source checked other otherCover) =
      PrefixLimits.compile (sortEq := sortEq) otherCover :=
  ⟨PrefixLimits.compiler_independent _ _,PrefixLimits.compiler_independent _ _⟩

theorem refined_index_address (level : Pair) {i d}
    (key : ((refinedPrefix source checked other) level).raw.IndexLaw i d) :
    ∃ original : (other level.2).raw.IndexLaw i d,
      (other level.2).indexAddress original = ((refinedPrefix source checked other) level).indexAddress key :=
  key.property.2

theorem refined_cell_address (level : Pair)
    (key : ((refinedPrefix source checked other) level).raw.Identity) :
    ∃ original : (other level.2).raw.Identity,
      (other level.2).cellAddress original = ((refinedPrefix source checked other) level).cellAddress key :=
  key.property.2

section Seeds

variable {X : Diagram.{m,m,m} J} (seed : Rows (C := C) header.signature X)

/-- The original fixed assigned row table restricts and reglues
literally on each leg of the actual principal common refinement. -/
theorem refinement_seed_agreement :
    ((MatchingRows.restrict (parts := prefixAt source checked) seed).glue (cover source checked) =
      (MatchingRows.restrict (parts := refinedPrefix source checked other) seed).glue
        (refinedCover source checked other otherCover)) ∧
    ((MatchingRows.restrict (parts := other) seed).glue otherCover =
      (MatchingRows.restrict (parts := refinedPrefix source checked other) seed).glue
        (refinedCover source checked other otherCover)) :=
  AdaptiveCoverRefinement.glue_eq_of_common_refinement (cover source checked) otherCover
    (MatchingRows.restrict seed) (MatchingRows.restrict seed)
    (refinedCover source checked other otherCover) (commonRefinement source checked other)
    (MatchingRows.restrict seed) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end Seeds


end RefineCovers


section Derived

variable {X : Diagram.{m,m,m} J} (seed : MatchingRows (parts := prefixAt source checked) X)

/-- Derived mapping cocycles from the principal free union contract
in every degree for arbitrary compatible assigned seed rows. -/
noncomputable def freeMappingContraction (target :
    (AdaptiveCoverDerivedElimination.separatedCategory (sortEq := sortEq) (cover source checked) seed).Obj) :=
  AdaptiveCoverDerivedElimination.mappingContraction (cover source checked) seed target

variable (display : AdaptiveCoverRelativeElimination.Displayed (cover source checked) (sortEq := sortEq) seed)

/-- The actual guarded derived section contraction applies directly
over the unrestricted principal cover. -/
noncomputable def derivedSectionContraction :=
  AdaptiveCoverDerivedElimination.displayedSectionContraction (cover source checked) seed display

theorem center_reads_eliminator :
    (AdaptiveCoverDerivedElimination.initialMap (cover source checked) seed
      (AdaptiveCoverDerivedElimination.displayedSeparated (cover source checked) seed display)).val.carrier =
      display.sectionMap :=
  AdaptiveCoverDerivedElimination.center_is_local_elimination (cover source checked) seed display

end Derived


end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.AdaptivePrincipalWindows
