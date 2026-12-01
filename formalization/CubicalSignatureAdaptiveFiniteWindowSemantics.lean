import CubicalSignatureAdaptiveFiniteWindows
import CubicalSignatureAdaptiveCoverSeedCoherence

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.AdaptiveFiniteWindows.WindowSemantics

open Signature LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)
open GeneratedPrefixes (Address)
open ScopedDependencyAssembly
open AppendConstruction
open AdaptiveGuards (Writer PrefixReads)
open PrefixLimits.CoverModels
open RawPrefixRecovery.Models (Rows Full)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {whole : Table SortLabel VarLabel Token Root Label}
  {header : Table.Checked sorts whole} {body : Body (J := J) whole}
  (source : ScopedRaw header body)

set_option hygiene false in
local notation "Key" => Address body
set_option hygiene false in
local notation "Closed" => Selection header body
set_option hygiene false in
local notation "HeadAt(" part ")" => checkedHeader whole (part).visible header
set_option hygiene false in
local notation "At(" part ")" => (scopedSource source (part) sortEq).checked
set_option hygiene false in
local notation "Guarded(" part ")" => AdaptiveGuards.Scoped.Conditions (At(part)).directShape C

/-- The raw inclusion of closed windows reflects the actual checked
guard licenses of the larger window to the smaller window. -/
theorem guards_restrict_window {small large : Closed}
    (below : ∀ address, small.keeps address → large.keeps address)
    (checked : Guarded(large)) : Guarded(small) := by
  let into := liftRoot below
  have injective {first next : {root : Root // small.visible root}} (same : into first = into next) : first = next :=
    Subtype.ext (congrArg (fun root : {name : Root // large.visible name} => root.val) same)
  have domains := domain_overlap (C := C) (sortEq := sortEq) source below
  refine ⟨?_,?_,(scopedSource source small sortEq).size,?_⟩
  · intro op
    let reading (context : Context (HeadAt(large)).signature ((HeadAt(small)).signature.head op).inputs) :=
      PrefixReads (C := C) (At(large)).domains context
    have lifted := Eq.mp (congrArg reading (domains op))
      (checked.1 (OperationReindex.operation (HeadAt(large)).signature into op))
    exact AdaptiveGuards.prefixes_reflect (HeadAt(large)).signature into injective
      (At(small)).domains (At(large)).domains domains _ lifted
  · rintro ⟨i,d,name⟩
    let earlier := HeaderInclusion.observation ((At(small)).indices ⟨i,d,name⟩)
    let licensed (law : Signature.Equation (HeadAt(large)).signature i d) :=
      law.result.Licensed (At(large)).domains C (Writer ((At(large)).domains.context law.op))
    have lifted := Eq.mp (congrArg licensed (index_overlap (C := C) (sortEq := sortEq) source below name))
      (checked.2.1 ⟨i,d,liftIndex below name⟩)
    exact AdaptiveGuards.equation_reflect (HeadAt(large)).signature into injective
      (At(small)).domains (At(large)).domains domains earlier lifted
  · rintro ⟨name,side⟩
    let earlier := selectedCell source small sortEq name
    let licensed (cell : HeaderInclusion.CellData (HeadAt(large)).signature) :=
      (cell.2.2.endpoint side).Licensed (At(large)).domains C (Writer ((At(large)).domains.context cell.2.1))
    have lifted := Eq.mp (congrArg licensed (cell_overlap (C := C) (sortEq := sortEq) source below name))
      (checked.2.2.2 (liftCell below name,side))
    exact AdaptiveGuards.equation_reflect (HeadAt(large)).signature into injective
      (At(small)).domains (At(large)).domains domains (earlier.2.2.equation side) lifted

/-- A cover by closed raw scopes detects acceptance on any particular
window, including one inside a source whose whole checker is unknown. -/
theorem checks_iff_cover {part : Closed} {N : Type m} (pieces : N → Closed)
    (small : ∀ i address, (pieces i).keeps address → part.keeps address)
    (complete : ∀ address, part.keeps address → ∃ i, (pieces i).keeps address) :
    Guarded(part) ↔ ∀ i, Guarded(pieces i) := by
  constructor
  · intro checked i
    exact guards_restrict_window source (small i) checked
  · intro checked
    apply (conditions_iff source part C sortEq).mpr
    intro address kept
    obtain ⟨i,localKept⟩ := complete address kept
    exact obligation_widen (C := C) (sortEq := sortEq) source (small i) localKept
      ((conditions_iff source (pieces i) C sortEq).mp (checked i) address localKept)

/-- This is the same descent statement at the actual optional raw
compiler entry point of each recovered scope. -/
theorem compiler_iff_cover {part : Closed} {N : Type m} (pieces : N → Closed)
    (small : ∀ i address, (pieces i).keeps address → part.keeps address)
    (complete : ∀ address, part.keeps address → ∃ i, (pieces i).keeps address) :
    (AdaptiveSequential.check (scopedSource source part sortEq).raw C sorts sortEq).isSome ↔
      ∀ i, (AdaptiveSequential.check (scopedSource source (pieces i) sortEq).raw C sorts sortEq).isSome :=
  (window_accepts_iff header body source part).trans
    ((checks_iff_cover source pieces small complete).trans
      (forall_congr' fun i => (window_accepts_iff header body source (pieces i)).symm))


def union (first next : Closed) : Closed where
  keeps address := first.keeps address ∨ next.keeps address
  closed edge inside := inside.elim (fun found => .inl (first.closed edge found)) (fun found => .inr (next.closed edge found))

/-- All finite accepted closed windows of a single actual scoped
source, each with its own guard proof. -/
structure Window where
  part : Closed
  finite : FiniteSelection header body part
  checked : Guarded(part)

namespace Window

variable {source}

set_option hygiene false in
local notation "Windows" => Window (C := C) (sortEq := sortEq) source

def below (first next : Windows) : Prop :=
  ∀ address, first.part.keeps address → next.part.keeps address

theorem below_refl (site : Windows) : site.below site := fun _ proof => proof

theorem below_trans {first middle last : Windows} (one : first.below middle) (two : middle.below last) :
    first.below last :=
  fun address kept => two address (one address kept)

def join (first next : Windows) : Windows where
  part := union first.part next.part
  finite := by
    obtain ⟨names,found⟩ := first.finite
    obtain ⟨more,later⟩ := next.finite
    exact ⟨names ++ more,fun address => ((or_congr (found address) (later address)).trans List.mem_append.symm)⟩
  checked := by
    apply (conditions_iff source (union first.part next.part) C sortEq).mpr
    intro address kept
    rcases kept with left | right
    · exact obligation_widen (C := C) (sortEq := sortEq) source (larger := union first.part next.part) (fun _ atFirst => .inl atFirst) left
        ((conditions_iff source first.part C sortEq).mp first.checked address left)
    · exact obligation_widen (C := C) (sortEq := sortEq) source (larger := union first.part next.part) (fun _ atNext => .inr atNext) right
        ((conditions_iff source next.part C sortEq).mp next.checked address right)

def meet (first next : Windows) : Windows where
  part := intersect header body first.part next.part
  finite := finite_of_contained header body (fun _ kept => kept.1) first.finite
  checked := guards_restrict_window source (fun _ kept => kept.1) first.checked

theorem below_join_left (first next : Windows) : first.below (first.join next) :=
  fun _ retained => .inl retained

theorem below_join_right (first next : Windows) : next.below (first.join next) :=
  fun _ retained => .inr retained

theorem join_least {first next last : Windows} (one : first.below last) (two : next.below last) :
    (first.join next).below last :=
  fun address retained => retained.elim (one address) (two address)

theorem meet_greatest {first next lower : Windows} (one : lower.below first) (two : lower.below next) :
    lower.below (first.meet next) :=
  fun address retained => ⟨one address retained,two address retained⟩

/-- Inclusion and address coverage describe families of these actual
windows inside their given parent window. -/
structure Covers (parent : Windows) {N : Type m} (pieces : N → Windows) : Prop where
  below : ∀ i, (pieces i).below parent
  cover : ∀ address, parent.part.keeps address → ∃ i, (pieces i).part.keeps address

namespace Covers

variable {parent small : Windows} {N : Type m} {pieces : N → Windows}

theorem identity (window : Windows) : Covers window (fun _ : PUnit.{m+1} => window) where
  below _ := below_refl window
  cover _ present := ⟨PUnit.unit,present⟩


theorem baseChange (given : Covers parent pieces) (inside : small.below parent) :
    Covers small (fun i => (pieces i).meet small) where
  below _ _ here := here.2
  cover address kept := by
    obtain ⟨level,there⟩ := given.cover address (inside address kept)
    exact ⟨level,there,kept⟩

theorem trans (given : Covers parent pieces) {Indices : N → Type m} (next : ∀ i, Indices i → Windows)
    (coversNext : ∀ i, Covers (pieces i) (next i)) :
    Covers parent (fun chosen : Sigma Indices => next chosen.1 chosen.2) where
  below index := below_trans ((coversNext index.1).below index.2) (given.below index.1)
  cover name contained := by
    obtain ⟨i,first⟩ := given.cover name contained
    obtain ⟨j,second⟩ := (coversNext i).cover name first
    exact ⟨⟨i,j⟩,second⟩

end Covers

end Window

section ActualFamilies

set_option hygiene false in
local notation "Families" => FiniteWindows header body source (C := C) (sortEq := sortEq)
set_option hygiene false in
local notation "Windows" => Window (C := C) (sortEq := sortEq) source

/-- The preordered system of all finite closed checked windows itself
constitutes a small actual cover. Each window contributes its own
recovered body, scope and checked adaptive guard certificate. -/
def allWindows (sample : Families) : Families where
  Index := Windows
  windows := Window.part
  finite := Window.finite
  guards := Window.checked
  covered address := by
    obtain ⟨level,kept⟩ := sample.covered address
    exact ⟨⟨sample.windows level,sample.finite level,sample.guards level⟩,kept⟩

noncomputable def requestedWindow (sample : Families) (addresses : List (Key)) : Windows :=
  let data := finiteWindowsOf header body source sample.footprints sample.acceptance
  ⟨data.windows addresses,data.finite addresses,data.guards addresses⟩

/-- Any finite window is recovered by taking its actual finite list
of addresses as the requested list. The least-window basis covers the
whole preorder in both directions. -/
theorem requested_cofinal (sample : Families) (window : Windows) :
    ∃ addresses : List (Key),
      window.below (requestedWindow source sample addresses) ∧
      (requestedWindow source sample addresses).below window := by
  obtain ⟨addresses,present⟩ := window.finite
  refine ⟨addresses,?_,?_⟩
  · intro key kept
    exact requested_contains header body ((present key).mp kept)
  · intro key kept
    exact requested_least header body window.part (fun name seen => (present name).mpr seen) kept


/-- Supply only the exact finite checker outcomes and finite footprint
certificates to obtain the full family of checked windows. -/
noncomputable def allWindowsOfChecks
    (bounded : FiniteFootprints header body)
    (checked : ∀ request : List (Key),
      (AdaptiveSequential.check (scopedSource source (requested header body request) sortEq).raw C sorts sortEq).isSome) :
    Families :=
  allWindows source (finiteWindowsOfChecks header body source bounded checked)

/-- The actual pairwise intersection cover supplies the compatibility
maps needed by the verified cover refinement and section comparison. -/
noncomputable def commonRefinement (first next : Families) :
    AdaptiveCoverRefinement.CommonRefinement first.prefixes next.prefixes (first.common next).prefixes where
  firstChoice := Prod.fst
  nextChoice := Prod.snd
  visibleFirst level root kept := (first.common_root next level root kept).1
  visibleNext level root kept := (first.common_root next level root kept).2

/-- Each accepted whole compiler certificate is literally the one
recovered from all finite windows, including every index and endpoint. -/
theorem compiler_readback (data : Families) (accepted : AdaptiveSequential.Compiled C sorts sortEq body)
    (observed : AdaptiveSequential.check body C sorts sortEq = some accepted) :
    PrefixLimits.compile (allWindows source data).cover = accepted :=
  Option.some.inj ((PrefixLimits.compiler_exact (allWindows source data).cover).symm.trans observed)

end ActualFamilies

section Semantics

set_option hygiene false in
local notation "Families" => FiniteWindows header body source (C := C) (sortEq := sortEq)

variable {X Y : Diagram.{m,m,m} J} (seed : Rows (C := C) header.signature X)

noncomputable def assign (data : Families) : MatchingRows (parts := data.prefixes) X :=
  MatchingRows.restrict seed

theorem assigned_exact (data : Families) :
    (assign source seed data).glue data.cover = seed :=
  MatchingRows.glue_restrict data.cover seed

theorem assignments_agree (first next : Families) :
    (assign source seed first).glue first.cover = (assign source seed next).glue next.cover :=
  (assigned_exact source seed first).trans (assigned_exact source seed next).symm

/-- Free completion is independent of the actual finite-window cover
chosen for an original assigned seed. -/
noncomputable def compareCovers (first next : Families) :=
  AdaptiveCoverRefinement.compare (sortEq := sortEq) first.cover next.cover (assign source seed first)
    (assign source seed next) (assignments_agree source seed first next)

/-- Both legs into the actual common refinement read the original
assigned witnesses literally at each shared operation. -/
theorem shared_assignment (first next : Families) :
    (assign source seed first).glue first.cover =
      (assign source seed (first.common next)).glue (first.common next).cover ∧
    (assign source seed next).glue next.cover =
      (assign source seed (first.common next)).glue (first.common next).cover :=
  AdaptiveCoverRefinement.glue_eq_of_common_refinement first.cover next.cover
    (assign source seed first) (assign source seed next) (first.common next).cover
    (commonRefinement source first next)
    (assign source seed (first.common next)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)


variable (first next : Families)
  (display : AdaptiveCoverRelativeElimination.Displayed first.cover (sortEq := sortEq) (assign source seed first))

/-- There is a guarded derived section theorem over every verified
finite-window cover with coherent local total data. -/
noncomputable def derivedLocalSection :=
  AdaptiveCoverDerivedElimination.displayedSectionContraction first.cover (assign source seed first) display

noncomputable def transportDisplay :
    AdaptiveCoverRelativeElimination.Displayed next.cover (sortEq := sortEq) (assign source seed next) :=
  AdaptiveCoverRefinement.reCover first.cover next.cover (assign source seed first) (assign source seed next)
    (assignments_agree source seed first next) (compareCovers source seed first next) display

/-- The new value is in the transported motive fibre over the
canonical comparison point. -/
theorem transported_value {i d} (point : ((free (sortEq := sortEq) first.cover (assign source seed first)).carrier i).At d) :
    AdaptiveCoverRefinement.forwardFibre first.cover next.cover (assign source seed first) (assign source seed next)
        (assignments_agree source seed first next) (compareCovers source seed first next) display (display.eliminate.value point) =
      (transportDisplay source seed first next display).eliminate.value
        (((compareCovers source seed first next).forward.component i).apply point) :=
  AdaptiveCoverRefinement.transport_elimination_value first.cover next.cover (assign source seed first)
    (assign source seed next) (assignments_agree source seed first next) (compareCovers source seed first next) display point

theorem transported_derived_center :
    composeMap (compareCovers source seed first next).forward
      (AdaptiveCoverDerivedElimination.initialMap next.cover (assign source seed next)
        (AdaptiveCoverDerivedElimination.displayedSeparated next.cover (assign source seed next)
          (transportDisplay source seed first next display))).val.carrier =
    (AdaptiveCoverDerivedElimination.initialMap first.cover (assign source seed first)
      (AdaptiveCoverDerivedElimination.displayedSeparated first.cover (assign source seed first) display)).val.carrier :=
  AdaptiveCoverRefinement.transport_derived_center first.cover next.cover (assign source seed first) (assign source seed next)
    (assignments_agree source seed first next) (compareCovers source seed first next) display

section Seeds

variable (target : Rows (C := C) header.signature Y) (morphism : RowImage.Strict seed target)

private def adaptChange {a b : Rows (C := C) header.signature X} {x y : Rows (C := C) header.signature Y}
    (sources : a = b) (targets : x = y) (original : RowImage.Strict a x) : RowImage.Strict b y := by
  cases sources
  cases targets
  exact original

private theorem adapt_change_carrier {a b : Rows (C := C) header.signature X} {x y : Rows (C := C) header.signature Y}
    (sources : a = b) (targets : x = y) (original : RowImage.Strict a x) :
    (adaptChange sources targets original).1 = original.1 := by
  cases sources
  cases targets
  rfl

noncomputable def forCover (data : Families) :
    AdaptiveCoverSeedChange.Change data.cover (assign source seed data) (assign source target data) :=
  adaptChange (assigned_exact source seed data).symm (assigned_exact source target data).symm morphism

theorem for_cover_carrier (data : Families) :
    (forCover source seed target morphism data).1 = morphism.1 :=
  adapt_change_carrier (assigned_exact source seed data).symm (assigned_exact source target data).symm morphism

/-- On actual finite-window covers a strict original seed morphism
has the same compiled free comparison under either order of changes. -/
theorem seed_comparison_square :
    composeMap (AdaptiveCoverSeedChange.compare (sortEq := sortEq) first.cover
      (forCover source seed target morphism first)).map (compareCovers source target first next).forward =
    composeMap (compareCovers source seed first next).forward
      (AdaptiveCoverSeedChange.compare (sortEq := sortEq) next.cover (forCover source seed target morphism next)).map :=
  AdaptiveCoverSeedCoherence.compare_square first.cover next.cover
    (forCover source seed target morphism first) (forCover source seed target morphism next)
    ((for_cover_carrier source seed target morphism first).trans (for_cover_carrier source seed target morphism next).symm)
    (compareCovers source seed first next) (compareCovers source target first next)

variable (rules : AdaptiveCoverRelativeElimination.Displayed first.cover (sortEq := sortEq) (assign source target first))

set_option hygiene false in
local notation "Before" => forCover source seed target morphism first
set_option hygiene false in
local notation "After" => forCover source seed target morphism next
set_option hygiene false in
local notation "Sources" => assignments_agree source seed first next
set_option hygiene false in
local notation "Targets" => assignments_agree source target first next
set_option hygiene false in
local notation "SourceIso" => compareCovers source seed first next
set_option hygiene false in
local notation "TargetIso" => compareCovers source target first next
set_option hygiene false in
local notation "SameArrow" =>
  (for_cover_carrier source seed target morphism first).trans (for_cover_carrier source seed target morphism next).symm

/-- On each actual finite-window cover, the two routes have checked
pullback displayed models built from the same original seed data. -/
noncomputable def seedThenCover :=
  transportDisplay source seed first next (AdaptiveCoverSeedChange.pulledDisplayed first.cover (Before) rules)

noncomputable def coverThenSeed :=
  AdaptiveCoverSeedChange.pulledDisplayed next.cover (After) (transportDisplay source target first next rules)

set_option hygiene false in
local notation "RouteOne" => seedThenCover source seed first next target morphism rules
set_option hygiene false in
local notation "RouteTwo" => coverThenSeed source seed first next target morphism rules

noncomputable def comparePullbacks : DiagramMap (RouteOne).carrier (RouteTwo).carrier :=
  AdaptiveCoverSeedCoherence.commuteForward first.cover next.cover (Sources) (Targets) (Before) (After)
    (SameArrow) (SourceIso) (TargetIso) rules

theorem section_seed_cover_coherent :
    composeMap (RouteOne).sectionMap (comparePullbacks source seed first next target morphism rules) =
      (RouteTwo).sectionMap :=
  AdaptiveCoverSeedCoherence.section_commutes first.cover next.cover (Sources) (Targets) (Before) (After)
    (SameArrow) (SourceIso) (TargetIso) rules

theorem seed_cover_value_coherent {i d}
    (point : ((free (sortEq := sortEq) next.cover (assign source seed next)).carrier i).At d) :
    AdaptiveCoverSeedCoherence.forwardFibre first.cover next.cover (Sources) (Targets) (Before) (After)
      (SameArrow) (SourceIso) (TargetIso) rules ((RouteOne).eliminate.value point) =
      (RouteTwo).eliminate.value point :=
  AdaptiveCoverSeedCoherence.fibre_commutes first.cover next.cover (Sources) (Targets) (Before) (After)
    (SameArrow) (SourceIso) (TargetIso) rules point


theorem derived_seed_cover_coherent :
    composeMap (AdaptiveCoverDerivedElimination.initialMap next.cover (assign source seed next)
      (AdaptiveCoverDerivedElimination.displayedSeparated next.cover (assign source seed next) (RouteOne))).val.carrier
      (comparePullbacks source seed first next target morphism rules) =
    (AdaptiveCoverDerivedElimination.initialMap next.cover (assign source seed next)
      (AdaptiveCoverDerivedElimination.displayedSeparated next.cover (assign source seed next) (RouteTwo))).val.carrier :=
  AdaptiveCoverSeedCoherence.derived_center_commutes first.cover next.cover (Sources) (Targets) (Before) (After)
    (SameArrow) (SourceIso) (TargetIso) rules

end Seeds


end Semantics


end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.AdaptiveFiniteWindows.WindowSemantics
