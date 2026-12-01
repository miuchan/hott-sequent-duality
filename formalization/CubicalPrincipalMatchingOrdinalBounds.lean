import CubicalPrincipalMatchingGlobalTarget

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

namespace SupportOrdinal

/-- Well-founded ordinal presentations. A distinguished branch permits
    successors, and the other branches are indexed by the given support. -/
inductive Tree (Support : Type m) : Type m where
  | node (active : Option Support → Prop) (child : ∀ label, active label → Tree Support)

variable {Support : Type m}

mutual

inductive Weak : Tree Support → Tree Support → Prop where
  | intro {active : Option Support → Prop} {child : ∀ label, active label → Tree Support} {right : Tree Support} :
      (∀ label (present : active label), Strict (child label present) right) →
        Weak (.node active child) right

inductive Strict : Tree Support → Tree Support → Prop where
  | into {active : Option Support → Prop} {child : ∀ label, active label → Tree Support} {left : Tree Support}
      (label : Option Support) (present : active label) :
      Weak left (child label present) → Strict left (.node active child)

end

theorem weak_child {active : Option Support → Prop} {child : ∀ label, active label → Tree Support}
    {right : Tree Support} (weak : Weak (.node active child) right) (label : Option Support) (present : active label) :
    Strict (child label present) right := by
  cases weak with
  | intro proof => exact proof label present

theorem strict_child {active : Option Support → Prop} {child : ∀ label, active label → Tree Support}
    {left : Tree Support} (strict : Strict left (.node active child)) :
    ∃ label, ∃ present : active label, Weak left (child label present) := by
  cases strict with
  | into label present proof => exact ⟨label, present, proof⟩

theorem weak_refl (tree : Tree Support) : Weak tree tree := by
  induction tree with
  | node active child ih =>
    exact .intro (fun label present => .into label present (ih label present))

/-- Comparison is compatible with passage through an intermediate height. -/
theorem composition (middle : Tree Support) :
    (∀ first last : Tree Support, Strict first middle → Weak middle last → Strict first last) ∧
      (∀ first last : Tree Support, Weak first middle → Weak middle last → Weak first last) := by
  induction middle with
  | node active child ih =>
    have leftStrict : ∀ first last : Tree Support,
        Strict first (.node active child) → Weak (.node active child) last → Strict first last := by
      intro first last fromFirst toLast
      obtain ⟨label, present, below⟩ := strict_child fromFirst
      have through := weak_child toLast label present
      cases last with
      | node lastActive lastChild =>
        obtain ⟨next, found, before⟩ := strict_child through
        exact .into next found ((ih label present).2 first (lastChild next found) below before)
    refine ⟨leftStrict, ?_⟩
    intro first last fromFirst toLast
    cases first with
    | node firstActive firstChild =>
      exact .intro (fun label present => leftStrict (firstChild label present) last
        (weak_child fromFirst label present) toLast)

theorem strict_weak_trans {first middle last : Tree Support}
    (a : Strict first middle) (b : Weak middle last) : Strict first last :=
  (composition middle).1 first last a b

theorem weak_trans {first middle last : Tree Support}
    (a : Weak first middle) (b : Weak middle last) : Weak first last :=
  (composition middle).2 first last a b

theorem weak_strict_trans {first middle last : Tree Support}
    (a : Weak first middle) (b : Strict middle last) : Strict first last := by
  cases last with
  | node active child =>
    obtain ⟨label, present, below⟩ := strict_child b
    exact .into label present (weak_trans a below)

theorem strict_imp_weak {first last : Tree Support} (strict : Strict first last) : Weak first last := by
  induction first generalizing last with
  | node active child ih =>
    cases last with
    | node lastActive lastChild =>
      obtain ⟨next, found, before⟩ := strict_child strict
      exact .intro (fun label present => .into next found (ih label present (weak_child before label present)))

theorem strict_trans {first middle last : Tree Support}
    (a : Strict first middle) (b : Strict middle last) : Strict first last :=
  weak_strict_trans (strict_imp_weak a) b

theorem weak_preserves_accessibility {first last : Tree Support}
    (below : Weak first last) (accessible : Acc Strict last) : Acc Strict first :=
  .intro first fun _ before => accessible.inv (strict_weak_trans before below)

theorem accessible (tree : Tree Support) : Acc Strict tree := by
  induction tree with
  | node active child ih =>
    refine .intro _ ?_
    intro earlier strict
    obtain ⟨label, present, below⟩ := strict_child strict
    exact weak_preserves_accessibility below (ih label present)

theorem wellFounded : WellFounded (@Strict Support) :=
  ⟨accessible⟩

/-- The two alternatives needed for comparison are proved together:
    the second alternative at each child proves the first at its parent. -/
theorem comparison (right : Tree Support) : ∀ left : Tree Support,
    ((¬ Strict left right) → Weak right left) ∧ ((¬ Weak left right) → Strict right left) := by
  classical
  induction right with
  | node active child ih =>
    have reverseWeak : ∀ left : Tree Support, (¬ Strict left (.node active child)) → Weak (.node active child) left := by
      intro left absent
      exact .intro (fun label present => (ih label present left).2 (fun below => absent (.into label present below)))
    intro left
    refine ⟨reverseWeak left, ?_⟩
    intro absent
    cases left with
    | node leftActive leftChild =>
      have someFailure : ∃ label, ∃ present : leftActive label,
          ¬ Strict (leftChild label present) (.node active child) := by
        apply Classical.byContradiction
        intro all
        apply absent
        exact .intro (fun label present => Classical.byContradiction (fun contra => all ⟨label, present, contra⟩))
      obtain ⟨label, present, failure⟩ := someFailure
      exact .into label present (reverseWeak (leftChild label present) failure)

def treeSetoid (Support : Type m) : Setoid (Tree Support) where
  r left right := Weak left right ∧ Weak right left
  iseqv :=
    ⟨fun a => ⟨weak_refl a, weak_refl a⟩,
     fun both => ⟨both.2, both.1⟩,
     fun first next => ⟨weak_trans first.1 next.1, weak_trans next.2 first.2⟩⟩

abbrev Stage (Support : Type m) := Quotient (treeSetoid Support)

def element (tree : Tree Support) : Stage Support := Quotient.mk (treeSetoid Support) tree

def below : Stage Support → Stage Support → Prop :=
  Quotient.lift₂ (fun first last => Strict first last)
    (fun _ _ _ _ sameFirst sameLast => propext
      ⟨fun strict => strict_weak_trans (weak_strict_trans sameFirst.2 strict) sameLast.1,
       fun strict => strict_weak_trans (weak_strict_trans sameFirst.1 strict) sameLast.2⟩)

theorem below_trans {first middle last : Stage Support}
    (a : below first middle) (b : below middle last) : below first last := by
  revert a b
  refine Quotient.inductionOn middle (fun middle => ?_)
  refine Quotient.inductionOn₂ first last (fun first last => ?_)
  exact strict_trans (first := first) (middle := middle) (last := last)

theorem accessible_class (tree : Tree Support) : Acc below (element tree) := by
  have access := accessible tree
  induction access with
  | intro current _ ih =>
    constructor
    intro earlier
    refine Quotient.inductionOn earlier (fun original less => ?_)
    exact ih original less

theorem quotient_wellFounded (Support : Type m) : WellFounded (@below Support) :=
  ⟨fun stage => Quotient.inductionOn stage accessible_class⟩

theorem trichotomy (left right : Stage Support) : below left right ∨ left = right ∨ below right left := by
  classical
  refine Quotient.inductionOn₂ left right (fun first last => ?_)
  by_cases firstBelow : Strict first last
  · exact Or.inl firstBelow
  · by_cases lastBelow : Strict last first
    · exact Or.inr (Or.inr lastBelow)
    · exact Or.inr (Or.inl (Quotient.sound (s := treeSetoid Support)
        ⟨(comparison first last).1 lastBelow, (comparison last first).1 firstBelow⟩))

def shape (Support : Type m) : OrdinalShape.{m} where
  Index := Stage Support
  before := below
  wellFounded := quotient_wellFounded Support
  trans := below_trans
  trichotomy := trichotomy

def zero (Support : Type m) : Tree Support :=
  .node (fun _ => False) (fun _ absent => False.elim absent)

def successor (tree : Tree Support) : Tree Support :=
  .node (fun label => label = none) (fun _ _ => tree)

def sup (family : Support → Tree Support) : Tree Support :=
  .node (fun label => match label with | none => False | some _ => True)
    (fun label present => match label with | none => False.elim present | some point => family point)

def start (Support : Type m) : (shape Support).Index := element (zero Support)

theorem least (stage : (shape Support).Index) : (shape Support).atOrBefore (start Support) stage := by
  classical
  refine Quotient.inductionOn stage (fun tree => ?_)
  by_cases strict : Strict (zero Support) tree
  · exact Or.inr strict
  · exact Or.inl (Quotient.sound (s := treeSetoid Support)
      ⟨.intro (fun _ absent => False.elim absent), (comparison tree (zero Support)).1 strict⟩)

theorem later (stage : (shape Support).Index) : ∃ next, (shape Support).before stage next := by
  refine Quotient.inductionOn stage (fun tree => ?_)
  exact ⟨element (successor tree), Strict.into none rfl (weak_refl tree)⟩

/-- The supremum of supplied representatives is a strict bound; the
    construction of the bound itself requires no choice. -/
theorem strictly_bound_representatives (family : Support → Stage Support)
    (representatives : Support → Tree Support)
    (represented : ∀ slot, element (representatives slot) = family slot) :
    ∃ common, ∀ slot, below (family slot) common := by
  let common := element (sup representatives)
  refine ⟨common, fun slot => ?_⟩
  have before : below (element (representatives slot)) common :=
    Strict.into (some slot) True.intro (weak_refl (representatives slot))
  exact (congrArg (fun stage => below stage common) (represented slot)).mp before

/-- Choosing representatives gives one strictly later stage for a whole family. -/
theorem strictly_bound_family (family : Support → (shape Support).Index) :
    ∃ common, ∀ slot, (shape Support).before (family slot) common :=
  strictly_bound_representatives family
    (fun slot => Classical.choose (Quotient.exists_rep (family slot)))
    (fun slot => Classical.choose_spec (Quotient.exists_rep (family slot)))

theorem no_cofinal_family (family : Support → (shape Support).Index) :
    ¬ (∀ desired, ∃ slot, (shape Support).atOrBefore desired (family slot)) := by
  intro cofinal
  obtain ⟨common, earlier⟩ := strictly_bound_family family
  obtain ⟨slot, reaches⟩ := cofinal common
  rcases reaches with same | strict
  · exact (shape Support).no_self common ((congrArg (fun x => (shape Support).before x common) same).mpr (earlier slot))
  · exact (shape Support).no_self common ((shape Support).trans strict (earlier slot))

theorem common_bound (Support : Type m) :
    ((shape Support).directed (start Support)).HasCommonBound Support := by
  intro family
  obtain ⟨common, earlier⟩ := strictly_bound_family family
  exact ⟨common, fun slot => Or.inr (earlier slot)⟩

end SupportOrdinal

namespace ScheduledLedger

variable {Stages : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} Stages J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
  (seed : LedgerIteration.State R)

def canonicalIndex : OrdinalShape.{m} := SupportOrdinal.shape (SignaturePositions seed)

def canonicalStart : (canonicalIndex seed).Index := SupportOrdinal.start (SignaturePositions seed)

theorem canonical_least (stage : (canonicalIndex seed).Index) :
    (canonicalIndex seed).atOrBefore (canonicalStart seed) stage :=
  SupportOrdinal.least stage

/-- Every small signature has a canonical ordinal stage set satisfying its
    uniform support bound, without an external cardinal arithmetic premise. -/
theorem canonical_bound : SignatureBound (canonicalIndex seed) seed (canonicalStart seed) :=
  ⟨SupportOrdinal.later, SupportOrdinal.common_bound _⟩

variable (charts : LedgerIteration.Charts (R := R))

noncomputable abbrev canonicalRows := rows (canonicalIndex seed) seed charts (canonicalStart seed)

theorem canonical_functional :
    (canonicalRows seed charts).colimitRows.Functional (fun _ _ first last => first = last) :=
  functional_limit (canonicalIndex seed) seed charts (canonicalStart seed) (canonical_bound seed)

theorem canonical_exact {op} (env : ((canonicalRows seed charts).scopeOf op).Env
    (((rule (canonicalIndex seed) seed charts).chain (canonicalStart seed)).colimit)) :
    (canonicalRows seed charts).Realized env ↔
      ∀ check, ((globalDomains (canonicalIndex seed) seed charts (canonicalStart seed)
        (canonical_bound seed).later).test op check).Holds (DemandInterpretation.limit (canonicalRows seed charts)) env :=
  exact_limit (canonicalIndex seed) seed charts (canonicalStart seed) (canonical_bound seed) env

/-- The actual canonical schedule's limit has functional rows and exact
    positive domains in the original signature profile. -/
theorem canonical_source_full :
    LedgerIteration.FullTarget (ScheduledTarget.limitRecords (canonicalIndex seed) seed charts (canonicalStart seed))
      seed.live.templates :=
  ScheduledTarget.source_full (canonicalIndex seed) seed charts (canonicalStart seed) (canonical_bound seed)

/-- The target property on the canonical ordinal requires only the target
    and chart-policy hypotheses, with its stage set chosen from the signature. -/
theorem canonical_relative_target_property {Y : Diagram.{m,m,m} J}
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    (full : LedgerIteration.FullTarget target seed.live.templates)
    (seedMap : LedgerIteration.SoundStage seed target)
    (soundPolicy : ScheduledTarget.SoundPolicy (canonicalIndex seed) seed charts target) :
    let ordinal := canonicalIndex seed
    let start := canonicalStart seed
    let chain := ScheduledTarget.carrierChain ordinal seed charts start
    let records := ScheduledTarget.limitRecords ordinal seed charts start
    let base := (ScheduledTarget.rootMap ordinal seed charts start target (canonical_least seed) full seedMap).map
    ∃ f : DiagramMap chain.colimit Y, Nonempty (DemandInterpretation.Map records target f) ∧
      (∀ i d (value : ((chain.stage start).carrier i).At d),
        (f.component i).apply ((chain.inclusion start).component i |>.apply value) =
          (base.component i).apply value) ∧
      ∀ g : DiagramMap chain.colimit Y, DemandInterpretation.Map records target g →
        (∀ i d (value : ((chain.stage start).carrier i).At d),
          (g.component i).apply ((chain.inclusion start).component i |>.apply value) =
            (base.component i).apply value) → g = f :=
  ScheduledTarget.relative_target_property (canonicalIndex seed) seed charts (canonicalStart seed)
    target (canonical_least seed) full seedMap soundPolicy

end ScheduledLedger
end NatCubical.Glue.Sections.PrincipalMatching
