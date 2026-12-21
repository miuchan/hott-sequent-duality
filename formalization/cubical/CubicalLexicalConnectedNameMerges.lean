import CubicalLexicalLabelGraph

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open SimpleFunctions (ReductionJoin)

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)
variable {context : Presheaf.{0}} {n : Nat} {scope : Telescope context n} {decls : VariableDeclarations scope}

local notation "Base" => (names.repairedRules host catalogue profile offers tests)

private def namedLabels (source : CutSource scope decls) (written : Expr .formation n scope.dimensionCount) :
    List {label : Nat // ContextSteps Base source (.ascribeBuilt written (.name label))} :=
  (names.namedDescendants host catalogue profile offers tests source).filterMap fun row =>
    if code : SyntaxKey.exprNumber row.goal.annotation = SyntaxKey.exprNumber written then
      some ⟨row.goal.label, by
        have walk := row.reaches
        change ContextSteps Base source (.ascribeBuilt row.goal.annotation (.name row.goal.label)) at walk
        rw [SyntaxKey.exprNumber_inj code] at walk
        exact walk⟩
    else none

private theorem namedLabels_exact (source : CutSource scope decls) (written : Expr .formation n scope.dimensionCount)
    (label : Nat) :
    label ∈ (names.namedLabels host catalogue profile offers tests source written).map Subtype.val ↔
      ContextSteps Base source (.ascribeBuilt written (.name label)) := by
  constructor
  · intro listed
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp listed
    exact row.property
  · intro walk
    obtain ⟨row, listed, exactGoal⟩ :=
      (names.namedDescendants_exact host catalogue profile offers tests source ⟨written, label⟩).mpr walk
    have code := congrArg (fun key : NamedGoal n scope.dimensionCount => SyntaxKey.exprNumber key.annotation) exactGoal
    have namesMatch := congrArg (fun key : NamedGoal n scope.dimensionCount => key.label) exactGoal
    let proof : ContextSteps Base source (.ascribeBuilt written (.name row.goal.label)) := by
      simpa only [exactGoal, NamedGoal.term] using walk
    exact List.mem_map.mpr ⟨⟨row.goal.label, proof⟩, List.mem_filterMap.mpr ⟨row, listed, by
      simp [code]⟩, namesMatch⟩

private def pairs (keys : List Nat) : List LabelGraph.Edge :=
  keys.flatMap fun first => keys.map (Prod.mk first)

private theorem pairs_exact (keys : List Nat) (first next : Nat) :
    LabelGraph.Step (pairs keys) first next ↔ first ∈ keys ∧ next ∈ keys := by
  constructor
  · intro edge
    obtain ⟨l, seenL, right⟩ := List.mem_flatMap.mp edge
    obtain ⟨r, seenR, made⟩ := List.mem_map.mp right
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj made
    exact ⟨seenL, seenR⟩
  · rintro ⟨one, two⟩
    exact List.mem_flatMap.mpr ⟨first, one, List.mem_map.mpr ⟨next, two, rfl⟩⟩

variable (seeds : MergeSeedCatalogue)

/-- Two labels are adjacent exactly when one listed origin reaches
them both at this written type. Labels can connect several origins. -/
def namedGraph (written : Expr .formation n scope.dimensionCount) (decls : VariableDeclarations scope) :
    List LabelGraph.Edge :=
  (seeds decls).flatMap fun source =>
    pairs ((names.namedLabels host catalogue profile offers tests source written).map Subtype.val)

theorem namedGraph_edge (written : Expr .formation n scope.dimensionCount) (first next : Nat) :
    LabelGraph.Step (names.namedGraph host catalogue profile offers tests seeds written decls) first next ↔
      ∃ origin ∈ seeds decls,
        ContextSteps Base origin (.ascribeBuilt written (.name first)) ∧
        ContextSteps Base origin (.ascribeBuilt written (.name next)) := by
  constructor
  · intro linked
    obtain ⟨origin, listed, pair⟩ := List.mem_flatMap.mp linked
    obtain ⟨one, two⟩ := (pairs_exact _ first next).mp pair
    exact ⟨origin, listed,
      (names.namedLabels_exact host catalogue profile offers tests origin written first).mp one,
      (names.namedLabels_exact host catalogue profile offers tests origin written next).mp two⟩
  · rintro ⟨origin, listed, one, two⟩
    exact List.mem_flatMap.mpr ⟨origin, listed, (pairs_exact _ first next).mpr
      ⟨(names.namedLabels_exact host catalogue profile offers tests origin written first).mpr one,
        (names.namedLabels_exact host catalogue profile offers tests origin written next).mpr two⟩⟩

theorem namedGraph_symmetric (written : Expr .formation n scope.dimensionCount)
    {first next : Nat} (linked : LabelGraph.Step (names.namedGraph host catalogue profile offers tests seeds written decls) first next) :
    LabelGraph.Step (names.namedGraph host catalogue profile offers tests seeds written decls) next first := by
  obtain ⟨origin, listed, one, two⟩ := (names.namedGraph_edge host catalogue profile offers tests seeds written first next).mp linked
  exact (names.namedGraph_edge host catalogue profile offers tests seeds written next first).mpr ⟨origin, listed, two, one⟩

theorem namedWalk_conversion {written : Expr .formation n scope.dimensionCount} {first next : Nat}
    (walk : LabelGraph.Walk (names.namedGraph host catalogue profile offers tests seeds written decls) first next) :
    SourceConversion Base (.ascribeBuilt (decls := decls) written (.name first)) (.ascribeBuilt written (.name next)) := by
  induction walk with
  | refl => exact .refl _
  | @more first middle next step rest ih =>
    obtain ⟨origin, listed, toFirst, toMiddle⟩ :=
      (names.namedGraph_edge host catalogue profile offers tests seeds written first middle).mp step
    let before : SourceConversion Base origin (.ascribeBuilt written (.name first)) :=
      toFirst.lift id (fun move => .single (.inl move))
    let after : SourceConversion Base origin (.ascribeBuilt written (.name middle)) :=
      toMiddle.lift id (fun move => .single (.inl move))
    exact before.reverse.trans (after.trans ih)

def leastConnectedLabel (written : Expr .formation n scope.dimensionCount) (decls : VariableDeclarations scope)
    (label : Nat) : Nat :=
  (LabelGraph.least (names.namedGraph host catalogue profile offers tests seeds written decls) label).val

def connectedLabelRows (current : NamedGoal n scope.dimensionCount) :
    List {target : CutSource scope decls // SpineLabelMerge Base current.term target} :=
  let minimum := LabelGraph.least (names.namedGraph host catalogue profile offers tests seeds current.annotation decls) current.label
  if smaller : minimum.val < current.label then
    [⟨.ascribeBuilt current.annotation (.name minimum.val), .merge smaller
      (names.namedWalk_conversion host catalogue profile offers tests seeds minimum.property)⟩]
  else []

/-- Send each named ascription to its least connected label using
the typed walk as a conversion certificate. -/
def connectedMerges : SpineMergeCatalogue Base :=
  fun {_} {_} {_} {_} term =>
    match readNamedGoal term with
    | none => []
    | some key => (names.connectedLabelRows host catalogue profile offers tests seeds key.val).map
        (fun row => key.property ▸ row)

theorem connectedMerges_exact (current : NamedGoal n scope.dimensionCount)
    (target : CutSource scope decls) :
    (SpineMergeCatalogue.rules (names.connectedMerges host catalogue profile offers tests seeds)).moves
      current.term target ↔
    let chosen := names.leastConnectedLabel host catalogue profile offers tests seeds current.annotation decls current.label
    chosen < current.label ∧ target = .ascribeBuilt current.annotation (.name chosen) := by
  change (∃ row ∈ names.connectedMerges host catalogue profile offers tests seeds current.term, row.val = target) ↔ _
  simp only [connectedMerges, readNamedGoal_exact, List.mem_map, connectedLabelRows, leastConnectedLabel]
  split
  · rename_i smaller
    simp only [List.mem_singleton, true_and, smaller]
    constructor
    · rintro ⟨row, ⟨_, rfl, rfl⟩, same⟩
      exact same.symm
    · rintro rfl
      exact ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
  · rename_i notSmaller
    simp [notSmaller]

theorem connectedMin_reached (written : Expr .formation n scope.dimensionCount) (label : Nat) :
    ContextSteps (SpineMergeCatalogue.rules (names.connectedMerges host catalogue profile offers tests seeds))
      (.ascribeBuilt (decls := decls) written (.name label))
      (.ascribeBuilt written (.name (names.leastConnectedLabel host catalogue profile offers tests seeds written decls label))) := by
  have bound : names.leastConnectedLabel host catalogue profile offers tests seeds written decls label ≤ label :=
    LabelGraph.least_le (.refl label)
  rcases Nat.lt_or_eq_of_le bound with smaller | same
  · exact .single (.root ((names.connectedMerges_exact host catalogue profile offers tests seeds ⟨written, label⟩ _).mpr
      ⟨smaller, rfl⟩))
  · rw [same]
    exact .refl _

theorem connectedNames_join (written : Expr .formation n scope.dimensionCount) {before after : Nat}
    (walk : LabelGraph.Walk (names.namedGraph host catalogue profile offers tests seeds written decls) before after) :
    SimpleFunctions.ReductionJoin
      (ContextStep (SpineMergeCatalogue.rules (names.connectedMerges host catalogue profile offers tests seeds)))
      (.ascribeBuilt (decls := decls) written (.name before)) (.ascribeBuilt written (.name after)) := by
  have same : names.leastConnectedLabel host catalogue profile offers tests seeds written decls before =
      names.leastConnectedLabel host catalogue profile offers tests seeds written decls after := LabelGraph.least_connected
    (names.namedGraph_symmetric host catalogue profile offers tests seeds written) walk
  refine ⟨_, names.connectedMin_reached host catalogue profile offers tests seeds written before, ?_⟩
  rw [same]
  exact names.connectedMin_reached host catalogue profile offers tests seeds written after

theorem connectedMin_root_terminal (written : Expr .formation n scope.dimensionCount) (label : Nat)
    (target : CutSource scope decls) :
    ¬ (SpineMergeCatalogue.rules (names.connectedMerges host catalogue profile offers tests seeds)).moves
      (.ascribeBuilt written (.name (names.leastConnectedLabel host catalogue profile offers tests seeds written decls label)))
      target := by
  intro step
  let edges := names.namedGraph host catalogue profile offers tests seeds written decls
  let chosen := names.leastConnectedLabel host catalogue profile offers tests seeds written decls label
  have fixed : names.leastConnectedLabel host catalogue profile offers tests seeds written decls chosen = chosen :=
    (LabelGraph.least_connected (names.namedGraph_symmetric host catalogue profile offers tests seeds written)
      (LabelGraph.least edges label).property).symm
  have impossible := (names.connectedMerges_exact host catalogue profile offers tests seeds ⟨written, chosen⟩ target).mp step
  change names.leastConnectedLabel host catalogue profile offers tests seeds written decls chosen < chosen ∧ _ at impossible
  rw [fixed] at impossible
  exact (Nat.lt_irrefl _ impossible.1)

theorem connectedLabelRootPeaks :
    RootContextPeaks (SpineMergeCatalogue.rules (names.connectedMerges host catalogue profile offers tests seeds)) := by
  intro _ _ _ _ _ _ _ merge competing
  have checked := SpineMergeCatalogue.checked (names.connectedMerges host catalogue profile offers tests seeds) merge
  cases checked with
  | @merge written before after lowers witnessed =>
    cases competing with
    | root next =>
      obtain ⟨_, firstTarget⟩ :=
        (names.connectedMerges_exact host catalogue profile offers tests seeds ⟨written, before⟩ _).mp merge
      obtain ⟨_, nextTarget⟩ :=
        (names.connectedMerges_exact host catalogue profile offers tests seeds ⟨written, before⟩ _).mp next
      have same := firstTarget.trans nextTarget.symm
      cases same
      exact ⟨_, .refl _, .refl _⟩
    | ascribeBuilt _ child =>
      cases child with
      | root move =>
        cases SpineMergeCatalogue.checked (names.connectedMerges host catalogue profile offers tests seeds) move

theorem connectedLabelStrongNormalization :
    WellFounded (fun after before : CutSource scope decls =>
      ContextStep (SpineMergeCatalogue.rules (names.connectedMerges host catalogue profile offers tests seeds)) before after) :=
  Subrelation.wf (fun step =>
    (SpineMergeCatalogue.contextRank (names.connectedMerges host catalogue profile offers tests seeds) step).2)
    (measure primitiveLabelSum).wf

/-- The connected name rules themselves are confluent in every
context. This uses syntax of their roots, not only a deterministic
schedule. -/
theorem connectedLabelConfluence {source first next : CutSource scope decls}
    (left : ContextSteps (SpineMergeCatalogue.rules (names.connectedMerges host catalogue profile offers tests seeds)) source first)
    (right : ContextSteps (SpineMergeCatalogue.rules (names.connectedMerges host catalogue profile offers tests seeds)) source next) :
    ReductionJoin (ContextStep (SpineMergeCatalogue.rules (names.connectedMerges host catalogue profile offers tests seeds))) first next :=
  ContextSteps.confluent_of_rootPeaks
    (names.connectedLabelRootPeaks host catalogue profile offers tests seeds)
    (names.connectedLabelStrongNormalization host catalogue profile offers tests seeds) left right

variable (goals : AscriptionGoalTests (names.install host))

def connectedSeedRules : RootRelation :=
  combinedRules names host catalogue profile offers tests
    (fun {_} {_} {_} {_} term => names.seededEndpoints host catalogue profile offers tests seeds goals term)
    (fun {_} {_} {_} {_} term => names.connectedMerges host catalogue profile offers tests seeds term)

def normalizeConnectedSeeds (source : CutSource scope decls) :
    FinishedReduction (names.connectedSeedRules host catalogue profile offers tests seeds goals) source :=
  names.combinedNormalize host catalogue profile offers tests
    (names.seededEndpoints host catalogue profile offers tests seeds goals)
    (names.connectedMerges host catalogue profile offers tests seeds) source

theorem connectedSeedConversion_iff (first next : CutSource scope decls) :
    SourceConversion (names.connectedSeedRules host catalogue profile offers tests seeds goals) first next ↔
    SourceConversion (names.jointRules host catalogue profile) first next :=
  names.combinedConversion_iff host catalogue profile offers tests
    (names.seededEndpoints host catalogue profile offers tests seeds goals)
    (names.connectedMerges host catalogue profile offers tests seeds) first next

theorem normalizeConnectedSeeds_observe (stable : CarrierConversions host.lexical.conversions)
    (source : CutSource scope decls) :
    observe (names.install host)
      (names.normalizeConnectedSeeds host catalogue profile offers tests seeds goals source).normal =
    observe (names.install host) source :=
  names.combinedNormalize_observe host catalogue profile offers tests
    (names.seededEndpoints host catalogue profile offers tests seeds goals)
    (names.connectedMerges host catalogue profile offers tests seeds) stable source

/-- Even paths through different seeds with shared labels reach the
same literal named term in the actual contextual normalizer. -/
theorem connectedSeeds_join (written : Expr .formation n scope.dimensionCount) {before after : Nat}
    (walk : LabelGraph.Walk (names.namedGraph host catalogue profile offers tests seeds written decls) before after) :
    ReductionJoin (ContextStep (names.connectedSeedRules host catalogue profile offers tests seeds goals))
      (.ascribeBuilt (decls := decls) written (.name before)) (.ascribeBuilt written (.name after)) := by
  obtain ⟨joined, first, next⟩ := names.connectedNames_join host catalogue profile offers tests seeds written walk
  let total := names.connectedSeedRules host catalogue profile offers tests seeds goals
  exact ⟨joined,
    first.lift id (fun edge => .single (edge.weakenRoots (nextRule := total) (fun root => .inr (.inr root)))),
    next.lift id (fun edge => .single (edge.weakenRoots (nextRule := total) (fun root => .inr (.inr root))))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
