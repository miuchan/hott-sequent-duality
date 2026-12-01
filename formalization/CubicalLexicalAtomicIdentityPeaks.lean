import CubicalLexicalAtomicNameGraph
import CubicalLexicalConnectedContinuations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {n : Nat} {scope : Telescope context n} {decls : VariableDeclarations scope}

/-- A bare target either removes one ascription or decreases the
label of an already bare name. Both cases carry a literal equation. -/
inductive BareNameMerge (base : RootRelation) {c : Presheaf.{0}} {k : Nat}
    {s : Telescope c k} {ds : VariableDeclarations s} : CutSource s ds → CutSource s ds → Prop
  | drop {written : Expr .formation k s.dimensionCount} {first next : Nat}
      (converted : SourceConversion base (.ascribeBuilt (decls := ds) written (.name first)) (.name next)) :
    BareNameMerge base (.ascribeBuilt written (.name first)) (.name next)
  | lower {first next : Nat} (smaller : next < first)
      (converted : SourceConversion base (.name (decls := ds) first) (.name next)) :
    BareNameMerge base (.name first) (.name next)

theorem BareNameMerge.expands {base : RootRelation} {first next : CutSource scope decls}
    (step : BareNameMerge base first next) : SourceConversion base first next := by
  cases step
  · assumption
  · assumption

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)
variable (seeds : MergeSeedCatalogue)

local notation "Base" => (names.repairedRules host catalogue profile offers tests)
local notation "Graph" => (names.atomicGraph host catalogue profile offers tests seeds decls)

private def moveToBare (atom : AtomicName n scope.dimensionCount)
    (chosen : LabelGraph.LeastBare Graph atom.encode) :
    Option {target : CutSource scope decls // BareNameMerge Base atom.term target} :=
  have conv : SourceConversion Base atom.term (.name chosen.label) :=
    names.atomicWalk_conversion host catalogue profile offers tests seeds (next := .bare chosen.label) chosen.reaches
  match atom with
  | .typed _ _ => some ⟨.name chosen.label, .drop conv⟩
  | .bare label =>
    if smaller : chosen.label < label then some ⟨.name chosen.label, .lower smaller conv⟩ else none

private def bareCandidate (term : CutSource scope decls) :
    Option {target : CutSource scope decls // BareNameMerge Base term target} :=
  match AtomicName.read term with
  | none => none
  | some atom =>
    ((LabelGraph.leastBare Graph atom.val.encode).bind
      (names.moveToBare host catalogue profile offers tests seeds atom.val)).map (fun selected => atom.property ▸ selected)

def bareNameRules : RootRelation :=
  ⟨fun term next => (names.bareCandidate host catalogue profile offers tests seeds term).map Subtype.val = some next⟩

def bareNameSelector : RootSelector (names.bareNameRules host catalogue profile offers tests seeds) where
  next term := (names.bareCandidate host catalogue profile offers tests seeds term).attach.map fun row =>
    ⟨row.val.val, Option.map_eq_some_iff.mpr ⟨row.val, row.property, rfl⟩⟩
  exhausted term empty target step := by
    obtain ⟨row, computed, _⟩ := Option.map_eq_some_iff.mp step
    rw [Option.attach_eq_some _ ⟨row, computed⟩] at empty
    cases empty

theorem bareName_checked {first next : CutSource scope decls}
    (step : (names.bareNameRules host catalogue profile offers tests seeds).moves first next) :
    BareNameMerge Base first next := by
  obtain ⟨row, _, rfl⟩ := Option.map_eq_some_iff.mp step
  exact row.property

private def lowersStructure : RootRelation := ⟨fun first next => next.reductionWeight < first.reductionWeight⟩
private def lowersBareLabel : RootRelation :=
  ⟨fun first next => next.preorderWord = first.preorderWord ∧ primitiveLabelSum next < primitiveLabelSum first⟩

theorem bareName_context_rank {first next : CutSource scope decls}
    (step : ContextStep (names.bareNameRules host catalogue profile offers tests seeds) first next) :
    LexRankLt next first ∨
      (next.lexRank = first.lexRank ∧ (canonicalEndpointMergeRank next).2 < (canonicalEndpointMergeRank first).2) := by
  let separate : RootRelation := ⟨fun a b => lowersStructure.moves a b ∨ lowersBareLabel.moves a b⟩
  have classified := step.weakenRoots (nextRule := separate) (by
    intro _ _ _ _ _ _ root
    cases names.bareName_checked host catalogue profile offers tests seeds root with
    | drop converted => exact .inl (by change (1 : Nat) < 2; decide)
    | lower smaller converted => exact .inr ⟨rfl, smaller⟩)
  rcases ContextStep.splitRootUnion (left := lowersStructure) (right := lowersBareLabel) classified with smaller | lower
  · exact .inl (.inl (smaller.decreases (fun h => h)))
  · obtain ⟨word, label⟩ := context_preservesWord_lowersLabels (fun h => h) lower
    have weights := congrArg List.length word
    rw [preorderWord_length, preorderWord_length] at weights
    exact .inr ⟨Prod.ext weights (congrArg preorderValue word), label⟩

theorem leastBare_reached (atom : AtomicName n scope.dimensionCount)
    (chosen : LabelGraph.LeastBare Graph atom.encode)
    (found : LabelGraph.leastBare Graph atom.encode = some chosen) :
    ContextSteps (names.bareNameRules host catalogue profile offers tests seeds)
      (atom.term (decls := decls)) (.name chosen.label) := by
  cases atom with
  | bare label =>
    have notLarger : chosen.label ≤ label := chosen.minimal label (.refl _)
    rcases Nat.lt_or_eq_of_le notLarger with smaller | equal
    · apply SimpleFunctions.ReductionPath.single
      apply ContextStep.root
      change (names.bareCandidate host catalogue profile offers tests seeds (.name label : CutSource scope decls)).map Subtype.val = _
      simp only [bareCandidate, AtomicName.read, found, Option.bind_some, moveToBare, dite_eq_left smaller]
      rfl
    · have literal := congrArg (CutSource.name (decls := decls)) equal
      rw [literal]
      exact .refl _
  | typed written label =>
    apply SimpleFunctions.ReductionPath.single
    apply ContextStep.root
    change (names.bareCandidate host catalogue profile offers tests seeds
      (.ascribeBuilt written (.name label) : CutSource scope decls)).map Subtype.val = _
    simp only [bareCandidate, AtomicName.read, found, Option.bind_some, moveToBare]
    rfl

/-- Two connected occurrences with a bare representative both
reach the same least bare name. -/
theorem connectedBare_join {first next : AtomicName n scope.dimensionCount}
    (connected : LabelGraph.Walk Graph first.encode next.encode)
    (hasBare : ∃ label, LabelGraph.Walk Graph first.encode (2 * label)) :
    ReductionJoin (ContextStep (names.bareNameRules host catalogue profile offers tests seeds))
      (first.term (decls := decls)) next.term := by
  obtain ⟨left, pickedLeft⟩ := Option.isSome_iff_exists.mp ((LabelGraph.leastBare_present Graph first.encode).mpr hasBare)
  have symmetric : ∀ {a b}, LabelGraph.Step Graph a b → LabelGraph.Step Graph b a :=
    names.atomicGraph_symmetric host catalogue profile offers tests seeds decls
  have fromNext := (LabelGraph.walk_reverse symmetric connected).trans left.reaches
  obtain ⟨right, pickedRight⟩ := Option.isSome_iff_exists.mp
    ((LabelGraph.leastBare_present Graph next.encode).mpr ⟨left.label, fromNext⟩)
  have same := LabelGraph.leastBare_connected symmetric connected left right
  refine ⟨.name left.label,
    names.leastBare_reached host catalogue profile offers tests seeds first left pickedLeft, ?_⟩
  rw [same]
  exact names.leastBare_reached host catalogue profile offers tests seeds next right pickedRight

/-- If the source of a mixed root peak occurs in the enumerated
base descendants, the actual identity step supplies the missing
edge to the bare branch. The other branch needs only its connected
same-type alias path. -/
theorem atomicIdentityLabelPeak {origin alias : CutSource scope decls}
    {written : Expr .formation n scope.dimensionCount} {label : Nat}
    (listed : origin ∈ seeds decls)
    (reaches : ContextSteps Base origin (.ascribeBuilt written (.name label)))
    (identity : IdentityAscriptionRoot (names.install host) (.ascribeBuilt (decls := decls) written (.name label)) (.name label))
    (renamed : (SpineMergeCatalogue.rules (names.connectedMerges host catalogue profile offers tests seeds)).moves
      (.ascribeBuilt written (.name label)) alias) :
    ReductionJoin (ContextStep (names.bareNameRules host catalogue profile offers tests seeds)) (.name label) alias := by
  let typed : AtomicName n scope.dimensionCount := .typed written label
  let bare : AtomicName n scope.dimensionCount := .bare label
  have computes := profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl identity)))
  have unwrapped : ContextSteps Base origin (bare.term (decls := decls)) :=
    reaches.trans (.single (.root (.inl (.inr (.inl computes)))))
  have edge : LabelGraph.Step Graph typed.encode bare.encode :=
    (names.atomicGraph_edge host catalogue profile offers tests seeds decls _ _).mpr
      ⟨origin, listed, typed, bare, rfl, rfl, reaches, unwrapped⟩
  have selects := (names.connectedMerges_exact host catalogue profile offers tests seeds ⟨written, label⟩ alias).mp renamed
  obtain ⟨_, rfl⟩ := selects
  have typedWalk := (LabelGraph.least (names.namedGraph host catalogue profile offers tests seeds written decls) label).property
  have lifted := names.namedWalk_atomic host catalogue profile offers tests seeds typedWalk
  have backwards := names.atomicGraph_symmetric host catalogue profile offers tests seeds decls edge
  exact names.connectedBare_join host catalogue profile offers tests seeds
    (first := bare) (.more backwards lifted) ⟨label, .refl _⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
