import CubicalLexicalDirectSelectedGuardedKanPeaks
import CubicalLexicalDirectKanResidualIdentityPeaks
import CubicalLexicalLabelGraph

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open AnchoredNames

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

/-- The two written annotations and the actual, typed upper cut of
a whole-wall residual. Only the primitive operand label is left open. -/
inductive NamedWallFrame : {c : Presheaf.{0}} → {k : Nat} → (s : Telescope c k) → VariableDeclarations s → Type 1
  | mk (cut : Lexical.SubstitutionContext)
      (upper : Expr .formation cut.m cut.target.dimensionCount)
      (wall : Expr .formation cut.n cut.source.dimensionCount) : NamedWallFrame cut.target cut.targetDecls

namespace NamedWallFrame

def fill : NamedWallFrame scope decls → Nat → CutSource scope decls
  | .mk substitution upper wall, label => .ascribeBuilt upper (.cut substitution (.ascribeBuilt wall (.name label)))

abbrev Read (term : CutSource scope decls) :=
  {named : NamedWallFrame scope decls × Nat // named.1.fill named.2 = term}

private def readCut : {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} → {ds : VariableDeclarations s} →
    (body : CutSource s ds) → (upper : Expr .formation k s.dimensionCount) → Option (Read (.ascribeBuilt upper body))
  | _, _, _, _, .cut substitution (.ascribeBuilt wall (.name label)), upper =>
    some ⟨⟨.mk substitution upper wall, label⟩, rfl⟩
  | _, _, _, _, _, _ => none

def read : (term : CutSource scope decls) → Option (Read term)
  | .ascribeBuilt upper body => readCut body upper
  | _ => none

theorem read_fill (frame : NamedWallFrame scope decls) (label : Nat) :
    read (frame.fill label) = some ⟨⟨frame, label⟩, rfl⟩ := by
  cases frame
  rfl

theorem fill_inj {first next : NamedWallFrame scope decls} {left right : Nat}
    (same : first.fill left = next.fill right) : first = next ∧ left = right := by
  have compare := congrArg (fun term => (read term).map Subtype.val) same
  simpa only [read_fill, Option.map_some, Option.some.injEq, Prod.mk.injEq] using compare

theorem fill_labels (frame : NamedWallFrame scope decls) (label : Nat) : primitiveLabelSum (frame.fill label) = label := by
  cases frame
  rfl

theorem fill_word (frame : NamedWallFrame scope decls) (left right : Nat) :
    (frame.fill left).preorderWord = (frame.fill right).preorderWord := by
  cases frame
  rfl

theorem fill_ascriptionCost (frame : NamedWallFrame scope decls) (left right : Nat) :
    ascriptionCost writtenFormationRank (frame.fill left) = ascriptionCost writtenFormationRank (frame.fill right) := by
  cases frame
  rfl

end NamedWallFrame

/-- Each graph edge is checked at this literal frame by two original
contractions of one source. Several distinct sources can share a vertex. -/
structure NamedWallGraph (walls : RootRelation) (frame : NamedWallFrame scope decls) where
  edges : List LabelGraph.Edge
  replay : ∀ {left right}, LabelGraph.Step edges left right → FullWallResidualFork walls (frame.fill left) (frame.fill right)
  symmetric : ∀ {left right}, LabelGraph.Step edges left right → LabelGraph.Step edges right left

abbrev NamedWallGraphs (walls : RootRelation) :=
  ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site},
    (frame : NamedWallFrame site variables) → NamedWallGraph walls frame

namespace NamedWallGraph

variable {walls : RootRelation} {frame : NamedWallFrame scope decls} (graph : NamedWallGraph walls frame)

theorem walk_conversion {left right : Nat} (walk : LabelGraph.Walk graph.edges left right) :
    SourceConversion walls (frame.fill left) (frame.fill right) := by
  induction walk with
  | refl => exact .refl _
  | more edge _ tail => exact (graph.replay edge).convert.trans tail

end NamedWallGraph

/-- A listed origin is an actual written composition. The constructor
records all the dependent wall scopes rather than flattening the table. -/
structure NamedWallOrigin (scope : Telescope context n) (decls : VariableDeclarations scope) where
  arity : Nat
  family : Expr .formation n (scope.dimensionCount + 1)
  cap : CutSource scope decls
  guards : Fin arity → WrittenFace scope
  walls : ∀ row, WallSource (decls := decls) guards row

def NamedWallOrigin.source (origin : NamedWallOrigin scope decls) : CutSource scope decls :=
  .compose origin.family origin.cap origin.guards origin.walls

namespace NamedWallGraph

variable {walls : RootRelation} (enumeration : FiniteRootEnumerator walls)
  (frame : NamedWallFrame scope decls) (origins : List (NamedWallOrigin scope decls))

/-- Frame equality is queried only on read results of the finitely
many actual roots of the listed origins. -/
abbrev FrameTests :=
  ∀ origin ∈ origins, ∀ row ∈ enumeration.roots origin.source,
    ∀ view : NamedWallFrame.Read row.val, NamedWallFrame.read row.val = some view → Decidable (view.val.1 = frame)

variable (tests : FrameTests enumeration frame origins)

private def labels (origin : {entry // entry ∈ origins}) :
    List {label // walls.moves origin.val.source (frame.fill label)} :=
  (enumeration.roots origin.val.source).attach.filterMap fun row =>
    match (NamedWallFrame.read row.val.val).attach with
    | none => none
    | some read =>
      @dite _ _ (tests origin.val origin.property row.val row.property read.val read.property)
        (fun same => some ⟨read.val.val.2, by
          have literal : frame.fill read.val.val.2 = row.val.val := by
            rw [← same]
            exact read.val.property
          rw [literal]
          exact row.val.property⟩) (fun _ => none)

private theorem labels_exact (origin : {entry // entry ∈ origins}) (label : Nat) :
    label ∈ (labels enumeration frame origins tests origin).map Subtype.val ↔
      walls.moves origin.val.source (frame.fill label) := by
  constructor
  · intro member
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp member
    exact row.property
  · intro valid
    obtain ⟨row, listed, atFrame⟩ := enumeration.complete valid
    have exactRow : row = ⟨frame.fill label, valid⟩ := Subtype.ext atFrame
    subst row
    refine List.mem_map.mpr ⟨⟨label, valid⟩, List.mem_filterMap.mpr ⟨⟨⟨frame.fill label, valid⟩, listed⟩,
      List.mem_attach _ _, ?_⟩, rfl⟩
    have read := frame.read_fill label
    have found := Option.attach_eq_some (NamedWallFrame.read (frame.fill label)) ⟨⟨⟨frame, label⟩, rfl⟩, read⟩
    dsimp only
    rw [found]
    split
    · rename_i impossible
      cases impossible
    · rename_i result same
      have resultEq := Option.some.inj same
      subst result
      split
      · rfl
      · rename_i different
        exact (different rfl).elim

private def edgeList : List LabelGraph.Edge :=
  origins.attach.flatMap fun origin =>
    let available := (labels enumeration frame origins tests origin).map Subtype.val
    available.flatMap fun left => available.map (Prod.mk left)

theorem compiled_edge {left right : Nat} :
    LabelGraph.Step (edgeList enumeration frame origins tests) left right ↔
      ∃ origin ∈ origins, walls.moves origin.source (frame.fill left) ∧ walls.moves origin.source (frame.fill right) := by
  constructor
  · intro edge
    obtain ⟨origin, _, pair⟩ := List.mem_flatMap.mp edge
    obtain ⟨first, foundFirst, nextRows⟩ := List.mem_flatMap.mp pair
    obtain ⟨next, foundNext, made⟩ := List.mem_map.mp nextRows
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj made
    exact ⟨origin.val, origin.property, (labels_exact enumeration frame origins tests origin first).mp foundFirst,
      (labels_exact enumeration frame origins tests origin next).mp foundNext⟩
  · rintro ⟨origin, listed, first, next⟩
    let source := (⟨origin, listed⟩ : {entry // entry ∈ origins})
    exact List.mem_flatMap.mpr ⟨source, List.mem_attach _ _, List.mem_flatMap.mpr ⟨left,
      (labels_exact enumeration frame origins tests source left).mpr first, List.mem_map.mpr ⟨right,
        (labels_exact enumeration frame origins tests source right).mpr next, rfl⟩⟩⟩

/-- Compile the local residual graph directly from the actual
canonical root enumerator. Failed checks produce no vertex or edge. -/
def compile : NamedWallGraph walls frame where
  edges := edgeList enumeration frame origins tests
  replay edge := by
    obtain ⟨origin, _, first, next⟩ := (compiled_edge enumeration frame origins tests).mp edge
    exact ⟨⟨origin.arity, origin.family, origin.cap, origin.guards, origin.walls, first, next⟩⟩
  symmetric edge := by
    obtain ⟨origin, listed, first, next⟩ := (compiled_edge enumeration frame origins tests).mp edge
    exact (compiled_edge enumeration frame origins tests).mpr ⟨origin, listed, next, first⟩

theorem compile_step_iff {left right : Nat} :
    LabelGraph.Step (compile enumeration frame origins tests).edges left right ↔
      ∃ origin ∈ origins, walls.moves origin.source (frame.fill left) ∧ walls.moves origin.source (frame.fill right) :=
  compiled_edge enumeration frame origins tests

end NamedWallGraph

namespace NamedWallGraphs

variable {walls : RootRelation} (graphs : NamedWallGraphs walls)

def minimum (frame : NamedWallFrame scope decls) (label : Nat) : Nat :=
  (LabelGraph.least (graphs frame).edges label).val

/-- The only new root goes to the least label in the entire finite
component of the actual frame. This can cross several distinct origins. -/
def relation : RootRelation :=
  ⟨fun source target => ∃ frame label, source = frame.fill label ∧ graphs.minimum frame label < label ∧
    target = frame.fill (graphs.minimum frame label)⟩

def next (source : CutSource scope decls) : Option {target // (graphs.relation).moves source target} :=
  (NamedWallFrame.read source).bind fun read =>
    if smaller : graphs.minimum read.val.1 read.val.2 < read.val.2 then
      some ⟨read.val.1.fill (graphs.minimum read.val.1 read.val.2), ⟨read.val.1, read.val.2, read.property.symm, smaller, rfl⟩⟩
    else none

theorem next_exact {source target : CutSource scope decls} :
    ((graphs.next source).map Subtype.val = some target) ↔ (graphs.relation).moves source target := by
  constructor
  · rintro found
    obtain ⟨row, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact row.property
  · rintro ⟨frame, label, rfl, smaller, rfl⟩
    simp only [next, NamedWallFrame.read_fill, Option.bind_some, dite_eq_left smaller, Option.map_some]

theorem root_unique {source first next : CutSource scope decls}
    (left : (graphs.relation).moves source first) (right : (graphs.relation).moves source next) : first = next :=
  Option.some.inj (((graphs.next_exact).mpr left).symm.trans ((graphs.next_exact).mpr right))

def selector : RootSelector graphs.relation where
  next := graphs.next
  exhausted source missing target move := by
    have found := (graphs.next_exact).mpr move
    rw [missing] at found
    cases found

def enumerator : FiniteRootEnumerator graphs.relation :=
  FiniteRootEnumerator.ofUnique graphs.selector (fun left right => graphs.root_unique left right)

theorem root_conversion {source target : CutSource scope decls} (move : (graphs.relation).moves source target) :
    SourceConversion walls source target := by
  obtain ⟨frame, label, rfl, _, rfl⟩ := move
  exact (graphs frame).walk_conversion (LabelGraph.least (graphs frame).edges label).property

theorem contextual_rank {first next : CutSource scope decls} (step : ContextStep graphs.relation first next) :
    next.preorderWord = first.preorderWord ∧ primitiveLabelSum next < primitiveLabelSum first :=
  AnchoredNames.context_preservesWord_lowersLabels (fun move => by
    obtain ⟨frame, label, rfl, smaller, rfl⟩ := move
    exact ⟨frame.fill_word _ _, by simpa only [NamedWallFrame.fill_labels] using smaller⟩) step

theorem decreases_residualRank {first next : CutSource scope decls} (step : ContextStep graphs.relation first next) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (fullWallResidualRank next) (fullWallResidualRank first) := by
  have cost := step.preserves_ascriptionCost (fun move => by
    obtain ⟨frame, _, rfl, _, rfl⟩ := move
    exact frame.fill_ascriptionCost _ _)
  obtain ⟨word, lower⟩ := graphs.contextual_rank step
  have weight := (preorderWord_length next).symm.trans ((congrArg List.length word).trans (preorderWord_length first))
  exact Prod.lex_def.mpr (.inr ⟨weight, Prod.lex_def.mpr (.inr ⟨cost, lower⟩)⟩)

theorem stronglyNormalizing : WellFounded (fun next first : CutSource scope decls => ContextStep graphs.relation first next) :=
  Subrelation.wf (fun step => (graphs.contextual_rank step).2) (measure primitiveLabelSum).wf

theorem reaches_minimum (frame : NamedWallFrame scope decls) (start : Nat) :
    ContextSteps graphs.relation (frame.fill start) (frame.fill (graphs.minimum frame start)) := by
  have bound : graphs.minimum frame start ≤ start := LabelGraph.least_le (.refl start)
  rcases Nat.lt_or_eq_of_le bound with smaller | same
  · exact .single (.root ⟨frame, start, rfl, smaller, rfl⟩)
  · rw [same]
    exact .refl _

/-- Every pair in a component reaches the same literal residual,
even when its two labels were supplied by different original forks. -/
theorem joins_component (frame : NamedWallFrame scope decls) {first next : Nat}
    (walk : LabelGraph.Walk (graphs frame).edges first next) :
    ReductionJoin (ContextStep graphs.relation) (frame.fill first) (frame.fill next) := by
  have same : graphs.minimum frame first = graphs.minimum frame next := LabelGraph.least_connected (graphs frame).symmetric walk
  exact ⟨_, graphs.reaches_minimum frame first, same.symm ▸ graphs.reaches_minimum frame next⟩

theorem joins_distinct_origins (frame : NamedWallFrame scope decls) {shared first next : Nat}
    (left : LabelGraph.Step (graphs frame).edges shared first) (right : LabelGraph.Step (graphs frame).edges shared next) :
    ReductionJoin (ContextStep graphs.relation) (frame.fill first) (frame.fill next) :=
  graphs.joins_component frame (.more ((graphs frame).symmetric left) (.single right))

private theorem ascribed_step {rule : RootRelation} {written : Expr .formation n scope.dimensionCount}
    {body target : CutSource scope decls} (step : ContextStep rule (.ascribeBuilt written body) target) :
    rule.moves (.ascribeBuilt written body) target ∨
      ∃ changed, ContextStep rule body changed ∧ target = .ascribeBuilt written changed := by
  cases step with
  | root root => exact .inl root
  | ascribeBuilt _ body => exact .inr ⟨_, body, rfl⟩

private theorem primitive_step {rule : RootRelation} {label : Nat} {target : CutSource scope decls}
    (step : ContextStep rule (.name label) target) : rule.moves (.name label) target := by
  cases step with
  | root root => exact root

theorem rootPeaks : RootContextPeaks graphs.relation := by
  intro _ _ _ _ source first next root other
  obtain ⟨frame, label, rfl, smaller, rfl⟩ := root
  cases frame with
  | mk substitution upper wall =>
    rcases ascribed_step other with competing | ⟨_, below, _⟩
    · have same := graphs.root_unique ⟨.mk substitution upper wall, label, rfl, smaller, rfl⟩ competing
      cases same
      exact ReductionJoin.refl _ _
    · rcases below.cut_view with atCut | ⟨_, belowCut, _⟩
      · exact (graphs.selector.exhausted _ rfl _ atCut).elim
      · rcases ascribed_step belowCut with atWall | ⟨_, atName, _⟩
        · exact (graphs.selector.exhausted _ rfl _ atWall).elim
        · exact (graphs.selector.exhausted _ rfl _ (primitive_step atName)).elim

theorem confluent {source first next : CutSource scope decls}
    (left : ContextSteps graphs.relation source first) (right : ContextSteps graphs.relation source next) :
    ReductionJoin (ContextStep graphs.relation) first next :=
  ContextSteps.confluent_of_rootPeaks graphs.rootPeaks graphs.stronglyNormalizing left right

/-- The actual compatible-context selector computes a terminal
judgment using the certified decreasing label measure. -/
def normalize (source : CutSource scope decls) : FinishedReduction graphs.relation source :=
  (graphs.stronglyNormalizing).fix (C := fun term => FinishedReduction graphs.relation term)
    (fun term descend =>
      match found : graphs.selector.locate term with
      | none => ⟨term, .refl term, (graphs.selector.locate_none_iff term).mp found⟩
      | some next =>
        let result := descend next.val next.property
        ⟨result.normal, .more next.property result.path, result.terminal⟩) source

theorem normalized_unique {source first : CutSource scope decls}
    (path : ContextSteps graphs.relation source first) (normal : ∀ other, ¬ ContextStep graphs.relation first other) :
    (graphs.normalize source).normal = first := by
  let actual := graphs.normalize source
  obtain ⟨_, left, right⟩ := graphs.confluent actual.path path
  exact (ReductionPath.eq_of_normal actual.terminal left).trans (ReductionPath.eq_of_normal normal right).symm

def withRules (base : RootRelation) : RootRelation :=
  ⟨fun source target => base.moves source target ∨ (graphs.relation).moves source target⟩

theorem withRules_conversion_iff {base : RootRelation}
    (expand : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} {a b : CutSource site variables},
      walls.moves a b → SourceConversion base a b) (source target : CutSource scope decls) :
    SourceConversion (graphs.withRules base) source target ↔ SourceConversion base source target := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ root
    rcases root with old | linked
    · exact .single (.inl (.root old))
    · exact (graphs.root_conversion linked).convert_via_roots expand
  · intro path
    exact path.map id (fun step => step.weakenRoots Or.inl)

end NamedWallGraphs

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (records : ErasureSlideCatalogue (profile.canonicalRoot least)) (graphs : NamedWallGraphs (profile.canonicalRoot least))

local notation "Before" => profile.selectedWithRecordedErasureSlides least records

def selectedWithWallComponents : RootRelation := graphs.withRules Before

theorem selectedWithWallComponents_conversion_iff (source target : CutSource scope decls) :
    SourceConversion (profile.selectedWithWallComponents least records graphs) source target ↔
      SourceConversion (profile.selectedWithIdentityAscriptions least) source target := by
  refine (graphs.withRules_conversion_iff ?_ source target).trans
    (profile.selectedWithRecordedErasureSlides_conversion_iff least records source target)
  intro _ _ _ _ first next root
  have canonical : SourceConversion (profile.canonicalRules least) first next := .single (.inl (.root (.inl root)))
  have old := (profile.canonicalConversion_iff least first next).mp canonical
  have guarded := (profile.selectedWithIdentityAscriptions_conversion_iff least first next).mpr
    (old.map id (fun step => step.weakenRoots Or.inl))
  exact (profile.selectedWithRecordedErasureSlides_conversion_iff least records first next).mpr guarded

theorem selectedWithWallComponents_rank {first next : CutSource scope decls}
    (step : ContextStep (profile.selectedWithWallComponents least records graphs) first next) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (fullWallResidualRank next) (fullWallResidualRank first) := by
  rcases ContextStep.splitRootUnion (left := Before) (right := graphs.relation) step with earlier | named
  · rcases ContextStep.splitRootUnion (left := profile.selectedWithIdentityAscriptions least)
      (right := records.rules host) earlier with kept | slide
    · exact profile.selectedWithIdentityAscriptions_rank least kept
    · exact Prod.Lex.left _ _ (slide.decreases (fun root => (records.checked root).decreases))
  · exact graphs.decreases_residualRank named

theorem selectedWithWallComponents_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (profile.selectedWithWallComponents least records graphs) first next) :=
  Subrelation.wf (fun step => profile.selectedWithWallComponents_rank least records graphs step)
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)

/-- Run the three exact root lists in one compatible-context descent. -/
def normalizeWallComponents (earlier : FiniteRootEnumerator (profile.selectedWithIdentityAscriptions least))
    (source : CutSource scope decls) : FinishedReduction (profile.selectedWithWallComponents least records graphs) source :=
  let enumeration := (earlier.union (records.enumerator profile.tests)).union graphs.enumerator
  (profile.selectedWithWallComponents_stronglyNormalizing least records graphs).fix
    (C := fun term => FinishedReduction (profile.selectedWithWallComponents least records graphs) term)
    (fun term descend => match found : enumeration.children term with
      | [] => ⟨term, .refl _, (enumeration.empty_children_iff term).mp (List.isEmpty_iff.mpr found)⟩
      | child :: _ =>
        let result := descend child.val child.property
        ⟨result.normal, .more child.property result.path, result.terminal⟩) source

theorem normalizeWallComponents_observe (earlier : FiniteRootEnumerator (profile.selectedWithIdentityAscriptions least))
    (source : CutSource scope decls) :
    observe host (profile.normalizeWallComponents least records graphs earlier source).normal = observe host source := by
  let finish := profile.normalizeWallComponents least records graphs earlier source
  have path : SourceConversion (profile.selectedWithWallComponents least records graphs) source finish.normal :=
    finish.path.lift id (fun step => .single (.inl step))
  exact (((profile.selectedWithWallComponents_conversion_iff least records graphs _ _).mp path).toEquality
    (profile.selectedIdentityReplayRules least).sound).observe_eq.symm

end GuardedKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
