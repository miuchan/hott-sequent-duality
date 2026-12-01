import CubicalLexicalDirectNamedWallComponents

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open AnchoredNames
open SimpleFunctions (ReductionJoin ReductionPath)

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

namespace NamedWallGraphs

variable {walls : RootRelation} (graphs : NamedWallGraphs walls)

private def predecessorsAt (frame : NamedWallFrame scope decls) (minimum : Nat) :
    List {source // (graphs.relation).moves source (frame.fill minimum)} :=
  (LabelGraph.reachable (graphs frame).edges minimum).filterMap fun row =>
    if selected : graphs.minimum frame row.val = minimum ∧ minimum < row.val then
      some ⟨frame.fill row.val, ⟨frame, row.val, rfl, selected.1.symm ▸ selected.2,
        congrArg frame.fill selected.1.symm⟩⟩
    else none

/-- Invert the actual component-minimum rule at this literal source.
Only the finitely reachable labels of the same checked frame are tested. -/
def predecessors (target : CutSource scope decls) : List {source // (graphs.relation).moves source target} :=
  match NamedWallFrame.read target with
  | none => []
  | some named => (graphs.predecessorsAt named.val.1 named.val.2).map fun row => ⟨row.val, by
    exact (congrArg (fun dest : CutSource scope decls => (graphs.relation).moves row.val dest) named.property).mp
      row.property⟩

theorem predecessors_exact (before target : CutSource scope decls) :
    (∃ row ∈ graphs.predecessors target, row.val = before) ↔ (graphs.relation).moves before target := by
  constructor
  · rintro ⟨row, _, rfl⟩
    exact row.property
  · rintro ⟨frame, first, rfl, less, rfl⟩
    let minimum := graphs.minimum frame first
    have connected : LabelGraph.Walk (graphs frame).edges minimum first :=
      LabelGraph.walk_reverse (graphs frame).symmetric (LabelGraph.least (graphs frame).edges first).property
    obtain ⟨row, listed, found⟩ := (LabelGraph.reachable_exact (graphs frame).edges minimum first).mpr connected
    have selected : graphs.minimum frame row.val = minimum ∧ minimum < row.val := by
      rw [found]
      exact ⟨rfl, less⟩
    let prior : {source // (graphs.relation).moves source (frame.fill minimum)} :=
      ⟨frame.fill row.val, ⟨frame, row.val, rfl, selected.1.symm ▸ selected.2, congrArg frame.fill selected.1.symm⟩⟩
    have present : prior ∈ graphs.predecessorsAt frame minimum := by
      apply List.mem_filterMap.mpr
      exact ⟨row, listed, dite_eq_left selected⟩
    simp only [predecessors, NamedWallFrame.read_fill]
    exact ⟨prior, List.mem_map.mpr ⟨prior, present, rfl⟩, congrArg frame.fill found⟩

/-- Replay a merge backward and then perform the actual identity
step at its predecessor, including merges witnessed by long walks. -/
def erasureRules (host : Host) : RootRelation :=
  ⟨fun source target => ∃ earlier, (graphs.relation).moves earlier source ∧ ContextStep (identityAscriptionRules host) earlier target⟩

def erasureEnumerator (checks : KanRootTests host) : FiniteRootEnumerator (graphs.erasureRules host) where
  roots source := (graphs.predecessors source).flatMap fun earlier =>
    ((identityAscriptionEnumerator checks).children earlier.val).map fun row =>
      ⟨row.val, ⟨earlier.val, earlier.property, row.property⟩⟩
  complete move := by
    obtain ⟨earlier, merge, erase⟩ := move
    obtain ⟨source, listed, sameSource⟩ := (graphs.predecessors_exact earlier _).mpr merge
    subst earlier
    obtain ⟨row, found, same⟩ := ((identityAscriptionEnumerator checks).children_exact source.val _).mpr erase
    exact ⟨_, List.mem_flatMap.mpr ⟨source, listed, List.mem_map.mpr ⟨row, found, rfl⟩⟩, same⟩

theorem erasure_weight {first next : CutSource scope decls} (step : (graphs.erasureRules host).moves first next) :
    next.reductionWeight < first.reductionWeight := by
  obtain ⟨earlier, merge, erase⟩ := step
  have same := congrArg List.length (graphs.contextual_rank (.root merge)).1
  rw [preorderWord_length, preorderWord_length] at same
  exact same.symm ▸ erase.decreases (identityAscriptionRules_decreases host)

private theorem name_not_filled {frame : NamedWallFrame scope decls} {label inner : Nat}
    (literal : .name label = frame.fill inner) : False := by
  have seen := congrArg (fun term => (NamedWallFrame.read term).isSome) literal
  rw [NamedWallFrame.read_fill] at seen
  cases seen

theorem no_root_from_name {label : Nat} {target : CutSource scope decls} :
    ¬ (graphs.relation).moves (.name label) target := by
  rintro ⟨_, _, literal, _, _⟩
  exact name_not_filled literal

theorem no_root_to_name {source : CutSource scope decls} {label : Nat} :
    ¬ (graphs.relation).moves source (.name label) := by
  rintro ⟨_, _, _, _, literal⟩
  exact name_not_filled literal

end NamedWallGraphs

private theorem walk_has_first_edge {edges : List LabelGraph.Edge} {left right : Nat}
    (walk : LabelGraph.Walk edges left right) (different : left ≠ right) : ∃ next, LabelGraph.Step edges left next := by
  cases walk with
  | refl => exact (different rfl).elim
  | more edge _ => exact ⟨_, edge⟩

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (records : ErasureSlideCatalogue (profile.canonicalRoot least)) (graphs : NamedWallGraphs (profile.canonicalRoot least))

local notation "Earlier" => profile.selectedWithWallComponents least records graphs

def selectedWithComponentErasures : RootRelation :=
  ⟨fun source target => (Earlier).moves source target ∨ (graphs.erasureRules host).moves source target⟩

local notation "Completed" => profile.selectedWithComponentErasures least records graphs

private theorem componentErasure_expands {first next : CutSource scope decls} (slide : (graphs.erasureRules host).moves first next) :
    SourceConversion Earlier first next := by
  obtain ⟨_, merge, erase⟩ := slide
  exact .more (.inr (.root (.inr merge)))
    (.single (.inl (erase.weakenRoots (nextRule := Earlier) (fun root => .inl (.inl (.inr root))))))

theorem selectedWithComponentErasures_conversion_iff (first next : CutSource scope decls) :
    SourceConversion Completed first next ↔ SourceConversion (profile.selectedWithIdentityAscriptions least) first next := by
  rw [← profile.selectedWithWallComponents_conversion_iff least records graphs first next]
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ move
    exact move.elim (fun kept => .single (.inl (.root kept))) (profile.componentErasure_expands least records graphs)
  · intro path
    exact path.map id (fun step => step.weakenRoots Or.inl)

theorem selectedWithComponentErasures_rank {first next : CutSource scope decls}
    (step : ContextStep Completed first next) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (fullWallResidualRank next) (fullWallResidualRank first) := by
  rcases ContextStep.splitRootUnion (left := Earlier) (right := graphs.erasureRules host) step with kept | erase
  · exact profile.selectedWithWallComponents_rank least records graphs kept
  · exact Prod.Lex.left _ _ (erase.decreases (graphs.erasure_weight (host := host)))

theorem selectedWithComponentErasures_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep Completed first next) :=
  Subrelation.wf (fun step => profile.selectedWithComponentErasures_rank least records graphs step)
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)

private theorem no_recorded_slide_from_name {label : Nat} {target : CutSource scope decls}
    (slide : (records.rules host).moves (.name label) target) : False := by
  have actual := records.checked slide
  cases actual with
  | follow merge _ =>
    obtain ⟨_, _, _, _, _, _, right⟩ := merge.fork.shared
    obtain ⟨_, _, _, _, _, _, impossible⟩ := right
    cases impossible

/-- The enlarged joint relation still supports the already proved
selected-wall replay of every proper cap or wall overlap. -/
theorem componentErasureReplayRules : profile.SelectedReplayRules least Completed := by
  refine ⟨fun root => .inl (.inl (.inl (.inl root))), ?_, ?_⟩
  · intro _ _ _ _ source target root
    have original := (profile.selectedWithComponentErasures_conversion_iff least records graphs source target).mp
      (.single (.inl (.root root)))
    exact original.toEquality (profile.selectedIdentityReplayRules least).sound
  · intro _ _ _ _ label target move
    rcases move with ((before | slide) | component) | newErase
    · exact (profile.selectedIdentityReplayRules least).namesTerminal before
    · exact profile.no_recorded_slide_from_name least records slide
    · exact graphs.no_root_from_name component
    · obtain ⟨_, initial, _⟩ := newErase
      exact graphs.no_root_to_name initial

/-- Every nontrivial component step starts at an actual canonical
full-wall residual and so has the same upper-identity obstruction. -/
theorem component_no_upper_identity {source merged target : CutSource scope decls}
    (graph : (graphs.relation).moves source merged) (erase : IdentityAscriptionRoot host source target) : False := by
  obtain ⟨frame, label, rfl, lower, _⟩ := graph
  have walk := (LabelGraph.least (graphs frame).edges label).property
  obtain ⟨_, edge⟩ := walk_has_first_edge walk (Nat.ne_of_lt lower).symm
  obtain ⟨_, _, _, _, _, first, _⟩ := ((graphs frame).replay edge).shared
  obtain ⟨_, _, _, _, _, cert, targetEq⟩ := first
  rw [targetEq] at erase
  exact (cert.canonicalize least).no_upper_identity erase

theorem component_target_no_upper_identity {source merged target : CutSource scope decls}
    (graph : (graphs.relation).moves source merged) (erase : IdentityAscriptionRoot host merged target) : False := by
  obtain ⟨frame, label, _, lower, literal⟩ := graph
  let walk := LabelGraph.walk_reverse (graphs frame).symmetric (LabelGraph.least (graphs frame).edges label).property
  obtain ⟨_, edge⟩ := walk_has_first_edge walk (Nat.ne_of_lt lower)
  obtain ⟨_, _, _, _, _, first, _⟩ := ((graphs frame).replay edge).shared
  obtain ⟨_, _, _, _, _, cert, targetEq⟩ := first
  rw [literal] at erase
  change IdentityAscriptionRoot host (frame.fill (LabelGraph.least (graphs frame).edges label).val) target at erase
  rw [targetEq] at erase
  exact (cert.canonicalize least).no_upper_identity erase

theorem selectedWall_componentErasures_peak {source first next : CutSource scope decls}
    (selected : profile.selectedWallMoves least source first) (other : ContextStep Completed source next) :
    ReductionJoin (ContextStep Completed) first next ∨ (Completed).moves source next :=
  profile.selectedWall_properPeak_with least (profile.componentErasureReplayRules least records graphs) selected other

/-- The graph branch joins the actual erased branch even when the
selected minimum was reached through several independent wall forks. -/
theorem component_identity_peak {source merged erased : CutSource scope decls}
    (graph : (graphs.relation).moves source merged)
    (identity : ContextStep (identityAscriptionRules host) source erased) :
    ReductionJoin (ContextStep Completed) merged erased :=
  ⟨erased, .single (.root (.inr ⟨source, graph, identity⟩)), .refl _⟩

def componentErasureEnumerator (earlier : FiniteRootEnumerator (profile.selectedWithIdentityAscriptions least)) :
    FiniteRootEnumerator Completed :=
  ((earlier.union (records.enumerator profile.tests)).union graphs.enumerator).union (graphs.erasureEnumerator profile.tests)

/-- Compute a terminal result by exact contextual enumeration. The
new mixed alternatives require no separately supplied predecessor list. -/
def normalizeComponentErasures (earlier : FiniteRootEnumerator (profile.selectedWithIdentityAscriptions least))
    (source : CutSource scope decls) : FinishedReduction Completed source :=
  let enumeration := profile.componentErasureEnumerator least records graphs earlier
  (profile.selectedWithComponentErasures_stronglyNormalizing least records graphs).fix
    (C := fun term => FinishedReduction Completed term)
    (fun term descend => match found : enumeration.children term with
      | [] => ⟨term, .refl _, (enumeration.empty_children_iff term).mp (List.isEmpty_iff.mpr found)⟩
      | child :: _ =>
        let result := descend child.val child.property
        ⟨result.normal, .more child.property result.path, result.terminal⟩) source

theorem normalizeComponentErasures_observe (earlier : FiniteRootEnumerator (profile.selectedWithIdentityAscriptions least))
    (source : CutSource scope decls) :
    observe host (profile.normalizeComponentErasures least records graphs earlier source).normal = observe host source := by
  let finish := profile.normalizeComponentErasures least records graphs earlier source
  have path : SourceConversion Completed source finish.normal := finish.path.lift id (fun step => .single (.inl step))
  exact (((profile.selectedWithComponentErasures_conversion_iff least records graphs _ _).mp path).toEquality
    (profile.selectedIdentityReplayRules least).sound).observe_eq.symm

theorem normalizeComponentErasures_recheck (earlier : FiniteRootEnumerator (profile.selectedWithIdentityAscriptions least))
    {source : CutSource scope decls} {reading : SurfaceReading scope} (accepted : Derives host source reading) :
    ∃ result, Derives host (profile.normalizeComponentErasures least records graphs earlier source).normal result ∧
      reading.inferredMember = result.inferredMember :=
  ((profile.normalizeComponentErasures least records graphs earlier source).path.toEquality
    (profile.componentErasureReplayRules least records graphs).sound).transport accepted

end GuardedKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
