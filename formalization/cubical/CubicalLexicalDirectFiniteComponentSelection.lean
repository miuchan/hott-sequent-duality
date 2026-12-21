import CubicalLexicalDirectNamedWallErasureJoins

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (fullWallTarget upperWallCut)
open AnchoredNames
open SimpleFunctions (ReductionJoin ReductionPath)

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

namespace NamedWallGraphs

variable {walls : RootRelation} (graphs : NamedWallGraphs walls)

def representative (term : CutSource scope decls) : CutSource scope decls :=
  ((graphs.next term).map Subtype.val).getD term

theorem representative_path (term : CutSource scope decls) :
    ContextSteps graphs.relation term (graphs.representative term) := by
  cases execute : graphs.next term with
  | none =>
    simp only [representative, execute, Option.map_none, Option.getD_none]
    exact .refl _
  | some step =>
    simp only [representative, execute, Option.map_some, Option.getD_some]
    exact .single (.root step.property)

theorem representative_fill (frame : NamedWallFrame scope decls) (label : Nat) :
    graphs.representative (frame.fill label) = frame.fill (graphs.minimum frame label) := by
  have bound : graphs.minimum frame label ≤ label := LabelGraph.least_le (.refl label)
  rcases Nat.lt_or_eq_of_le bound with smaller | same
  · simp only [representative, next, NamedWallFrame.read_fill, Option.bind_some, dite_eq_left smaller,
      Option.map_some, Option.getD_some]
  · simp only [representative, next, NamedWallFrame.read_fill, Option.bind_some, same,
      dite_eq_right (Nat.lt_irrefl label), Option.map_none, Option.getD_none]

end NamedWallGraphs

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (graphs : NamedWallGraphs (profile.canonicalRoot least))

private abbrev WallAt (decls : VariableDeclarations scope) (guard : WrittenFace scope) :=
  CutSource (.dimension (.face scope guard.interpret.face)) (decls.faceExtension guard.interpret.face).dimensionExtension

private theorem move_name {first next : WrittenFace scope} (same : next = first) (label : Nat) :
    (same ▸ (.name label : WallAt decls next) : WallAt decls first) = .name label := by
  cases same
  rfl

/-- The actual annotations and typed cut are literal data. At a
named source, every pair of canonical alternatives shares that data. -/
theorem namedWall_commonFrame {source first next : CutSource scope decls}
    (named : profile.onlyNamedWallTargets least source = true)
    (left : profile.canonicalMoves least source first) (right : profile.canonicalMoves least source next) :
    ∃ (frame : NamedWallFrame scope decls) (a b : Nat), first = frame.fill a ∧ next = frame.fill b := by
  cases source <;> try exact left.elim
  case compose family guards cap walls =>
    obtain ⟨leftHead, i, _, leftGuard, leftListed, leftCert, rfl⟩ := left
    obtain ⟨rightHead, j, _, rightGuard, rightListed, rightCert, rfl⟩ := right
    have sameHead := Option.some.inj ((checkKanHead_complete leftHead).symm.trans (checkKanHead_complete rightHead))
    subst rightHead
    obtain ⟨a, leftShape⟩ := profile.named_of_all least named leftCert leftGuard leftListed
    obtain ⟨b, rightShape⟩ := profile.named_of_all least named rightCert rightGuard rightListed
    let codes := leftCert.canonicalCodes least
    let frame := NamedWallFrame.mk (upperWallCut decls (guards i) leftCert.full) codes.upper codes.wall
    let wrap := fun inner : WallAt decls (guards i) => fullWallTarget (guards i) leftCert.full inner codes.wall codes.upper
    let same := fullWall_guards_eq rightCert.full leftCert.full
    let reindex := fun inner : WallAt decls (guards j) => (same ▸ inner : WallAt decls (guards i))
    have atRight := (congrArg reindex rightShape).trans (move_name same b)
    exact ⟨frame, a, b, congrArg wrap leftShape,
      (leftCert.canonicalTarget_common_frame rightCert least).trans (congrArg wrap atRight)⟩

/-- Choose one actual row only if the graph makes all discarded rows
join it. A failed test leaves every original canonical row enabled. -/
def componentChoice (source : CutSource scope decls) : Option {target // profile.canonicalMoves least source target} :=
  if profile.onlyNamedWallTargets least source then
    (profile.leastWallTarget least source).filter fun selected =>
      ((profile.canonicalWallEnumerator least).roots source).all fun row =>
        primitiveLabelSum (graphs.representative row.val) == primitiveLabelSum (graphs.representative selected.val)
  else none

theorem componentChoice_joins {source target : CutSource scope decls}
    {chosen : {result // profile.canonicalMoves least source result}}
    (choice : profile.componentChoice least graphs source = some chosen)
    (candidate : profile.canonicalMoves least source target) :
    graphs.representative target = graphs.representative chosen.val := by
  unfold componentChoice at choice
  split at choice
  · rename_i named
    obtain ⟨_, checked⟩ := Option.filter_eq_some_iff.mp choice
    obtain ⟨row, listed, targetEq⟩ := (profile.canonicalWallEnumerator least).complete candidate
    have labels := beq_iff_eq.mp (List.all_eq_true.mp checked row listed)
    rw [targetEq] at labels
    obtain ⟨frame, left, right, leftEq, rightEq⟩ := profile.namedWall_commonFrame least named candidate chosen.property
    rw [leftEq, rightEq, graphs.representative_fill, graphs.representative_fill, frame.fill_labels, frame.fill_labels] at labels
    rw [leftEq, rightEq, graphs.representative_fill, graphs.representative_fill, labels]
  · cases choice

theorem componentChoice_exact {source : CutSource scope decls}
    {chosen : {target // profile.canonicalMoves least source target}} :
    profile.componentChoice least graphs source = some chosen ↔
      profile.onlyNamedWallTargets least source = true ∧ profile.leastWallTarget least source = some chosen ∧
        ∀ target, profile.canonicalMoves least source target →
          graphs.representative target = graphs.representative chosen.val := by
  constructor
  · intro selected
    refine ⟨?_, ?_, fun _ candidate => profile.componentChoice_joins least graphs selected candidate⟩
    · unfold componentChoice at selected
      split at selected
      · assumption
      · cases selected
    · unfold componentChoice at selected
      split at selected
      · exact (Option.filter_eq_some_iff.mp selected).1
      · cases selected
  · rintro ⟨names, picked, same⟩
    simp only [componentChoice, names, ite_true, Option.filter_eq_some_iff]
    exact ⟨picked, List.all_eq_true.mpr (fun candidate _ => beq_iff_eq.mpr
      (congrArg primitiveLabelSum (same candidate.val candidate.property)))⟩

def compressedWallMoves (source target : CutSource scope decls) : Prop :=
  match profile.componentChoice least graphs source with
  | some chosen => target = chosen.val
  | none => profile.canonicalMoves least source target

theorem compressedWallMoves_canonical {source target : CutSource scope decls}
    (edge : profile.compressedWallMoves least graphs source target) : profile.canonicalMoves least source target := by
  cases choice : profile.componentChoice least graphs source with
  | none => simpa only [compressedWallMoves, choice] using edge
  | some chosen =>
    have eq : target = chosen.val := by simpa only [compressedWallMoves, choice] using edge
    exact eq.symm ▸ chosen.property

def compressedWallRules : RootRelation := ⟨profile.compressedWallMoves least graphs⟩

def compressedWallEnumerator : FiniteRootEnumerator (profile.compressedWallRules least graphs) where
  roots source :=
    match choice : profile.componentChoice least graphs source with
    | none => ((profile.canonicalWallEnumerator least).roots source).map fun row =>
      ⟨row.val, by simpa only [compressedWallRules, compressedWallMoves, choice, canonicalRoot] using row.property⟩
    | some chosen => [⟨chosen.val, by simp only [compressedWallRules, compressedWallMoves, choice]⟩]
  complete := by
    intro _ _ _ _ source target edge
    split
    · rename_i choice
      have move : (profile.canonicalRoot least).moves source target := by simpa only
        [compressedWallRules, compressedWallMoves, choice, canonicalRoot] using edge
      obtain ⟨row, listed, same⟩ := (profile.canonicalWallEnumerator least).complete move
      exact ⟨_, List.mem_map.mpr ⟨row, listed, rfl⟩, same⟩
    · rename_i chosen choice
      have same : target = chosen.val := by simpa only [compressedWallRules, compressedWallMoves, choice] using edge
      exact ⟨_, List.mem_singleton_self _, same.symm⟩

theorem compressedWall_covers {source target : CutSource scope decls}
    (candidate : profile.canonicalMoves least source target) :
    ∃ kept, profile.compressedWallMoves least graphs source kept ∧ ReductionJoin (ContextStep graphs.relation) target kept := by
  cases choice : profile.componentChoice least graphs source with
  | none => exact ⟨target, by simpa only [compressedWallMoves, choice] using candidate, ReductionJoin.refl _ _⟩
  | some chosen =>
    have same := profile.componentChoice_joins least graphs choice candidate
    exact ⟨chosen.val, by simp only [compressedWallMoves, choice], graphs.representative target,
      graphs.representative_path target, same.symm ▸ graphs.representative_path chosen.val⟩

theorem compressedWall_hasRoot_iff (source : CutSource scope decls) :
    (∃ target, profile.compressedWallMoves least graphs source target) ↔ ∃ target, profile.canonicalMoves least source target := by
  constructor
  · rintro ⟨target, edge⟩
    exact ⟨target, profile.compressedWallMoves_canonical least graphs edge⟩
  · rintro ⟨target, canonical⟩
    obtain ⟨chosen, selected, _⟩ := profile.compressedWall_covers least graphs canonical
    exact ⟨chosen, selected⟩

def finiteComponentCore : RootRelation :=
  ⟨fun source target => (profile.compressedWallMoves least graphs source target ∨ (canonicalTypeAliasRules host).moves source target) ∨
    (identityAscriptionRules host).moves source target⟩

def finiteComponentRules : RootRelation :=
  ⟨fun source target => (graphs.withRules (profile.finiteComponentCore least graphs)).moves source target ∨
    (graphs.erasureRules host).moves source target⟩

def finiteComponentEnumerator : FiniteRootEnumerator (profile.finiteComponentRules least graphs) :=
  let aliases := FiniteRootEnumerator.ofUnique (canonicalTypeAliasSelector least) CanonicalTypeAliasRoot.targets_equal
  let core := ((profile.compressedWallEnumerator least graphs).union aliases).union (identityAscriptionEnumerator profile.tests)
  (core.union graphs.enumerator).union (graphs.erasureEnumerator profile.tests)

local notation "Actual" => profile.finiteComponentRules least graphs

def guardedWithAliasesAndIdentity : RootRelation :=
  ⟨fun source target => profile.guardedWithAliases.moves source target ∨ (identityAscriptionRules host).moves source target⟩

local notation "Original" => profile.guardedWithAliasesAndIdentity

private theorem old_canonical {source target : CutSource scope decls}
    (root : (profile.canonicalRules least).moves source target) : SourceConversion Original source target := by
  have before : SourceConversion (profile.canonicalRules least) source target := .single (.inl (.root root))
  exact ((profile.canonicalConversion_iff least source target).mp before).map id (fun step => step.weakenRoots Or.inl)

private theorem old_graph {source target : CutSource scope decls} (root : (graphs.relation).moves source target) :
    SourceConversion Original source target :=
  (graphs.root_conversion root).convert_via_roots (fun edge => profile.old_canonical least (.inl edge))

private theorem graphPath_in_actual {source target : CutSource scope decls}
    (path : ContextSteps graphs.relation source target) : ContextSteps Actual source target :=
  path.lift id (fun step => .single (step.weakenRoots (nextRule := Actual) (fun move => .inl (.inr move))))

private theorem put_canonical {source target : CutSource scope decls}
    (edge : (profile.canonicalRules least).moves source target) : SourceConversion Actual source target := by
  rcases edge with row | alias
  · obtain ⟨kept, selected, common, fromTarget, fromKept⟩ := profile.compressedWall_covers least graphs row
    have checked : SourceConversion Actual source kept := .single (.inl (.root (.inl (.inl (.inl (.inl selected))))))
    have left : SourceConversion Actual kept common := (profile.graphPath_in_actual least graphs fromKept).lift id
      (fun step => .single (.inl step))
    have right : SourceConversion Actual target common := (profile.graphPath_in_actual least graphs fromTarget).lift id
      (fun step => .single (.inl step))
    exact checked.trans (left.trans right.reverse)
  · exact .single (.inl (.root (.inl (.inl (.inl (.inr alias))))))

/-- The finite calculus keeps every original guarded equation. The
graph supplies enough directed evidence before any row is removed. -/
theorem finiteComponentConversion_iff (source target : CutSource scope decls) :
    SourceConversion Actual source target ↔ SourceConversion Original source target := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ root
    rcases root with (((wall | alias) | identity) | merge) | erase
    · exact profile.old_canonical least (.inl (profile.compressedWallMoves_canonical least graphs wall))
    · exact profile.old_canonical least (.inr alias)
    · exact .single (.inl (.root (.inr identity)))
    · exact profile.old_graph least graphs merge
    · obtain ⟨_, prior, actualErase⟩ := erase
      exact (profile.old_graph least graphs prior).reverse.trans
        (.single (.inl (actualErase.weakenRoots (nextRule := Original) Or.inr)))
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ first next root
    rcases root with old | identity
    · have before : SourceConversion profile.guardedWithAliases first next := .single (.inl (.root old))
      exact ((profile.canonicalConversion_iff least first next).mpr before).convert_via_roots
        (profile.put_canonical least graphs)
    · exact .single (.inl (.root (.inl (.inl (.inr identity)))))

theorem finiteComponent_sound : RootSound Actual host := by
  intro _ _ _ _ first next root
  have original := (profile.finiteComponentConversion_iff least graphs first next).mp (.single (.inl (.root root)))
  exact original.toEquality (fun move => move.elim (fun prior => prior.elim profile.sound (canonicalTypeAlias_sound host))
    (identityAscriptionRules_sound host))

section OperandReplay

variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
variable {cap nextCap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls nextWalls : ∀ i, WallSource (decls := decls) guards i}

theorem finiteComponentWall_replays_with {rule : RootRelation} (sound : RootSound rule host)
    (includes : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} {a b : CutSource site variables},
      (Actual).moves a b → rule.moves a b)
    {target : CutSource scope decls}
    (root : profile.compressedWallMoves least graphs (.compose family cap guards walls) target)
    (capPath : ContextSteps rule cap nextCap) (wallPaths : ∀ i, ContextSteps rule (walls i) (nextWalls i)) :
    ReductionJoin (ContextStep rule) target (.compose family nextCap guards nextWalls) := by
  obtain ⟨head, index, codes, supported, listed, cert, rfl⟩ := profile.compressedWallMoves_canonical least graphs root
  obtain ⟨schedule⟩ := head.replay_contextual_paths sound capPath wallPaths
  let residual := cert.replayInSchedule schedule
  have checked : profile.canonicalMoves least (.compose family nextCap guards nextWalls) (residual.canonicalize least).target :=
    ⟨schedule.updated, index, codes, supported, listed, residual, rfl⟩
  obtain ⟨kept, moved, common, fromOriginal, fromKept⟩ := profile.compressedWall_covers least graphs checked
  have atKept : ContextStep rule (.compose family nextCap guards nextWalls) kept := .root (includes (.inl (.inl (.inl (.inl moved)))))
  have keepGraph {a b : CutSource scope decls} (path : ContextSteps graphs.relation a b) : ContextSteps rule a b :=
    (profile.graphPath_in_actual least graphs path).lift id (fun step => .single (step.weakenRoots includes))
  exact ⟨common, (cert.canonical_reduct_path schedule least (wallPaths index)).trans
    (keepGraph fromOriginal), .more atKept (keepGraph fromKept)⟩

theorem finiteComponentWall_replays {target : CutSource scope decls}
    (root : profile.compressedWallMoves least graphs (.compose family cap guards walls) target)
    (capPath : ContextSteps Actual cap nextCap) (wallPaths : ∀ i, ContextSteps Actual (walls i) (nextWalls i)) :
    ReductionJoin (ContextStep Actual) target (.compose family nextCap guards nextWalls) :=
  profile.finiteComponentWall_replays_with least graphs (profile.finiteComponent_sound least graphs) id root capPath wallPaths

end OperandReplay

/-- The finite compression is compatible with every proper cap or
wall reduction, even when rechecking changes the decision to compress. -/
theorem finiteComponentWall_properPeak_with {rule : RootRelation} (sound : RootSound rule host)
    (includes : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} {a b : CutSource site variables},
      (Actual).moves a b → rule.moves a b)
    {source first next : CutSource scope decls}
    (root : profile.compressedWallMoves least graphs source first) (other : ContextStep rule source next) :
    ReductionJoin (ContextStep rule) first next ∨ rule.moves source next := by
  have canonical := profile.compressedWallMoves_canonical least graphs root
  cases source <;> try exact canonical.elim
  case compose family guards cap walls =>
    cases other with
    | root competing => exact .inr competing
    | composeCap _ _ _ step =>
      exact .inl (profile.finiteComponentWall_replays_with least graphs sound includes root (.single step) (fun _ => .refl _))
    | @composeWall _ _ _ _ _ _ _ _ _ after index inside unchanged =>
      have paths (row : Fin _) : ContextSteps rule (walls row) (after row) := by
        by_cases same : row = index
        · subst row
          exact .single inside
        · rw [unchanged row same]
          exact .refl _
      exact .inl (profile.finiteComponentWall_replays_with least graphs sound includes root (.refl _) paths)

theorem finiteComponentWall_properPeak {source first next : CutSource scope decls}
    (root : profile.compressedWallMoves least graphs source first) (other : ContextStep Actual source next) :
    ReductionJoin (ContextStep Actual) first next ∨ (Actual).moves source next :=
  profile.finiteComponentWall_properPeak_with least graphs (profile.finiteComponent_sound least graphs) id root other

theorem finiteComponent_rank {first next : CutSource scope decls} (step : ContextStep Actual first next) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (fullWallResidualRank next) (fullWallResidualRank first) := by
  rcases ContextStep.splitRootUnion (left := graphs.withRules (profile.finiteComponentCore least graphs))
    (right := graphs.erasureRules host) step with old | erase
  · rcases ContextStep.splitRootUnion (left := profile.finiteComponentCore least graphs)
      (right := graphs.relation) old with kept | merged
    · rcases ContextStep.splitRootUnion
        (left := ⟨fun a b => profile.compressedWallMoves least graphs a b ∨ (canonicalTypeAliasRules host).moves a b⟩)
        (right := identityAscriptionRules host) kept with canonical | identity
      · exact profile.residualMerges_rank least (canonical.weakenRoots
          (firstRule := ⟨fun a b => profile.compressedWallMoves least graphs a b ∨ (canonicalTypeAliasRules host).moves a b⟩)
          (nextRule := withFullWallResidualMerges (profile.canonicalRules least) (profile.canonicalRoot least))
          (fun edge => .inl (edge.imp (profile.compressedWallMoves_canonical least graphs) id)))
      · exact Prod.Lex.left _ _ (identity.decreases (identityAscriptionRules_decreases host))
    · exact graphs.decreases_residualRank merged
  · exact Prod.Lex.left _ _ (erase.decreases (graphs.erasure_weight (host := host)))

theorem finiteComponent_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep Actual first next) :=
  Subrelation.wf (fun step => profile.finiteComponent_rank least graphs step)
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)

/-- No external enumerator for the former residual relation is
required. All compatible positions are checked by the assembled list. -/
def normalizeFiniteComponents (source : CutSource scope decls) : FinishedReduction Actual source :=
  let enumeration := profile.finiteComponentEnumerator least graphs
  (profile.finiteComponent_stronglyNormalizing least graphs).fix (C := fun term => FinishedReduction Actual term)
    (fun term descend => match found : enumeration.children term with
      | [] => ⟨term, .refl _, (enumeration.empty_children_iff term).mp (List.isEmpty_iff.mpr found)⟩
      | child :: _ =>
        let result := descend child.val child.property
        ⟨result.normal, .more child.property result.path, result.terminal⟩) source

theorem normalizeFiniteComponents_recheck {source : CutSource scope decls} {reading : SurfaceReading scope}
    (checked : Derives host source reading) :
    ∃ result, Derives host (profile.normalizeFiniteComponents least graphs source).normal result ∧
      reading.inferredMember = result.inferredMember :=
  ((profile.normalizeFiniteComponents least graphs source).path.toEquality
    (profile.finiteComponent_sound least graphs)).transport checked

/-- Recover the common pre-erasure judgment from one erased result
and its typed frame. The component search supplies its label. -/
def inspectedErasureOrigin (frame : NamedWallFrame scope decls) (erased : CutSource scope decls) : CutSource scope decls :=
  frame.fill (graphs.minimum frame (primitiveLabelSum erased))

abbrev InspectedErasureArm (source target : CutSource scope decls) : Prop :=
  (graphs.erasureRules host).moves source target ∨ ContextStep (identityAscriptionRules host) source target

def inspectedErasureArms (frame : NamedWallFrame scope decls) (erased : CutSource scope decls) :
    List {target // profile.InspectedErasureArm least graphs (profile.inspectedErasureOrigin least graphs frame erased) target} :=
  let before := profile.inspectedErasureOrigin least graphs frame erased
  ((graphs.erasureEnumerator profile.tests).roots before).map (fun row => ⟨row.val, .inl row.property⟩) ++
    ((identityAscriptionEnumerator profile.tests).children before).map (fun row => ⟨row.val, .inr row.property⟩)

theorem inspectedErasureArms_exact (frame : NamedWallFrame scope decls) (erased target : CutSource scope decls) :
    (∃ row ∈ profile.inspectedErasureArms least graphs frame erased, row.val = target) ↔
      profile.InspectedErasureArm least graphs (profile.inspectedErasureOrigin least graphs frame erased) target := by
  constructor
  · rintro ⟨row, _, rfl⟩
    exact row.property
  · intro branch
    rcases branch with slide | identity
    · obtain ⟨outcome, listed, exactTarget⟩ := (graphs.erasureEnumerator profile.tests).complete slide
      exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨outcome, listed, rfl⟩), exactTarget⟩
    · obtain ⟨outcome, listed, exactTarget⟩ := ((identityAscriptionEnumerator profile.tests).children_exact _ _).mpr identity
      exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨outcome, listed, rfl⟩), exactTarget⟩

/-- Every actual fork with a graph arm at this frame is recovered
by inspecting either erased result, not by looking up the fork. -/
theorem inspectedErasureFork_replay (frame : NamedWallFrame scope decls) (label : Nat)
    {first next : CutSource scope decls}
    (left : profile.InspectedErasureArm least graphs (frame.fill label) first)
    (right : profile.InspectedErasureArm least graphs (frame.fill label) next)
    (usesGraph : (graphs.erasureRules host).moves (frame.fill label) first ∨
      (graphs.erasureRules host).moves (frame.fill label) next) :
    (∃ row ∈ profile.inspectedErasureArms least graphs frame first, row.val = next) ∧
    (∃ row ∈ profile.inspectedErasureArms least graphs frame next, row.val = first) := by
  have arrival : ∃ origin, (graphs.relation).moves origin (frame.fill label) := by
    have extract {target} (slide : (graphs.erasureRules host).moves (frame.fill label) target) :
        ∃ origin, (graphs.relation).moves origin (frame.fill label) := by
      obtain ⟨origin, stored, _⟩ := slide
      exact ⟨origin, stored⟩
    exact usesGraph.elim extract extract
  obtain ⟨_, stored⟩ := arrival
  have firstAt := (profile.inspect_erased_component_source least graphs frame label stored left).2
  have nextAt := (profile.inspect_erased_component_source least graphs frame label stored right).2
  exact ⟨(profile.inspectedErasureArms_exact least graphs frame first next).mpr
      ((congrArg (fun before => profile.InspectedErasureArm least graphs before next) firstAt).mp right),
    (profile.inspectedErasureArms_exact least graphs frame next first).mpr
      ((congrArg (fun before => profile.InspectedErasureArm least graphs before first) nextAt).mp left)⟩

end GuardedKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
