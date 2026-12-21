import CubicalLexicalDirectParallelWallReplay
import CubicalLexicalDirectPrincipalInner
import CubicalLexicalDirectFiniteKanSelection
import CubicalLexicalDirectCutFrames

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall fullWallTarget upperWallCut)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count arity : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host} {base : RootRelation}
variable {family : Expr .formation count (scope.dimensionCount + 1)} {guards : Fin arity → WrittenFace scope}
variable {cap nextCap : CutSource scope decls}
variable {walls nextWalls : ∀ i, WallSource (decls := decls) guards i}

private theorem replayOperandReading {localContext : Presheaf.{0}} {n : Nat}
    {site : Telescope localContext n} {declarations : VariableDeclarations site}
    {first next : CutSource site declarations} {reading : SurfaceReading site}
    (sound : RootSound base host)
    (path : ReductionPath (CanonicalMultipleEmptyStepFor base host) (scriptClass first) (scriptClass next))
    (atFirst : Derives host first reading) :
    ∃ after, Derives host next after ∧ reading.inferredMember = after.inferredMember := by
  have exactRead := canonicalOverlap_path_reading sound path host.lexical.conversions
  change (compile host first).bind (ParameterSurface.infer host.lexical.conversions) =
    (compile host next).bind (ParameterSurface.infer host.lexical.conversions) at exactRead
  rw [observe_compiled, observe_compiled, ← observe_exact, ← observe_exact, atFirst.accepts] at exactRead
  obtain ⟨after, accepted, same⟩ := Option.map_eq_some_iff.mp exactRead.symm
  exact ⟨after, eliminate_reflects host next after accepted, same.symm⟩

/-- All operands are checked again, keeping the literal ambient
formation, scoped guards, and exact observed section at every row. -/
structure CheckedKanSchedule (head : CheckedKanHead host family cap guards walls)
    (nextCap : CutSource scope decls) (nextWalls : ∀ i, WallSource (decls := decls) guards i) where
  updated : CheckedKanHead host family nextCap guards nextWalls
  ambient : head.ambient = updated.ambient
  capReading : head.lower.inferredMember = updated.lower.inferredMember
  wallReading : ∀ i, (head.sides i).inferredMember = (updated.sides i).inferredMember
  wholeReading : head.boundary.result.inferredMember = updated.boundary.result.inferredMember

theorem CheckedKanHead.replayOperandPaths (head : CheckedKanHead host family cap guards walls)
    (sound : RootSound base host)
    (capPath : ReductionPath (CanonicalMultipleEmptyStepFor base host) (scriptClass cap) (scriptClass nextCap))
    (wallPaths : ∀ i, ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (walls i)) (scriptClass (nextWalls i))) :
    Nonempty (CheckedKanSchedule head nextCap nextWalls) := by
  obtain ⟨lower, checkedLower, exactLower⟩ := replayOperandReading sound capPath head.capAt
  have each i := replayOperandReading sound (wallPaths i) (head.wallsAt i)
  let sides i := Classical.choose (each i)
  have checkedSides i : Derives host (nextWalls i) (sides i) := (Classical.choose_spec (each i)).1
  have exactSides i : (head.sides i).inferredMember = (sides i).inferredMember := (Classical.choose_spec (each i)).2
  obtain ⟨boundary⟩ := replayKanOperands head.boundary exactLower exactSides
  let updated : CheckedKanHead host family nextCap guards nextWalls :=
    ⟨head.ambient, lower, sides, head.familyAt, checkedLower, checkedSides, boundary⟩
  have path := kanOperands_reductionPath family guards capPath wallPaths
  obtain ⟨_, reached, exactWhole⟩ :=
    replayOperandReading sound path (.compose head.familyAt head.capAt head.wallsAt head.boundary)
  have rebuilt := Derives.compose updated.familyAt updated.capAt updated.wallsAt updated.boundary
  exact ⟨⟨updated, rfl, exactLower, exactSides,
    exactWhole.trans (congrArg SurfaceReading.inferredMember (sameReading reached rebuilt))⟩⟩

/-- Recheck arbitrary sound contextual operand paths; the reductions
need no scheduling counters and the original boundary test is retained. -/
theorem CheckedKanHead.replay_contextual_paths (head : CheckedKanHead host family cap guards walls)
    (sound : RootSound base host)
    (capPath : ContextSteps base cap nextCap) (wallPaths : ∀ i, ContextSteps base (walls i) (nextWalls i)) :
    Nonempty (CheckedKanSchedule head nextCap nextWalls) := by
  obtain ⟨lower, checkedLower, exactLower⟩ := (capPath.toEquality sound).transport head.capAt
  have each i := ((wallPaths i).toEquality sound).transport (head.wallsAt i)
  let sides i := Classical.choose (each i)
  have checkedSides i : Derives host (nextWalls i) (sides i) := (Classical.choose_spec (each i)).1
  have exactSides i : (head.sides i).inferredMember = (sides i).inferredMember := (Classical.choose_spec (each i)).2
  obtain ⟨boundary⟩ := replayKanOperands head.boundary exactLower exactSides
  let moved : CheckedKanHead host family nextCap guards nextWalls :=
    ⟨head.ambient, lower, sides, head.familyAt, checkedLower, checkedSides, boundary⟩
  have step : ContextualEquality host (.compose family cap guards walls) (.compose family nextCap guards nextWalls) :=
    .compose family guards (capPath.toEquality sound) (fun i => (wallPaths i).toEquality sound)
  obtain ⟨_, actual, reads⟩ := step.transport (.compose head.familyAt head.capAt head.wallsAt head.boundary)
  have exact := sameReading actual (Derives.compose moved.familyAt moved.capAt moved.wallsAt moved.boundary)
  exact ⟨⟨moved, rfl, exactLower, exactSides, reads.trans (congrArg SurfaceReading.inferredMember exact)⟩⟩

theorem CheckedKanSchedule.checks {head : CheckedKanHead host family cap guards walls}
    (schedule : CheckedKanSchedule head nextCap nextWalls) :
    checkKanHead host family nextCap guards nextWalls = some schedule.updated :=
  checkKanHead_complete schedule.updated

/-- Reuse the same full row, written annotation pair and actual
offered isomorphism at the newly checked head. -/
def KanRootCertificate.replayInSchedule {head : CheckedKanHead host family cap guards walls}
    (schedule : CheckedKanSchedule head nextCap nextWalls) {index : Fin arity} {choice : KanAnnotations scope}
    (original : KanRootCertificate head index choice) : KanRootCertificate schedule.updated index choice := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, same, _, _, _⟩ := schedule
  cases head
  cases same
  exact ⟨original.full, original.wallAt, original.upperAt, original.offered⟩

theorem KanRootCertificate.replayed_alternative_checks {head : CheckedKanHead host family cap guards walls}
    (schedule : CheckedKanSchedule head nextCap nextWalls) (generators : FiniteGenerators context)
    (tests : KanRootTests host) {index : Fin arity} {choice : KanAnnotations scope}
    (original : KanRootCertificate head index choice) :
    checkKanAlternative generators tests schedule.updated index choice = some (original.replayInSchedule schedule) :=
  checkKanAlternative_complete generators tests _

private def typeAscriptionContext {localContext : Presheaf.{0}} {n : Nat}
    {site : Telescope localContext n} {declarations : VariableDeclarations site}
    (written : Expr .formation n site.dimensionCount) :
    ScriptCompatibleContext site declarations site declarations where
  fill := .ascribeBuilt written
  scripts := .ascribeBuilt written
  steps := .ascribeBuilt written
  counters names weight := ⟨names, Nat.add_le_add_right weight 1⟩

private def selectedWallContext (index : Fin arity) (full : FullWall (guards index))
    (choice : KanAnnotations scope) :
    ScriptCompatibleContext (.dimension (.face scope (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension scope decls :=
  ((typeAscriptionContext choice.wall).thenDo (ScriptCompatibleContext.cut (upperWallCut decls (guards index) full))).thenDo
    (typeAscriptionContext choice.upper)

/-- The original reduct follows just its selected whole-wall path.
Both checked annotations and the intervening upper cut stay fixed. -/
theorem KanRootCertificate.reduct_path {head : CheckedKanHead host family cap guards walls}
    (schedule : CheckedKanSchedule head nextCap nextWalls) {index : Fin arity} {choice : KanAnnotations scope}
    (original : KanRootCertificate head index choice)
    (wallPath : ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (walls index)) (scriptClass (nextWalls index))) :
    ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass original.target) (scriptClass (original.replayInSchedule schedule).target) := by
  exact (selectedWallContext (guards := guards) index original.full choice).path wallPath

/-- Contracting the original full root or independently scheduling
all its operands joins at the exact replayed full-root target. -/
theorem KanRootCertificate.join_complete_schedule {head : CheckedKanHead host family cap guards walls}
    (schedule : CheckedKanSchedule head nextCap nextWalls)
    (includes : IncludesPrincipal base host) {index : Fin arity} {choice : KanAnnotations scope}
    (original : KanRootCertificate head index choice)
    (wallPath : ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (walls index)) (scriptClass (nextWalls index))) :
    ReductionJoin (CanonicalMultipleEmptyStepFor base host) (scriptClass original.target)
      (scriptClass (.compose family nextCap guards nextWalls)) := by
  let replayed := original.replayInSchedule schedule
  have selected : CanonicalMultipleEmptyStepFor base host (scriptClass (.compose family nextCap guards nextWalls))
      (scriptClass replayed.target) :=
    .inl ⟨⟨_, _, .root (includes replayed.principal), rfl, rfl⟩, replayed.principal.visibleNames_le,
      Nat.le_of_lt (principalRules_decrease host replayed.principal)⟩
  exact ⟨_, original.reduct_path schedule wallPath, .single selected⟩

/-- Every actual principal contraction of a written composition has
one of the proof-relevant certificates replayed by the schedule. -/
theorem PrincipalRoot.kanCertificate {target : CutSource scope decls}
    (principal : PrincipalRoot host (.compose family cap guards walls) target) :
    ∃ (head : CheckedKanHead host family cap guards walls) (index : Fin arity) (choice : KanAnnotations scope)
      (checked : KanRootCertificate head index choice), checked.target = target := by
  cases principal with
  | kanFull familyAt capAt wallsAt condition index full wallAt upperAt offered =>
    exact ⟨⟨_, _, _, familyAt, capAt, wallsAt, condition⟩, index, ⟨_, _⟩,
      ⟨full, ⟨_, wallAt⟩, ⟨_, upperAt⟩, offered⟩, rfl⟩

/-- The same newly checked head works for every previously accepted
choice, independently of the order used to schedule the cap and walls. -/
theorem CheckedKanHead.replays_all_alternatives (head : CheckedKanHead host family cap guards walls)
    (sound : RootSound base host) (includes : IncludesPrincipal base host)
    (capPath : ReductionPath (CanonicalMultipleEmptyStepFor base host) (scriptClass cap) (scriptClass nextCap))
    (wallPaths : ∀ i, ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (walls i)) (scriptClass (nextWalls i)))
    (generators : FiniteGenerators context) (tests : KanRootTests host) :
    ∃ schedule : CheckedKanSchedule head nextCap nextWalls,
      checkKanHead host family nextCap guards nextWalls = some schedule.updated ∧
      ∀ (index : Fin arity) (choice : KanAnnotations scope) (original : KanRootCertificate head index choice),
        checkKanAlternative generators tests schedule.updated index choice = some (original.replayInSchedule schedule) ∧
        ReductionJoin (CanonicalMultipleEmptyStepFor base host) (scriptClass original.target)
          (scriptClass (.compose family nextCap guards nextWalls)) := by
  obtain ⟨schedule⟩ := head.replayOperandPaths sound capPath wallPaths
  refine ⟨schedule, schedule.checks, fun index _ original => ?_⟩
  exact ⟨original.replayed_alternative_checks schedule generators tests,
    original.join_complete_schedule schedule includes (wallPaths index)⟩

/-- The join replays in any fixed compatible outer context, including
successive interpreted mixed cuts. -/
theorem KanRootCertificate.join_schedule_in_context {head : CheckedKanHead host family cap guards walls}
    (schedule : CheckedKanSchedule head nextCap nextWalls)
    (includes : IncludesPrincipal base host) {index : Fin arity} {choice : KanAnnotations scope}
    (original : KanRootCertificate head index choice)
    (wallPath : ReductionPath (CanonicalMultipleEmptyStepFor base host)
      (scriptClass (walls index)) (scriptClass (nextWalls index)))
    {outerContext : Presheaf.{0}} {outerCount : Nat} {outerScope : Telescope outerContext outerCount}
    {outerDecls : VariableDeclarations outerScope}
    (frame : ScriptCompatibleContext scope decls outerScope outerDecls) :
    ReductionJoin (CanonicalMultipleEmptyStepFor base host) (scriptClass (frame.fill original.target))
      (scriptClass (frame.fill (.compose family nextCap guards nextWalls))) :=
  (original.join_complete_schedule schedule includes wallPath).map frame.fillClass (fun step => frame.move step)

section CutFrames

open Lexical (SubstitutionContext)

private def pullReading {old new : Presheaf.{0}} (reading : InferredMember old) (map : Map new old) :
    InferredMember new :=
  ⟨reading.type.reindex map, reading.member.pull map, .pull reading.formation map⟩

/-- After a full operand schedule, both the staged cuts and their
composite compile the actual reselected Kan reduct. The observations
are calculated from the original whole composition. The staged and
composite presentations retain their literal formation indices. -/
theorem KanRootCertificate.compileScheduledCutFrames {first : SubstitutionContext} {rows : Nat}
    {written : Expr .formation first.n (first.source.dimensionCount + 1)} {faces : Fin rows → WrittenFace first.source}
    {lower nextLower : CutSource first.source first.sourceDecls}
    {sides nextSides : ∀ i, WallSource (decls := first.sourceDecls) faces i}
    {head : CheckedKanHead host written lower faces sides}
    (schedule : CheckedKanSchedule head nextLower nextSides)
    {index : Fin rows} {choice : KanAnnotations first.source} (original : KanRootCertificate head index choice)
    {last : Presheaf.{0}} {lastCount : Nat} (site : Telescope last lastCount) (declarations : VariableDeclarations site)
    {replacement : LexicalSubstitution first.m first.target.dimensionCount lastCount site.dimensionCount}
    (geometry : LexicalSubstitution.Geometry first.target site replacement) :
    let selected := (original.replayInSchedule schedule).target
    let read := head.boundary.result.inferredMember
    ∃ staged direct : ParameterSurface site,
      compile host (.cut (first.next site declarations geometry) (.cut first selected)) = some staged ∧
      compile host (.cut (first.thenDo site declarations geometry) selected) = some direct ∧
      staged.CutFreeSyntax ∧ direct.CutFreeSyntax ∧ staged.ruleTree = direct.ruleTree ∧
      (∀ receiver,
        staged.infer receiver = some (pullReading (pullReading read first.geometry.map) geometry.map) ∧
        direct.infer receiver = some (pullReading read (geometry.map.thenMap first.geometry.map))) ∧
      Section.Compares (flattenPullback read.type first.geometry.map geometry.map)
        (read.member.pull (geometry.map.thenMap first.geometry.map)) ((read.member.pull first.geometry.map).pull geometry.map) := by
  let replayed := original.replayInSchedule schedule
  obtain ⟨calculation⟩ := replayed.principal.exact
  have afterSchedule := Derives.compose schedule.updated.familyAt schedule.updated.capAt
    schedule.updated.wallsAt schedule.updated.boundary
  have reads : head.boundary.result.inferredMember = calculation.after.inferredMember :=
    schedule.wholeReading.trans
      ((congrArg SurfaceReading.inferredMember (sameReading afterSchedule calculation.sourceAt)).trans calculation.reads)
  obtain ⟨staged, direct, stagedAt, directAt, stagedFree, directFree, stagedTree, directTree, observed, _⟩ :=
    compileCutFrames site declarations geometry calculation.targetAt
  refine ⟨staged, direct, stagedAt, directAt, stagedFree, directFree, stagedTree.trans directTree.symm, ?_,
    flattenPullback_sections head.boundary.result.member first.geometry.map geometry.map⟩
  intro receiver
  obtain ⟨left, right⟩ := observed receiver
  exact ⟨left.trans (congrArg (fun read => some (pullReading (pullReading read first.geometry.map) geometry.map)) reads.symm),
    right.trans (congrArg (fun read => some (pullReading read (geometry.map.thenMap first.geometry.map))) reads.symm)⟩

end CutFrames

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
