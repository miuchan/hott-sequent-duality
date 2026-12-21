import CubicalFormationUnitalPulls
import CubicalLexicalDirectPreparedCutReadback

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open FormationCompiler (Comparison Derivation UnitalPullStep)
open ScheduledRussellProducts (Small)

private theorem cast_section_apply {context : Presheaf.{0}} {before after : Small context}
    (same : before = after) (member : Section before) (site : context.At degree) :
    (cast (congrArg Section same) member).member.apply site =
      cast (congrArg (fun value : Small context => value.family.total.At degree) same) (member.member.apply site) := by
  cases same
  rfl

/-- The actual lifted section of the identity pullback is the old
section after the split reindexing transport, including its dependency. -/
theorem Section.pull_identity_heq {context : Presheaf.{0}} {type : Small context} (member : Section type) :
    HEq (member.pull (Map.identityMap context)) member := by
  let id := Map.identityMap context
  let lifted := member.pull id
  let same := type.reindex_identity
  have transported : cast (congrArg Section same) lifted = member := by
    apply section_eq_of_member
    apply Map.equal_of_apply_eq
    intro degree site
    rw [cast_section_apply same lifted site]
    have actual : lifted.member.apply site = member.member.apply site :=
      recover_value (Comparison.canonical type id) (member.along id) site
    have unchanged : HEq (cast (congrArg (fun value : Small context => value.family.total.At degree) same)
        (lifted.member.apply site)) (lifted.member.apply site) := cast_heq _ _
    exact (eq_of_heq unchanged).trans actual
  exact (cast_heq (congrArg Section same) lifted).symm.trans (heq_of_eq transported)

namespace InferredMember

noncomputable def unital {context : Presheaf.{0}} (reading : InferredMember context) : InferredMember context :=
  ⟨reading.type, reading.member, reading.formation.unital⟩

theorem unital_idempotent {context : Presheaf.{0}} (reading : InferredMember context) : reading.unital.unital = reading.unital :=
  congrArg (InferredMember.mk reading.type reading.member) (UnitalPullStep.unital_idempotent reading.formation)

theorem unital_onPullback {old new : Presheaf.{0}} (reading : InferredMember old) (change : Map new old) :
    (reading.unital.onPullback change).unital = (reading.onPullback change).unital :=
  congrArg (InferredMember.mk _ (reading.member.pull change)) (reading.formation.unital_pull_unital change)

theorem onPullback_preserves_unital {old new : Presheaf.{0}} {before after : InferredMember old}
    (same : before.unital = after.unital) (change : Map new old) :
    (before.onPullback change).unital = (after.onPullback change).unital := by
  rw [← unital_onPullback before change, same, unital_onPullback]

theorem unital_pull_identity {context : Presheaf.{0}} (reading : InferredMember context) :
    (reading.onPullback (Map.identityMap context)).unital = reading.unital := by
  apply (InferredMember.mk.injEq ..).mpr
  exact ⟨reading.type.reindex_identity, reading.member.pull_identity_heq,
    (Sigma.mk.inj reading.formation.withType_unital_identity).2⟩

theorem unital_pull_compose {old middle new : Presheaf.{0}} (reading : InferredMember old)
    (outer : Map middle old) (inner : Map new middle) :
    ((reading.onPullback outer).onPullback inner).unital = (reading.onPullback (inner.thenMap outer)).unital := by
  apply (InferredMember.mk.injEq ..).mpr
  exact ⟨reading.type.reindex_compose outer inner, pulledSections_compose reading.member outer inner,
    (Sigma.mk.inj (reading.formation.withType_unital_compose outer inner)).2⟩

end InferredMember

namespace LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)

/-- The exact checker is run before emitting the native certificate.
Only the formation spelling in its output is changed. -/
noncomputable def compileUnital (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (written : CutSource scope decls) : Option (ParameterSurface scope) :=
  (eliminate host written).map fun reading =>
    .decorated (.convert reading.formation.unital (FibrantIso.identity reading.type) reading.term)

theorem compileUnital_acceptance (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (written : CutSource scope decls) :
    (compileUnital host written).isSome = (compile host written).isSome := by
  simp only [compileUnital, compile, Option.isSome_map]

theorem compileUnital_exact {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : CutSource scope decls} {reading : SurfaceReading scope}
    (checked : Derives host written reading) :
    ∃ output, compileUnital host written = some output ∧ output.CutFreeSyntax ∧
      output.ruleTree = reading.term.ruleTree ∧
      ∀ receiver, output.infer receiver = some reading.inferredMember.unital := by
  refine ⟨.decorated (.convert reading.formation.unital (FibrantIso.identity reading.type) reading.term),
    congrArg (Option.map _) checked.accepts, True.intro, rfl, ?_⟩
  intro receiver
  have exactMember : convert (FibrantIso.identity reading.type) reading.member = reading.member :=
    section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)
  change some (InferredMember.mk _ (convert (FibrantIso.identity _) reading.member) reading.formation.unital) =
    some reading.inferredMember.unital
  rw [exactMember]
  rfl

theorem compileUnital_normalResult {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : CutSource scope decls}
    {output : ParameterSurface scope} {receiver : Conversions} {result : InferredMember context}
    (accepted : compileUnital host written = some output) (reads : output.infer receiver = some result) :
    ∀ next, ¬ UnitalPullStep result.formation next := by
  obtain ⟨reading, read, _⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨canonical, exactCompile, _, _, exactRead⟩ := compileUnital_exact (eliminate_reflects host written reading read)
  have same := Option.some.inj (exactCompile.symm.trans accepted)
  have actual := Option.some.inj (reads.symm.trans
    ((congrArg (fun found => ParameterSurface.infer receiver found) same).symm.trans (exactRead receiver)))
  subst result
  exact UnitalPullStep.unital_terminal reading.formation

def identityCutContext {context : Presheaf.{0}} {scope : Telescope context count}
    (decls : VariableDeclarations scope) : SubstitutionContext :=
  ⟨scope, scope, LexicalSubstitution.identity, LexicalSubstitution.Geometry.identity scope, decls, decls⟩

/-- A genuine written identity cut and its original body both compile
to cut-free certificates with the same complete unital observation. -/
theorem compileUnital_identity_cut {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : CutSource scope decls} {reading : SurfaceReading scope}
    (checked : Derives host written reading) :
    ∃ staged original : ParameterSurface scope,
      compileUnital host (.cut (identityCutContext decls) written) = some staged ∧
      compileUnital host written = some original ∧ staged.CutFreeSyntax ∧ original.CutFreeSyntax ∧
      staged.ruleTree = original.ruleTree ∧ ∀ receiver, staged.infer receiver = original.infer receiver := by
  let read := reading.pull scope (Map.identityMap context)
  have atCut : Derives host (.cut (identityCutContext decls) written) read := .cut checked
  obtain ⟨staged, compiled, free, tree, rechecked⟩ := compileUnital_exact atCut
  obtain ⟨original, initial, originalFree, originalTree, first⟩ := compileUnital_exact checked
  have same : read.inferredMember.unital = reading.inferredMember.unital := by
    rw [reading.pull_reading scope (Map.identityMap context)]
    exact reading.inferredMember.unital_pull_identity
  exact ⟨staged, original, compiled, initial, free, originalFree,
    tree.trans ((reading.pull_tree scope _).trans originalTree.symm),
    fun receiver => (rechecked receiver).trans ((congrArg some same).trans (first receiver).symm)⟩

theorem identity_cut_literal_reading_ne {context : Presheaf.{0}} {scope : Telescope context count}
    (reading : SurfaceReading scope) :
    (reading.pull scope (Map.identityMap context)).inferredMember ≠ reading.inferredMember := by
  intro same
  rw [reading.pull_reading scope (Map.identityMap context)] at same
  have sizes := congrArg (fun result : InferredMember context => result.formation.size) same
  change reading.formation.size + 1 = reading.formation.size at sizes
  omega

namespace CutSequence

variable {old new : Presheaf.{0}} {source : Telescope old n} {sourceDecls : VariableDeclarations source}
  {target : Telescope new m} {decls : VariableDeclarations target}
  {written : LexicalSubstitution n source.dimensionCount m target.dimensionCount}

theorem unital_reading (chain : CutSequence source sourceDecls target decls written) (read : SurfaceReading source) :
    (chain.reading read).inferredMember.unital = (read.pull target chain.composite.map).inferredMember.unital := by
  induction chain with
  | single => rfl
  | append prior targetDecls geometry priorRead =>
    simp only [reading, composite]
    rw [(prior.reading read).pull_reading, read.pull_reading]
    change ((prior.reading read).inferredMember.onPullback geometry.map).unital =
      (read.inferredMember.onPullback (geometry.map.thenMap prior.composite.map)).unital
    have aligned : (prior.reading read).inferredMember.unital =
        (read.inferredMember.onPullback prior.composite.map).unital := by
      rw [priorRead, read.pull_reading]
      rfl
    exact (InferredMember.onPullback_preserves_unital aligned geometry.map).trans
      (read.inferredMember.unital_pull_compose prior.composite.map geometry.map)

/-- Every actual finite mixed cut sequence, with arbitrary scope
changes, has the same cut-free observation as its single composite. -/
theorem compileUnital_exact (chain : CutSequence source sourceDecls target decls written)
    {host : Host} {term : CutSource source sourceDecls} {read : SurfaceReading source} (checked : Derives host term read) :
    ∃ staged direct : ParameterSurface target,
      compileUnital host (chain.cuts term) = some staged ∧ compileUnital host (chain.singleCut term) = some direct ∧
      staged.CutFreeSyntax ∧ direct.CutFreeSyntax ∧ staged.ruleTree = direct.ruleTree ∧
      ∀ receiver, staged.infer receiver = direct.infer receiver := by
  have directAt : Derives host (chain.singleCut term) (read.pull target chain.composite.map) := .cut checked
  obtain ⟨staged, stagedAt, stagedFree, stages, readsStaged⟩ := CutSource.compileUnital_exact (chain.derives checked)
  obtain ⟨direct, compiledAt, directFree, directs, readsDirect⟩ := CutSource.compileUnital_exact directAt
  exact ⟨staged, direct, stagedAt, compiledAt, stagedFree, directFree,
    stages.trans ((chain.ruleTree read).trans ((read.pull_tree target _).symm.trans directs.symm)),
    fun receiver => (readsStaged receiver).trans ((congrArg some (chain.unital_reading read)).trans (readsDirect receiver).symm)⟩

/-- If a nonempty sequence returns to its initial scope and its
actual composite is the identity, the compiler can read it back at
the unpulled formation of the original written term. -/
theorem compileUnital_of_composite_identity
    {written : LexicalSubstitution n source.dimensionCount n source.dimensionCount}
    (chain : CutSequence source sourceDecls source sourceDecls written)
    (composition : chain.composite.map = Map.identityMap old)
    {host : Host} {term : CutSource source sourceDecls} {read : SurfaceReading source} (checked : Derives host term read) :
    ∃ staged original : ParameterSurface source,
      compileUnital host (chain.cuts term) = some staged ∧ compileUnital host term = some original ∧
      staged.CutFreeSyntax ∧ original.CutFreeSyntax ∧ staged.ruleTree = original.ruleTree ∧
      ∀ receiver, staged.infer receiver = original.infer receiver := by
  obtain ⟨staged, stagedAt, stagedFree, stages, readsStaged⟩ := CutSource.compileUnital_exact (chain.derives checked)
  obtain ⟨original, checkedAt, originalFree, readsTree, readsOriginal⟩ := CutSource.compileUnital_exact checked
  have same := chain.unital_reading read
  rw [composition, read.pull_reading source (Map.identityMap old)] at same
  have final : (chain.reading read).inferredMember.unital = read.inferredMember.unital :=
    same.trans read.inferredMember.unital_pull_identity
  exact ⟨staged, original, stagedAt, checkedAt, stagedFree, originalFree,
    stages.trans ((chain.ruleTree read).trans readsTree.symm),
    fun receiver => (readsStaged receiver).trans ((congrArg some final).trans (readsOriginal receiver).symm)⟩

end CutSequence

end LexicalRussell.Direct.CutSource

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
