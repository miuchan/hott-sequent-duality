import CubicalFormationPullReduction
import CubicalLexicalDirectCutFrames

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open FormationCompiler (Comparison Derivation PullFusion)
open ScheduledRussellProducts (Small)

private theorem castSectionAt {context : Presheaf.{0}} {first next : Small context}
    (same : first = next) (member : Section first) (site : context.At degree) :
    (cast (congrArg Section same) member).member.apply site =
      cast (congrArg (fun value : Small context => value.family.total.At degree) same) (member.member.apply site) := by
  cases same
  rfl

/-- The actual sections of successive and composed pullbacks agree
after transporting the literal split equality of the small families. -/
theorem pulledSections_compose {old middle new : Presheaf.{0}} {type : Small old}
    (member : Section type) (first : Map middle old) (next : Map new middle) :
    HEq ((member.pull first).pull next) (member.pull (next.thenMap first)) := by
  let composed := next.thenMap first
  let flat := member.pull composed
  let staged := (member.pull first).pull next
  let same := (type.reindex_compose first next).symm
  have transported : cast (congrArg Section same) flat = staged := by
    apply section_eq_of_member
    apply Map.equal_of_apply_eq
    intro d site
    rw [castSectionAt same flat site]
    have raw : flat.member.apply site = staged.member.apply site := by
      apply Sigma.ext ((flat.indexed site).trans (staged.indexed site).symm)
      let directProject := (Comparison.canonical type composed).map.value
      let firstProject := (Comparison.canonical type first).map.value
      let nextProject := (Comparison.canonical (type.reindex first) next).map.value
      have directAt : directProject.apply (flat.member.apply site) = member.member.apply (composed.apply site) :=
        Section.recover_value (Comparison.canonical type composed) (member.along composed) site
      have stagedAt : firstProject.apply (nextProject.apply (staged.member.apply site)) =
          member.member.apply (composed.apply site) :=
        (congrArg firstProject.apply
          (Section.recover_value (Comparison.canonical (type.reindex first) next) ((member.pull first).along next) site)).trans
          (Section.recover_value (Comparison.canonical type first) (member.along first) (next.apply site))
      exact (Sigma.mk.inj (directAt.trans stagedAt.symm)).2
    have unchanged : HEq
        (cast (congrArg (fun value : Small new => value.family.total.At d) same) (flat.member.apply site))
        (flat.member.apply site) := cast_heq _ _
    exact (eq_of_heq unchanged).trans raw
  have unchangedByCast : HEq (cast (congrArg Section same) flat) flat := cast_heq _ _
  exact (heq_of_eq transported.symm).trans unchangedByCast

namespace InferredMember

def prepared {context : Presheaf.{0}} (reading : InferredMember context) : InferredMember context :=
  ⟨reading.type, reading.member, reading.formation.prepare⟩

def onPullback {old new : Presheaf.{0}} (reading : InferredMember old) (change : Map new old) :
    InferredMember new :=
  ⟨_, reading.member.pull change, .pull reading.formation change⟩

theorem prepared_onPullback {old new : Presheaf.{0}} (reading : InferredMember old) (change : Map new old) :
    (reading.prepared.onPullback change).prepared = (reading.onPullback change).prepared := by
  unfold prepared onPullback
  rw [Derivation.prepare_pull_prepare]

theorem onPullback_preserves_prepared {old new : Presheaf.{0}} {before after : InferredMember old}
    (same : before.prepared = after.prepared) (change : Map new old) :
    (before.onPullback change).prepared = (after.onPullback change).prepared := by
  rw [← prepared_onPullback before change, same, prepared_onPullback]

/-- The entire prepared observation, including the type, section and
formation, is the same for a two-step and a direct mixed substitution. -/
theorem prepared_pull_compose {old middle new : Presheaf.{0}} (reading : InferredMember old)
    (first : Map middle old) (next : Map new middle) :
    (⟨_, (reading.member.pull first).pull next, .pull (.pull reading.formation first) next⟩ :
      InferredMember new).prepared =
    (⟨_, reading.member.pull (next.thenMap first), .pull reading.formation (next.thenMap first)⟩ :
      InferredMember new).prepared := by
  change (InferredMember.mk _ ((reading.member.pull first).pull next) _ =
    InferredMember.mk _ (reading.member.pull (next.thenMap first)) _)
  rw [InferredMember.mk.injEq]
  exact ⟨reading.type.reindex_compose first next, pulledSections_compose reading.member first next,
    (Sigma.mk.inj (reading.formation.prepare_pull_compose first next)).2⟩

end InferredMember

namespace LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)

private theorem identityConversion_member {context : Presheaf.{0}} {type : Small context}
    (member : Section type) : convert (FibrantIso.identity type) member = member :=
  section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)

/-- Use the existing checker and prepare only the returned formation.
The conversion stays inside the typed cut-free certificate. -/
def compilePrepared (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (written : CutSource scope decls) : Option (ParameterSurface scope) :=
  (eliminate host written).map fun reading =>
    .decorated (.convert reading.formation.prepare (FibrantIso.identity reading.type) reading.term)

theorem compilePrepared_acceptance (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (written : CutSource scope decls) :
    (compilePrepared host written).isSome = (compile host written).isSome := by
  simp only [compilePrepared, compile, Option.isSome_map]

theorem compilePrepared_exact {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : CutSource scope decls} {reading : SurfaceReading scope}
    (checked : Derives host written reading) :
    ∃ output, compilePrepared host written = some output ∧ output.CutFreeSyntax ∧
      output.ruleTree = reading.term.ruleTree ∧
      ∀ receiver, output.infer receiver = some reading.inferredMember.prepared := by
  refine ⟨.decorated (.convert reading.formation.prepare (FibrantIso.identity reading.type) reading.term),
    congrArg (Option.map _) checked.accepts, True.intro, rfl, ?_⟩
  intro receiver
  change some (InferredMember.mk _ (convert (FibrantIso.identity _) reading.member) reading.formation.prepare) =
    some reading.inferredMember.prepared
  simp only [identityConversion_member, InferredMember.prepared, SurfaceReading.inferredMember]

theorem compilePrepared_normalResult {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : CutSource scope decls}
    {output : ParameterSurface scope} {receiver : Conversions} {result : InferredMember context}
    (accepted : compilePrepared host written = some output) (reads : output.infer receiver = some result) :
    ∀ next, ¬ PullFusion result.formation next := by
  change Option.map _ (eliminate host written) = some output at accepted
  obtain ⟨reading, input, _⟩ := Option.map_eq_some_iff.mp accepted
  have checked := eliminate_reflects host written reading input
  obtain ⟨canonical, evaluates, _, _, readback⟩ := compilePrepared_exact checked
  have outputEq := Option.some.inj (evaluates.symm.trans accepted)
  have readSame := congrArg (fun chosen : ParameterSurface scope => chosen.infer receiver) outputEq
  have resultEq := Option.some.inj ((readback receiver).symm.trans (readSame.trans reads))
  subst result
  exact PullFusion.prepared_terminal reading.formation

/-- Compile actual independent mixed substitutions with unchanged
checking conditions. The prepared outputs read identically at every
receiving registry and still retain the original rule tree. -/
theorem compilePreparedCutFrames {host : Host} {first : SubstitutionContext} {last : Presheaf.{0}}
    (target : Telescope last count) (decls : VariableDeclarations target)
    {replacement : LexicalSubstitution first.m first.target.dimensionCount count target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry first.target target replacement)
    {written : CutSource first.source first.sourceDecls} {reading : SurfaceReading first.source}
    (checked : Derives host written reading) :
    ∃ staged direct : ParameterSurface target,
      compilePrepared host (.cut (first.next target decls geometry) (.cut first written)) = some staged ∧
      compilePrepared host (.cut (first.thenDo target decls geometry) written) = some direct ∧
      staged.CutFreeSyntax ∧ direct.CutFreeSyntax ∧
      staged.ruleTree = reading.term.ruleTree ∧ direct.ruleTree = reading.term.ruleTree ∧
      ∀ receiver, staged.infer receiver = direct.infer receiver := by
  let mid := reading.pull first.target first.geometry.map
  let stagedRead := mid.pull target geometry.map
  let directRead := reading.pull target (geometry.map.thenMap first.geometry.map)
  have underFirst : Derives host (.cut first written) mid := .cut checked
  have stagedAt : Derives host (.cut (first.next target decls geometry) (.cut first written)) stagedRead :=
    .cut underFirst
  have directAt : Derives host (.cut (first.thenDo target decls geometry) written) directRead :=
    .cut checked
  obtain ⟨staged, stages, freeStages, treeStages, readsStages⟩ := compilePrepared_exact stagedAt
  obtain ⟨direct, compiles, freeDirect, treeDirect, readsDirect⟩ := compilePrepared_exact directAt
  have sameRead : stagedRead.inferredMember.prepared = directRead.inferredMember.prepared := by
    rw [mid.pull_reading, reading.pull_reading]
    have native : mid.formation = .pull reading.formation first.geometry.map :=
      reading.term.pull_formation first.target first.geometry.map
    rw [native]
    exact reading.inferredMember.prepared_pull_compose first.geometry.map geometry.map
  refine ⟨staged, direct, stages, compiles, freeStages, freeDirect,
    treeStages.trans ((mid.pull_tree target geometry.map).trans (reading.pull_tree first.target first.geometry.map)),
    treeDirect.trans (reading.pull_tree target _), fun receiver => ?_⟩
  exact (readsStages receiver).trans ((congrArg some sameRead).trans (readsDirect receiver).symm)

/-- A nonempty chain of independently checked mixed substitutions.
The index is the actual composite written substitution. -/
inductive CutSequence {old : Presheaf.{0}} {n : Nat} (source : Telescope old n)
    (sourceDecls : VariableDeclarations source) :
    {new : Presheaf.{0}} → {m : Nat} → (target : Telescope new m) → VariableDeclarations target →
      LexicalSubstitution n source.dimensionCount m target.dimensionCount → Type 1
  | single {new : Presheaf.{0}} {m : Nat} {target : Telescope new m}
      (targetDecls : VariableDeclarations target)
      {written : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
      (geometry : LexicalSubstitution.Geometry source target written) :
      CutSequence source sourceDecls target targetDecls written
  | append {middle new : Presheaf.{0}} {k m : Nat} {prior : Telescope middle k} {target : Telescope new m}
      {priorDecls : VariableDeclarations prior}
      {first : LexicalSubstitution n source.dimensionCount k prior.dimensionCount}
      (earlier : CutSequence source sourceDecls prior priorDecls first)
      (targetDecls : VariableDeclarations target)
      {next : LexicalSubstitution k prior.dimensionCount m target.dimensionCount}
      (geometry : LexicalSubstitution.Geometry prior target next) :
      CutSequence source sourceDecls target targetDecls (first.thenDo next)

namespace CutSequence

variable {old : Presheaf.{0}} {n : Nat} {source : Telescope old n} {sourceDecls : VariableDeclarations source}

def composite :
    {new : Presheaf.{0}} → {m : Nat} → {target : Telescope new m} → {decls : VariableDeclarations target} →
    {written : LexicalSubstitution n source.dimensionCount m target.dimensionCount} →
    CutSequence source sourceDecls target decls written → LexicalSubstitution.Geometry source target written
  | _, _, _, _, _, .single _ geometry => geometry
  | _, _, _, _, _, .append earlier _ geometry => earlier.composite.thenDo geometry

def cuts :
    {new : Presheaf.{0}} → {m : Nat} → {target : Telescope new m} → {decls : VariableDeclarations target} →
    {written : LexicalSubstitution n source.dimensionCount m target.dimensionCount} →
    CutSequence source sourceDecls target decls written → CutSource source sourceDecls → CutSource target decls
  | _, _, target, decls, written, .single _ geometry, term =>
    .cut ⟨source, target, written, geometry, sourceDecls, decls⟩ term
  | _, _, target, decls, _, .append (next := next) earlier _ geometry, term =>
    .cut ⟨_, target, next, geometry, _, decls⟩ (earlier.cuts term)

def reading :
    {new : Presheaf.{0}} → {m : Nat} → {target : Telescope new m} → {decls : VariableDeclarations target} →
    {written : LexicalSubstitution n source.dimensionCount m target.dimensionCount} →
    CutSequence source sourceDecls target decls written → SurfaceReading source → SurfaceReading target
  | _, _, target, _, _, .single _ geometry, read => read.pull target geometry.map
  | _, _, target, _, _, .append earlier _ geometry, read => (earlier.reading read).pull target geometry.map

variable {new : Presheaf.{0}} {m : Nat} {target : Telescope new m} {decls : VariableDeclarations target}
variable {written : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
variable (chain : CutSequence source sourceDecls target decls written)

def singleCut (term : CutSource source sourceDecls) : CutSource target decls :=
  .cut ⟨source, target, written, chain.composite, sourceDecls, decls⟩ term

theorem derives {host : Host} {term : CutSource source sourceDecls} {read : SurfaceReading source}
    (checked : Derives host term read) : Derives host (chain.cuts term) (chain.reading read) := by
  induction chain with
  | single => exact .cut checked
  | append prior targetDecls geometry priorRead => exact .cut priorRead

theorem ruleTree (read : SurfaceReading source) : (chain.reading read).term.ruleTree = read.term.ruleTree := by
  induction chain with
  | single => exact read.pull_tree _ _
  | append prior targetDecls geometry priorRead =>
    exact ((prior.reading read).pull_tree _ _).trans priorRead

theorem prepared_reading (read : SurfaceReading source) :
    (chain.reading read).inferredMember.prepared =
      (read.pull target chain.composite.map).inferredMember.prepared := by
  induction chain with
  | single => rfl
  | append prior targetDecls geometry priorRead =>
    simp only [reading, composite]
    rw [(prior.reading read).pull_reading, read.pull_reading]
    change ((prior.reading read).inferredMember.onPullback geometry.map).prepared =
      (read.inferredMember.onPullback (geometry.map.thenMap prior.composite.map)).prepared
    have aligned :
        (prior.reading read).inferredMember.prepared =
          (read.inferredMember.onPullback prior.composite.map).prepared := by
      rw [priorRead, read.pull_reading]
      rfl
    exact (InferredMember.onPullback_preserves_prepared aligned geometry.map).trans
      (read.inferredMember.prepared_pull_compose prior.composite.map geometry.map)

/-- Different intermediate scopes and written codes give the same
prepared readback when their actual composite maps agree. -/
theorem prepared_reading_of_same_map
    {otherWritten : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
    (other : CutSequence source sourceDecls target decls otherWritten)
    (same : chain.composite.map = other.composite.map) (read : SurfaceReading source) :
    (chain.reading read).inferredMember.prepared = (other.reading read).inferredMember.prepared :=
  (chain.prepared_reading read).trans
    ((congrArg (fun map => (read.pull target map).inferredMember.prepared) same).trans
      (other.prepared_reading read).symm)

/-- The actual compiler has the same complete prepared readback
for any nonempty finite sequence and its single mixed substitution. -/
theorem compile_exact {host : Host} {term : CutSource source sourceDecls} {read : SurfaceReading source}
    (checked : Derives host term read) :
    ∃ staged direct : ParameterSurface target,
      compilePrepared host (chain.cuts term) = some staged ∧
      compilePrepared host (chain.singleCut term) = some direct ∧
      staged.CutFreeSyntax ∧ direct.CutFreeSyntax ∧
      staged.ruleTree = read.term.ruleTree ∧ direct.ruleTree = read.term.ruleTree ∧
      ∀ receiver, staged.infer receiver = direct.infer receiver := by
  have directAt : Derives host (chain.singleCut term) (read.pull target chain.composite.map) := .cut checked
  obtain ⟨staged, compiledStaged, freeStaged, treeStaged, readStages⟩ :=
    compilePrepared_exact (chain.derives checked)
  obtain ⟨direct, compiledDirect, freeDirect, treeDirect, readDirect⟩ := compilePrepared_exact directAt
  refine ⟨staged, direct, compiledStaged, compiledDirect, freeStaged, freeDirect,
    treeStaged.trans (chain.ruleTree read), treeDirect.trans (read.pull_tree target _), ?_⟩
  intro receiver
  exact (readStages receiver).trans
    ((congrArg some (chain.prepared_reading read)).trans (readDirect receiver).symm)

end CutSequence

end LexicalRussell.Direct.CutSource

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
