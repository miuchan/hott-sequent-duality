import CubicalNativeNatNormalization
import CubicalNativeDeclaredPathSpecializationReplay
import CubicalNativeNatReductionSearch
import CubicalNativeUnifiedCCHMNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Rebuilt

open NativeJudgement (RootRelation CompatibleStep RuleTree innermostCutRoots)
open NativeJudgement.StepSearch (Answer Inspection RootQuery cutQuery inspect)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open RecursiveSystemTerms (pack)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s}

/-- The actual native contractions that replay a principal step after its surrounding mixed cut has already been executed. -/
def repairRoots : NativeJudgement.RootRelation :=
  (pathSpecializationReplayPackedRoots.align.union ordinarySpecializationReplayPackedRoots.align).union
    declaredPathSpecializationPackedRoots.align

theorem repair_sound : repairRoots.PreservesFormation :=
  RootRelation.union_preservesFormation
    (RootRelation.union_preservesFormation
      (pathSpecializationReplayPackedRoots.align_preservesFormation PathSpecializationReplay.preserves_inferredMember)
      ordinarySpecializationReplay_preservesFormation)
    declaredPathSpecialization_preservesFormation

theorem repair_decreases : repairRoots.DecreasesTree :=
  RootRelation.union_decreasesTree
    (RootRelation.union_decreasesTree
      (pathSpecializationReplayPackedRoots.align_decreasesTree PathSpecializationReplay.decreases_tree)
      ordinarySpecializationReplay_decreasesTree)
    declaredPathSpecialization_decreasesTree

def exactRoots : NativeJudgement.RootRelation := strategyRoots.union repairRoots
def fullRoots : NativeJudgement.RootRelation := natBoundaryRoots.union repairRoots

abbrev Exact := WithIdentityErasure (scope := s) exactRoots
abbrev Full := WithIdentityErasure (scope := s) fullRoots

theorem exact_sound : exactRoots.PreservesFormation :=
  RootRelation.union_preservesFormation
    (RootRelation.union_preservesFormation boundaryPrincipalRoots_preservesFormation
      (leafRoots.align_preservesFormation fun edge => edge.full.preserves_inferredMember)) repair_sound

theorem exact_decreases : exactRoots.DecreasesTree :=
  RootRelation.union_decreasesTree
    (RootRelation.union_decreasesTree boundaryPrincipalRoots_decreasesTree leafRoots_decreasesTree) repair_decreases

theorem exact_stronglyNormalizing : WellFounded (fun next first : NativeCutProof s => Exact first next) :=
  withIdentityErasure_stronglyNormalizing exact_decreases

theorem exact_reads (step : Exact first next) : first.inferredMember = next.inferredMember :=
  withIdentityErasure_preserves_inferredMember exact_sound step

theorem exact_includes (step : Exact first next) : Full first next := by
  rcases step with (cut | computation) | identity
  · exact .inl (.inl cut)
  · apply Or.inl
    apply Or.inr
    apply computation.weakenRoots
    intro _ _ _ _ _ _ _ calculation
    rcases calculation with (boundary | nat) | repair
    · exact .inl (.inl boundary)
    · exact .inl (.inr nat.full)
    · exact .inr repair
  · exact .inr identity

private theorem strategy_in_exact (step : Strategy first next) : Exact first next :=
  .inl (step.imp id (fun move => move.weakenRoots (larger := exactRoots) Or.inl))

/-- Any move in the full rebuilt relation has an available move of the exact decreasing strategy. -/
theorem full_progress (step : Full first next) : ∃ result, Exact first result := by
  rcases step with (cut | root) | identity
  · exact ⟨next, .inl (.inl cut)⟩
  · cases root with
    | atProof edge =>
      rcases edge.splitUnion with ordinary | repair
      · obtain ⟨result, decreasing⟩ := strategy_progress (.inr (.atProof ordinary))
        exact ⟨result, strategy_in_exact decreasing⟩
      · exact ⟨_, .inl (.inr (.atProof (repair.weakenRoots Or.inr)))⟩
  · exact ⟨next, .inr identity⟩

/-- Exact rebuilt normalization finds a terminal of all the combined native rules, including identity erasure. -/
theorem reaches_full_terminal (source : NativeCutProof s) :
    ∃ normal, ReductionPath Exact source normal ∧ (∀ next, ¬ Full normal next) ∧
      normal.inferredMember = source.inferredMember := by
  classical
  refine exact_stronglyNormalizing.induction
    (C := fun before => ∃ normal, ReductionPath Exact before normal ∧ (∀ next, ¬ Full normal next) ∧
      normal.inferredMember = before.inferredMember) source ?_
  intro before smaller
  by_cases available : ∃ next, Exact before next
  · obtain ⟨next, step⟩ := available
    obtain ⟨normal, trace, terminal, reads⟩ := smaller next step
    exact ⟨normal, .more step trace, terminal, reads.trans (exact_reads step).symm⟩
  · exact ⟨before, .refl _, fun result step => available (full_progress step), rfl⟩

theorem reaches_cutFree (source : NativeCutProof s) :
    ∃ reading : SurfaceReading s, ReductionPath Exact source (ofReading reading) ∧
      (∀ next, ¬ Full (ofReading reading) next) ∧ reading.inferredMember = source.inferredMember := by
  obtain ⟨normal, trace, terminal, reads⟩ := reaches_full_terminal source
  have cutFree : ∀ next, ¬ NativeJudgement.InnermostCut normal.proof next := by
    intro next move
    exact terminal (pack next) (.inl (.inl (.atProof move)))
  have unchanged : ofReading normal.normalReading = normal := by
    rw [ofReading_normalReading]
    exact congrArg (NativeCutProof.mk normal.type normal.member)
      (NativeJudgement.InnermostCut.eq_normal_of_terminal normal.proof cutFree).symm
  refine ⟨normal.normalReading, ?_, ?_, (ofReading_inferred_exact normal.normalReading).symm.trans
    ((congrArg NativeCutProof.inferredMember unchanged).trans reads)⟩
  · rwa [unchanged]
  · rwa [unchanged]

/-- The new specialization steps expand into existing typed conversion paths with all original formation data. -/
theorem repairs_replay (step : Compatible repairRoots first next) :
    SymmetricConversion ContextualNatBoundaryComputation first next := by
  rcases compatible_union_iff.mp step with beforeDeclared | declared
  · rcases compatible_union_iff.mp beforeDeclared with path | ordinary
    · exact (pathSpecializationReplay_conservative (core := natBoundaryRoots) (fun edge =>
        .inl (boundaryRetainsComputedPath edge))).mp (.single (.inl (.inr (path.weakenRoots Or.inr))))
    · exact (ordinarySpecialization_conservative (core := natBoundaryRoots) (fun edge =>
        .inl (.inl (.inl (.inr edge))))).mp (.single (.inl (.inr (ordinary.weakenRoots Or.inr))))
  · exact (declaredPathSpecialization_conservative (core := natBoundaryRoots) (fun edge =>
      .inl (.inl (.inr edge)))).mp (.single (.inl (.inr (declared.weakenRoots Or.inr))))

/-- Computation with the repaired heads is conservative over typed Nat/CCHM conversion with exact identity erasure. -/
theorem conversion_iff :
    SymmetricConversion Full first next ↔ SymmetricConversion (WithIdentityErasure natBoundaryRoots) first next := by
  have expands {a b : NativeCutProof s} (step : Full a b) :
      SymmetricConversion (WithIdentityErasure natBoundaryRoots) a b := by
    rcases step with (cut | computation) | identity
    · exact .single (.inl (.inl (.inl cut)))
    · rcases compatible_union_iff.mp computation with original | repaired
      · exact .single (.inl (.inl (.inr original)))
      · exact (repairs_replay repaired).lift id (fun edge => .single (edge.imp Or.inl Or.inl))
    · exact .single (.inl (.inr identity))
  constructor
  · intro conversion
    exact conversion.lift id (fun step => step.elim expands (fun backward => (expands backward).reverse))
  · intro conversion
    have includes {a b : NativeCutProof s} (step : WithIdentityErasure natBoundaryRoots a b) : Full a b := by
      rcases step with (cut | computation) | identity
      · exact .inl (.inl cut)
      · exact .inl (.inr (computation.weakenRoots Or.inl))
      · exact .inr identity
    exact conversion.lift id (fun step => .single (step.imp includes includes))

private def repairTree : RuleTree → Bool
  | .node .apply (.node .lambda _ :: _) => true
  | .node .first [.node .pair _] | .node .second [.node .pair _] => true
  | .node .pathApply [.node .path _] | .node .pathApply [.node .pathAt _] => true
  | _ => false

/-- Specialization may insert conversions, so this gate tests the literal logical tree, which retains the original head. -/
def repairHead {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement true s a) : Bool := repairTree proof.tree

private theorem repairHead_packed {before after : NativeCutProof s}
    (goes : (PathSpecializationReplay before after ∨ OrdinarySpecializationReplay before after) ∨
      DeclaredPathSpecializationReplay before after) : repairHead before.proof = true := by
  unfold repairHead
  rcases goes with (path | ordinary) | declared
  · cases path with
    | afterCut outer body position inner => rw [structuralSpecialization_tree]; rfl
  · cases ordinary with
    | afterCut outer beta =>
      rw [structuralSpecialization_tree]
      cases beta <;> rfl
  · cases declared with
    | afterCut outer beta =>
      rw [structuralSpecialization_tree]
      change DeclaredPathRoot _ _ at beta
      cases beta <;> rfl

theorem repairHead_required {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {before after : NativeJudgement true s a} (goes : repairRoots.moves before after) : repairHead before = true :=
  repairHead_packed (before := pack before) (after := pack after) goes

def identityHead : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
    NativeJudgement true s a → Bool
  | _, _, _, _, _, .convert _ _ _ => true
  | _, _, _, _, _, _ => false

theorem identityHead_required {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {before after : NativeJudgement true s a} (goes : identityRoots.moves before after) : identityHead before = true := by
  change IdentityErasure (pack before) (pack after) at goes
  cases goes
  rfl

structure Queries where
  ordinary : PrincipalQuery
  rebuilt : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true s a), repairHead before = true → Inspection repairRoots.moves before
  identity : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true s a), identityHead before = true → Inspection identityRoots.moves before

private def unite {left right : NativeJudgement.RootRelation} (first : RootQuery left) (later : RootQuery right) :
    RootQuery (left.union right) := fun before =>
  match first before with
  | .found ⟨next, move⟩ => .found ⟨next, .inl move⟩
  | .absent noFirst => match later before with
    | .found ⟨next, move⟩ => .found ⟨next, .inr move⟩
    | .absent noLater => .absent fun next step => step.elim (noFirst next) (noLater next)

/-- The native search asks local tests only at eligible literal, rebuilt, or identity heads. -/
def query (checks : Queries) : RootQuery (innermostCutRoots.union (exactRoots.union identityRoots)) :=
  unite cutQuery (unite (unite
    (fun before => if eligible : principalHead before = true then checks.ordinary before eligible
      else .absent fun _ step => eligible (principalHead_required step))
    (fun before => if eligible : repairHead before = true then checks.rebuilt before eligible
      else .absent fun _ step => eligible (repairHead_required step)))
    (fun before => if eligible : identityHead before = true then checks.identity before eligible
      else .absent fun _ step => eligible (identityHead_required step)))

structure Result (first : NativeCutProof s) where
  last : NativeCutProof s
  trace : ReductionPath Exact first last
  terminal : ∀ next, ¬ Full last next
  reads : last.inferredMember = first.inferredMember

/-- Iterate the actual contextual search, decreasing the native tree, cut count, or conversion count. -/
def normalize (checks : Queries) (source : NativeCutProof s) : Result source :=
  exact_stronglyNormalizing.fix (C := Result) (fun before recurse =>
    match inspect (query checks) before.proof with
    | .absent blocked => ⟨before, .refl _, fun next move => by
        obtain ⟨candidate, progress⟩ := full_progress move
        have compatible := contextualComputation_iff_compatible.mp (withIdentityErasure_iff_compatible.mp progress)
        cases compatible with
        | atProof step => exact blocked _ step, rfl⟩
    | .found ⟨byProof, reduction⟩ =>
      let candidate := pack byProof
      have exactStep : Exact before candidate := by
        apply withIdentityErasure_iff_compatible.mpr
        apply contextualComputation_iff_compatible.mpr
        cases before
        exact .atProof reduction
      let result := recurse candidate exactStep
      ⟨result.last, .more exactStep result.trace, result.terminal, result.reads.trans (exact_reads exactStep).symm⟩) source

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Rebuilt

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeTerms

open WrittenNat (Recognizer)
open NativeCutProof.NatNormalization.Rebuilt (Queries Result)

/-- Compile actual written cuts and carry their exact native proof through the rebuilt search. -/
noncomputable def normalizeRebuilt (host : Host) (recognizer : Recognizer) (checks : Queries)
    {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
    {mode : Judgement} {goal : Goal c mode}
    (written : Written s decls goal) : Option ((proof : NativeCutProof s) × Result proof) :=
  (compile host recognizer written).map fun proof => ⟨proof, NativeCutProof.NatNormalization.Rebuilt.normalize checks proof⟩

theorem normalizeRebuilt_reads (host : Host) (recognizer : Recognizer) (checks : Queries)
    {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
    {mode : Judgement} {goal : Goal c mode}
    {written : Written s decls goal} {output : Output s goal} {term : SurfaceReading s}
    (checked : Written.Checks host recognizer written output)
    (selects : termReading goal output = some term) :
    ∃ result, normalizeRebuilt host recognizer checks written = some result ∧
      result.2.last.inferredMember = term.inferredMember := by
  obtain ⟨proof, compiled, same⟩ := compile_checked host recognizer checked selects
  let result := NativeCutProof.NatNormalization.Rebuilt.normalize checks proof
  refine ⟨⟨proof, result⟩, ?_, result.reads.trans same⟩
  rw [normalizeRebuilt, compiled]
  rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeTerms
