import CubicalNativeContextualNatComputation
import CubicalNativeContextualIdentityErasure

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open RecursiveSystemTerms (pack)
open RecursiveSystemTerms.DependentNat (Methods natural zero zeroProof successorProof eliminateProof
  zeroReduct successorReduct stepScope)
open RecursiveSystemTerms.DependentNat.Scoped (Read)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

namespace NatNormalization

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {motive : Small (natural c).family.total}
  {first next : NativeCutProof scope}

/-- Emit the selected Nat branch as one actual checked native leaf.
The chosen dependent step still has its original telescope and cut.
The branch leaf suppresses arbitrary expansion of its proof presentation. -/
inductive LeafRoot : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    NativeCutProof scope → NativeCutProof scope → Prop
  | zero {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {motive : Small (natural c).family.total}
      (form : Derivation _ motive) (methods : Methods motive)
      (methodForm : Derivation c (motive.reindex (zero (c := c)).member)) :
      LeafRoot (pack (eliminateProof form methods (zeroProof scope)))
        (zeroReduct form (.supplied methodForm methods.atZero))
  | successor {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {motive : Small (natural c).family.total}
      (form : Derivation _ motive) (methods : Methods motive) (predecessor : Read scope)
      (methodForm : Derivation _ (motive.reindex (RecursiveSystemTerms.DependentNat.stepIndex motive))) :
      LeafRoot (pack (eliminateProof form methods (successorProof scope predecessor.value)))
        (successorReduct form methods predecessor.value (.supplied methodForm methods.atStep))

theorem LeafRoot.full (root : LeafRoot first next) : NatRoot first next := by
  cases root with
  | zero form methods methodForm => exact .zero form methods (.supplied methodForm methods.atZero)
  | successor form methods predecessor methodForm =>
    exact .successor form methods predecessor (.supplied methodForm methods.atStep)

def leafRoots : PackedRoots := ⟨LeafRoot⟩

def strategyRoots : NativeJudgement.RootRelation := boundaryPrincipalRoots.union leafRoots.align

abbrev Strategy := ContextualComputation (scope := scope) strategyRoots

theorem strategy_includes (step : Strategy first next) : ContextualNatBoundaryComputation first next := by
  have includes : strategyRoots.Subset natBoundaryRoots := by
    intro site arity scope type member before after root
    change boundaryPrincipalRoots.moves before after ∨ LeafRoot (pack before) (pack after) at root
    exact root.imp id LeafRoot.full
  exact step.elim Or.inl fun native => .inr (native.weakenRoots includes)

theorem leafRoots_decreasesTree : leafRoots.align.DecreasesTree := by
  apply leafRoots.align_decreasesTree
  intro c n scope first next root
  change LeafRoot first next at root
  cases root <;>
    simp only [successorReduct, zeroReduct, eliminateProof, zeroProof, successorProof, pack,
      NativeJudgement.tree, NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;>
    omega

theorem strategy_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof scope => Strategy first next) :=
  contextualComputation_stronglyNormalizing
    (NativeJudgement.RootRelation.union_decreasesTree boundaryPrincipalRoots_decreasesTree leafRoots_decreasesTree)

private theorem leaf_step (root : LeafRoot first next) : Strategy first next :=
  .inr ((leafRoots.compatible root root.full.preserves_inferredMember).weakenRoots
    (larger := strategyRoots) (fun step => .inr step))

private theorem can_cut (first : NativeCutProof scope) (nonzero : first.proof.explicitCuts ≠ 0) :
    ∃ next, Strategy first next := by
  classical
  by_cases moves : ∃ next, Strategy first next
  · exact moves
  · exfalso
    apply nonzero
    apply (NativeJudgement.InnermostCut.terminal_iff first.proof).mp
    intro target step
    exact moves ⟨pack target, .inl (.atProof step)⟩

private theorem nat_root_progress (root : NatRoot first next) : ∃ target, Strategy first target := by
  cases root with
  | zero form methods checked => exact ⟨_, leaf_step (.zero form methods checked.formation)⟩
  | successor form methods predecessor checked =>
    exact ⟨_, leaf_step (.successor form methods predecessor checked.formation)⟩
  | rebuild target form cut methods operand =>
    apply can_cut
    simp [RecursiveSystemTerms.DependentNat.Substitution.cutElimination, pack, NativeJudgement.explicitCuts]
  | cutZero target form cut methods checked =>
    apply can_cut
    simp [RecursiveSystemTerms.DependentNat.Substitution.cutElimination, pack, NativeJudgement.explicitCuts]
  | cutSuccessor target form cut methods predecessor checked =>
    apply can_cut
    simp [RecursiveSystemTerms.DependentNat.Substitution.cutElimination, pack, NativeJudgement.explicitCuts]

private theorem replacePremise_here {Index : Type} [DecidableEq Index] {Premise : Index → Type u}
    (table : ∀ i, Premise i) (chosen : Index) (replacement : Premise chosen) :
    replacePremise table chosen replacement chosen = replacement := by
  unfold replacePremise
  rw [dite_eq_left (Eq.refl chosen)]

/-- Replacing a root with any compatible move at the same native input preserves the existence of a move in every proof frame. -/
theorem redirect_compatible {fromRules into : NativeJudgement.RootRelation}
    (replace : ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {member : Section A}
      {before after : NativeJudgement true scope member}, fromRules.moves before after →
        ∃ target, NativeJudgement.CompatibleStep into before target)
    {A : Small c} {member : Section A} {before after : NativeJudgement true scope member}
    (edge : NativeJudgement.CompatibleStep fromRules before after) :
    ∃ target, NativeJudgement.CompatibleStep into before target := by
  induction edge with
  | root move => exact replace move
  | underCut cut _ moved => exact moved.elim fun _ step => ⟨_, .underCut cut step⟩
  | lambda form _ moved => exact moved.elim fun _ step => ⟨_, .lambda form step⟩
  | applyFn form argument _ moved => exact moved.elim fun _ step => ⟨_, .applyFn form argument step⟩
  | applyArg form function _ moved => exact moved.elim fun _ step => ⟨_, .applyArg form function step⟩
  | pairLeft form tail _ moved => exact moved.elim fun _ step => ⟨_, .pairLeft form tail step⟩
  | pairRight form head _ moved => exact moved.elim fun _ step => ⟨_, .pairRight form head step⟩
  | first form _ moved => exact moved.elim fun _ step => ⟨_, .first form step⟩
  | second form _ moved => exact moved.elim fun _ step => ⟨_, .second form step⟩
  | convert form iso _ moved => exact moved.elim fun _ step => ⟨_, .convert form iso step⟩
  | path _ moved => exact moved.elim fun _ step => ⟨_, .path step⟩
  | pathBody boundary fit _ moved => exact moved.elim fun _ step => ⟨_, .pathBody boundary fit step⟩
  | @pathEndpoint context n scope family term ends body fit original _ side _ _ moved =>
    obtain ⟨child, step⟩ := moved
    refine ⟨.pathAt (replacePremise original side child) body fit, .pathEndpoint body fit side ?_ ?_⟩
    · simpa only [replacePremise_here] using step
    · intro j unchanged
      simp only [replacePremise, dite_eq_right unchanged]
  | pathApply form line position _ moved => exact moved.elim fun _ step => ⟨_, .pathApply form line position step⟩
  | kanCap faces form walls fit _ moved => exact moved.elim fun _ step => ⟨_, .kanCap faces form walls fit step⟩
  | @kanWall context n scope arity faces ambient form cap sides base fit original _ row _ _ moved =>
    obtain ⟨child, step⟩ := moved
    refine ⟨.kan faces form base (replacePremise original row child) fit, .kanWall faces form base fit row ?_ ?_⟩
    · simpa only [replacePremise_here] using step
    · intro j unchanged
      simp only [replacePremise, dite_eq_right unchanged]
  | glueBase formed side fit _ moved => exact moved.elim fun _ step => ⟨_, .glueBase formed side fit step⟩
  | gluePart formed head fit _ moved => exact moved.elim fun _ step => ⟨_, .gluePart formed head fit step⟩
  | unglue formed _ moved => exact moved.elim fun _ step => ⟨_, .unglue formed step⟩
  | russellCode meaning body _ moved => exact moved.elim fun _ step => ⟨_, .russellCode meaning body step⟩
  | russellValue meaning head _ moved => exact moved.elim fun _ step => ⟨_, .russellValue meaning head step⟩

private theorem redirect_root {A : Small c} {member : Section A}
    {before after : NativeJudgement true scope member}
    (root : (NativeJudgement.innermostCutRoots.union natBoundaryRoots).moves before after) :
    ∃ target, NativeJudgement.CompatibleStep (NativeJudgement.innermostCutRoots.union strategyRoots) before target := by
  change _ ∨ (_ ∨ NatRoot (pack before) (pack after)) at root
  rcases root with cut | ordinary | nat
  · exact ⟨after, .root (.inl cut)⟩
  · exact ⟨after, .root (.inr (.inl ordinary))⟩
  · obtain ⟨target, step⟩ := nat_root_progress nat
    cases contextualComputation_iff_compatible.mp step with
    | atProof move => exact ⟨_, move⟩

/-- Whenever the full relation has a move, the decreasing strategy
also has a move from the same actual proof. The targets may differ. -/
theorem strategy_progress (step : ContextualNatBoundaryComputation first next) : ∃ target, Strategy first target := by
  cases contextualComputation_iff_compatible.mp step with
  | atProof move =>
    obtain ⟨target, localStep⟩ := redirect_compatible (fun root => redirect_root root) move
    exact ⟨pack target, contextualComputation_iff_compatible.mpr (.atProof localStep)⟩

/-- All strategy maximal traces are terminal also for the unrestricted
combined relation. In particular the full relation weakly normalizes,
despite its expanding zero computations. -/
theorem reaches_full_normal (first : NativeCutProof scope) :
    ∃ normal, ReductionPath Strategy first normal ∧
      (∀ next, ¬ ContextualNatBoundaryComputation normal next) ∧ normal.inferredMember = first.inferredMember := by
  classical
  have reaches (source : NativeCutProof scope) :
      ∃ normal, ReductionPath Strategy source normal ∧ ∀ next, ¬ Strategy normal next := by
    apply strategy_stronglyNormalizing.induction source
    intro current descend
    by_cases moves : ∃ next, Strategy current next
    · obtain ⟨next, step⟩ := moves
      obtain ⟨normal, path, terminal⟩ := descend next step
      exact ⟨normal, .more step path, terminal⟩
    · exact ⟨current, .refl _, fun next step => moves ⟨next, step⟩⟩
  obtain ⟨normal, path, terminal⟩ := reaches first
  refine ⟨normal, path, ?_, (natBoundary_trace_reads (path.lift id
    (fun edge => ReductionPath.single (strategy_includes edge)))).symm⟩
  intro next move
  obtain ⟨target, admitted⟩ := strategy_progress move
  exact terminal target admitted

/-- The terminal packed proof really is the quoted cut-free native
reading of an independently accepted proof and has no full-rule move. -/
theorem reaches_full_cutFree_reading (first : NativeCutProof scope) :
    ∃ reading : SurfaceReading scope, ReductionPath Strategy first (ofReading reading) ∧
      (∀ next, ¬ ContextualNatBoundaryComputation (ofReading reading) next) ∧
      reading.inferredMember = first.inferredMember := by
  obtain ⟨normal, path, terminal, exactRead⟩ := reaches_full_normal first
  have cutFree : ∀ next, ¬ NativeJudgement.InnermostCut normal.proof next := by
    intro next move
    exact terminal (pack next) (.inl (.atProof move))
  have unchanged : ofReading normal.normalReading = normal := by
    rw [ofReading_normalReading]
    exact congrArg (NativeCutProof.mk normal.type normal.member)
      (NativeJudgement.InnermostCut.eq_normal_of_terminal normal.proof cutFree).symm
  refine ⟨normal.normalReading, ?_, ?_, (ofReading_inferred_exact normal.normalReading).symm.trans
    ((congrArg NativeCutProof.inferredMember unchanged).trans exactRead)⟩
  · rw [unchanged]
    exact path
  · rw [unchanged]
    exact terminal

theorem normalize_accepted {host : Host} {decls : VariableDeclarations scope}
    {written : CutSource scope decls} {original : SurfaceReading scope}
    (accepted : Derives host written original) :
    ∃ reading : SurfaceReading scope, CutSource.eliminate host written = some original ∧
      ReductionPath Strategy (ofReading original) (ofReading reading) ∧
      (∀ next, ¬ ContextualNatBoundaryComputation (ofReading reading) next) ∧
      reading.inferredMember = original.inferredMember := by
  obtain ⟨reading, path, terminal, same⟩ := reaches_full_cutFree_reading (ofReading original)
  exact ⟨reading, accepted.accepts, path, terminal, same.trans (ofReading_inferred_exact original)⟩

section Expansion

private abbrev zeroResult (methods : Methods motive) :=
  DependentPiSigma.application (DependentPiSigma.lambda methods.recursor) zero

private theorem zeroSame (methods : Methods motive) : zeroResult methods = methods.atZero :=
  (section_eq_of_member (pi_beta methods.recursor zero)).trans methods.zero_beta

private theorem identityResult {A : Small c} (a : Section A) :
    DependentPiSigma.convert (FibrantIso.identity A) a = a :=
  section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)

private def castTerm {A : Small c} {a b : Section A} (same : a = b)
    (term : NativeJudgement true scope a) : NativeJudgement true scope b :=
  same ▸ term

private theorem castTerm_pack {A : Small c} {a b : Section A} (same : a = b)
    (term : NativeJudgement true scope a) :
    pack (castTerm same term) = pack term := by
  cases same
  rfl

private theorem castTerm_compatible {roots : NativeJudgement.RootRelation} {A : Small c}
    {a b : Section A} (same : a = b) {first next : NativeJudgement true scope a}
    (step : NativeJudgement.CompatibleStep roots first next) :
    NativeJudgement.CompatibleStep roots (castTerm same first) (castTerm same next) := by
  cases same
  exact step

private theorem castTerm_conversions {A : Small c} {a b : Section A} (same : a = b)
    (term : NativeJudgement true scope a) :
    (castTerm same term).conversionCount = term.conversionCount := by
  cases same
  rfl

private def wrapZero (form : Derivation _ motive) (methods : Methods motive)
    (term : NativeJudgement true scope (zeroResult methods)) : NativeJudgement true scope (zeroResult methods) :=
  castTerm ((identityResult methods.atZero).trans (zeroSame methods).symm)
    (.convert (.pull form zero.member) (FibrantIso.identity _) (castTerm (zeroSame methods) term))

private theorem wrapZero_compatible (form : Derivation _ motive) (methods : Methods motive)
    {first next : NativeJudgement true scope (zeroResult methods)}
    (step : NativeJudgement.CompatibleStep natBoundaryRoots first next) :
    NativeJudgement.CompatibleStep natBoundaryRoots (wrapZero form methods first) (wrapZero form methods next) :=
  castTerm_compatible _ (.convert _ _ (castTerm_compatible (zeroSame methods) step))

private theorem wraps_initial (form : Derivation _ motive) (methods : Methods motive) :
    NativeJudgement.CompatibleStep natBoundaryRoots (eliminateProof form methods (zeroProof scope))
      (wrapZero form methods (eliminateProof form methods (zeroProof scope))) := by
  let initial := eliminateProof form methods (zeroProof scope)
  have step : NatRoot (pack initial) (zeroReduct form (castTerm (zeroSame methods) initial)) :=
    .zero form methods (castTerm (zeroSame methods) initial)
  have packed := (natPackedRoots.compatible step step.preserves_inferredMember).weakenRoots
    (larger := natBoundaryRoots) (fun root => .inr root)
  have casted : Compatible natBoundaryRoots (pack initial) (pack (wrapZero form methods initial)) := by
    rw [wrapZero, castTerm_pack]
    exact packed
  cases casted with
  | atProof edge => exact edge

private def towers (form : Derivation _ motive) (methods : Methods motive) (scope : Telescope c n) :
    Nat → NativeJudgement true scope (zeroResult methods)
  | 0 => eliminateProof form methods (zeroProof scope)
  | count + 1 => wrapZero form methods (towers form methods scope count)

private theorem tower_step (form : Derivation _ motive) (methods : Methods motive) (count : Nat) :
    NativeJudgement.CompatibleStep natBoundaryRoots (towers form methods scope count)
      (towers form methods scope (count + 1)) := by
  induction count with
  | zero => exact wraps_initial form methods
  | succ count step => exact wrapZero_compatible form methods step

private theorem tower_grows (form : Derivation _ motive) (methods : Methods motive) (count : Nat) :
    (towers form methods scope (count + 1)).conversionCount =
      (towers form methods scope count).conversionCount + 1 := by
  simp only [towers, wrapZero, castTerm_conversions, NativeJudgement.conversionCount]

/-- The full relation can use the original redex as its own zero
method proof. It then repeats under identity conversions. The actual
certificate grows at every step, so this is an infinite expanding
sequence of distinct proof presentations. -/
theorem infinite_zero_trace (form : Derivation _ motive) (methods : Methods motive) :
    ∃ trace : Nat → NativeCutProof scope,
      trace 0 = pack (eliminateProof form methods (zeroProof scope)) ∧
      ∀ index, ContextualNatBoundaryComputation (trace index) (trace (index + 1)) ∧
        (trace (index + 1)).proof.conversionCount = (trace index).proof.conversionCount + 1 :=
  ⟨fun index => pack (towers form methods scope index), rfl, fun index =>
    ⟨.inr (.atProof (tower_step form methods index)), tower_grows form methods index⟩⟩

private theorem inaccessible_of_trace {α : Type u} {step : α → α → Prop}
    (trace : Nat → α) (edges : ∀ index, step (trace index) (trace (index + 1))) :
    ∀ index, ¬ Acc (fun next first => step first next) (trace index) := by
  have impossible (source : α) (accessible : Acc (fun next first => step first next) source) :
      ∀ index, source = trace index → False := by
    induction accessible with
    | intro source below ih =>
      intro index same
      exact ih (trace (index + 1)) (same.symm ▸ edges index) (index + 1) rfl
  intro index accessible
  exact impossible _ accessible index rfl

theorem full_not_stronglyNormalizing (form : Derivation _ motive) (methods : Methods motive) :
    ¬ WellFounded (fun next first : NativeCutProof scope => ContextualNatBoundaryComputation first next) := by
  intro found
  obtain ⟨trace, _, edges⟩ := infinite_zero_trace (scope := scope) form methods
  exact inaccessible_of_trace trace (fun n => (edges n).1) 0 (found.apply (trace 0))

end Expansion
end NatNormalization
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
