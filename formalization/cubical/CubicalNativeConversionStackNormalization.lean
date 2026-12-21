import CubicalNativeConstructorTerminals
import CubicalNativeFiniteOrdinaryNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.ConversionStackNormalization

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open NativeCutProof.NatNormalization
open NativeJudgement (CompatibleStep RuleTree innermostCutRoots)
open NativeJudgement.StepSearch (Inspection cutQuery)
open Integrated
open Integrated.ConversionDecision (ProbeLookup)
open GeneratedFormation (Names Resolver)
open RecursiveSystemTerms (pack)
open RecursiveSystemTerms.DependentNat.Unified.FiniteOrdinaryNormalization (Execution)
open RecursiveSystemTerms.DependentNat.Unified.PathGlueRetag (CancelRoundtrip)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A B : Small c} {a : Section A} {b : Section B}

/-- These outer logical rules have no principal eliminator at their
    root. Native conversions leave this logical head unchanged. -/
def constructorHead : RuleTree → Bool
  | .node .leaf _ | .node .lambda _ | .node .pair _ | .node .path _ | .node .pathAt _
  | .node .glue _ | .node .russell _ => true
  | _ => false

private theorem disabled_heads (proof : NativeJudgement true scope a) (quiet : constructorHead proof.tree = true) :
    Rebuilt.repairHead proof = false ∧ Partial.mixedKanHead proof = false ∧ Partial.movedNatHead proof = false ∧
      Partial.mixedPathHead proof = false ∧ Partial.mixedGlueHead proof = false ∧
      Partial.rebuiltSigmaHead proof = false ∧ Partial.rebuiltPiHead proof = false := by
  unfold Rebuilt.repairHead Partial.mixedKanHead Partial.movedNatHead Partial.mixedPathHead Partial.mixedGlueHead
    Partial.rebuiltSigmaHead Partial.rebuiltPiHead
    RecursiveSystemTerms.DependentNat.Unified.NatCutHeads.mixedNatHead
    RecursiveSystemTerms.DependentNat.Unified.MixedPathEndpoint.mixedPathHead
    RecursiveSystemTerms.DependentNat.Unified.MixedGlueBeta.mixedGlueHead
    RecursiveSystemTerms.DependentNat.Unified.RebuiltSigmaProjection.projectionHead
    RecursiveSystemTerms.DependentNat.Unified.RebuiltPiApplication.applicationHead
  dsimp only [pack]
  cases tree : proof.tree with
  | node rule children =>
    cases rule <;> simp [tree, constructorHead] at quiet <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem identity_included {first next : NativeJudgement true scope b}
    (move : identityRoots.moves first next) : searchRoots.moves first next :=
  .inl (.inr (.inr move))

private theorem inverse_included {first next : NativeJudgement true scope b}
    (move : conversions.moves first next) : searchRoots.moves first next :=
  .inr (.inr (.inl move))

/-- On a non-pulled conversion of a constructor head, all integrated
    root rules except identity and inverse-pair erasure are excluded. -/
theorem only_conversion_roots (form : Derivation c B) (iso : FibrantIso A B) (body : NativeJudgement true scope a)
    (unpulled : form.rootIsPull = false) (quiet : constructorHead body.tree = true)
    {next : NativeJudgement true scope (convert iso a)}
    (move : searchRoots.moves (.convert form iso body) next) :
    identityRoots.moves (.convert form iso body) next ∨ conversions.moves (.convert form iso body) next := by
  obtain ⟨repair, kan, nat, path, glue, sigma, pi⟩ := disabled_heads (.convert form iso body) quiet
  have cutAbsent : ∃ absent, cutQuery (.convert form iso body) = .absent absent := ⟨_, rfl⟩
  obtain ⟨noCut, _⟩ := cutAbsent
  rcases move with ((cut | ((head | rebuilt) | identity)) | (boundary | (inverse | specialized)))
  · exact (noCut _ cut).elim
  · exact (Bool.false_ne_true (principalHead_required head)).elim
  · exact (Bool.false_ne_true (repair.symm.trans (Rebuilt.repairHead_required rebuilt))).elim
  · exact .inl identity
  · have pulled := Partial.boundaryHead_required boundary
    change form.rootIsPull = true at pulled
    rw [unpulled] at pulled
    contradiction
  · exact .inr inverse
  · rcases specialized with (((wall | extraWall) | (moved | specializedPath)) |
        (specializedGlue | ((rebuiltPath | quotedPath) | (rebuiltGlue | (sum | product)))))
    · exact (Bool.false_ne_true (kan.symm.trans (Partial.mixedKanHead_required (.inl wall)))).elim
    · exact (Bool.false_ne_true (kan.symm.trans (Partial.mixedKanHead_required (.inr extraWall)))).elim
    · exact (Bool.false_ne_true (nat.symm.trans (Partial.movedNatHead_required moved))).elim
    · exact (Bool.false_ne_true (path.symm.trans (Partial.mixedPathHead_required specializedPath))).elim
    · exact (Bool.false_ne_true (glue.symm.trans (Partial.mixedGlueHead_required specializedGlue))).elim
    · exact (Bool.false_ne_true (path.symm.trans (Partial.rebuiltPathHead_required rebuiltPath))).elim
    · exact (Bool.false_ne_true (path.symm.trans (Partial.quotedPathHead_required quotedPath))).elim
    · exact (Bool.false_ne_true (glue.symm.trans (Partial.rebuiltGlueHead_required rebuiltGlue))).elim
    · exact (Bool.false_ne_true (sigma.symm.trans (Partial.rebuiltSigmaHead_required sum))).elim
    · exact (Bool.false_ne_true (pi.symm.trans (Partial.rebuiltPiHead_required product))).elim

private def inverseInspection {names : Names} (forms : Resolver names) (probes : ProbeLookup)
    (proof : NativeJudgement true scope a) : Option (Inspection conversions.moves proof) :=
  if possible : inversePairHead proof = true then ConversionDecision.inversePair forms probes proof
  else some (.absent fun _ move => possible (inversePairHead_required move))

variable {names : Names} (forms : Resolver names) (probes : ProbeLookup)

/-- A successful inspection uses solely the generated formation and
    map tests at the actual outer conversion. A missing test stays
    undecided. -/
def inspect (form : Derivation c B) (iso : FibrantIso A B) (body : NativeJudgement true scope a)
    (unpulled : form.rootIsPull = false) (quiet : constructorHead body.tree = true) :
    Option (Inspection searchRoots.moves (.convert form iso body)) :=
  match ConversionDecision.identity forms probes (.convert form iso body) with
  | some (.found result) => some (.found ⟨result.val, identity_included result.property⟩)
  | identity =>
    match inverseInspection forms probes (.convert form iso body) with
    | some (.found result) => some (.found ⟨result.val, inverse_included result.property⟩)
    | some (.absent noInverse) =>
      match identity with
      | some (.absent noIdentity) =>
        some (.absent fun next step =>
          (only_conversion_roots form iso body unpulled quiet step).elim (noIdentity next) (noInverse next))
      | _ => none
    | none => none

theorem inspect_available (form : Derivation c B) (iso : FibrantIso A B) (body : NativeJudgement true scope a)
    (unpulled : form.rootIsPull = false) (quiet : constructorHead body.tree = true)
    (identity : (ConversionDecision.identity forms probes (.convert form iso body)).isSome = true)
    (inverse : inversePairHead (.convert form iso body) = true →
      (ConversionDecision.inversePair forms probes (.convert form iso body)).isSome = true) :
    (inspect forms probes form iso body unpulled quiet).isSome = true := by
  have inverseReady : (inverseInspection forms probes (.convert form iso body)).isSome = true := by
    unfold inverseInspection
    split
    · exact inverse (by assumption)
    · rfl
  obtain ⟨identityResult, offered⟩ := Option.isSome_iff_exists.mp identity
  obtain ⟨inverseResult, available⟩ := Option.isSome_iff_exists.mp inverseReady
  cases identityResult <;> cases inverseResult <;> simp only [inspect, offered, available, Option.isSome_some]

private abbrev Terminal (proof : NativeCutProof scope) := ∀ next, ¬ Integrated.Full proof next

private def BodyTerminal :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
    NativeJudgement true scope a → Prop
  | _, _, _, _, _, .convert _ _ body => Terminal (pack body)
  | _, _, _, _, _, _ => False

private theorem identity_target_terminal {first next : NativeCutProof scope}
    (move : IdentityErasure first next) (inside : BodyTerminal first.proof) : Terminal next := by
  cases move
  exact inside

private theorem compatible_of_full {first next : NativeCutProof scope} (move : Integrated.Full first next) :
    ∃ target, CompatibleStep searchRoots first.proof target := by
  obtain ⟨target, chosen⟩ := Integrated.full_progress move
  cases Integrated.exact_iff_compatible.mp chosen with
  | atProof legal => exact ⟨_, legal⟩

private theorem inverse_target_terminal {first next : NativeCutProof scope}
    (move : CancelRoundtrip first next) (inside : BodyTerminal first.proof) : Terminal next := by
  cases move with
  | cancel iso middle _ body _ =>
    intro next full
    obtain ⟨target, active⟩ := compatible_of_full full
    change Terminal (pack (.convert middle iso body)) at inside
    exact inside (pack (.convert middle iso target))
      (Integrated.exact_in_full (Integrated.exact_iff_compatible.mpr (.atProof (.convert middle iso active))))

private theorem exposed_target_terminal (form : Derivation c B) (iso : FibrantIso A B)
    (body : NativeJudgement true scope a) (unpulled : form.rootIsPull = false) (quiet : constructorHead body.tree = true)
    (inside : Terminal (pack body)) {next : NativeJudgement true scope (convert iso a)}
    (move : searchRoots.moves (.convert form iso body) next) : Terminal (pack next) := by
  rcases only_conversion_roots form iso body unpulled quiet move with identity | inverse
  · exact identity_target_terminal identity inside
  · exact inverse_target_terminal inverse inside

theorem conversion_invariants (form : Derivation c B) (iso : FibrantIso A B)
    (body : NativeJudgement true scope a) (unpulled : form.rootIsPull = false) (quiet : constructorHead body.tree = true)
    {next : NativeJudgement true scope (convert iso a)}
    (move : searchRoots.moves (.convert form iso body) next) :
    body.tree = next.tree ∧ body.explicitCuts = next.explicitCuts ∧
      next.conversionCount < (NativeJudgement.convert form iso body).conversionCount := by
  rcases only_conversion_roots form iso body unpulled quiet move with identity | inverse
  · exact NativeCutProof.Compatible.identity_invariants (.atProof (.root identity))
  · exact Integrated.conversions_invariants (.atProof (.root inverse))

private theorem no_move_with_quiet_body {first next : NativeJudgement true scope a}
    (move : CompatibleStep searchRoots first next)
    (rootAbsent : ∀ after, ¬ searchRoots.moves first after) (inside : BodyTerminal first) : False := by
  cases move with
  | root edge => exact rootAbsent _ edge
  | convert _ _ edge => exact inside _ (Integrated.exact_in_full (Integrated.exact_iff_compatible.mpr (.atProof edge)))
  | _ => exact inside.elim

private theorem wrapped_terminal (form : Derivation c B) (iso : FibrantIso A B)
    (body : NativeJudgement true scope a) (inside : Terminal (pack body))
    (rootAbsent : ∀ after, ¬ searchRoots.moves (.convert form iso body) after) :
    Terminal (pack (.convert form iso body)) := by
  intro next move
  obtain ⟨_, selected⟩ := compatible_of_full move
  exact no_move_with_quiet_body selected rootAbsent inside

structure Result (proof : NativeJudgement true scope a) where
  execution : Execution proof
  terminal : Terminal (pack execution.reduct)
  tree : proof.tree = execution.reduct.tree

private def Result.toIntegrated {proof : NativeJudgement true scope a} (result : Result proof) :
    Integrated.Result (pack proof) :=
  ⟨pack result.execution.reduct, result.execution.exactTrace, result.terminal, result.execution.reads⟩

/-- Once the inner proof is terminal, an erasure exposes that proof or
    one of its terminal premises. A negative inspection certifies the
    rebuilt conversion itself. -/
def finish (form : Derivation c B) (iso : FibrantIso A B) (body : NativeJudgement true scope a)
    (inside : Terminal (pack body)) : Option (Result (.convert form iso body)) :=
  if eligible : form.rootIsPull = false ∧ constructorHead body.tree = true then
    (inspect forms probes form iso body eligible.1 eligible.2).map fun result =>
      match result with
      | .found step => ⟨⟨step.val, .single (.root step.property)⟩,
          exposed_target_terminal form iso body eligible.1 eligible.2 inside step.property,
          (conversion_invariants form iso body eligible.1 eligible.2 step.property).1⟩
      | .absent absent => ⟨Execution.reflexive _, wrapped_terminal form iso body inside absent, rfl⟩
  else none

/-- Normalize the inner conversion stack first, then run the actual
    identity and inverse tests at the rebuilt annotation. The base is an
    independently recognized constructor terminal. -/
def execute :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
    (proof : NativeJudgement true scope a) → Option (Result proof)
  | _, _, _, _, _, .convert form iso body => do
    let inside ← execute body
    let finished ← finish forms probes form iso inside.execution.reduct inside.terminal
    let prepared := inside.execution.under (.convert form iso) (CompatibleStep.convert form iso)
    return ⟨prepared.thenDo finished.execution, finished.terminal, inside.tree.trans finished.tree⟩
  | _, _, _, _, _, proof =>
    (ConstructorTerminals.read (pack proof)).map fun terminal => ⟨Execution.reflexive proof, terminal.down, rfl⟩
termination_by structural _ _ _ _ _ proof => proof

def run (source : NativeCutProof scope) : Option (Integrated.Result source) := by
  obtain ⟨type, member, proof⟩ := source
  exact (execute forms probes proof).map Result.toIntegrated

theorem finish_available (form : Derivation c B) (iso : FibrantIso A B) (body : NativeJudgement true scope a)
    (inside : Terminal (pack body)) (unpulled : form.rootIsPull = false) (quiet : constructorHead body.tree = true)
    (identity : (ConversionDecision.identity forms probes (.convert form iso body)).isSome = true)
    (inverse : inversePairHead (.convert form iso body) = true →
      (ConversionDecision.inversePair forms probes (.convert form iso body)).isSome = true) :
    (finish forms probes form iso body inside).isSome = true := by
  unfold finish
  rw [dite_eq_left ⟨unpulled, quiet⟩, Option.isSome_map]
  exact inspect_available forms probes form iso body unpulled quiet identity inverse

theorem execute_conversion_available (form : Derivation c B) (iso : FibrantIso A B) (body : NativeJudgement true scope a)
    {inside : Result body} (computed : execute forms probes body = some inside)
    (unpulled : form.rootIsPull = false) (quiet : constructorHead inside.execution.reduct.tree = true)
    (identity : (ConversionDecision.identity forms probes (.convert form iso inside.execution.reduct)).isSome = true)
    (inverse : inversePairHead (.convert form iso inside.execution.reduct) = true →
      (ConversionDecision.inversePair forms probes (.convert form iso inside.execution.reduct)).isSome = true) :
    (execute forms probes (.convert form iso body)).isSome = true := by
  obtain ⟨finished, available⟩ := Option.isSome_iff_exists.mp
    (finish_available forms probes form iso inside.execution.reduct inside.terminal unpulled quiet identity inverse)
  simp only [execute, computed, Option.bind_eq_bind, Option.bind_some, available, Option.pure_def, Option.isSome_some]

/-- It suffices to check the constructor head on the original child.
    Normalization preserves that logical tree across all deleted wrappers. -/
theorem execute_over_constructor (form : Derivation c B) (iso : FibrantIso A B) (body : NativeJudgement true scope a)
    {inside : Result body} (computed : execute forms probes body = some inside)
    (unpulled : form.rootIsPull = false) (quiet : constructorHead body.tree = true)
    (identity : (ConversionDecision.identity forms probes (.convert form iso inside.execution.reduct)).isSome = true)
    (inverse : inversePairHead (.convert form iso inside.execution.reduct) = true →
      (ConversionDecision.inversePair forms probes (.convert form iso inside.execution.reduct)).isSome = true) :
    (execute forms probes (.convert form iso body)).isSome = true :=
  execute_conversion_available forms probes form iso body computed unpulled (inside.tree ▸ quiet) identity inverse

/-- Coverage follows the written stack. At each normalized child it
    asks only for the two applicable registered conversion tests. -/
inductive Covered (forms : Resolver names) (probes : ProbeLookup) {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} :
    {A : Small c} → {a : Section A} → NativeJudgement true scope a → Prop where
  | base {A : Small c} {a : Section A} (proof : NativeJudgement true scope a)
      (ready : (ConstructorTerminals.read (pack proof)).isSome = true) : Covered forms probes proof
  | wrap {A B : Small c} {a : Section A} (form : Derivation c B) (iso : FibrantIso A B)
      (body : NativeJudgement true scope a) (inner : Covered forms probes body)
      (unpulled : form.rootIsPull = false) (quiet : constructorHead body.tree = true)
      (decisions : ∀ child, execute forms probes body = some child →
        let rebuilt := NativeJudgement.convert form iso child.execution.reduct
        (ConversionDecision.identity forms probes rebuilt).isSome = true ∧
          (inversePairHead rebuilt = true → (ConversionDecision.inversePair forms probes rebuilt).isSome = true)) :
      Covered forms probes (.convert form iso body)

theorem execute_of_covered {proof : NativeJudgement true scope a} (covered : Covered forms probes proof) :
    (execute forms probes proof).isSome = true := by
  induction covered with
  | base proof ready =>
    have recognized := (ConstructorTerminals.read_iff (pack proof)).mp ready
    cases proof <;> first
      | cases recognized
      | simpa only [execute, Option.isSome_map] using ready
  | wrap form iso body _ unpulled quiet decisions childReady =>
    obtain ⟨child, found⟩ := Option.isSome_iff_exists.mp childReady
    exact execute_over_constructor forms probes form iso body found unpulled quiet
      (decisions child found).1 (decisions child found).2

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.ConversionStackNormalization
