import CubicalNativeDefinitiveMixedPathInspection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveMixedGlueInspection

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open NativeCutProof (ofReading ofReading_normalReading)
open NativeCutProof.NatNormalization
open NestedKanFull (Chain)
open NativeJudgement.StepSearch (Inspection)
open Integrated.Partial (LocalChecks)

set_option maxHeartbeats 900000

/-- A test is recorded at actual generalized sites, independently of
its representation or its validity argument. -/
abbrev Probe (c : Presheaf.{0}) := ∀ {d}, c.At d → Bool

inductive Observation (c : Presheaf.{0}) where
  | intro (inside : Probe c)
  | elim (outside inside : Probe c)

def Observation.pull {c new : Presheaf.{0}} (observation : Observation c) (change : Map new c) : Observation new :=
  match observation with
  | .intro inside => .intro (fun site => inside (change.apply site))
  | .elim outside inside => .elim (fun site => outside (change.apply site)) (fun site => inside (change.apply site))

private def exterior {c : Presheaf.{0}} (formed : DependentGlue.Formation c) : Probe c :=
  formed.input.test.exposed

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {value : Section A}
  {cuts : Bool}

/-- Read the actual outer unglue and its leading inner introduction.
Conversions do not invent a new face for either native rule. -/
def observe :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {value : Section A} →
    NativeJudgement cuts scope value → Option (Observation c)
  | _, _, _, _, _, .glue formed _ _ _ => some (.intro (exterior formed))
  | _, _, _, _, _, .unglue formed operand =>
    match observe operand with
    | some (.intro inside) => some (.elim (exterior formed) inside)
    | _ => none
  | _, _, _, _, _, .substitute (change := change) _ _ child =>
    (observe child).map (fun found => found.pull change)
  | _, _, _, _, _, .convert _ _ child => observe child
  | _, _, _, _, _, _ => none

private theorem cast_observe {next : Section A} (proof : NativeJudgement cuts scope value) (same : value = next) :
    observe (same ▸ proof : NativeJudgement cuts scope next) = observe proof := by
  cases same
  rfl

private theorem pullIntro {new : Presheaf.{0}} {m : Nat} (target : Telescope new m)
    (formed : DependentGlue.Formation c) (change : Map new c)
    {base : Section formed.input.base} {part : Section formed.input.part}
    (fit : DependentGlue.Compatible formed.input base part)
    (baseProof : NativeJudgement false target (base.pull change))
    (partProof : NativeJudgement false (.face target (formed.input.face.pull change))
      (part.pull (formed.input.face.contextMap change))) :
    observe (NativeJudgement.pullGlue formed fit target change baseProof partProof) =
      some ((Observation.intro (exterior formed)).pull change) := by
  simp only [NativeJudgement.pullGlue, NativeJudgement.finish, cast_observe, observe]
  rfl

private theorem pullElim {new : Presheaf.{0}} {m : Nat} (target : Telescope new m)
    (formed : DependentGlue.Formation c) (change : Map new c)
    {member : Section formed.type} (body : NativeJudgement false target (member.pull change))
    {test : Probe c} (observed : observe body = some ((Observation.intro test).pull change)) :
    observe (NativeJudgement.pullUnglue formed target change body) =
      some ((Observation.elim (exterior formed) test).pull change) := by
  simp only [NativeJudgement.pullUnglue, NativeJudgement.finish, cast_observe, observe, NativeJudgement.localizeProof,
    observed, Observation.pull]
  rfl

theorem eliminateAlong_observe (proof : NativeJudgement false scope value) :
    ∀ {new : Presheaf.{0}} {m : Nat} (target : Telescope new m) (change : Map new c)
      {reading : Observation c}, observe proof = some reading →
      observe (proof.eliminateAlong target change) = some (reading.pull change) := by
  induction proof <;> intro new m target change reading observed <;> try contradiction
  case convert _ _ child recurse =>
    rw [NativeJudgement.eliminateAlong, cast_observe]
    exact recurse target change observed
  case glue formed whole side base part fit _ _ =>
    have same : Observation.intro (exterior formed) = reading := Option.some.inj observed
    subst reading
    exact pullIntro target formed change fit _ _
  case unglue formed member child recurse =>
    cases childSeen : observe child with
    | none => simp [observe, childSeen] at observed
    | some earlier =>
      cases earlier with
      | elim => simp [observe, childSeen] at observed
      | intro inside =>
        have same : Observation.elim (exterior formed) inside = reading :=
          Option.some.inj (by simpa only [observe, childSeen] using observed)
        subst reading
        exact pullElim target formed change _ (recurse target change childSeen)

theorem allowCuts_observe (proof : NativeJudgement false scope value) : observe proof.allowCuts = observe proof := by
  induction proof <;> simp_all only [NativeJudgement.allowCuts, observe] <;> contradiction

theorem normalize_observe (proof : NativeJudgement cuts scope value) (reading : Observation c)
    (observed : observe proof = some reading) : observe proof.normalizeCuts = some reading := by
  induction proof <;> try contradiction
  case convert _ _ child recurse => exact recurse reading observed
  case glue => exact observed
  case unglue formed member child recurse =>
    cases childSeen : observe child with
    | none => simp [observe, childSeen] at observed
    | some earlier =>
      cases earlier with
      | elim => simp [observe, childSeen] at observed
      | intro inside =>
        have same : Observation.elim (exterior formed) inside = reading :=
          Option.some.inj (by simpa only [observe, childSeen] using observed)
        subst reading
        simp only [NativeJudgement.normalizeCuts, observe, recurse _ childSeen]
  case substitute change _ _ child recurse =>
    cases childSeen : observe child with
    | none => simp [observe, childSeen] at observed
    | some old =>
      have same : old.pull change = reading :=
        Option.some.inj (by simpa only [observe, childSeen, Option.map_some] using observed)
      subst reading
      exact eliminateAlong_observe child.normalizeCuts _ change (recurse old childSeen)

section Source

variable {ctx : Lexical.SubstitutionContext}

private theorem chain_observe {body : NativeCutProof ctx.source} (chain : Chain ctx)
    {reading : Observation ctx.old} (observed : observe body.proof = some reading) :
    observe (chain.applyNative body).proof = some (reading.pull ctx.geometry.map) := by
  induction chain with
  | single ctx =>
    change (observe body.proof).map (fun found => found.pull ctx.geometry.map) = _
    rw [observed]
    rfl
  | @append old prior new m target decls written geometry ih =>
    change (observe (prior.applyNative body).proof).map (fun found => found.pull geometry.map) = _
    rw [ih observed]
    cases reading <;> rfl

private theorem compiled_observe (head : MixedGlueBeta.Head ctx.source) (chain : Chain ctx) :
    observe (head.compiled chain).proof =
      some ((Observation.elim (exterior head.formed) (exterior head.formed)).pull ctx.geometry.map) :=
  chain_observe chain rfl

private theorem pushed_observe (head : MixedGlueBeta.Head ctx.source) (chain : Chain ctx) :
    observe (head.pushed chain).proof =
      some ((Observation.elim (exterior head.formed) (exterior head.formed)).pull ctx.geometry.map) := by
  unfold MixedGlueBeta.Head.pushed
  rw [ofReading_normalReading]
  change observe (head.compiled chain).proof.normalizeCuts.allowCuts = _
  rw [allowCuts_observe]
  exact normalize_observe _ _ (compiled_observe head chain)

end Source

/-- A genuine mixed Glue root has the same effective Boolean face
test on the elimination and on the original introduction. -/
theorem requires_same_face {first next : NativeCutProof scope} (move : MixedGlueBeta.Root first next) :
    ∃ test, observe first.proof = some (.elim test test) := by
  cases move with
  | compiled head chain => exact ⟨_, compiled_observe head chain⟩
  | pushed head chain => exact ⟨_, pushed_observe head chain⟩

section Inspect

variable {proof : NativeJudgement true scope value}

/-- One actual disagreeing generalized site already refutes every
root of the mixed Glue family at this proof. -/
theorem reject_probe {outside inside : Probe c}
    (observed : observe proof = some (.elim outside inside)) {d : Nat} (site : c.At d)
    (different : outside site ≠ inside site) :
    ∀ other, ¬ Integrated.mixedGlueRoots.moves proof other := by
  intro other move
  obtain ⟨test, same⟩ := requires_same_face (first := pack proof) (next := pack other) move
  obtain ⟨left, right⟩ := Observation.elim.inj (Option.some.inj (observed.symm.trans same))
  exact different (congrArg (fun value : Probe c => value site) (left.trans right.symm))

def testsAgree (basis : FiniteGenerators c) (outside inside : Probe c) : Bool :=
  basis.sites.all fun site => outside site.2 == inside site.2

theorem testsAgree_exact (basis : FiniteGenerators c) (outside inside : Probe c) :
    testsAgree basis outside inside = true ↔ ∀ site ∈ basis.sites, outside site.2 = inside site.2 := by
  rw [testsAgree, List.all_eq_true]
  exact ⟨fun all site listed => beq_iff_eq.mp (all site listed),
    fun all site listed => beq_iff_eq.mpr (all site listed)⟩

private theorem reject_disagreement (basis : FiniteGenerators c) {outside inside : Probe c}
    (observed : observe proof = some (.elim outside inside))
    (mismatch : testsAgree basis outside inside ≠ true) :
    ∀ other, ¬ Integrated.mixedGlueRoots.moves proof other := by
  intro other move
  obtain ⟨test, same⟩ := requires_same_face (first := pack proof) (next := pack other) move
  obtain ⟨left, right⟩ := Observation.elim.inj (Option.some.inj (observed.symm.trans same))
  exact mismatch ((testsAgree_exact basis outside inside).mpr
    (fun site _ => congrArg (fun test : Probe c => test site.2) (left.trans right.symm)))

/-- An unequal sample rejects the exact mixed Glue family. Agreement
on the sampled sites leaves this query pending. -/
def inspect (basis : FiniteGenerators c) (proof : NativeJudgement true scope value) :
    Option (Inspection Integrated.mixedGlueRoots.moves proof) :=
  match seen : observe proof with
  | some (.elim outside inside) =>
    if agrees : testsAgree basis outside inside = true then none
    else some (.absent (reject_disagreement basis seen agrees))
  | _ => none

theorem inspect_mismatch (basis : FiniteGenerators c) {outside inside : Probe c}
    (observed : observe proof = some (.elim outside inside))
    (mismatch : testsAgree basis outside inside ≠ true) :
    inspect basis proof = some (.absent (reject_disagreement basis observed mismatch)) := by
  unfold inspect
  split
  · rename_i left right seen
    obtain ⟨sameLeft, sameRight⟩ := Observation.elim.inj (Option.some.inj (seen.symm.trans observed))
    subst left
    subst right
    rw [dite_eq_right mismatch]
  · rename_i impossible
    exact (impossible outside inside observed).elim

theorem inspect_pending_on_agreement (basis : FiniteGenerators c) {outside inside : Probe c}
    (observed : observe proof = some (.elim outside inside))
    (agrees : testsAgree basis outside inside = true) : inspect basis proof = none := by
  unfold inspect
  split
  · rename_i left right seen
    obtain ⟨sameLeft, sameRight⟩ := Observation.elim.inj (Option.some.inj (seen.symm.trans observed))
    subst left
    subst right
    rw [dite_eq_left agrees]
  · rfl

end Inspect

/-- Use exact negative face probes only when the original mixed Glue
consultation is unresolved. -/
def withNativeMixedGlue (bases : CoveringKan.Bases) (checks : LocalChecks) : LocalChecks :=
  {checks with mixedGlue := fun {_} {_} {site} {_} {_} proof eligible =>
    (checks.mixedGlue proof eligible).orElse fun _ =>
      match bases site with
      | none => none
      | some basis => inspect basis proof}

theorem withNativeMixedGlue_preserves (bases : CoveringKan.Bases) (checks : LocalChecks)
    (proof : NativeJudgement true scope value) (eligible : Integrated.Partial.mixedGlueHead proof = true)
    {reply : Inspection Integrated.mixedGlueRoots.moves proof} (known : checks.mixedGlue proof eligible = some reply) :
    (withNativeMixedGlue bases checks).mixedGlue proof eligible = some reply := by
  simp only [withNativeMixedGlue, known, Option.orElse_some]

theorem withNativeMixedGlue_rejects (bases : CoveringKan.Bases) (checks : LocalChecks)
    (proof : NativeJudgement true scope value) (eligible : Integrated.Partial.mixedGlueHead proof = true)
    (unanswered : checks.mixedGlue proof eligible = none)
    {basis : FiniteGenerators c} (provided : bases scope = some basis) {outside inside : Probe c}
    (observed : observe proof = some (.elim outside inside)) (mismatch : testsAgree basis outside inside ≠ true) :
    (withNativeMixedGlue bases checks).mixedGlue proof eligible =
      some (.absent (reject_disagreement basis observed mismatch)) := by
  simp only [withNativeMixedGlue, unanswered, Option.orElse_none, provided, inspect_mismatch basis observed mismatch]


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveMixedGlueInspection
