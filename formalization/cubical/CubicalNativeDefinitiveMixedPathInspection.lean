import CubicalNativeUnifiedMixedPathEndpoint
import CubicalNativeIntegratedPartialNormalization
import CubicalNativeUnifiedCoveringKan

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveMixedPathInspection

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open DependentPaths (Interval endpointPosition)
open NativeCutProof (ofReading ofReading_normalReading)
open NativeCutProof.NatNormalization
open NestedKanFull (Chain)
open NativeJudgement.StepSearch (Inspection)
open Integrated.Partial (LocalChecks)

set_option maxHeartbeats 700000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {value : Section A}
  {cuts : Bool}

/-- Read the actual current map of a leading Path application. A
literal substitution composes its actual map and a conversion just
reannotates the same coordinate. -/
def position :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {value : Section A} →
    NativeJudgement cuts scope value → Option (Map c Interval)
  | _, _, _, _, _, .pathApply _ _ _ current => some current
  | _, _, _, _, _, .substitute (change := change) _ _ child =>
    (position child).map (change.thenMap ·)
  | _, _, _, _, _, .convert _ _ child => position child
  | _, _, _, _, _, _ => none

private theorem cast_position {next : Section A} (proof : NativeJudgement cuts scope value) (same : value = next) :
    position (same ▸ proof : NativeJudgement cuts scope next) = position proof := by
  cases same
  rfl

private theorem finish_position {new : Presheaf.{0}} {m : Nat} {target : Telescope new m}
    {B : Small new} {map : Map new c} (frame : Comparison B A map) (form : Derivation c A)
    {current : Section B} (built : NativeJudgement false target current)
    (agrees : Section.Compares frame value current) :
    position (NativeJudgement.finish frame form built agrees) = position built := by
  simp only [NativeJudgement.finish, cast_position, position]

private theorem pullApply_position {lineContext : Presheaf.{0}} {family : Small lineContext}
    (form : Derivation lineContext family) (line : PathLine c family.family.projection) (atOld : Map c Interval)
    {old : Section (line.fibrant family.kan)}
    {new : Presheaf.{0}} {m : Nat} (target : Telescope new m) (change : Map new c)
    (body : NativeJudgement false target (old.pull change)) :
    position (NativeJudgement.pullPathApply form line atOld target change body) = some (change.thenMap atOld) := by
  simp only [NativeJudgement.pullPathApply, NativeJudgement.finish, cast_position, position]

/-- The actual coordinate is functorial when the structural cut
eliminator moves a leading Path application. -/
theorem eliminateAlong_position (proof : NativeJudgement false scope value) :
    ∀ {new : Presheaf.{0}} {m : Nat} (target : Telescope new m) (change : Map new c)
      {current : Map c Interval}, position proof = some current →
      position (proof.eliminateAlong target change) = some (change.thenMap current) := by
  induction proof <;> intro new m target change current observed <;> try contradiction
  case convert _ _ child recurse =>
    rw [NativeJudgement.eliminateAlong, cast_position]
    exact recurse target change observed
  case pathApply _ _ _ atOld _ =>
    have same : atOld = current := Option.some.inj observed
    subst current
    exact pullApply_position _ _ _ _ _ _

theorem allowCuts_position (proof : NativeJudgement false scope value) :
    position proof.allowCuts = position proof := by
  induction proof <;> simp_all only [NativeJudgement.allowCuts, position] <;> contradiction

theorem normalize_position (proof : NativeJudgement cuts scope value) (current : Map c Interval)
    (observed : position proof = some current) : position proof.normalizeCuts = some current := by
  induction proof <;> try contradiction
  case convert _ _ _ recurse => exact recurse current observed
  case pathApply => exact observed
  case substitute change _ _ child recurse =>
    cases childRead : position child with
    | none =>
      simp only [position, childRead, Option.map_none] at observed
      contradiction
    | some before =>
      have maps : change.thenMap before = current := by
        exact Option.some.inj (by simpa only [position, childRead, Option.map_some] using observed)
      rw [← maps]
      exact eliminateAlong_position child.normalizeCuts _ change (recurse before childRead)

section Chain

variable {ctx : Lexical.SubstitutionContext}

private theorem chain_position {body : NativeCutProof ctx.source} (chain : Chain ctx)
    {atSource : Map ctx.old Interval} (observed : position body.proof = some atSource) :
    position (chain.applyNative body).proof = some (ctx.geometry.map.thenMap atSource) := by
  induction chain with
  | single ctx =>
    change (position body.proof).map (ctx.geometry.map.thenMap ·) = _
    rw [observed]
    rfl
  | @append old prior new m target decls written geometry recurse =>
    change (position (prior.applyNative body).proof).map (geometry.map.thenMap ·) = _
    rw [recurse observed]
    apply congrArg some
    exact Map.equal_of_apply_eq (fun _ => rfl)

theorem compiled_position (head : MixedPathEndpoint.Head ctx.source) (chain : Chain ctx) :
    position (head.compiled chain).proof = some (ctx.geometry.map.thenMap head.position) :=
  chain_position chain rfl

theorem pushed_position (head : MixedPathEndpoint.Head ctx.source) (chain : Chain ctx) :
    position (head.pushed chain).proof = some (ctx.geometry.map.thenMap head.position) := by
  unfold MixedPathEndpoint.Head.pushed
  rw [ofReading_normalReading]
  change position (head.compiled chain).proof.normalizeCuts.allowCuts = _
  rw [allowCuts_position]
  exact normalize_position _ _ (compiled_position head chain)

end Chain

/-- Every root of the mixed endpoint family forces the actual observed
coordinate to be a global endpoint, on either literal or pushed proofs. -/
theorem requires_endpoint {first next : NativeCutProof scope} (move : MixedPathEndpoint.Root first next) :
    ∃ side, position first.proof = some (endpointPosition c side) := by
  cases move with
  | compiled head chain side selected => exact ⟨side, (compiled_position head chain).trans (congrArg some selected)⟩
  | pushed head chain side selected => exact ⟨side, (pushed_position head chain).trans (congrArg some selected)⟩

section Decide

inductive Decision (proof : NativeJudgement true scope value) where
  | endpoint (side : Bool) (selected : position proof = some (endpointPosition c side))
  | absent (noEnd : ∀ side, position proof ≠ some (endpointPosition c side))

/-- Decide whether either sign is globally full at the actually observed
current coordinate. -/
def decide (basis : FiniteGenerators c) (proof : NativeJudgement true scope value) : Decision proof :=
  match read : position proof with
  | none => .absent fun side atEnd => by rw [read] at atEnd; contradiction
  | some current =>
    if lower : compareIntervalMaps basis current (endpointPosition c false) = true then
      .endpoint false (read.trans (congrArg some ((compareIntervalMaps_exact basis _ _).mp lower)))
    else if upper : compareIntervalMaps basis current (endpointPosition c true) = true then
      .endpoint true (read.trans (congrArg some ((compareIntervalMaps_exact basis _ _).mp upper)))
    else .absent fun side atEnd => by
      have selected := Option.some.inj (read.symm.trans atEnd)
      cases side
      · exact lower ((compareIntervalMaps_exact basis _ _).mpr selected)
      · exact upper ((compareIntervalMaps_exact basis _ _).mpr selected)

def Decision.selected {proof : NativeJudgement true scope value} :
    Decision proof → Option {side // position proof = some (endpointPosition c side)}
  | .endpoint side atEnd => some ⟨side, atEnd⟩
  | .absent _ => none

theorem Decision.selected_iff {proof : NativeJudgement true scope value} (answer : Decision proof) :
    answer.selected.isSome = true ↔ ∃ side, position proof = some (endpointPosition c side) := by
  cases answer with
  | endpoint side atEnd => exact ⟨fun _ => ⟨side, atEnd⟩, fun _ => rfl⟩
  | absent denied => exact ⟨fun impossible => by contradiction, fun ⟨side, atEnd⟩ => (denied side atEnd).elim⟩

/-- A native open position excludes the entire mixed endpoint family.
An endpoint observation awaits a positive checked declaration. -/
def inspect (basis : FiniteGenerators c) (proof : NativeJudgement true scope value) :
    Option (Inspection Integrated.mixedPathRoots.moves proof) :=
  match decide basis proof with
  | .endpoint _ _ => none
  | .absent denied => some (.absent fun other step => by
    obtain ⟨side, selected⟩ := requires_endpoint (first := pack proof) (next := pack other) step
    exact denied side selected)

theorem inspect_iff (basis : FiniteGenerators c) (proof : NativeJudgement true scope value) :
    (inspect basis proof).isSome = true ↔ ∀ side, position proof ≠ some (endpointPosition c side) := by
  unfold inspect
  cases decide basis proof with
  | endpoint side selected =>
    exact ⟨fun impossible => by contradiction, fun denied => (denied side selected).elim⟩
  | absent denied => exact ⟨fun _ => denied, fun _ => rfl⟩

theorem inspect_pending_atEndpoint (basis : FiniteGenerators c) (proof : NativeJudgement true scope value)
    (side : Bool) (selected : position proof = some (endpointPosition c side)) : inspect basis proof = none := by
  unfold inspect
  cases decide basis proof with
  | endpoint => rfl
  | absent denied => exact (denied side selected).elim

end Decide

section Source

variable {ctx : Lexical.SubstitutionContext} (head : MixedPathEndpoint.Head ctx.source) (chain : Chain ctx)
  (basis : FiniteGenerators ctx.new)

def compiledChoice : Option {next // MixedPathEndpoint.Root (head.compiled chain) next} :=
  (decide basis (head.compiled chain).proof).selected.map fun result =>
    let side := result.val
    have selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side :=
      Option.some.inj ((compiled_position head chain).symm.trans result.property)
    let target := head.reduct (ctx := ctx) chain side selected
    have move : MixedPathEndpoint.Root (head.compiled chain) target :=
      MixedPathEndpoint.Root.compiled (ctx := ctx) head chain side selected
    ⟨target, move⟩

def pushedChoice : Option {next // MixedPathEndpoint.Root (head.pushed chain) next} :=
  (decide basis (head.pushed chain).proof).selected.map fun result =>
    let side := result.val
    have selected : ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side :=
      Option.some.inj ((pushed_position head chain).symm.trans result.property)
    let target := head.reduct (ctx := ctx) chain side selected
    have move : MixedPathEndpoint.Root (head.pushed chain) target :=
      MixedPathEndpoint.Root.pushed (ctx := ctx) head chain side selected
    ⟨target, move⟩

theorem compiledChoice_iff :
    (compiledChoice head chain basis).isSome = true ↔
      ∃ side, ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side := by
  rw [compiledChoice, Option.isSome_map, Decision.selected_iff, compiled_position]
  exact ⟨fun ⟨side, equal⟩ => ⟨side, Option.some.inj equal⟩, fun ⟨side, equal⟩ => ⟨side, congrArg some equal⟩⟩

theorem pushedChoice_iff :
    (pushedChoice head chain basis).isSome = true ↔
      ∃ side, ctx.geometry.map.thenMap head.position = endpointPosition ctx.new side := by
  rw [pushedChoice, Option.isSome_map, Decision.selected_iff, pushed_position]
  exact ⟨fun ⟨side, equal⟩ => ⟨side, Option.some.inj equal⟩, fun ⟨side, equal⟩ => ⟨side, congrArg some equal⟩⟩

end Source

/-- Fill the missing mixed-Path family query using finite probes of its
current actual scope. Existing answers retain priority. -/
def withNativeMixedPath (bases : CoveringKan.Bases) (checks : LocalChecks) : LocalChecks :=
  {checks with mixedPath := fun {_} {_} {site} {_} {_} proof eligible =>
    (checks.mixedPath proof eligible).orElse fun _ =>
      match bases site with
      | none => none
      | some basis => inspect basis proof}

theorem withNativeMixedPath_preserves (bases : CoveringKan.Bases) (checks : LocalChecks)
    (proof : NativeJudgement true scope value) (eligible : Integrated.Partial.mixedPathHead proof = true)
    {reply : Inspection Integrated.mixedPathRoots.moves proof} (known : checks.mixedPath proof eligible = some reply) :
    (withNativeMixedPath bases checks).mixedPath proof eligible = some reply := by
  simp only [withNativeMixedPath, known, Option.orElse_some]

theorem withNativeMixedPath_rejects (bases : CoveringKan.Bases) (checks : LocalChecks)
    (proof : NativeJudgement true scope value) (eligible : Integrated.Partial.mixedPathHead proof = true)
    (unanswered : checks.mixedPath proof eligible = none)
    {basis : FiniteGenerators c} (provided : bases scope = some basis)
    (away : ∀ side, position proof ≠ some (endpointPosition c side)) :
    ∃ denied, (withNativeMixedPath bases checks).mixedPath proof eligible = some (.absent denied) := by
  simp only [withNativeMixedPath, unanswered, Option.orElse_none, provided]
  unfold inspect
  cases decide basis proof with
  | endpoint side selected => exact (away side selected).elim
  | absent denied =>
    refine ⟨fun other step => ?_, rfl⟩
    obtain ⟨side, selected⟩ := requires_endpoint (first := pack proof) (next := pack other) step
    exact denied side selected


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveMixedPathInspection
