import CubicalSignatureBasedSourceReindex
import CubicalSignatureOutputValueReindex

namespace NatCubical.Glue.Sections.SignatureBasedSourceRecheck

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureIdentityCompiler SignatureSurface SignatureBasedJReplay
open SignatureBasedInputCharts (InputChartReindex)
open SignatureBasedSourceReindex (InputReindex values memberCoordinates)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput CompanionWithOutput readWithOutput readWithOutput_replay)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputValueReindex (ReadingReindex)
open BoundSides (CubeSub)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option hygiene false in
local notation "Inputs" => InputsWithOutput registry environment external full supplier Adapter output

set_option hygiene false in
local notation "JRead" => CheckedJWithOutput registry environment external full supplier Adapter output

set_option hygiene false in
local notation "BetaRead" => CheckedBetaWithOutput registry environment external full supplier Adapter output

set_option hygiene false in
local notation "Check" => SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output

variable {Γ Δ : Context.{u}} {locals : List (Value Γ)} {nextLocals : List (Value Δ)}
  {point motive method : SignatureCompleteTerms.Raw registry}

def betaValue (target : Inputs Γ locals point motive method) : Value Γ :=
  .core (Binding.beta target.motiveJudgement target.bodyExpr target.methodExpr)

/-- The actual point, opened motive and converted method determine a
beta reading with its own exact native output. -/
def betaOfInputs (target : Inputs Γ locals point motive method) :
    BetaRead locals point motive method (betaValue target) :=
  ⟨target, rfl⟩

theorem beta_rechecks (target : Inputs Γ locals point motive method) :
    Check Γ locals (.jBeta point motive method) = some (betaValue target) :=
  (jBeta_exactWithOutput registry environment external full supplier Adapter output).mpr ⟨betaOfInputs target⟩

section BetaComparison

variable {oldValue : Value Γ} (change : Map Δ Γ) (oldBeta : BetaRead locals point motive method oldValue)
  (target : Inputs Δ nextLocals point motive method) (reindexed : InputReindex change oldBeta.inputs target)

/-- Recheck the target beta and compare its actual line in the old
motive, including every mixed restriction of its value. -/
theorem beta_recheck_along :
    Check Δ nextLocals (.jBeta point motive method) = some (betaValue target) ∧
      ∀ {degree targetDegree : Nat} (parameter : Δ.At degree) (sub : CubeSub (degree + 1) targetDegree),
        (values reindexed.base _ _ reindexed.motive_codes).value.apply
          (target.motiveJudgement.family.family.total.restrict ((betaOfInputs target).line.value parameter) sub) =
          oldBeta.inputs.motiveJudgement.family.family.total.restrict (oldBeta.line.value (change.apply parameter)) sub :=
  ⟨beta_rechecks target, fun parameter sub =>
    SignatureBasedSourceReindex.beta_line_along change oldBeta (betaOfInputs target) reindexed parameter sub⟩

theorem beta_recheck_signed :
    Check Δ nextLocals (.jBeta point motive method) = some (betaValue target) ∧
      ∀ {degree : Nat} (parameter : Δ.At degree) (side : Bool),
        (values reindexed.base _ _ reindexed.motive_codes).value.apply
          (((betaOfInputs target).line.endpoint side).apply parameter) =
          (oldBeta.line.endpoint side).apply (change.apply parameter) :=
  ⟨beta_rechecks target, fun parameter side =>
    SignatureBasedSourceReindex.beta_signed_along change oldBeta (betaOfInputs target) reindexed parameter side⟩

end BetaComparison

section Reflexive

variable (target : Inputs Δ nextLocals point motive method)
  (reflexive : ∀ code : Map Δ russellUniverse.{u}, environment.localCompiler.identity.converts code code)

/-- The actual reflexive kernel is available at the target from its
native point, motive and method, with no separate endpoint or proof search. -/
def reflexiveOfInputs : CompanionWithOutput (betaOfInputs target) :=
  Classical.choice (CompanionWithOutput.available (betaOfInputs target) reflexive (fun _ => rfl))

theorem reflexive_rechecks :
    Check Δ nextLocals (.j point motive method point (.refl point)) = some (reflexiveOfInputs target reflexive).value :=
  (reflexiveOfInputs target reflexive).lexical_exact

variable {oldValue : Value Γ} (change : Map Δ Γ)
  (first : JRead locals point motive method point (.refl point) oldValue)
  (related : InputReindex change first.inputs target)

include first related in
/-- The target reflexive J is actually read and gives the original
member observation after the context map. -/
theorem reflexive_recheck_along :
    let next := reflexiveOfInputs target reflexive
    Check Δ nextLocals (.j point motive method point (.refl point)) = some next.value ∧
      next.value.eraseCore.bind memberCoordinates =
        (oldValue.eraseCore.bind memberCoordinates).map change.thenMap := by
  let next := reflexiveOfInputs target reflexive
  have transported : InputReindex change first.inputs next.checked.inputs := next.sameInputs.symm ▸ related
  exact ⟨reflexive_rechecks target reflexive,
    (SignatureBasedSourceReindex.j_reflexive_value_along change first next.checked transported).2⟩

end Reflexive

section Elimination

set_option hygiene false in
local notation "ReadCore" => coreReadWithOutput registry environment external full supplier Adapter output

variable {endpoint proof : SignatureCompleteTerms.Raw registry} {oldValue : Value Γ}
  (change : Map Δ Γ) (oldJ : JRead locals point motive method endpoint proof oldValue)
  (target : Inputs Δ nextLocals point motive method) (related : InputReindex change oldJ.inputs target)
  {reached proofValue : Synthesized Δ}

/-- Build the target elimination from the actual endpoint and proof
reads and their checked kernel result. -/
def jOfInputs
    (reachedRead : ReadCore Δ nextLocals endpoint = some reached)
    (proofRead : ReadCore Δ nextLocals proof = some proofValue)
    (kernel : KernelResult target.motiveJudgement)
    (kernelRead : kernelCheck environment.localCompiler.identity target.start target.binderRead
      target.motiveJudgement target.bodyExpr target.methodExpr reached proofValue = some kernel) :
    JRead nextLocals point motive method endpoint proof (.core kernel.output) :=
  ⟨target, reached, reachedRead, proofValue, proofRead, kernel, kernelRead, rfl⟩

/-- The target J reader succeeds from its actual core endpoint and
proof lookups and its target kernel check. The resulting source value
is compared in the common chart using the whole argument square. -/
theorem j_recheck_along
    (reachedRead : ReadCore Δ nextLocals endpoint = some reached)
    (proofRead : ReadCore Δ nextLocals proof = some proofValue)
    (kernel : KernelResult target.motiveJudgement)
    (kernelRead : kernelCheck environment.localCompiler.identity target.start target.binderRead
      target.motiveJudgement target.bodyExpr target.methodExpr reached proofValue = some kernel)
    (arguments : kernel.arguments.identity.thenMap related.base.basedMap =
      change.thenMap oldJ.kernel.arguments.identity) :
    Check Δ nextLocals (.j point motive method endpoint proof) = some (.core kernel.output) ∧
      target.motiveJudgement.atArguments kernel.arguments.identity =
        change.thenMap (oldJ.inputs.motiveJudgement.atArguments oldJ.kernel.arguments.identity) ∧
      (Value.core kernel.output).eraseCore.bind memberCoordinates =
        (oldValue.eraseCore.bind memberCoordinates).map change.thenMap := by
  let checked := jOfInputs target reachedRead proofRead kernel kernelRead
  exact ⟨(j_exactWithOutput registry environment external full supplier Adapter output).mpr ⟨checked⟩,
    SignatureBasedSourceReindex.j_value_along change oldJ checked related arguments⟩

end Elimination

section ChartComparison

set_option hygiene false in
local notation "ReadAt" => ReadingWithOutput environment external full supplier Adapter output
set_option hygiene false in
local notation "ReadCore" => coreReadWithOutput registry environment external full supplier Adapter output

variable {before after : State.{u} Value} {occurrence : Occurrence registry}
  {point motive method endpoint proof : SignatureCompleteTerms.Raw registry}

/-- An actual checked target of the original occurrence, with the
native chart relation on its whole result. -/
structure TargetRecheck (change : Map after.context before.context)
    (original : ReadAt before.locals occurrence) where
  reading : ReadAt after.locals occurrence
  comparison : ReadingReindex change original reading

namespace TargetRecheck

variable {change : Map after.context before.context}
  {original : ReadAt before.locals occurrence} (rechecked : TargetRecheck change original)

theorem replays :
    readWithOutput environment external full supplier Adapter output after.locals occurrence = some rechecked.reading :=
  readWithOutput_replay environment external full supplier Adapter output after.locals rechecked.reading

theorem lexical_replays :
    Check after.context after.locals occurrence.raw = some rechecked.reading.lexicalValue :=
  rechecked.reading.lexical_exact

end TargetRecheck

/-- The actual opened inputs suffice to recheck a beta occurrence.
The certificate uses native charts of the point, motive and method. -/
def recheckBeta (change : Map after.context before.context) {oldValue : Value before.context}
    (oldBeta : BetaRead before.locals point motive method oldValue)
    (target : Inputs after.context after.locals point motive method)
    (charts : InputChartReindex change oldBeta.inputs target) :
    TargetRecheck change (.computation oldBeta) :=
  ⟨.computation (betaOfInputs target), .computationChart oldBeta (betaOfInputs target) charts⟩

theorem recheckBeta_binderMap (change : Map after.context before.context) {oldValue : Value before.context}
    (oldBeta : BetaRead before.locals point motive method oldValue)
    (target : Inputs after.context after.locals point motive method)
    (charts : InputChartReindex change oldBeta.inputs target) :
    (recheckBeta change oldBeta target charts).comparison.binderMap = charts.base.basedMap :=
  rfl

/-- The target elimination is rechecked from its selected point,
motive, method, endpoint and proof. The entire argument square gives
the comparison of the two actual checked kernel readings. -/
def recheckJ (change : Map after.context before.context) {oldValue : Value before.context}
    (oldJ : JRead before.locals point motive method endpoint proof oldValue)
    (target : Inputs after.context after.locals point motive method)
    (charts : InputChartReindex change oldJ.inputs target)
    {reached proofValue : Synthesized after.context}
    (reachedRead : ReadCore after.context after.locals endpoint = some reached)
    (proofRead : ReadCore after.context after.locals proof = some proofValue)
    (kernel : KernelResult target.motiveJudgement)
    (kernelRead : kernelCheck environment.localCompiler.identity target.start target.binderRead
      target.motiveJudgement target.bodyExpr target.methodExpr reached proofValue = some kernel)
    (arguments : kernel.arguments.identity.thenMap charts.base.basedMap =
      change.thenMap oldJ.kernel.arguments.identity) :
    TargetRecheck change (.elimination oldJ) :=
  let checked := jOfInputs target reachedRead proofRead kernel kernelRead
  ⟨.elimination checked, .eliminationChart oldJ checked charts arguments⟩

/-- A reflexive occurrence needs no independent endpoint, proof or
argument-square obligation. Its two actual kernel arguments are
the canonical reflexivities of the selected pointed binders. -/
def recheckReflexive (change : Map after.context before.context) {oldValue : Value before.context}
    (oldJ : JRead before.locals point motive method point (.refl point) oldValue)
    (target : Inputs after.context after.locals point motive method)
    (charts : InputChartReindex change oldJ.inputs target)
    (reflexive : ∀ code : Map after.context russellUniverse.{u}, environment.localCompiler.identity.converts code code) :
    TargetRecheck change (.elimination oldJ) := by
  let checked := (reflexiveOfInputs target reflexive)
  let moved : InputChartReindex change oldJ.inputs checked.checked.inputs := checked.sameInputs.symm ▸ charts
  refine ⟨checked.reading, .eliminationChart oldJ checked.checked moved ?_⟩
  rw [oldJ.reflexive_arguments (fun _ => rfl), checked.canonical]
  exact Map.equal_of_apply_eq moved.base.refl

/-- The generated companion uses the same opening and method charts
as its checked beta occurrence at each end of the base change. -/
def recheckCompanion (change : Map after.context before.context) {oldValue : Value before.context}
    (oldBeta : BetaRead before.locals point motive method oldValue) (companion : CompanionWithOutput oldBeta)
    (target : Inputs after.context after.locals point motive method)
    (charts : InputChartReindex change oldBeta.inputs target)
    (reflexive : ∀ code : Map after.context russellUniverse.{u}, environment.localCompiler.identity.converts code code) :
    TargetRecheck change companion.reading :=
  recheckReflexive change companion.checked target (companion.sameInputs.symm ▸ charts) reflexive

end ChartComparison

end
end NatCubical.Glue.Sections.SignatureBasedSourceRecheck
