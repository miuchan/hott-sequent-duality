import CubicalSignatureBasedInputCharts
import CubicalSignatureComputedSourceReindex
import CubicalSignatureOutputRequestReindex

namespace NatCubical.Glue.Sections.SignatureOutputValueReindex

open BasedIdentity (PointedMap)
open BoundSides (CubeSub)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureBasedInputCharts (InputChartReindex identity_arguments identity_basedMap)
open SignatureBasedJReplay (CheckedJWithOutput CheckedBetaWithOutput)
open SignatureBasedSourceReindex (InputReindex values)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput CompanionWithOutput)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputInferredSites (Request)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {before after : State.{u} Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier Adapter output

set_option hygiene false in
local notation "JAt" => CheckedJWithOutput registry environment external full supplier Adapter output

set_option hygiene false in
local notation "BetaAt" => CheckedBetaWithOutput registry environment external full supplier Adapter output

/-- Compare actual reads at one occurrence through their native
binder, motive and method charts. Elimination also compares the
complete native argument, including the path supplied to J. -/
inductive ReadingReindex (change : Map after.context before.context) :
    ∀ {occurrence : Occurrence registry}, ReadingAt before.locals occurrence →
      ReadingAt after.locals occurrence → Type (max m (u+2)) where
  | eliminationChart {point motive method endpoint proof : SignatureCompleteTerms.Raw registry}
      {oldValue : Value before.context} {nextValue : Value after.context}
      (old : JAt before.locals point motive method endpoint proof oldValue)
      (next : JAt after.locals point motive method endpoint proof nextValue)
      (inputs : InputChartReindex change old.inputs next.inputs)
      (arguments : next.kernel.arguments.identity.thenMap inputs.base.basedMap =
        change.thenMap old.kernel.arguments.identity) :
      ReadingReindex change (.elimination old) (.elimination next)
  | computationChart {point motive method : SignatureCompleteTerms.Raw registry}
      {oldValue : Value before.context} {nextValue : Value after.context}
      (old : BetaAt before.locals point motive method oldValue)
      (next : BetaAt after.locals point motive method nextValue)
      (inputs : InputChartReindex change old.inputs next.inputs) :
      ReadingReindex change (.computation old) (.computation next)

namespace ReadingReindex

/-- The original literal-input transport induces the same native
chart comparison. -/
def elimination {change : Map after.context before.context}
    {point motive method endpoint proof : SignatureCompleteTerms.Raw registry}
    {oldValue : Value before.context} {nextValue : Value after.context}
    (old : JAt before.locals point motive method endpoint proof oldValue)
    (next : JAt after.locals point motive method endpoint proof nextValue)
    (inputs : InputReindex change old.inputs next.inputs)
    (arguments : next.kernel.arguments.identity.thenMap inputs.base.basedMap =
      change.thenMap old.kernel.arguments.identity) :
    ReadingReindex change (.elimination old) (.elimination next) :=
  .eliminationChart old next (.ofInputReindex inputs) arguments

def computation {change : Map after.context before.context}
    {point motive method : SignatureCompleteTerms.Raw registry}
    {oldValue : Value before.context} {nextValue : Value after.context}
    (old : BetaAt before.locals point motive method oldValue)
    (next : BetaAt after.locals point motive method nextValue)
    (inputs : InputReindex change old.inputs next.inputs) :
    ReadingReindex change (.computation old) (.computation next) :=
  .computationChart old next (.ofInputReindex inputs)

/-- Identity comparison works for the actual derivation recorded by
the native checker. -/
def identity {occurrence : Occurrence registry} (reading : ReadingAt before.locals occurrence) :
    ReadingReindex (Map.identityMap before.context) reading reading := by
  cases reading with
  | elimination checked =>
    exact .eliminationChart checked checked (.identity checked.inputs)
      (identity_arguments checked.inputs.binder checked.kernel.arguments.identity)
  | computation checked =>
    exact .computationChart checked checked (.identity checked.inputs)


variable {change : Map after.context before.context} {occurrence : Occurrence registry}
  {sourceReading : ReadingAt before.locals occurrence} {targetReading : ReadingAt after.locals occurrence}
  (comparison : ReadingReindex change sourceReading targetReading)

def base : PointedMap targetReading.binder.pointed sourceReading.binder.pointed change := by
  cases comparison with
  | eliminationChart _ _ inputs _ => exact inputs.base
  | computationChart _ _ inputs => exact inputs.base

abbrev binderMap : Map targetReading.binder.scope sourceReading.binder.scope :=
  comparison.base.basedMap

theorem identity_binderMap (reading : ReadingAt before.locals occurrence) :
    (identity reading).binderMap = Map.identityMap reading.binder.scope := by
  cases reading with
  | elimination checked => exact identity_basedMap checked.inputs.binder
  | computation checked => exact identity_basedMap checked.inputs.binder

theorem motive_codes : comparison.binderMap.thenMap sourceReading.motive.code = targetReading.motive.code := by
  cases comparison with
  | eliminationChart _ _ inputs _ => exact inputs.motive_codes
  | computationChart _ _ inputs => exact inputs.motive_codes

/-- Evaluate in the old named sort using the actual motive
projection. The source value uses the image of the target sample. -/
theorem evaluate_projected {carrier : Presheaf.{m}}
    (prior : Map sourceReading.target carrier) {degree : Nat} (parameter : after.context.At degree) :
    targetReading.evaluate ((values comparison.base _ _ comparison.motive_codes).value.thenMap prior) parameter =
      sourceReading.evaluate prior (change.apply parameter) := by
  cases comparison with
  | eliminationChart old next inputs arguments =>
    exact SignatureComputedSourceReindex.elimination_along inputs.base _ _ inputs.motive_codes
      inputs.motive_methods prior _ rfl old.kernel next.kernel arguments parameter
  | computationChart old next inputs =>
    exact SignatureComputedSourceReindex.computation_along inputs.base _ _ inputs.motive_codes
      inputs.motive_methods prior _ rfl old.inputs.bodyExpr old.inputs.methodExpr next.inputs.bodyExpr next.inputs.methodExpr parameter

end ReadingReindex

section Pullback

variable {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {X : Diagram.{m,m,m} J}
  {change : Map after.context before.context} {occurrence : Occurrence registry}
  {sourceReading : ReadingAt before.locals occurrence} {targetReading : ReadingAt after.locals occurrence}
  (comparison : ReadingReindex change sourceReading targetReading)
  {source : Request sorts X VarLabel before sourceReading}
  {target : Request sorts X VarLabel after targetReading} {old : source.Checked}
  (data : Request.Pullback source target old change comparison.binderMap)

/-- The transported catalogue projection agrees with the actual
pointed-motive comparison in the old named result sort. -/
theorem interpretation_along :
    HEq data.checked.interpretation
      ((values comparison.base sourceReading.motive targetReading.motive comparison.motive_codes).value.thenMap
        old.interpretation) := by
  let mapType (view : Fibrant.{u+1,u} targetReading.binder.scope) :=
    Map view.family.total (X.carrier old.site.resultSort)
  let projection := (sourceReading.motive.family.family.reindexFamilyMap comparison.binderMap).value.thenMap old.interpretation
  have canonical := Russell.decodeFibrant_reindex sourceReading.motive.code comparison.binderMap
  have renamed := congrArg Russell.decodeFibrant comparison.motive_codes
  have square := SignatureComputedSourceReindex.interpretation_square comparison.base sourceReading.motive
    targetReading.motive comparison.motive_codes old.interpretation
  exact data.interpret_exact.trans
    ((cast_heq (congrArg mapType canonical) projection).trans
      ((cast_heq (congrArg mapType (canonical.trans renamed)) projection).symm.trans (heq_of_eq square)))

private theorem evaluate_cast {first next : Presheaf.{m}} (carrier : next = first) {a b : Nat} (degree : b = a)
    (current : Map targetReading.target next) (projected : Map targetReading.target first)
    (same : HEq current projected) (parameter : after.context.At b) :
    HEq (targetReading.evaluate current parameter) (targetReading.evaluate projected (degree ▸ parameter)) := by
  cases carrier
  cases degree
  cases eq_of_heq same
  rfl

/-- Replaying the request preserves the actual cube supplied to the
native batch. Only the underlying typed readings and their charts
are compared before evaluation. -/
theorem evaluated_along :
    HEq (targetReading.evaluate data.checked.interpretation data.checked.site.parameter.2)
      (sourceReading.evaluate old.interpretation old.site.parameter.2) := by
  have sameSort := congrArg X.carrier data.sort_exact
  let projection := (values comparison.base _ _ comparison.motive_codes).value.thenMap old.interpretation
  let sample : after.context.At source.parameter.1 := data.grade ▸ data.checked.site.parameter.2
  have casted := evaluate_cast (targetReading := targetReading) sameSort data.grade
    data.checked.interpretation projection (interpretation_along comparison data) data.checked.site.parameter.2
  have computed := comparison.evaluate_projected old.interpretation sample
  have sampleExact := congrArg (sourceReading.evaluate old.interpretation) data.sample_exact
  exact casted.trans (heq_of_eq (computed.trans sampleExact))

end Pullback

section Companions

variable {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {X : Diagram.{m,m,m} J}
  {change : Map after.context before.context}
  {point motive method : SignatureCompleteTerms.Raw registry}
  {oldValue : Value before.context} {nextValue : Value after.context}
  (oldBeta : BetaAt before.locals point motive method oldValue)
  (nextBeta : BetaAt after.locals point motive method nextValue)
  {source : Request sorts X VarLabel before (.computation oldBeta)}
  {target : Request sorts X VarLabel after (.computation nextBeta)}
  {old : source.Checked}

private theorem restrict_cast {first next : Presheaf.{m}} (carrier : next = first) {a b : Nat} (degree : b = a)
    {current : next.At (b + 1)} {prior : first.At (a + 1)} (same : HEq current prior) (side : Bool) :
    HEq (next.restrict current (CubeSub.close side)) (first.restrict prior (CubeSub.close side)) := by
  cases carrier
  cases degree
  cases eq_of_heq same
  rfl

section Charts

variable (charts : InputChartReindex change oldBeta.inputs nextBeta.inputs)
  (data : Request.Pullback source target old change
    (ReadingReindex.computationChart oldBeta nextBeta charts).binderMap)

theorem beta_signed_evaluated_along_chart (side : Bool) :
    HEq ((X.carrier data.checked.site.resultSort).restrict
      ((ReadingWithOutput.computation nextBeta).evaluate data.checked.interpretation data.checked.site.parameter.2)
      (CubeSub.close side))
    ((X.carrier old.site.resultSort).restrict
      ((ReadingWithOutput.computation oldBeta).evaluate old.interpretation old.site.parameter.2) (CubeSub.close side)) :=
  restrict_cast (congrArg X.carrier data.sort_exact) data.grade
    (evaluated_along (ReadingReindex.computationChart oldBeta nextBeta charts) data) side

/-- The generated companions use the very same samples and catalogue
projections as their beta rows. The already rechecked signed face
therefore gives exact replay of the companion value. -/
theorem companion_evaluated_along_chart
    (oldCompanion : CompanionWithOutput oldBeta) (nextCompanion : CompanionWithOutput nextBeta) :
    HEq (nextCompanion.reading.evaluate (nextCompanion.companionInterpretation data.checked.interpretation)
      data.checked.site.parameter.2)
      (oldCompanion.reading.evaluate (oldCompanion.companionInterpretation old.interpretation) old.site.parameter.2) := by
  have before := (oldCompanion.evaluated_faces old.interpretation old.site.parameter.2).1
  have after := (nextCompanion.evaluated_faces data.checked.interpretation data.checked.site.parameter.2).1
  exact (heq_of_eq after).symm.trans
    ((beta_signed_evaluated_along_chart oldBeta nextBeta charts data false).trans (heq_of_eq before))

end Charts

section Literal

variable (inputs : InputReindex change oldBeta.inputs nextBeta.inputs)
  (data : Request.Pullback source target old change (ReadingReindex.computation oldBeta nextBeta inputs).binderMap)

theorem beta_signed_evaluated_along (side : Bool) :
    HEq ((X.carrier data.checked.site.resultSort).restrict
      ((ReadingWithOutput.computation nextBeta).evaluate data.checked.interpretation data.checked.site.parameter.2)
      (CubeSub.close side))
    ((X.carrier old.site.resultSort).restrict
      ((ReadingWithOutput.computation oldBeta).evaluate old.interpretation old.site.parameter.2) (CubeSub.close side)) :=
  beta_signed_evaluated_along_chart oldBeta nextBeta (.ofInputReindex inputs) data side

theorem companion_evaluated_along
    (oldCompanion : CompanionWithOutput oldBeta) (nextCompanion : CompanionWithOutput nextBeta) :
    HEq (nextCompanion.reading.evaluate (nextCompanion.companionInterpretation data.checked.interpretation)
      data.checked.site.parameter.2)
      (oldCompanion.reading.evaluate (oldCompanion.companionInterpretation old.interpretation) old.site.parameter.2) :=
  companion_evaluated_along_chart oldBeta nextBeta (.ofInputReindex inputs) data oldCompanion nextCompanion

end Literal

end Companions

end
end NatCubical.Glue.Sections.SignatureOutputValueReindex
