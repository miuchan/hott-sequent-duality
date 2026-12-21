import CubicalSignatureOperationalClosureReplay
import CubicalSignatureFormedSmallExternalApplyReplay
import CubicalSignaturePositiveClosureCoverage
import CubicalSignatureExternalClosureCoverage
import CubicalSignatureFormedMethodCaptureReplay

namespace NatCubical.Glue.Sections.SignatureOperationalClosureNaturality

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureIntrinsicBoundaries (Realizes)
open SignatureLexicalBoundaryLowering (Denotes)
open SignatureConstructorApplications (UnarySection)
open SignatureSymbolicClosures (Template Closure ExternalSection SmallExternalSection nativeSmallApply)
open SignatureOperationalClosureReplay (OperationalInterprets interprets_iff)
open SignatureFormedValueReplay (ValueChart CoreChart coreReads)
open SignatureFormedSmallExternalApplyReplay (ProductReplay TokenReplay)
open SignatureMovingExternalApplicationReplay (ArgumentReplay)
open SignaturePositiveClosureCoverage (ObservedArgumentDescent positiveApply_reflect)
open SignatureExternalClosureCoverage (LargeArgumentReflection TokenReflection large_cover small_cover_of_section)
open SignatureFormedMethodCaptureReplay (carryClosure)
open SignatureUnifiedSurface (InfinitaryEnvironment)

universe m u

noncomputable section

section Shapes

variable {Γ Δ : Context.{u}} {change : Map Δ Γ} {shifted : Value Δ}

private theorem positive_shape (old : UnarySection Γ) (chart : ValueChart change old.value shifted) :
    ∃ next : UnarySection Δ, shifted = next.value := by
  cases old
  cases chart with
  | bound history =>
    cases history with
    | @along X Y first next prior later change firstTerm nextTerm firstAt nextAt formation parameters named =>
      cases formation
      exact ⟨⟨Y, later, _, _, nextTerm, nextAt⟩, rfl⟩

private theorem external_shape (old : ExternalSection Γ) (chart : ValueChart change old.value shifted) :
    ∃ next : ExternalSection Δ, shifted = next.value := by
  cases old
  cases chart with
  | bound history =>
    cases history with
    | @along X Y first next prior later change firstTerm nextTerm firstAt nextAt formation parameters named =>
      cases formation
      exact ⟨⟨Y, later, _, _, nextTerm, nextAt⟩, rfl⟩

private theorem small_shape {source target : SignatureExternalProducts.Host.{u}}
    (products : ProductReplay source target change) (old : SmallExternalSection source Γ)
    (chart : ValueChart change old.native shifted) :
    ∃ next : SmallExternalSection target Δ, shifted = next.native := by
  obtain ⟨_, erased, observed⟩ := coreReads.erase chart _ old.erased
  cases observed with
  | member member =>
    obtain ⟨next, selected, _⟩ := products member.code_exact old.resolves
    exact ⟨⟨_, _, shifted, erased, next, selected⟩, rfl⟩

end Shapes

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table)
  {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (source target : InfinitaryEnvironment.{m,u} domains rows)
  (oldExternal nextExternal : SignatureExternalProducts.Host.{u}) {Γ Δ : Context.{u}} (change : Map Δ Γ)

/-- Forward observation at the actual erased native values. -/
def ObservationsAt : Prop :=
  ∀ {i : J.Obj} {d : Nat} {cube : (Y.carrier i).At d} {first shifted},
    CoreChart change first shifted → (source.host Γ).operand first cube → (target.host Δ).operand shifted cube

/-- The application premises are about successful target reads. They
recover actual earlier calls and compare the literal native results. -/
structure Coverage : Prop where
  observations : ObservationsAt header source target change
  products : ProductReplay oldExternal nextExternal change
  positive : ∀ {first shifted : Value _}, ValueChart change first shifted →
    ∀ {argument result : Value Δ} {i : J.Obj} {d : Nat} {cube : (Y.carrier i).At d},
      Denotes header target argument cube →
      Value.positiveApply target.localCompiler.identity shifted argument = some result →
      ∃ oldArgument oldResult : Value Γ,
        Value.positiveApply source.localCompiler.identity first oldArgument = some oldResult ∧
          Denotes header source oldArgument cube ∧ ValueChart change oldResult result
  large : ∀ {first shifted : Value _}, ValueChart change first shifted → ∀ (token : Nat) {result : Value Δ},
    Value.externalLargeApply nextExternal shifted token = some result →
      ∃ oldResult, Value.externalLargeApply oldExternal first token = some oldResult ∧ ValueChart change oldResult result
  small : ∀ (first : SmallExternalSection oldExternal Γ) {shifted : Value Δ},
    ValueChart change first.native shifted → ∀ (token : Nat) {result : Value Δ},
      nativeSmallApply nextExternal shifted token = some result →
        ∃ oldResult, nativeSmallApply oldExternal first.native token = some oldResult ∧ ValueChart change oldResult result

/-- Native member descent and reflection of the selected external
argument queries supply all three actual application comparisons. -/
theorem Coverage.of_native
    (observations : ObservationsAt header source target change)
    (products : ProductReplay oldExternal nextExternal change)
    (reflexive : ∀ code : Map Γ russellUniverse.{u}, source.localCompiler.identity.converts code code)
    (descends : ObservedArgumentDescent header source target change)
    (forwards : ArgumentReplay change oldExternal nextExternal)
    (reflects : LargeArgumentReflection change oldExternal nextExternal) :
    Coverage header source target oldExternal nextExternal change where
  observations := observations
  products := products
  positive := by
    intro first shifted chart argument result i d cube observed applied
    exact positiveApply_reflect header source target change reflexive descends chart applied observed
  large := by
    intro first shifted chart token result applied
    exact large_cover change oldExternal nextExternal forwards reflects chart token applied
  small := by
    intro first shifted chart token result applied
    exact small_cover_of_section change oldExternal nextExternal products (TokenReplay.of_large oldExternal nextExternal change forwards)
      (TokenReflection.of_large change oldExternal nextExternal reflects) first chart token applied

theorem denotes_along (observations : ObservationsAt header source target change)
    {i : J.Obj} {d : Nat} {cube : (Y.carrier i).At d} {first : Value Γ} {shifted : Value Δ}
    (chart : ValueChart change first shifted) (denoted : Denotes header source first cube) :
    Denotes header target shifted cube := by
  obtain ⟨core, erased, seen⟩ := denoted
  obtain ⟨next, read, exact⟩ := coreReads.erase chart core erased
  exact ⟨next, read, observations exact seen⟩

theorem realizes_along (observations : ObservationsAt header source target change)
    {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable} {i : J.Obj} {d : Nat}
    (values : scope.Env Y) {term : SignatureIntrinsicBoundaries.Symbolic header names i d}
    {first : Value Γ} {shifted : Value Δ} (chart : ValueChart change first shifted)
    (realized : Realizes header names source Γ values term first) :
    Realizes header names target Δ values term shifted := by
  obtain ⟨cube, evaluates, denoted⟩ := realized
  exact ⟨cube, evaluates, denotes_along header source target change observations chart denoted⟩

/-- Retain the same template and valuation. Each actual successful
target call uses a corresponding source continuation. -/
theorem operational_along (coverage : Coverage header source target oldExternal nextExternal change)
    {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable} (template : Template header scope names) :
    ∀ (values : scope.Env Y) {first : Value Γ} {shifted : Value Δ},
      ValueChart change first shifted →
      OperationalInterprets header source oldExternal Γ template values first →
      OperationalInterprets header target nextExternal Δ template values shifted := by
  induction template with
  | ordinary term =>
    intro values first shifted chart realized
    exact realizes_along header source target change coverage.observations values chart realized
  | positive i d opened body ih =>
    intro values first shifted chart
    rintro ⟨old, rfl, run⟩
    obtain ⟨next, selected⟩ := positive_shape old chart
    refine ⟨next, selected, ?_⟩
    intro argument result cube observed accepted
    obtain ⟨oldArgument, oldResult, earlier, seen, compared⟩ := coverage.positive chart observed accepted
    exact ih _ compared (run oldArgument oldResult cube seen earlier)
  | external available branches ih =>
    intro values first shifted chart
    rintro ⟨old, rfl, run⟩
    obtain ⟨next, selected⟩ := external_shape old chart
    refine ⟨next, selected, ?_⟩
    intro token chosen result accepted
    obtain ⟨oldResult, earlier, compared⟩ := coverage.large chart token accepted
    exact ih token chosen values compared (run token chosen oldResult earlier)
  | externalSmall available branches ih =>
    intro values first shifted chart
    rintro ⟨old, rfl, run⟩
    obtain ⟨next, selected⟩ := small_shape coverage.products old chart
    refine ⟨next, selected, ?_⟩
    intro token chosen result accepted
    obtain ⟨oldResult, earlier, compared⟩ := coverage.small old chart token accepted
    exact ih token chosen values compared (run token chosen oldResult earlier)

theorem template_along (coverage : Coverage header source target oldExternal nextExternal change)
    {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable} (template : Template header scope names)
    (values : scope.Env Y) {first : Value Γ} {shifted : Value Δ} (chart : ValueChart change first shifted)
    (interprets : Template.Interprets header source oldExternal Γ template values first) :
    Template.Interprets header target nextExternal Δ template values shifted :=
  (interprets_iff header target nextExternal Δ template values shifted).mpr
    (operational_along header source target oldExternal nextExternal change coverage template values chart
      ((interprets_iff header source oldExternal Γ template values first).mp interprets))

/-- Closed capture valuations and their evaluation are fixed in the
common model. The reached lexical closure is the part that changes. -/
theorem closure_along (coverage : Coverage header source target oldExternal nextExternal change)
    {scope : DemandScope.{m,m,m} J} (names : Names VarLabel scope.Variable) (values : scope.Env Y)
    (closure : Closure header names) {first : Value Γ} {shifted : Value Δ} (chart : ValueChart change first shifted)
    (interprets : Closure.Interprets header names source oldExternal Γ values closure first) :
    Closure.Interprets header names target nextExternal Δ values closure shifted := by
  cases closure with
  | direct term => exact realizes_along header source target change coverage.observations values chart interprets
  | capture template assignment =>
    obtain ⟨captured, represents, body⟩ := interprets
    exact ⟨captured, represents, template_along header source target oldExternal nextExternal change coverage template captured chart body⟩

/-- The same interpretation applies after retagging the typed
symbolic frame and its actual retained valuation. -/
theorem closure_along_retag (coverage : Coverage header source target oldExternal nextExternal change)
    {firstScope nextScope : DemandScope.{m,m,m} J} (scopes : firstScope = nextScope)
    {firstNames : Names VarLabel firstScope.Variable} {nextNames : Names VarLabel nextScope.Variable}
    (names : HEq firstNames nextNames) {firstValues : firstScope.Env Y} {nextValues : nextScope.Env Y}
    (values : HEq firstValues nextValues) (closure : Closure header firstNames)
    {first : Value Γ} {shifted : Value Δ} (chart : ValueChart change first shifted)
    (interprets : Closure.Interprets header firstNames source oldExternal Γ firstValues closure first) :
    Closure.Interprets header nextNames target nextExternal Δ nextValues (carryClosure scopes names closure) shifted := by
  cases scopes
  cases eq_of_heq names
  cases eq_of_heq values
  exact closure_along header source target oldExternal nextExternal change coverage firstNames firstValues closure chart interprets

end
end NatCubical.Glue.Sections.SignatureOperationalClosureNaturality
