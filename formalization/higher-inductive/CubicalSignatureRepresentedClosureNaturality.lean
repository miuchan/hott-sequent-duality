import CubicalSignatureOperationalClosureNaturality
import CubicalSignatureRepresentedPositiveCoverage
import CubicalSignatureMemberChartDescent

namespace NatCubical.Glue.Sections.SignatureRepresentedClosureNaturality

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureConstructorApplications (UnarySection)
open SignatureConstructorObservation (Configuration environment)
open SignatureUnifiedSurface (LocalCompiler)
open SignatureFormedValueReplay (ValueChart)
open SignatureMovingPositiveApplicationReplay (expected_code)
open SignatureLexicalChartReindex (observeMember)
open SignatureExternalClosureCoverage (CartesianArgumentPolicy)
open SignatureFormedSmallExternalApplyReplay (ProductReplay)
open SignatureRepresentedPositiveCoverage (SelectedSourceSamples TerminalConversionsAt coverage_of_observedSections)
open SignatureFormedNativeCallReplay (SamplesAlong configured_operands_at)
open SignaturePositiveClosureCoverage (ObservedArgumentDescent)
open SignatureMemberChartDescent (DegreewiseSurjective ConstantOnFibers descendedMember_chart)
open SignatureOperationalClosureNaturality (Coverage)

universe m u

noncomputable section

/-- The checked argument code of a linked positive section is the
strictly transported source argument code. -/
theorem positive_argument_codes {Γ Δ : Context.{u}} (change : Map Δ Γ) (first : UnarySection Γ) (next : UnarySection Δ)
    (functions : ValueChart change first.value next.value) :
    next.parameter.thenMap next.domain.name = change.thenMap (first.parameter.thenMap first.domain.name) := by
  cases first
  cases next
  cases functions with
  | bound history =>
    cases history with
    | @along X Y first next prior later base firstTerm nextTerm firstAt nextAt formation parameters _ =>
      cases formation with
      | inductiveProduct codes body => exact expected_code change base _ _ codes parameters

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table) {domains : Signature.Domains header.signature}
  {Y : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y)
  (config : Configuration header.interleaved Y) (compiler : LocalCompiler.{m})
  (full : FullTarget rows (domains.templates C)) {Γ Δ : Context.{m}} (change : Map Δ Γ)

set_option hygiene false in
local notation "Native" => environment rows config compiler full

/-- Whole-fibre agreement is checked only for an observed target
argument at the actual linked positive section. -/
def ObservedFibres : Prop :=
  ∀ (first : UnarySection Γ) (next : UnarySection Δ), ValueChart change first.value next.value →
    ∀ (checked : next.CheckedArgument) {i : J.Obj} {d : Nat} {cube : (Y.carrier i).At d},
      ((Native).host Δ).operand (.member _ checked) cube → ConstantOnFibers change (observeMember checked)

/-- Descent of the complete converted member and alignment of the
actual selected samples give native positive argument coverage. -/
theorem positive_coverage_of_fibres (onto : DegreewiseSurjective change) (samples : SamplesAlong config change)
    (covered : SelectedSourceSamples (Γ := Γ) (Δ := Δ) config)
    (reflexive : ∀ name : Map Γ russellUniverse.{m}, compiler.identity.converts name name)
    (fibres : ObservedFibres header rows config compiler full change) :
    ObservedArgumentDescent header (Native) (Native) change := by
  apply coverage_of_observedSections header rows config compiler full change samples covered
    (TerminalConversionsAt.of_surjective config compiler change (fun {d} => onto d) reflexive)
  intro first next compared checked i d cube seen
  exact ⟨_, descendedMember_chart change checked (positive_argument_codes change first next compared)
    onto (fibres first next compared checked seen)⟩

/-- A represented scope can build closure coverage from its actual
sample reads, fibrewise section descent, and one external token policy. -/
theorem coverage_of_fibres (oldExternal nextExternal : SignatureExternalProducts.Host.{m})
    (onto : DegreewiseSurjective change) (samples : SamplesAlong config change)
    (covered : SelectedSourceSamples (Γ := Γ) (Δ := Δ) config)
    (reflexive : ∀ name : Map Γ russellUniverse.{m}, compiler.identity.converts name name)
    (converts : SignatureMemberConversionReplay.ConversionReplay compiler.identity compiler.identity)
    (fibres : ObservedFibres header rows config compiler full change)
    (products : ProductReplay oldExternal nextExternal change)
    (arguments : CartesianArgumentPolicy change oldExternal nextExternal) :
    Coverage header (Native) (Native) oldExternal nextExternal change :=
  Coverage.of_native header (Native) (Native) oldExternal nextExternal change
    (configured_operands_at rows config compiler full converts samples) products reflexive
    (positive_coverage_of_fibres header rows config compiler full change onto samples covered reflexive fibres)
    (CartesianArgumentPolicy.forward change oldExternal nextExternal arguments)
    (CartesianArgumentPolicy.reflects change oldExternal nextExternal arguments)

end
end NatCubical.Glue.Sections.SignatureRepresentedClosureNaturality
