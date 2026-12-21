import CubicalSignaturePositiveClosureCoverage
import CubicalSignatureFormedNativeCallReplay
import CubicalSignatureExternalProductLookupReindex

namespace NatCubical.Glue.Sections.SignatureRepresentedPositiveCoverage

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Host MemberAt)
open SignatureConstructorApplications (UnarySection)
open SignatureConstructorObservation (Chart Configuration environment)
open SignatureInferredResultRealization (ambient code projection terminal unpack)
open SignatureFormedNativeCallReplay (SamplesAlong terminal_code_along terminal_member_at)
open SignatureExternalProductLookupReindex (code_eq_iff_of_surjective)
open SignatureFormedValueReplay (ValueChart)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignaturePositiveApplicationRecheck (observed_conversion)
open SignaturePositiveClosureCoverage (ObservedArgumentDescent)
open SignatureUnifiedSurface (LocalCompiler)

universe m

noncomputable section

section Terminal

variable {Γ Δ : Context.{m}} {A : Presheaf.{m}} (source target : Host.{m})
  (kan : Kan Cofibrations.original (terminal A)) (change : Map Δ Γ)
  {oldCode : Map Γ russellUniverse.{m}} {newCode : Map Δ russellUniverse.{m}}
  {first : MemberAt oldCode} {next : MemberAt newCode} {d : Nat}
  {oldPoint : Γ.At d} {newPoint : Δ.At d} {cube : A.At d}

/-- The actual converted members have the same value at corresponding
samples. Only the particular query against the terminal sort code needs
to reflect to the source identity host. -/
theorem chart_member_observation_reflect (points : change.apply newPoint = oldPoint)
    (related : MemberChart change first next)
    (converts : target.converts newCode (code kan Δ) → source.converts oldCode (code kan Γ))
    (observed : (Chart.member kan).Observes target newPoint (.member newCode next) cube) :
    (Chart.member kan).Observes source oldPoint (.member oldCode first) cube := by
  obtain ⟨nextConversion, atPoint⟩ := observed
  let oldConversion := converts nextConversion
  let oldMember : MemberAt (code kan Γ) := source.sound oldConversion ▸ first
  let newMember : MemberAt (code kan Δ) := target.sound nextConversion ▸ next
  have oldRead : source.member first = some oldMember :=
    (source.member_eq_some first oldMember).mpr ⟨oldConversion, rfl⟩
  have newRead : target.member next = some newMember :=
    (target.member_eq_some next newMember).mpr ⟨nextConversion, rfl⟩
  have chart : MemberChart change oldMember newMember :=
    ⟨terminal_code_along (ambient A kan) change,
      (observed_conversion target newRead).trans (related.observed.trans
        (congrArg change.thenMap (observed_conversion source oldRead).symm))⟩
  have same := congrArg (unpack A).apply (terminal_member_at (ambient A kan) change chart newPoint)
  refine ⟨oldConversion, ?_⟩
  exact (congrArg (fun point => (projection kan Γ).apply (oldMember.term.name.apply point)) points).symm.trans
    (same.symm.trans atPoint)

end Terminal

section Configuration

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y)
  (config : Configuration signature Y) (compiler : LocalCompiler.{m})
  (full : FullTarget rows (domains.templates C)) {Γ Δ : Context.{m}} (change : Map Δ Γ)

/-- For a selected target sample the same represented grade has a
source sample. The forward policy already specifies their alignment. -/
def SelectedSourceSamples : Prop :=
  ∀ (i : J.Obj) (d : Nat), (config.point Δ i d).isSome → (config.point Γ i d).isSome

/-- Reflect conversion tests only to configured member-sort codes. -/
def TerminalConversionsAt : Prop :=
  ∀ (i : J.Obj) (kan : Kan Cofibrations.original (terminal (Y.carrier i))), config.chart i = .member kan →
    ∀ {oldName : Map Γ russellUniverse.{m}} {newName : Map Δ russellUniverse.{m}},
      newName = change.thenMap oldName →
      compiler.identity.converts newName (code kan Δ) → compiler.identity.converts oldName (code kan Γ)

/-- Sound target conversion, surjectivity on cubes, and reflexivity of
the source policy imply the needed terminal comparison. -/
theorem TerminalConversionsAt.of_surjective
    (onto : ∀ {d : Nat}, Function.Surjective (change.apply (d := d)))
    (reflexive : ∀ name : Map Γ russellUniverse.{m}, compiler.identity.converts name name) :
    TerminalConversionsAt config compiler change := by
  intro i kan _ oldName newName names converted
  have namesOnTarget : change.thenMap oldName = change.thenMap (code kan Γ) :=
    names.symm.trans ((compiler.identity.sound converted).trans (terminal_code_along (ambient (Y.carrier i) kan) change))
  have namesOnSource := (code_eq_iff_of_surjective change onto oldName (code kan Γ)).mp namesOnTarget
  exact namesOnSource ▸ reflexive oldName

set_option hygiene false in
local notation "Model" => environment rows config compiler full

/-- The concrete represented host reflects a member observation when
the actual member comparison and the two local policies are known. -/
theorem configured_member_observation_reflect (samples : SamplesAlong config change)
    (covered : SelectedSourceSamples (Γ := Γ) (Δ := Δ) config)
    (conversions : TerminalConversionsAt config compiler change)
    {oldCode : Map Γ russellUniverse.{m}} {newCode : Map Δ russellUniverse.{m}}
    {first : MemberAt oldCode} {next : MemberAt newCode}
    {i : J.Obj} {d : Nat} {cube : (Y.carrier i).At d}
    (related : MemberChart change first next)
    (observed : ((Model).host Δ).operand (.member newCode next) cube) :
    ((Model).host Γ).operand (.member oldCode first) cube := by
  obtain ⟨newPoint, targetPoint, seen⟩ := observed
  have existsAt := covered i d (Option.isSome_of_eq_some targetPoint)
  let oldPoint := (config.point Γ i d).get existsAt
  have sourcePoint : config.point Γ i d = some oldPoint := (Option.some_get existsAt).symm
  obtain ⟨moved, selected, aligned⟩ := samples i d sourcePoint
  have same := Option.some.inj (selected.symm.trans targetPoint)
  subst moved
  refine ⟨oldPoint, sourcePoint, ?_⟩
  cases branch : config.chart i with
  | member kan =>
    rw [branch] at seen
    exact chart_member_observation_reflect compiler.identity compiler.identity kan change aligned related
      (conversions i kan branch related.code_exact) seen
  | code _ _ =>
    rw [branch] at seen
    cases seen

end Configuration

section Coverage

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table) {domains : Signature.Domains header.signature}
  {Y : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y)
  (config : Configuration header.interleaved Y) (compiler : LocalCompiler.{m})
  (full : FullTarget rows (domains.templates C)) {Γ Δ : Context.{m}} (change : Map Δ Γ)

set_option hygiene false in
local notation "Model" => environment rows config compiler full

/-- The geometric requirement is the descent of the whole checked
section at each observed target argument. Its source observation is
then obtained from the host's selected samples and conversion tests. -/
theorem coverage_of_observedSections (samples : SamplesAlong config change)
    (covered : SelectedSourceSamples (Γ := Γ) (Δ := Δ) config)
    (conversions : TerminalConversionsAt config compiler change)
    (descends : ∀ (first : UnarySection Γ) (next : UnarySection Δ), ValueChart change first.value next.value →
      ∀ (checked : next.CheckedArgument) {i : J.Obj} {d : Nat} {cube : (Y.carrier i).At d},
        ((Model).host Δ).operand (.member _ checked) cube →
        ∃ before : first.CheckedArgument, MemberChart change before checked) :
    ObservedArgumentDescent header (Model) (Model) change := by
  apply ObservedArgumentDescent.of_checked
  intro first next functions checked i d cube observed
  obtain ⟨before, related⟩ := descends first next functions checked observed
  exact ⟨before, configured_member_observation_reflect rows config compiler full change
    samples covered conversions related observed, related⟩

end Coverage

end
end NatCubical.Glue.Sections.SignatureRepresentedPositiveCoverage
