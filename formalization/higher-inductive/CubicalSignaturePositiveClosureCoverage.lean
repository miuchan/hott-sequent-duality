import CubicalSignatureConstructorApplications
import CubicalSignatureMovingPositiveApplicationReplay

namespace NatCubical.Glue.Sections.SignaturePositiveClosureCoverage

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureConstructorApplications (UnarySection)
open SignatureFormationRecheck (FormationChart)
open SignatureFormationProductReplay (Cartesian)
open SignatureFormedValueReplay (BoundChart ValueChart)
open SignatureLexicalBoundaryLowering (Denotes)
open SignatureLexicalChartReindex (MemberChart)
open SignatureLargeApplication (decodedArgument decodedArgument_at)
open SignatureMovingPositiveApplicationReplay (decodedArgument_project)
open SignatureMovingExternalApplicationReplay (applyAt_chart)
open SignatureUnifiedSurface (InfinitaryEnvironment)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table) {domains : Signature.Domains header.signature}
  {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (source target : InfinitaryEnvironment.{m,u} domains rows) {Γ Δ : Context.{u}} (change : Map Δ Γ)

/-- Each observed target argument that passes its actual conversion has
an observed source member at the original function's exact domain. -/
def ObservedArgumentDescent : Prop :=
  ∀ (first : UnarySection Γ) (next : UnarySection Δ), ValueChart change first.value next.value →
    ∀ {actual : Map Δ russellUniverse.{u}} (member : MemberAt actual) {checked : next.CheckedArgument}
      {i : J.Obj} {d : Nat} {cube : (Y.carrier i).At d},
      target.localCompiler.identity.member member = some checked →
      (target.host Δ).operand (.member actual member) cube →
      ∃ before : first.CheckedArgument,
        (source.host Γ).operand (.member _ before) cube ∧ MemberChart change before checked

/-- A coverage policy for already converted arguments suffices. The
exact target conversion preserves the original observation. -/
theorem ObservedArgumentDescent.of_checked
    (descends : ∀ (first : UnarySection Γ) (next : UnarySection Δ), ValueChart change first.value next.value →
      ∀ (checked : next.CheckedArgument) {i : J.Obj} {d : Nat} {cube : (Y.carrier i).At d},
        (target.host Δ).operand (.member _ checked) cube →
        ∃ before : first.CheckedArgument,
          (source.host Γ).operand (.member _ before) cube ∧ MemberChart change before checked) :
    ObservedArgumentDescent header source target change := by
  intro first next functions actual member checked i d cube converted observed
  obtain ⟨admitted, exactMember⟩ := (target.localCompiler.identity.member_eq_some member checked).mp converted
  have exactCode := target.localCompiler.identity.sound admitted
  subst actual
  cases exactMember
  exact descends first next functions _ observed

/-- Reflect a successful observed target cut through the two actual
function sections. The returned old operand inhabits the precise
historical domain and its cut computes the compared native value. -/
theorem positiveApply_reflect_core
    (reflexive : ∀ name : Map Γ russellUniverse.{u}, source.localCompiler.identity.converts name name)
    (descends : ObservedArgumentDescent header source target change)
    {oldFunction : Value Γ} {nextFunction nextArgument nextResult : Value Δ}
    (functions : ValueChart change oldFunction nextFunction)
    (applied : Value.positiveApply target.localCompiler.identity nextFunction nextArgument = some nextResult)
    {i : J.Obj} {d : Nat} {cube : (Y.carrier i).At d}
    (observed : Denotes header target nextArgument cube) :
    ∃ (old : UnarySection Γ), oldFunction = old.value ∧
      ∃ (member : old.CheckedArgument) (oldResult : Value Γ),
        Value.positiveApply source.localCompiler.identity oldFunction (.core (.member _ member)) = some oldResult ∧
        Denotes header source (.core (.member _ member)) cube ∧ ValueChart change oldResult nextResult := by
  cases functions with
  | core _ => cases applied
  | bound historical =>
    cases historical with
    | @along X Z old next prior later base first shifted firstAt shiftedAt formation parameters names =>
      cases formation with
      | @inductiveProduct _ _ _ oldDomain newDomain oldBody newBody codes body =>
        let oldSection : UnarySection Γ := ⟨X, prior, oldDomain, oldBody, first, firstAt⟩
        let nextSection : UnarySection Δ := ⟨Z, later, newDomain, newBody, shifted, shiftedAt⟩
        obtain ⟨actual, member, checked, erased, converted, rfl⟩ :=
          (nextSection.applies target.localCompiler.identity nextArgument nextResult).mp applied
        obtain ⟨core, exactCore, seen⟩ := observed
        cases Option.some.inj (exactCore.symm.trans erased)
        have chart : ValueChart change oldSection.value nextSection.value :=
          .bound (.along (.inductiveProduct codes body) parameters names)
        obtain ⟨earlier, oldSeen, argChart⟩ := descends oldSection nextSection chart member converted seen
        let code := oldSection.parameter.thenMap oldSection.domain.name
        have oldConversion : source.localCompiler.identity.member earlier = some earlier :=
          (source.localCompiler.identity.member_eq_some earlier earlier).mpr ⟨reflexive code, rfl⟩
        have argName := decodedArgument_project change base oldDomain newDomain codes parameters
          earlier checked argChart.observed
        refine ⟨oldSection, rfl, earlier, oldSection.instantiate earlier, ?_, ⟨.member _ earlier, rfl, oldSeen⟩, ?_⟩
        · exact (oldSection.applies source.localCompiler.identity _ _).mpr ⟨code, earlier, earlier, rfl, oldConversion, rfl⟩
        · exact .bound (applyAt_chart change (Cartesian.decoded base oldDomain newDomain codes) body
            prior later first shifted firstAt shiftedAt (decodedArgument prior oldDomain earlier)
            (decodedArgument later newDomain checked) (decodedArgument_at prior oldDomain earlier)
            (decodedArgument_at later newDomain checked) parameters names argName)
      | «universe» | decoded | codeIdentity | externalProduct => cases applied

/-- The reflected call and its argument are actual values of the old
lexical kernel, with the same observed cube as the new call. -/
theorem positiveApply_reflect
    (reflexive : ∀ name : Map Γ russellUniverse.{u}, source.localCompiler.identity.converts name name)
    (descends : ObservedArgumentDescent header source target change)
    {oldFunction : Value Γ} {nextFunction nextArgument nextResult : Value Δ}
    (functions : ValueChart change oldFunction nextFunction)
    (applied : Value.positiveApply target.localCompiler.identity nextFunction nextArgument = some nextResult)
    {i : J.Obj} {d : Nat} {cube : (Y.carrier i).At d}
    (observed : Denotes header target nextArgument cube) :
    ∃ oldArgument oldResult : Value Γ,
      Value.positiveApply source.localCompiler.identity oldFunction oldArgument = some oldResult ∧
      Denotes header source oldArgument cube ∧ ValueChart change oldResult nextResult := by
  obtain ⟨_, _, member, result, read, seen, chart⟩ :=
    positiveApply_reflect_core header source target change reflexive descends functions applied observed
  exact ⟨.core (.member _ member), result, read, seen, chart⟩

end
end NatCubical.Glue.Sections.SignaturePositiveClosureCoverage
