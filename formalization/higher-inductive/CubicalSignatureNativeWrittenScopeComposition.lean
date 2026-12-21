import CubicalSignatureNativeWrittenGuardAppendReplay

namespace NatCubical.Glue.Sections.SignatureNativeWrittenScopeComposition

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureFormedValueReplay (ValueChart CoreChart BoundChart)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsGuardScopeCharts (formationIdentity)
open SignatureLexicalChartReindex (observe_weaken)
open SignatureBoundUniverseReplay (namedCodeProof_reads)
open SignatureNativeWrittenGuardAppendReplay (forgetChange)

universe u

noncomputable section

variable {A C D : Context.{u}} {change : Map C A}

/-- Another lexical weakening preserves the already checked observations
    of a value, including its formation origin and whole universe line. -/
theorem weaken_along (later : Map D C) {first : Value A} {current : Value C} (checked : ValueChart change first current) :
    ValueChart (later.thenMap change) first (current.weaken later) := by
  cases checked with
  | core chart =>
    apply ValueChart.core
    cases chart with
    | code names => exact .code (congrArg later.thenMap names)
    | member names =>
      apply CoreChart.member
      constructor
      · exact congrArg later.thenMap names.code_exact
      · rw [observe_weaken]
        exact congrArg later.thenMap names.observed
    | @line oldType newType first next lines =>
      apply CoreChart.line
      change SignatureLexical.largeLine ((SignatureLexical.largeLine newType next).substitute later).codeIdentity
        (SignatureBoundUniverseReplay.namedCodeProof ((SignatureLexical.largeLine newType next).substitute later)) = _
      rw [namedCodeProof_reads, lines]
      rfl
  | bound chart =>
    cases chart with
    | @along _ _ old new prior next base first shifted oldAt newAt formation parameters named =>
      exact .bound (.along (shiftedAt := fun point => newAt (later.apply point))
        formation (congrArg later.thenMap parameters) (congrArg later.thenMap named))

def identity (scope : Scope.{u}) : ScopeChange scope scope where
  base := Map.identityMap scope.base
  rename := ⟨Map.identityMap scope.total, id, by
    intro slot found known
    refine ⟨found, known, ?_⟩
    cases found with
    | core synthesized =>
      apply ValueChart.core
      cases synthesized
      · exact .code rfl
      · exact .member ⟨rfl, rfl⟩
      · exact .line rfl
    | bound type term over =>
      rcases type with ⟨origin, formation, parameters⟩
      let chart := formationIdentity formation
      exact .bound (.along (firstAt := over) (shiftedAt := over) chart.val rfl (congrArg term.name.thenMap chart.property))⟩
  parameters := rfl

/-- Compose an admitted old lexical comparison with installation of a
    new declaration. The checker sees precisely its shifted addresses. -/
def append {first current : Scope.{u}} (prior : ScopeChange first current) (formation : TypeForm current.total) :
    ScopeChange first (current.bind formation) where
  base := prior.base
  rename := {
    change := (forgetChange current formation).rename.change.thenMap prior.rename.change
    index slot := (prior.rename.index slot).succ
    lookup := by
      intro slot value found
      obtain ⟨named, actual, relation⟩ := prior.rename.lookup found
      refine ⟨named.weaken (ScopeWeakening.bind current formation).map, ?_,
        weaken_along (ScopeWeakening.bind current formation).map relation⟩
      exact ((ScopeWeakening.bind current formation).locals (prior.rename.index slot)).trans
        (congrArg (Option.map (Value.weaken (ScopeWeakening.bind current formation).map)) actual) }
  parameters := congrArg (forgetChange current formation).rename.change.thenMap prior.parameters

end
end NatCubical.Glue.Sections.SignatureNativeWrittenScopeComposition
