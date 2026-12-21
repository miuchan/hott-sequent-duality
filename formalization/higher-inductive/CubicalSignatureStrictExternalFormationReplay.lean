import CubicalSignatureFormedValueReplay
import CubicalSignatureExternalProducts

namespace NatCubical.Glue.Sections.SignatureStrictExternalFormationReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureExternalProducts (Host Product)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalRecheckAssembly (ExternalFormationReplay ReadAgrees productCode)
open SignatureFormedValueReplay (ValueChart CoreChart)

universe u

noncomputable section

variable {Γ Δ : Context.{u}} (change : Map Δ Γ) (domain : Fibrant.{u+1,u} Γ)

/-- Independent codomain checks with related names form the same
actual small product code over the canonically reindexed domain. -/
theorem product_replay {old : Synthesized domain.family.total} {next : Synthesized (domain.reindex change).family.total}
    (body : CoreChart (domain.family.reindexFamilyMap change).value old next) :
    ReadAgrees (CoreChart change) (productCode domain old) (productCode (domain.reindex change) next) := by
  intro result accepted
  cases body with
  | @code first shifted names =>
    cases Option.some.inj accepted
    let prior : Product Γ := ⟨domain, first⟩
    let moved : Product Δ := ⟨domain.reindex change, shifted⟩
    have actualName : moved.form.name = (prior.reindex change).form.name :=
      congrArg (fun name => SmallDisplayedProducts.code (domain.reindex change) (Russell.decodeFibrant name)) names
    exact ⟨.code moved.form, rfl, .code (actualName.trans (prior.form_reindex change))⟩
  | member _ | line _ => cases accepted

/-- The host returns its actual reindexed domain at the selected token. -/
def CanonicalDomains (host : Host.{u}) : Prop :=
  ∀ {old next : State.{u} Value} (scope : ScopeMap ValueChart old next) {token : Nat}
    {first : Fibrant.{u+1,u} old.context}, host.domain old.context token = some first →
      host.domain next.context token = some (first.reindex scope.change)

/-- A canonical token read supplies both the pullback square used by
the lexical body and the strict product code used by the compiler. -/
theorem externalFormation (host : Host.{u}) (reads : CanonicalDomains host) :
    ExternalFormationReplay host ValueChart CoreChart := by
  intro old next scope token first found
  exact ⟨first.reindex scope.change, reads scope found, first.family.reindexFamilyMap scope.change,
    ⟨first.family.reindexLift scope.change⟩, fun chart => product_replay scope.change first chart⟩

end

end NatCubical.Glue.Sections.SignatureStrictExternalFormationReplay
