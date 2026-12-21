import CubicalSignatureKaposiKovacsRetainedExternalReplay
import CubicalSignatureNativeExternalKernelExample

namespace NatCubical.Glue.Sections.SignatureNativeRetainedExternalSpineExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureLexicalTypeClosure (Value TypeForm TypeAt)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsRetainedExternalReplay (Spine Retained spine_rechecks)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureFormedValueReplay (coreReads)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units singleton units_reindex)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureNativeNonmonicExternalReplayExample (targetBase collapse collapse_noninjective)
open SignatureNativeExternalKernelExample (host kernel)
open SignatureLargeApplication (Over externalArgument externalArgument_at)

noncomputable section

abbrev initial := Scope.empty base
abbrev externalScope := initial.underExternal (units base)
abbrev outerDomain := (units base).reindex initial.parameters
abbrev innerDomain := (units externalScope.base).reindex externalScope.parameters
abbrev body : TypeForm externalScope.total := .externalProduct innerDomain .universeType
abbrev historical : TypeForm base := .externalProduct outerDomain body
abbrev old := initial.bind historical

def writtenType : RawType := .externalProduct 7 (.externalProduct 8 .typeUniverse)
def written : RawTerm := .externalApply (.externalApply (.variable 0) 7) 8

theorem declaration : RawType.elaborate host initial writtenType = some historical := rfl

private theorem selected_domain {C D : Context.{0}} (domain : Fibrant.{1,0} D) (same : domain = units D)
    (parameter : Map old.total C) (historicalParameter : Map old.total D) :
    (units C).reindex parameter = domain.reindex historicalParameter :=
  (units_reindex parameter).trans
    (((congrArg (fun (type : Fibrant.{1,0} D) => type.reindex historicalParameter) same).trans
      (units_reindex historicalParameter)).symm)

abbrev head := Value.boundTerm (TypeAt.here historical)
abbrev prior := (TypeAt.here historical).atCurrent.projection

private abbrev firstEquality := selected_domain outerDomain (units_reindex initial.parameters) old.parameters prior
private abbrev firstArgument := externalArgument prior outerDomain (firstEquality ▸ pullArgument old.parameters (singleton base))
private theorem firstAt : Over outerDomain.family.projection prior firstArgument :=
  externalArgument_at prior outerDomain (firstEquality ▸ pullArgument old.parameters (singleton base))
private abbrev firstValue := Value.applyAt prior body head (Value.boundTerm_over (TypeAt.here historical)) firstArgument firstAt

private theorem firstCut : RawTerm.elaborate host old (.externalApply (.variable 0) 7) = some firstValue := by
  rw [RawTerm.elaborate]
  exact (Host.largeApply_iff host old prior outerDomain body head (Value.boundTerm_over (TypeAt.here historical)) 7 _).mpr
    ⟨units base, singleton base, firstEquality, rfl, rfl⟩

private abbrev secondPrior := firstArgument.name
private abbrev secondHead := SignatureLargeApplication.apply prior body.formed head
  (Value.boundTerm_over (TypeAt.here historical)) firstArgument firstAt
private theorem secondWithin : Over body.formed.projection secondPrior secondHead :=
  SignatureLargeApplication.apply_at prior body.formed head (Value.boundTerm_over (TypeAt.here historical)) firstArgument firstAt
private abbrev secondEquality := selected_domain innerDomain (units_reindex externalScope.parameters) old.parameters secondPrior
private abbrev secondArgument := externalArgument secondPrior innerDomain
  (secondEquality ▸ pullArgument old.parameters (singleton base))
private theorem secondAt : Over innerDomain.family.projection secondPrior secondArgument :=
  externalArgument_at secondPrior innerDomain (secondEquality ▸ pullArgument old.parameters (singleton base))

def original : Value old.total := Value.applyAt secondPrior .universeType secondHead secondWithin secondArgument secondAt

theorem source_read : RawTerm.elaborate host old written = some original := by
  unfold written
  rw [RawTerm.elaborate, firstCut]
  change host.largeApply old firstValue 8 = some original
  exact (Host.largeApply_iff host old secondPrior innerDomain .universeType secondHead secondWithin 8 _).mpr
    ⟨units base, singleton base, secondEquality, rfl, rfl⟩

private abbrev projection := old.parameters.pullbackFamilyMap collapse

/-- Change the external base by the literal Boolean collapse while keeping
    the originally declared historical binding and reindexing its name. -/
def next : Scope.{0} :=
  ⟨targetBase, old.parameters.pullback collapse, old.parameters.pullbackProjection collapse,
    old.locals.map (Value.weaken projection.value)⟩

def move : ScopeChange old next where
  base := collapse
  rename := ⟨projection.value, id, fun found =>
    ⟨_, List.getElem?_map.trans (congrArg (Option.map (Value.weaken projection.value)) found),
      Retained.weaken projection.value _ |>.chart⟩⟩
  parameters := Map.equal_of_apply_eq fun point => (projection.over point).symm

theorem noninjective : ¬ Function.Injective (@move.base.apply 0) := collapse_noninjective

theorem rechecks :
    ∃ result, RawTerm.elaborate host next written = some result ∧ Retained move.rename.change original result := by
  let shape : Spine written := .apply (.apply (.slot 0) 7) 8
  have replay := spine_rechecks kernel move True.intro shape (fun found =>
    ⟨_, List.getElem?_map.trans (congrArg (Option.map (Value.weaken projection.value)) found),
      Retained.weaken projection.value _⟩)
  change SignatureLexicalRecheckAssembly.ReadAgrees (Retained move.rename.change) (RawTerm.elaborate host old written)
    (RawTerm.elaborate host next (SignatureKaposiKovacsRawRenaming.term id written)) at replay
  simpa only [SignatureKaposiKovacsRawRenaming.term_id] using replay original source_read

/-- The second actual result, after both dependent cuts, reads the exact
    pulled universe code on the genuinely changed external context. -/
theorem code_reads :
    ∃ first shifted, RawTerm.code host old written = some first ∧ RawTerm.code host next written = some shifted ∧
      shifted.name = move.rename.change.thenMap first.name := by
  obtain ⟨result, accepted, retained⟩ := rechecks
  obtain ⟨code, erased⟩ : ∃ code, original.eraseCore = some (.code code) := ⟨_, rfl⟩
  obtain ⟨_, after, related⟩ := coreReads.erase retained.chart (.code code) erased
  cases related with
  | code named => exact ⟨code, _, code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, source_read, erased⟩),
      code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨result, accepted, after⟩), named⟩

end
end NatCubical.Glue.Sections.SignatureNativeRetainedExternalSpineExample
