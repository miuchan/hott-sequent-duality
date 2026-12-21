import CubicalSignatureKaposiKovacsExternalKernelReplay
import CubicalSignatureNativeNonmonicExternalReplayExample
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeGeometry

namespace NatCubical.Glue.Sections.SignatureNativeExternalKernelExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureLexicalTypeClosure (Value TypeAt TypeForm)
open SignatureLargeApplication (externalArgument externalArgument_at)
open SignatureKaposiKovacsExternalKernelReplay (Kernel largeApply_recheck)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units singleton units_reindex)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureNativeNonmonicExternalReplayExample (targetBase collapse collapse_noninjective)
open SignatureFormationProductReplay (Cartesian)
open SignatureFormationRecheck (FormationChart)
open SignatureDeclaredVariableReplay (bindMap boundTerm_along)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureFormedValueReplay (ValueChart coreReads)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)

noncomputable section

/-- The external host returns the actual unit family and unit section
    at each token. One kernel proof covers arbitrary external maps. -/
def host : Host.{0} where
  external := ⟨fun X _ => some (units X), fun X _ => some ⟨units X, singleton X⟩⟩
  identity := ⟨fun _ _ => none, fun _ _ _ => False, by simp, Eq, fun _ _ => Classical.propDecidable _, id⟩
  smallProduct := fun _ _ => none

private theorem argument_ext {C : Context.{0}} {domain : Fibrant.{1,0} C} {first next : Argument domain}
    (same : first.term = next.term) : first = next := by
  cases first
  cases next
  cases same
  rfl

private theorem sigma_arg_eq {C : Context.{0}} {first next : Fibrant.{1,0} C}
    (same : first = next) (term : Argument first) (moved : Argument next)
    (after : (same ▸ term : Argument next) = moved) :
    (⟨first, term⟩ : (domain : Fibrant.{1,0} C) × Argument domain) = ⟨next, moved⟩ := by
  cases same
  cases after
  rfl

private theorem named_cast {C : Context.{0}} {first next : Fibrant.{1,0} C}
    (same : first = next) (term : Argument first) (named : term.term = Term.named term.term.name) :
    (same ▸ term : Argument next).term = Term.named (same ▸ term : Argument next).term.name := by
  cases same
  exact named

private theorem unit_argument_change {C D : Context.{0}} (change : Map D C) :
    (⟨(units C).reindex change, pullArgument change (singleton C)⟩ : (domain : Fibrant.{1,0} D) × Argument domain) =
      ⟨units D, singleton D⟩ := by
  let same := units_reindex change
  let moved : Argument (units D) := same ▸ pullArgument change (singleton C)
  have names : moved.term.name = (singleton D).term.name := by
    apply Map.equal_of_apply_eq
    intro d point
    exact Sigma.ext (moved.over point) (heq_of_eq (Unit.ext _ _))
  exact sigma_arg_eq same _ _ (argument_ext
    ((named_cast same (pullArgument change (singleton C)) rfl).trans (congrArg Term.named names)))

theorem kernel : Kernel host host (fun {_ _} _ => True) where
  domains {D C} {change} _ {token domain} read := by
    have named : domain = units C := Option.some.inj read.symm
    subst domain
    exact congrArg some (units_reindex change).symm
  arguments {D C} {change} _ {token domain term} read := by
    have same : (⟨units C, singleton C⟩ : (domain : Fibrant.{1,0} C) × Argument domain) = ⟨domain, term⟩ :=
      Option.some.inj read
    have moved := congrArg (fun (entry : (domain : Fibrant.{1,0} C) × Argument domain) =>
      (⟨entry.1.reindex change, pullArgument change entry.2⟩ : (domain : Fibrant.{1,0} D) × Argument domain)) same
    exact congrArg some ((unit_argument_change change).symm.trans moved)
  underExternal := fun {_ _ _} _ {_ _} _ => True.intro

abbrev oldInitial := Scope.empty base
abbrev newInitial := Scope.empty targetBase
abbrev oldDomain := (units base).reindex oldInitial.parameters
abbrev newDomain := oldDomain.reindex collapse
abbrev oldType : TypeForm base := .externalProduct oldDomain .universeType
abbrev newType : TypeForm targetBase := .externalProduct newDomain .universeType
abbrev old := oldInitial.bind oldType
abbrev next := newInitial.bind newType

private abbrev domainChart : Cartesian collapse (.small oldDomain) (.small newDomain) :=
  ⟨oldDomain.family.reindexFamilyMap collapse, oldDomain.family.reindexLift collapse⟩
private abbrev bodyChart : FormationChart domainChart.map.value .universeType .universeType :=
  .universe domainChart.map.value
private abbrev wholeChart : FormationChart collapse oldType newType := .externalProduct domainChart bodyChart

def writtenType : RawType := .externalProduct 7 .typeUniverse
def written : RawTerm := .externalApply (.variable 0) 7

theorem source_declaration : RawType.elaborate host oldInitial writtenType = some oldType := rfl

private theorem new_domain :
    (units targetBase).reindex newInitial.parameters = newDomain :=
  ((units targetBase).reindex_identity).trans
    (((units base).reindex_compose oldInitial.parameters collapse).trans (units_reindex collapse)).symm

theorem target_declaration : RawType.elaborate host newInitial writtenType = some newType := by
  have native : RawType.elaborate host newInitial writtenType =
      some (.externalProduct ((units targetBase).reindex newInitial.parameters) .universeType) := rfl
  exact native.trans (congrArg (fun family => some (TypeForm.externalProduct family .universeType)) new_domain)

private abbrev oldProjection := baseProjection (scope := oldInitial) oldType
private abbrev newProjection := baseProjection (scope := newInitial) newType
private abbrev scopeMap := bindMap oldType newType collapse wholeChart.cartesian.map

private theorem namedFunction :
    (Value.boundTerm (TypeAt.here newType)).name.thenMap (domainChart.product bodyChart.cartesian).map.value =
      scopeMap.value.thenMap (Value.boundTerm (TypeAt.here oldType)).name :=
  (boundTerm_along oldType newType collapse wholeChart.cartesian.map).symm

private theorem parameterNames : newProjection.thenMap collapse = scopeMap.value.thenMap oldProjection :=
  Map.equal_of_apply_eq fun point => (scopeMap.over point).symm

private theorem binding_chart :
    ValueChart scopeMap.value (Value.boundVariable (TypeAt.here oldType)) (Value.boundVariable (TypeAt.here newType)) :=
  .bound (.along wholeChart parameterNames namedFunction)

def change : ScopeChange old next where
  base := collapse
  rename := ⟨scopeMap.value, id, fun {slot value} found => by
    cases slot with
    | zero =>
      have same : Value.boundVariable (TypeAt.here oldType) = value := Option.some.inj found
      subst value
      exact ⟨_, rfl, binding_chart⟩
    | succ slot => cases found⟩
  parameters := parameterNames

private theorem selected_old_domain : (units base).reindex old.parameters = oldDomain.reindex oldProjection :=
  ((units base).reindex_compose oldInitial.parameters oldProjection).symm

private abbrev oldArgument : Argument (oldDomain.reindex oldProjection) :=
  selected_old_domain ▸ pullArgument old.parameters (singleton base)

def oldResult : Value old.total :=
  Value.applyAt oldProjection .universeType (Value.boundTerm (TypeAt.here oldType)) (Value.boundTerm_over (TypeAt.here oldType))
    (externalArgument oldProjection oldDomain oldArgument) (externalArgument_at oldProjection oldDomain oldArgument)

private theorem large_read :
    host.largeApply old (Value.boundVariable (TypeAt.here oldType)) 7 = some oldResult :=
  (Host.largeApply_iff host old oldProjection oldDomain .universeType
    (Value.boundTerm (TypeAt.here oldType)) (Value.boundTerm_over (TypeAt.here oldType)) 7 _).mpr
      ⟨units base, singleton base, selected_old_domain, rfl, rfl⟩

theorem source_read : RawTerm.elaborate host old written = some oldResult := by
  unfold written
  rw [RawTerm.elaborate]
  exact large_read

theorem target_read :
    ∃ result, RawTerm.elaborate host next written = some result ∧ ValueChart change.rename.change oldResult result := by
  obtain ⟨result, actual, chart⟩ :=
    largeApply_recheck kernel change True.intro collapse oldDomain oldProjection newProjection parameterNames bodyChart
      (Value.boundTerm (TypeAt.here oldType)) (Value.boundTerm (TypeAt.here newType))
      (Value.boundTerm_over (TypeAt.here oldType)) (Value.boundTerm_over (TypeAt.here newType))
      namedFunction 7 large_read
  refine ⟨result, ?_, chart⟩
  unfold written
  rw [RawTerm.elaborate]
  exact actual

/-- Actual universe-valued external application and strict code
    comparison under the original noninjective external substitution. -/
theorem code_reads :
    ∃ first nextCode, RawTerm.code host old written = some first ∧ RawTerm.code host next written = some nextCode ∧
      nextCode.name = change.rename.change.thenMap first.name := by
  obtain ⟨result, moved, chart⟩ := target_read
  have found : ∃ first, oldResult.eraseCore = some (.code first) := ⟨_, rfl⟩
  obtain ⟨first, firstRead⟩ := found
  obtain ⟨later, laterRead, related⟩ := coreReads.erase chart (.code first) firstRead
  cases related with
  | code named =>
    exact ⟨first, _, code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, source_read, firstRead⟩),
      code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨result, moved, laterRead⟩), named⟩

end
end NatCubical.Glue.Sections.SignatureNativeExternalKernelExample
