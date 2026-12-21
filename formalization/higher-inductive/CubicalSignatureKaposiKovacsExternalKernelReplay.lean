import CubicalSignatureKaposiKovacsExternalParameterReplay
import CubicalSignatureMovingExternalApplicationReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsExternalKernelReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange ExternalCode)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over externalArgument externalArgument_at)
open SignatureFormationProductReplay (Cartesian)
open SignatureFormationRecheck (FormationChart)
open SignatureFormedValueReplay (ValueChart)

universe u

noncomputable section

/-- A chosen external theory transports successful original token
    readings on the admitted actual morphisms. The class is closed
    under the external binder selected by a successful type read. -/
structure Kernel (source target : Host.{u})
    (Admits : ∀ {next old : Context.{u}}, Map next old → Prop) : Prop where
  domains : ∀ {next old : Context.{u}} {change : Map next old}, Admits change →
    ∀ {token domain}, source.external.type old token = some domain →
      target.external.type next token = some (domain.reindex change)
  arguments : ∀ {next old : Context.{u}} {change : Map next old}, Admits change →
    ∀ {token} {domain : Fibrant.{u+1,u} old} {value : Argument domain},
      source.external.term old token = some ⟨domain, value⟩ →
      target.external.term next token = some ⟨domain.reindex change, pullArgument change value⟩
  underExternal : ∀ {next old : Context.{u}} {change : Map next old}, Admits change →
    ∀ {token domain}, source.external.type old token = some domain →
      Admits (domain.family.reindexFamilyMap change).value

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel source target Admits)

include kernel in
/-- The one external kernel law supplies all the selected token reads
    of the actual recursive native product spine. -/
theorem Kernel.tokens {written : RawTerm} (shape : ExternalCode written) {old next : Scope.{u}}
    (change : ScopeChange old next) (admitted : Admits change.base) :
    ExternalCode.TokenReads source target change shape := by
  induction shape generalizing old next with
  | var slot => exact True.intro
  | product token body inner =>
    intro domain read
    exact ⟨kernel.domains admitted read, inner (change.underExternal domain) (kernel.underExternal admitted read)⟩

include kernel in
theorem Kernel.recheck {written : RawTerm} (shape : ExternalCode written) {old next : Scope.{u}}
    (change : ScopeChange old next) (admitted : Admits change.base)
    {original : Term old.total russellUniverse.{u}} (reads : RawTerm.code source old written = some original) :
    ∃ shifted, RawTerm.code target next (shape.rename change.rename.index) = some shifted ∧
      shifted.name = change.rename.change.thenMap original.name :=
  ExternalCode.recheck source target shape change (kernel.tokens shape change admitted) reads

section Cut

variable {old next : Scope.{u}} (change : ScopeChange old next)
variable {X Y : Context.{u}} (historical : Map Y X) (domain : Fibrant.{u+1,u} X)
variable (prior : Map old.total X) (later : Map next.total Y)
variable (parameters : later.thenMap historical = change.rename.change.thenMap prior)
variable (native : Fibrant.{u+1,u} old.base) (arg : Argument native)
variable (oldMatch : native.reindex old.parameters = domain.reindex prior)

include parameters oldMatch in
theorem selected_domain_eq :
    (change.nextExternal native).reindex next.parameters = (domain.reindex historical).reindex later :=
  (change.domain_eq native).symm.trans
    ((congrArg (fun family => family.reindex change.rename.change) oldMatch).trans
      (((domain.reindex_compose prior change.rename.change).trans
        (congrArg domain.reindex parameters.symm)).trans (domain.reindex_compose historical later).symm))

private theorem cast_argument_fibre {C : Context.{u}} {first second : Fibrant.{u+1,u} C}
    (same : first = second) (value : Argument first) {d : Nat} (point : C.At d) :
    HEq ((show Argument second from same ▸ value).term.name.apply point).2 (value.term.name.apply point).2 := by
  cases same
  rfl

private abbrev oldSelected : Argument (domain.reindex prior) :=
  oldMatch ▸ pullArgument old.parameters arg

private abbrev newSelected : Argument ((domain.reindex historical).reindex later) :=
  selected_domain_eq change historical domain prior later parameters native oldMatch ▸
    pullArgument next.parameters (change.externalArgument native arg)

/-- The argument supplied by the two actual external token reads
    agrees in the historical domain after the literal conversion
    checks on both sides. -/
theorem selected_argument_name :
    (externalArgument later (domain.reindex historical)
      (newSelected change historical domain prior later parameters native arg oldMatch)).name.thenMap
        (domain.family.reindexFamilyMap historical).value =
      change.rename.change.thenMap (externalArgument prior domain (oldSelected domain prior native arg oldMatch)).name := by
  apply Map.equal_of_apply_eq
  intro d point
  have newFibre := cast_argument_fibre (selected_domain_eq change historical domain prior later parameters native oldMatch)
    (pullArgument next.parameters (change.externalArgument native arg)) point
  have oldFibre := cast_argument_fibre oldMatch (pullArgument old.parameters arg) (change.rename.change.apply point)
  have same := congrArg (fun map => map.apply point) (change.external_argument_named native arg)
  have middle := ((native.reindex old.parameters).family.realizedMap_value change.rename.change
    (congrArg Fibrant.family (change.domain_eq native))
    ((pullArgument next.parameters (change.externalArgument native arg)).term.name.apply point)).symm.trans
      (Sigma.ext_iff.mp same).2
  have first :=
    (congrArg historical.apply (externalArgument_at later (domain.reindex historical)
      (newSelected change historical domain prior later parameters native arg oldMatch) point)).trans
      ((congrArg (fun map => map.apply point) parameters).trans
        (externalArgument_at prior domain (oldSelected domain prior native arg oldMatch)
          (change.rename.change.apply point)).symm)
  exact Sigma.ext first (newFibre.trans (middle.trans oldFibre.symm))

end Cut

section NativeLarge

variable {old next : Scope.{u}} (change : ScopeChange old next) (admitted : Admits change.base)
variable {X Y : Context.{u}} (historical : Map Y X) (domain : Fibrant.{u+1,u} X)
variable (prior : Map old.total X) (later : Map next.total Y)
variable (parameters : later.thenMap historical = change.rename.change.thenMap prior)

private abbrev canonicalDomain : Cartesian historical (.small domain) (.small (domain.reindex historical)) :=
  ⟨domain.family.reindexFamilyMap historical, domain.family.reindexLift historical⟩

variable {oldBody : TypeForm domain.family.total} {newBody : TypeForm (domain.reindex historical).family.total}
variable (body : FormationChart (domain.family.reindexFamilyMap historical).value oldBody newBody)
variable (oldFn : Term old.total (TypeForm.externalProduct domain oldBody).formed.total)
variable (newFn : Term next.total (TypeForm.externalProduct (domain.reindex historical) newBody).formed.total)
variable (oldOver : Over (TypeForm.externalProduct domain oldBody).formed.projection prior oldFn)
variable (newOver : Over (TypeForm.externalProduct (domain.reindex historical) newBody).formed.projection later newFn)
variable (functionName : newFn.name.thenMap ((canonicalDomain historical domain).product body.cartesian).map.value =
  change.rename.change.thenMap oldFn.name)

include kernel admitted parameters functionName in
/-- Recheck a native large external application, including its actual
    target argument and native code conversion. The historical domain
    is its strict chosen reindexing, as required by the native test. -/
theorem largeApply_recheck (token : Nat) {value : Value old.total}
    (found : source.largeApply old (.bound ⟨X, .externalProduct domain oldBody, prior⟩ oldFn oldOver) token = some value) :
    ∃ selected,
      target.largeApply next (.bound ⟨Y, .externalProduct (domain.reindex historical) newBody, later⟩ newFn newOver) token =
        some selected ∧ ValueChart change.rename.change value selected := by
  obtain ⟨native, arg, same, read, rfl⟩ := (Host.largeApply_iff source old prior domain oldBody oldFn oldOver token _).mp found
  let selected := newSelected change historical domain prior later parameters native arg same
  let applied := Value.applyAt later newBody newFn newOver (externalArgument later (domain.reindex historical) selected)
    (externalArgument_at later (domain.reindex historical) selected)
  refine ⟨applied, (Host.largeApply_iff target next later (domain.reindex historical) newBody newFn newOver token _).mpr
    ⟨change.nextExternal native, change.externalArgument native arg,
      selected_domain_eq change historical domain prior later parameters native same, kernel.arguments admitted read, rfl⟩,
    .bound ?_⟩
  exact SignatureMovingExternalApplicationReplay.applyAt_chart change.rename.change (canonicalDomain historical domain)
    body prior later oldFn newFn oldOver newOver
    (externalArgument prior domain (oldSelected domain prior native arg same))
    (externalArgument later (domain.reindex historical) selected)
    (externalArgument_at prior domain (oldSelected domain prior native arg same))
    (externalArgument_at later (domain.reindex historical) selected)
    parameters functionName (selected_argument_name change historical domain prior later parameters native arg same)

end NativeLarge

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsExternalKernelReplay
