import CubicalSignatureKaposiKovacsNativeExternalReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsNativeLargeChartReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over externalArgument externalArgument_at)
open SignatureFormationProductReplay (Cartesian)
open SignatureFormationRecheck (FormationChart)
open SignatureFormedValueReplay (ValueChart)
open SignatureLexicalRecheckAssembly (ReadAgrees)

universe u

noncomputable section

/-- Retag the whole external domain along equality in its current scope. -/
def retagDomain {C : Context.{u}} {D E : Fibrant.{u+1,u} C} (same : D = E) :
    Map D.family.total E.family.total := by
  cases same
  exact Map.identityMap _

private theorem read_retagDomain {C : Context.{u}} {D E : Fibrant.{u+1,u} C} (same : D = E)
    (arg : Argument D) : (show Argument E from same ▸ arg).term.name = arg.term.name.thenMap (retagDomain same) := by
  cases same
  rfl

variable {old next : Scope.{u}} (change : ScopeChange old next)
variable {X Y : Context.{u}} {base : Map Y X} {oldDomain : Fibrant.{u+1,u} X} {newDomain : Fibrant.{u+1,u} Y}
variable (domains : Cartesian base (.small oldDomain) (.small newDomain))
variable (prior : Map old.total X) (later : Map next.total Y)
variable (native : Fibrant.{u+1,u} old.base)
variable (oldMatch : native.reindex old.parameters = oldDomain.reindex prior)

/-- Compare the two external token domain maps after pulling back to the
    actual application scopes. An equality between whole historical
    domains is unnecessary. -/
structure SelectedDomain : Prop where
  domain_exact : (change.nextExternal native).reindex next.parameters = newDomain.reindex later
  square : (retagDomain domain_exact).thenMap ((newDomain.family.reindexFamilyMap later).value.thenMap domains.map.value) =
    (change.totalComparison native).value.thenMap
      ((retagDomain oldMatch).thenMap (oldDomain.family.reindexFamilyMap prior).value)

private theorem argument_name (chart : SelectedDomain change domains prior later native oldMatch)
    (arg : Argument native) :
    (externalArgument later newDomain (chart.domain_exact ▸
      pullArgument next.parameters (change.externalArgument native arg))).name.thenMap domains.map.value =
      change.rename.change.thenMap (externalArgument prior oldDomain (oldMatch ▸ pullArgument old.parameters arg)).name := by
  change ((show Argument (newDomain.reindex later) from chart.domain_exact ▸
      pullArgument next.parameters (change.externalArgument native arg)).term.name.thenMap
        (newDomain.family.reindexFamilyMap later).value).thenMap domains.map.value =
      change.rename.change.thenMap ((show Argument (oldDomain.reindex prior) from oldMatch ▸
        pullArgument old.parameters arg).term.name.thenMap (oldDomain.family.reindexFamilyMap prior).value)
  rw [read_retagDomain, read_retagDomain]
  have moved := change.external_argument_named native arg
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply
    ((pullArgument next.parameters (change.externalArgument native arg)).term.name.apply point)) chart.square).trans
      (congrArg (fun item => (oldDomain.family.reindexFamilyMap prior).value.apply ((retagDomain oldMatch).apply item))
        (congrArg (fun map => map.apply point) moved))

section Application

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (kernel : Kernel source target Admits) (admitted : Admits change.base)

include kernel admitted in
/-- Recheck at an independently read historical Cartesian product.
    The selected domain law is local to the actual token and chart. -/
theorem largeApply_bound_rechecks
    {oldBody : TypeForm oldDomain.family.total} {newBody : TypeForm newDomain.family.total}
    (body : FormationChart domains.map.value oldBody newBody)
    (first : Term old.total (TypeForm.externalProduct oldDomain oldBody).formed.total)
    (shifted : Term next.total (TypeForm.externalProduct newDomain newBody).formed.total)
    (firstAt : Over (TypeForm.externalProduct oldDomain oldBody).formed.projection prior first)
    (shiftedAt : Over (TypeForm.externalProduct newDomain newBody).formed.projection later shifted)
    (parameters : later.thenMap base = change.rename.change.thenMap prior)
    (named : shifted.name.thenMap (domains.product body.cartesian).map.value = change.rename.change.thenMap first.name)
    (token : Nat)
    (choice : ∀ {native : Fibrant.{u+1,u} old.base} {argument : Argument native},
      source.external.term old.base token = some ⟨native, argument⟩ →
      ∀ same : native.reindex old.parameters = oldDomain.reindex prior, SelectedDomain change domains prior later native same) :
    ReadAgrees (ValueChart change.rename.change)
      (source.largeApply old (.bound ⟨X, .externalProduct oldDomain oldBody, prior⟩ first firstAt) token)
      (target.largeApply next (.bound ⟨Y, .externalProduct newDomain newBody, later⟩ shifted shiftedAt) token) := by
  intro result found
  obtain ⟨native, arg, same, read, rfl⟩ :=
    (Host.largeApply_iff source old prior oldDomain oldBody first firstAt token _).mp found
  let compared := choice read same
  let selected : Argument (newDomain.reindex later) :=
    compared.domain_exact ▸ pullArgument next.parameters (change.externalArgument native arg)
  let moved := Value.applyAt later newBody shifted shiftedAt (externalArgument later newDomain selected)
    (externalArgument_at later newDomain selected)
  refine ⟨moved, (Host.largeApply_iff target next later newDomain newBody shifted shiftedAt token _).mpr
    ⟨_, change.externalArgument native arg, compared.domain_exact, kernel.arguments admitted read, rfl⟩, .bound ?_⟩
  exact SignatureMovingExternalApplicationReplay.applyAt_chart change.rename.change domains body prior later
    first shifted firstAt shiftedAt (externalArgument prior oldDomain (same ▸ pullArgument old.parameters arg))
    (externalArgument later newDomain selected) (externalArgument_at prior oldDomain _)
    (externalArgument_at later newDomain selected) parameters named
    (argument_name change domains prior later native same compared arg)

/-- Supply the comparison of the selected external domain for each
    historical product chart and actual source token read. -/
def DomainsReplay (source : Host.{u}) (change : ScopeChange old next) : Prop :=
  ∀ {X Y : Context.{u}} {base : Map Y X} {oldDomain : Fibrant.{u+1,u} X} {newDomain : Fibrant.{u+1,u} Y}
    (domains : Cartesian base (.small oldDomain) (.small newDomain))
    {prior : Map old.total X} {later : Map next.total Y}
    (_ : later.thenMap base = change.rename.change.thenMap prior)
    {token : Nat} {native : Fibrant.{u+1,u} old.base} {argument : Argument native}
    (_ : source.external.term old.base token = some ⟨native, argument⟩)
    (oldMatch : native.reindex old.parameters = oldDomain.reindex prior),
    SelectedDomain change domains prior later native oldMatch

include kernel admitted in
theorem largeApply_rechecks (choice : DomainsReplay source change)
    {first : Value old.total} {shifted : Value next.total}
    (values : ValueChart change.rename.change first shifted) (token : Nat) :
    ReadAgrees (ValueChart change.rename.change) (source.largeApply old first token)
      (target.largeApply next shifted token) := by
  intro result found
  cases values with
  | core chart =>
    unfold Host.largeApply at found
    obtain ⟨⟨_, _⟩, _, impossible⟩ := Option.bind_eq_some_iff.mp found
    cases impossible
  | bound chart =>
    cases chart with
    | @along X Y oldForm nextForm prior later base first shifted firstAt shiftedAt formation parameters named =>
      cases formation with
      | @externalProduct _ _ base oldDomain newDomain oldBody newBody domains body =>
        exact largeApply_bound_rechecks change domains prior later kernel admitted body first shifted firstAt shiftedAt
          parameters named token (choice domains parameters) result found
      | «universe» | decoded | codeIdentity | inductiveProduct =>
        unfold Host.largeApply at found
        obtain ⟨⟨_, _⟩, _, impossible⟩ := Option.bind_eq_some_iff.mp found
        cases impossible

end Application

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsNativeLargeChartReplay
