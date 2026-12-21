import CubicalSignatureKaposiKovacsExternalKernelReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsNativeExternalReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureExternalProducts (Product)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over)
open SignatureKaposiKovacsExternalKernelReplay (Kernel largeApply_recheck)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureFormationProductReplay (Cartesian)
open SignatureFormationRecheck (FormationChart)
open SignatureFormedValueReplay (ValueChart coreReads)

universe u

noncomputable section

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel source target Admits)
variable {old next : Scope.{u}} (change : ScopeChange old next) (admitted : Admits change.base)

private theorem product_name {X Y : Context.{u}} {map : Map Y X} (original : Product X) (moved : Product Y)
    (domain : original.domain.reindex map = moved.domain)
    (body : moved.body.name = (original.domain.family.realizedMap map (congrArg Fibrant.family domain)).value.thenMap
      original.body.name) :
    moved.form.name = map.thenMap original.form.name := by
  rcases moved with ⟨domain', codomain⟩
  change _ = domain' at domain
  subst domain'
  exact (congrArg (fun name => SmallDisplayedProducts.code (original.domain.reindex map)
    (Russell.decodeFibrant name)) body).trans (original.form_reindex map)

include kernel admitted in
/-- The product branch uses the one actual selected external token and
    recursively rechecks its body in the canonical external opening.
    No restriction on the form of that body is imposed here. -/
theorem infinitaryProduct_recheck {body movedBody : RawTerm} {token : Nat}
    (bodies : ∀ {domain : Fibrant.{u+1,u} old.base}, source.external.type old.base token = some domain →
      ReadAgrees (ValueChart (change.underExternal domain).rename.change)
        (RawTerm.elaborate source (old.underExternal domain) body)
        (RawTerm.elaborate target (next.underExternal (change.nextExternal domain)) movedBody)) :
    ReadAgrees (ValueChart change.rename.change) (RawTerm.elaborate source old (.infinitaryProduct token body))
      (RawTerm.elaborate target next (.infinitaryProduct token movedBody)) := by
  intro result accepted
  obtain ⟨domain, domainAt, codomain, codomainAt, rfl⟩ :=
    (RawTerm.infinitary_product_iff source old token body result).mp accepted
  obtain ⟨bodyValue, bodyAt, erased⟩ := Option.bind_eq_some_iff.mp (code_iff_erase.mp codomainAt)
  obtain ⟨newValue, newBodyAt, observed⟩ := bodies domainAt bodyValue bodyAt
  obtain ⟨native, newErasure, chart⟩ := coreReads.erase observed (.code codomain) erased
  cases chart with
  | @code _ codomain' names =>
    let original : Product old.total := ⟨domain.reindex old.parameters, codomain⟩
    let moved : Product next.total := ⟨(change.nextExternal domain).reindex next.parameters, codomain'⟩
    have checked : RawTerm.code target (next.underExternal (change.nextExternal domain)) movedBody = some codomain' :=
      code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, newBodyAt, newErasure⟩)
    exact ⟨.core (.code moved.form), (RawTerm.infinitary_product_iff target next token movedBody _).mpr
      ⟨change.nextExternal domain, kernel.domains admitted domainAt, codomain', checked, rfl⟩,
      .core (.code (product_name original moved (change.domain_eq domain) names))⟩

/-- A large external head comparison retains the actual historical
    product. The chosen domain must be the canonical reindexing:
    a Cartesian isomorphism alone does not decide the literal native
    argument-type test. -/
inductive LargeHead : Value old.total → Value next.total → Prop where
  | external {X Y : Context.{u}} {historical : Map Y X}
      {domain : Fibrant.{u+1,u} X}
      {oldBody : TypeForm domain.family.total} {newBody : TypeForm (domain.reindex historical).family.total}
      {prior : Map old.total X} {later : Map next.total Y}
      {oldFn : Term old.total (TypeForm.externalProduct domain oldBody).formed.total}
      {newFn : Term next.total (TypeForm.externalProduct (domain.reindex historical) newBody).formed.total}
      {oldOver : Over (TypeForm.externalProduct domain oldBody).formed.projection prior oldFn}
      {newOver : Over (TypeForm.externalProduct (domain.reindex historical) newBody).formed.projection later newFn}
      (parameters : later.thenMap historical = change.rename.change.thenMap prior)
      (body : FormationChart (domain.family.reindexFamilyMap historical).value oldBody newBody)
      (functionName : newFn.name.thenMap
        ((⟨domain.family.reindexFamilyMap historical, domain.family.reindexLift historical⟩ :
          Cartesian historical (.small domain) (.small (domain.reindex historical))).product body.cartesian).map.value =
          change.rename.change.thenMap oldFn.name) :
      LargeHead (.bound ⟨X, .externalProduct domain oldBody, prior⟩ oldFn oldOver)
        (.bound ⟨Y, .externalProduct (domain.reindex historical) newBody, later⟩ newFn newOver)

include kernel admitted in
theorem largeHead_apply {first shifted : Value _} (head : LargeHead change first shifted) (token : Nat) :
    ReadAgrees (ValueChart change.rename.change) (source.largeApply old first token) (target.largeApply next shifted token) := by
  intro value accepted
  cases head with
  | @external X Y historical domain oldBody newBody prior later oldFn newFn oldOver newOver parameters body names =>
    exact largeApply_recheck kernel change admitted historical domain prior later parameters body oldFn newFn oldOver newOver
      names token accepted

include kernel admitted in
/-- Re-run the actual written external cut using the recursive function
    read and the comparison of its historical large product. -/
theorem externalApply_recheck {function movedFunction : RawTerm} {token : Nat}
    (functions : ReadAgrees (LargeHead change) (RawTerm.elaborate source old function)
      (RawTerm.elaborate target next movedFunction)) :
    ReadAgrees (ValueChart change.rename.change) (RawTerm.elaborate source old (.externalApply function token))
      (RawTerm.elaborate target next (.externalApply movedFunction token)) := by
  intro result accepted
  rw [RawTerm.elaborate] at accepted ⊢
  obtain ⟨first, firstAt, cut⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨shifted, shiftedAt, inputs⟩ := functions first firstAt
  obtain ⟨moved, rewritten, chart⟩ := largeHead_apply kernel change admitted inputs token result cut
  exact ⟨moved, Option.bind_eq_some_iff.mpr ⟨shifted, shiftedAt, rewritten⟩, chart⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsNativeExternalReplay
