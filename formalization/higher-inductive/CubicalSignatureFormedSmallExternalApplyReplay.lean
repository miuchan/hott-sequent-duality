import CubicalSignatureFormedValueReplay
import CubicalSignatureSmallExternalCatalogueRecheck
import CubicalSignatureSymbolicClosures
import CubicalSignatureMovingExternalApplicationReplay

namespace NatCubical.Glue.Sections.SignatureFormedSmallExternalApplyReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Argument Host Product ProductHead)
open SignatureFormedValueReplay (ValueChart CoreChart coreReads)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureSmallExternalRecheck (CutRead CutChart forwardFunction forwardFunction_observe)
open SignatureExternalProductLookupReindex (withProductCatalogue)
open SignatureSmallExternalCatalogueRecheck (QueryTests configuredProduct_replays_at)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument pulledArgument_over)
open SignatureSymbolicClosures (nativeSmallApply)
open SignatureLargeApplication (externalArgument)
open SignatureMovingExternalApplicationReplay (ArgumentReplay)
open SignatureFormationProductReplay (Chart)

universe u

noncomputable section

variable {Γ Δ : Context.{u}} (source target : Host.{u}) (change : Map Δ Γ)

/-- The target product lookup selects the reindexed actual source
head at the target's proved transported native code. -/
def ProductReplay : Prop :=
  ∀ {oldCode : Map Γ russellUniverse.{u}} {newCode : Map Δ russellUniverse.{u}},
    newCode = change.thenMap oldCode → ∀ {old : ProductHead oldCode}, source.product Γ oldCode = some old →
    ∃ next : ProductHead newCode, target.product Δ newCode = some next ∧ next.product = old.product.reindex change

/-- In a configured catalogue, strict formation supplies the exact
new key for each entry. The remaining test includes reflection, since
distinct old names can become equal under contextual substitution. -/
theorem ProductReplay.of_catalogue
    (oldEntries newEntries : ∀ scope : Context.{u}, List (Product scope))
    (selected : newEntries Δ = (oldEntries Γ).map (fun product => product.reindex change))
    (tests : ∀ (query : Map Γ russellUniverse.{u}) (product : Product Γ), product ∈ oldEntries Γ →
      (source.core.identity.converts product.form.name query ↔
        target.core.identity.converts (change.thenMap product.form.name) (change.thenMap query))) :
    ProductReplay (withProductCatalogue source oldEntries) (withProductCatalogue target newEntries) change := by
  intro oldCode newCode code_exact old found
  have checked : QueryTests source target change oldEntries oldCode newCode := by
    intro product listed
    rw [product.form_reindex, code_exact]
    exact tests oldCode product listed
  exact configuredProduct_replays_at source target change oldEntries newEntries selected newCode checked found

/-- The exact selected target argument projects to the old section
along the change, at the same external token. -/
def TokenReplay : Prop :=
  ∀ (product : Product Γ) {token : Nat} {before : Argument product.domain},
    source.argument Γ product.domain token = some before →
    ∃ after : Argument (product.domain.reindex change),
      target.argument Δ (product.domain.reindex change) token = some after ∧
      product.originalArgument change after = change.thenMap before.term.name

theorem TokenReplay.of_cartesian
    (tokens : ∀ (product : Product Γ) {token : Nat} {before : Argument product.domain},
      source.argument Γ product.domain token = some before →
      target.argument Δ (product.domain.reindex change) token = some (pullArgument change before)) :
    TokenReplay source target change := by
  intro product token before found
  exact ⟨pullArgument change before, tokens product found, pulledArgument_over change before⟩

private theorem argument_cast_read (host : Host.{u}) {X : Context.{u}}
    {first next : Fibrant.{u+1,u} X} (same : first = next) {token : Nat} {arg : Argument first}
    (found : host.argument X first token = some arg) :
    host.argument X next token = some (same ▸ arg) := by
  cases same
  exact found

private theorem argument_cast_coordinates {X : Context.{u}} {first next : Fibrant.{u+1,u} X}
    (same : first = next) (arg : Argument first) {d : Nat} (point : X.At d) :
    let casted : Argument next := same ▸ arg
    (casted.term.name.apply point).1 = (arg.term.name.apply point).1 ∧
      HEq (casted.term.name.apply point).2 (arg.term.name.apply point).2 := by
  cases same
  exact ⟨rfl, HEq.rfl⟩

private theorem identity_argument_name {X : Context.{u}} (family : Fibrant.{u+1,u} X)
    (arg : Argument (family.reindex (Map.identityMap X))) :
    (externalArgument (Map.identityMap X) family arg).name =
      (show Argument family from family.reindex_identity ▸ arg).term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  have coordinates := argument_cast_coordinates family.reindex_identity arg point
  exact Sigma.ext coordinates.1.symm coordinates.2.symm

private theorem argument_cast_roundtrip {X : Context.{u}} {first next : Fibrant.{u+1,u} X}
    (same : first = next) (arg : Argument next) :
    (show Argument next from same ▸ (show Argument first from same.symm ▸ arg)) = arg := by
  cases same
  rfl

/-- The already established moving-domain argument rule specializes
to the small cut, so the host need supply only one token replay law. -/
theorem TokenReplay.of_large (large : ArgumentReplay change source target) :
    TokenReplay source target change := by
  intro product token before found
  let old := product.domain
  let next := old.reindex change
  let moved := (Chart.smallReindex change old).toCartesian
  let beforeHere : Argument (old.reindex (Map.identityMap Γ)) := old.reindex_identity.symm ▸ before
  have read := argument_cast_read source old.reindex_identity.symm found
  have parameters : (Map.identityMap Δ).thenMap change = change.thenMap (Map.identityMap Γ) :=
    Map.equal_of_apply_eq fun _ => rfl
  obtain ⟨afterHere, afterRead, named⟩ := large moved parameters read
  let after : Argument next := next.reindex_identity ▸ afterHere
  have oldNames : (externalArgument (Map.identityMap Γ) old beforeHere).name = before.term.name := by
    rw [identity_argument_name]
    exact congrArg (fun argument : Argument old => argument.term.name)
      (argument_cast_roundtrip old.reindex_identity before)
  have nextNames : (externalArgument (Map.identityMap Δ) next afterHere).name = after.term.name :=
    identity_argument_name next afterHere
  refine ⟨after, argument_cast_read target next.reindex_identity afterRead, ?_⟩
  rw [oldNames, nextNames] at named
  exact named

/-- Recover the actual choices of the native small application,
including the erased function, product table and external argument. -/
theorem nativeSmallApply_iff (host : Host.{u}) (function : Value Γ) (token : Nat) (result : Value Γ) :
    nativeSmallApply host function token = some result ↔
      ∃ cut : CutRead host function token, result = cut.value := by
  change (function.eraseCore.bind fun value => match value with
    | .member code member =>
      (host.product Γ code).bind fun head =>
        (host.argument Γ head.product.domain token).bind fun arg => some (Value.core (head.apply member arg))
    | _ => none) = some result ↔ _
  constructor
  · intro found
    obtain ⟨observed, erased, selected⟩ := Option.bind_eq_some_iff.mp found
    cases observed with
    | code _ | codePath _ _ => cases selected
    | member code member =>
      obtain ⟨head, headRead, application⟩ := Option.bind_eq_some_iff.mp selected
      obtain ⟨argument, argumentRead, produced⟩ := Option.bind_eq_some_iff.mp application
      exact ⟨⟨code, member, erased, head, headRead, argument, argumentRead⟩, (Option.some.inj produced).symm⟩
  · rintro ⟨cut, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨.member cut.code cut.member, cut.erased,
      Option.bind_eq_some_iff.mpr ⟨cut.head, cut.productRead,
        Option.bind_eq_some_iff.mpr ⟨cut.argument, cut.argumentRead, rfl⟩⟩⟩

private theorem observe_cast {context : Context.{u}} {first next : Map context russellUniverse.{u}}
    (equality : first = next) (member : MemberAt first) :
    observeMember (show MemberAt next from equality ▸ member) = observeMember member := by
  cases equality
  rfl

/-- The chart of the actual erased function determines the chart at
the product head after both checked casts and the chosen Π comparison. -/
private theorem functions_along
    {product : Product Γ} {oldCode : Map Γ russellUniverse.{u}} {newCode : Map Δ russellUniverse.{u}}
    (oldName : product.form.name = oldCode) (nextName : (product.reindex change).form.name = newCode)
    {before : MemberAt oldCode} {after : MemberAt newCode} (related : MemberChart change before after) :
    MemberChart change (oldName.symm ▸ before) (forwardFunction product change (nextName.symm ▸ after)) := by
  let normalized : MemberAt (product.reindex change).form.name := nextName.symm ▸ after
  refine ⟨rfl, (forwardFunction_observe product change normalized).trans ?_⟩
  exact (observe_cast (product.form_reindex change) normalized).trans
    ((observe_cast nextName.symm after).trans
      (related.observed.trans (congrArg change.thenMap (observe_cast oldName.symm before).symm)))

/-- The actual linked function values and local host table rechecks
supply the entire native small application rule. -/
theorem nativeSmallApply_replay
    (products : ProductReplay source target change) (tokens : TokenReplay source target change)
    {function : Value Γ} {shifted : Value Δ} (related : ValueChart change function shifted) (token : Nat) :
    ReadAgrees (ValueChart change) (nativeSmallApply source function token) (nativeSmallApply target shifted token) := by
  intro result found
  obtain ⟨old, rfl⟩ := (nativeSmallApply_iff source function token _).mp found
  obtain ⟨nextCore, erased, observed⟩ := coreReads.erase related _ old.erased
  cases observed with
  | @member _ nextCode _ nextMember members =>
    obtain ⟨⟨nextProduct, formed⟩, productRead, reindexed⟩ := products members.code_exact old.productRead
    change nextProduct = old.head.product.reindex change at reindexed
    subst nextProduct
    obtain ⟨argument, argumentRead, projected⟩ := tokens old.head.product old.argumentRead
    let next : CutRead target shifted token := ⟨nextCode, nextMember, erased, ⟨_, formed⟩, productRead, argument, argumentRead⟩
    have charts : CutChart change old next :=
      ⟨rfl, functions_along change old.head.formed formed members, projected⟩
    exact ⟨next.value, (nativeSmallApply_iff target shifted token _).mpr ⟨next, rfl⟩, .core (.member (charts.result change old next))⟩

/-- The same native operation replays with a configured ordered
catalogue and its existing external argument lookup. -/
theorem catalogueSmallApply_replay
    (oldEntries newEntries : ∀ scope : Context.{u}, List (Product scope))
    (selected : newEntries Δ = (oldEntries Γ).map (fun product => product.reindex change))
    (tests : ∀ (query : Map Γ russellUniverse.{u}) (product : Product Γ), product ∈ oldEntries Γ →
      (source.core.identity.converts product.form.name query ↔
        target.core.identity.converts (change.thenMap product.form.name) (change.thenMap query)))
    (tokens : TokenReplay source target change)
    {function : Value Γ} {shifted : Value Δ} (related : ValueChart change function shifted) (token : Nat) :
    ReadAgrees (ValueChart change) (nativeSmallApply (withProductCatalogue source oldEntries) function token)
      (nativeSmallApply (withProductCatalogue target newEntries) shifted token) :=
  nativeSmallApply_replay (withProductCatalogue source oldEntries) (withProductCatalogue target newEntries) change
    (ProductReplay.of_catalogue source target change oldEntries newEntries selected tests) tokens related token


end
end NatCubical.Glue.Sections.SignatureFormedSmallExternalApplyReplay
