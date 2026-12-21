import CubicalSignatureFormedSmallExternalApplyReplay
import CubicalSignatureMovingExternalApplicationReplay

namespace NatCubical.Glue.Sections.SignatureExternalClosureCoverage

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureExternalProducts (Argument Host Product)
open SignatureLexicalTypeClosure (Value)
open SignatureFormedValueReplay (ValueChart coreReads)
open SignatureFormationProductReplay (Cartesian Chart)
open SignatureLexicalChartReindex (MemberChart)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureLargeApplication (Over externalArgument externalArgument_at)
open SignatureMovingExternalApplicationReplay
  (ArgumentReplay pullArgument externalLargeApply_replay)
open SignatureFormedSmallExternalApplyReplay
  (ProductReplay TokenReplay nativeSmallApply_iff nativeSmallApply_replay)
open SignatureExternalProductLookupReindex (withProductCatalogue productLookup productLookup_none_iff)
open SignatureSymbolicClosures (nativeSmallApply SmallExternalSection)

universe u v w

noncomputable section

private theorem recheck_result {A : Type v} {B : Type w} {related : A → B → Prop}
    {old : Option A} {next : Option B} (forward : ReadAgrees related old next)
    (existsOld : old.isSome) {newResult : B} (accepted : next = some newResult) :
    ∃ oldResult, old = some oldResult ∧ related oldResult newResult := by
  obtain ⟨first, found⟩ := Option.isSome_iff_exists.mp existsOld
  obtain ⟨last, read, observes⟩ := forward first found
  exact ⟨first, found, (Option.some.inj (read.symm.trans accepted)) ▸ observes⟩

variable {Γ Δ : Context.{u}} (change : Map Δ Γ) (source target : Host.{u})

/-- A reflected token hit needs only the actual domain square and its
current parameter maps. It need not choose a new target value. -/
def LargeArgumentReflection : Prop :=
  ∀ {X Y : Context.{u}} {base : Map Y X}
    {oldDomain : Fibrant.{u+1,u} X} {newDomain : Fibrant.{u+1,u} Y},
    Cartesian base (.small oldDomain) (.small newDomain) →
    ∀ {prior : Map Γ X} {later : Map Δ Y}, later.thenMap base = change.thenMap prior →
    ∀ token, (target.argument Δ (newDomain.reindex later) token).isSome →
      (source.argument Γ (oldDomain.reindex prior) token).isSome

/-- State the shared token policy as an equality of actual options.
The equality preserves success and excludes extra target-only hits. -/
def CartesianArgumentPolicy : Prop :=
  ∀ {X Y : Context.{u}} {base : Map Y X}
    {oldDomain : Fibrant.{u+1,u} X} {newDomain : Fibrant.{u+1,u} Y}
    (domains : Cartesian base (.small oldDomain) (.small newDomain))
    {prior : Map Γ X} {later : Map Δ Y} (parameters : later.thenMap base = change.thenMap prior)
    (token : Nat),
    target.argument Δ (newDomain.reindex later) token =
      (source.argument Γ (oldDomain.reindex prior) token).map (pullArgument change domains prior later parameters)

theorem CartesianArgumentPolicy.forward (policy : CartesianArgumentPolicy change source target) :
    ArgumentReplay change source target := by
  apply ArgumentReplay.ofCartesianReads
  intro X Y base oldDomain newDomain domains prior later parameters token oldArg found
  rw [policy domains parameters token, found, Option.map_some]

theorem CartesianArgumentPolicy.reflects (policy : CartesianArgumentPolicy change source target) :
    LargeArgumentReflection change source target := by
  intro X Y base oldDomain newDomain domains prior later parameters token found
  rwa [policy domains parameters token, Option.isSome_map] at found

/-- An accepted target external large cut reflects to a checked source
cut and replays the chart of its actual dependent result. -/
theorem large_cover (arguments : ArgumentReplay change source target)
    (reflects : LargeArgumentReflection change source target)
    {old : Value Γ} {next : Value Δ} (compare : ValueChart change old next) (token : Nat)
    {result : Value Δ} (accepted : Value.externalLargeApply target next token = some result) :
    ∃ before, Value.externalLargeApply source old token = some before ∧ ValueChart change before result := by
  apply recheck_result (externalLargeApply_replay change source target arguments compare token) _ accepted
  cases compare with
  | core _ => cases accepted
  | bound historical =>
    cases historical with
    | @along X Y oldForm newForm prior later base first next firstAt nextAt formation parameters _ =>
      cases formation with
      | @externalProduct _ _ _ oldDomain newDomain oldBody newBody domains body =>
        obtain ⟨nextArg, found, _⟩ :=
          (Value.externalLargeApply_product_iff target later newDomain newBody next nextAt token result).mp accepted
        obtain ⟨oldArg, oldRead⟩ := Option.isSome_iff_exists.mp
          (reflects domains parameters token (Option.isSome_of_eq_some found))
        let argument := externalArgument prior oldDomain oldArg
        let atArgument : Over oldDomain.family.projection prior argument := externalArgument_at prior oldDomain oldArg
        let before := Value.applyAt prior oldBody first firstAt argument atArgument
        exact Option.isSome_of_eq_some
          ((Value.externalLargeApply_product_iff source prior oldDomain oldBody first firstAt token before).mpr
            ⟨oldArg, oldRead, rfl⟩)
      | «universe» | decoded | codeIdentity | inductiveProduct => cases accepted

/-- Related formed values have the same native erasure availability.
This permits reflecting a successful use of a target member. -/
theorem erase_available {old : Value Γ} {next : Value Δ} (compare : ValueChart change old next) :
    old.eraseCore.isSome ↔ next.eraseCore.isSome := by
  cases compare with
  | core _ => rfl
  | bound historical =>
    cases historical with
    | along formation _ _ => cases formation <;> rfl

theorem erased_member_reflects {old : Value Γ} {next : Value Δ} (compare : ValueChart change old next)
    {code : Map Δ russellUniverse.{u}} {member : MemberAt code}
    (accepted : next.eraseCore = some (.member code member)) :
    ∃ (firstCode : Map Γ russellUniverse.{u}) (first : MemberAt firstCode),
      old.eraseCore = some (.member firstCode first) ∧ MemberChart change first member := by
  obtain ⟨original, found⟩ := Option.isSome_iff_exists.mp
    ((erase_available change compare).mpr (Option.isSome_of_eq_some accepted))
  obtain ⟨actual, read, charts⟩ := coreReads.erase compare original found
  have exactMember := Option.some.inj (read.symm.trans accepted)
  subst actual
  cases charts with
  | member observes => exact ⟨_, _, found, observes⟩

/-- Only reflect the existence of a selected product lookup at the
actual transported code. The forward lookup fixes the target head. -/
def ProductReflection : Prop :=
  ∀ {oldCode : Map Γ russellUniverse.{u}} {nextCode : Map Δ russellUniverse.{u}},
    nextCode = change.thenMap oldCode →
    (target.product Δ nextCode).isSome → (source.product Γ oldCode).isSome

/-- The same ordered catalogue decisions reflect native product
availability at the actually transported query code. -/
theorem ProductReflection.of_catalogue
    (before after : ∀ context : Context.{u}, List (Product context))
    (entries : after Δ = (before Γ).map (fun product => product.reindex change))
    (tests : ∀ (query : Map Γ russellUniverse.{u}) (entry : Product Γ), entry ∈ before Γ →
      (source.core.identity.converts entry.form.name query ↔
        target.core.identity.converts (change.thenMap entry.form.name) (change.thenMap query))) :
    ProductReflection change (withProductCatalogue source before) (withProductCatalogue target after) := by
  intro oldCode newCode named found
  subst newCode
  change (productLookup target.core.identity (change.thenMap oldCode) (after Δ)).isSome at found
  change (productLookup source.core.identity oldCode (before Γ)).isSome
  rw [entries] at found
  cases checked : productLookup source.core.identity oldCode (before Γ) with
  | some _ => rfl
  | none =>
    have rejected := (productLookup_none_iff source.core.identity target.core.identity oldCode change
      (before Γ) (fun product => product.reindex change) (fun product _ => product.form_reindex change)
      (tests oldCode)).mp checked
    rw [rejected] at found
    cases found

/-- A reflected small argument read uses the actual original and
reindexed domains of the selected product. -/
def TokenReflection : Prop :=
  ∀ (product : Product Γ) (token : Nat),
    (target.argument Δ (product.domain.reindex change) token).isSome →
    (source.argument Γ product.domain token).isSome

/-- The already reflected large token law specializes to the
current domains of a small cut. -/
theorem TokenReflection.of_large (large : LargeArgumentReflection change source target) :
    TokenReflection change source target := by
  intro product token found
  let domain := product.domain
  let next := domain.reindex change
  have parameters : (Map.identityMap Δ).thenMap change = change.thenMap (Map.identityMap Γ) :=
    Map.equal_of_apply_eq fun _ => rfl
  have current : (target.argument Δ (next.reindex (Map.identityMap Δ)) token).isSome := by
    rwa [next.reindex_identity]
  have earlier := large (Chart.smallReindex change domain).toCartesian parameters token current
  have names := congrArg (fun family => (source.argument Γ family token).isSome) domain.reindex_identity
  exact names.symm.trans earlier

/-- A configured small cut already has a checked source head. Only
the external argument needs reflecting and the forward head lookup
identifies its actual target domain. -/
theorem small_cover_of_section (products : ProductReplay source target change) (tokens : TokenReplay source target change)
    (reflectedToken : TokenReflection change source target)
    (old : SmallExternalSection source Γ) {next : Value Δ}
    (compare : ValueChart change old.native next) (token : Nat)
    {result : Value Δ} (accepted : nativeSmallApply target next token = some result) :
    ∃ before, nativeSmallApply source old.native token = some before ∧ ValueChart change before result := by
  apply recheck_result (nativeSmallApply_replay source target change products tokens compare token) _ accepted
  obtain ⟨cut, _⟩ := (nativeSmallApply_iff target next token result).mp accepted
  obtain ⟨actual, read, related⟩ := coreReads.erase compare _ old.erased
  have same := Option.some.inj (read.symm.trans cut.erased)
  subst actual
  cases related with
  | member names =>
    obtain ⟨nextHead, nextRead, reindexed⟩ := products names.code_exact old.resolves
    have headExact : cut.head = nextHead := Option.some.inj (cut.productRead.symm.trans nextRead)
    have productExact : cut.head.product = old.head.product.reindex change :=
      (congrArg (fun actual => actual.product) headExact).trans reindexed
    have domainExact : cut.head.product.domain = old.head.product.domain.reindex change :=
      congrArg Product.domain productExact
    have tokenHit : (target.argument Δ (old.head.product.domain.reindex change) token).isSome := by
      rw [← domainExact]
      exact Option.isSome_of_eq_some cut.argumentRead
    obtain ⟨argument, argumentRead⟩ := Option.isSome_iff_exists.mp (reflectedToken old.head.product token tokenHit)
    exact Option.isSome_of_eq_some ((old.applies token (old.instantiate argument)).mpr ⟨argument, argumentRead, rfl⟩)

/-- Cover an actual target small cut when the source product has not
already been selected by a checked template. -/
theorem small_cover (products : ProductReplay source target change) (tokens : TokenReplay source target change)
    (reflectedProduct : ProductReflection change source target)
    (reflectedToken : TokenReflection change source target)
    {old : Value Γ} {next : Value Δ} (compare : ValueChart change old next) (token : Nat)
    {result : Value Δ} (accepted : nativeSmallApply target next token = some result) :
    ∃ before, nativeSmallApply source old token = some before ∧ ValueChart change before result := by
  obtain ⟨cut, _⟩ := (nativeSmallApply_iff target next token result).mp accepted
  obtain ⟨oldCode, member, erased, names⟩ := erased_member_reflects change compare cut.erased
  obtain ⟨head, headRead⟩ := Option.isSome_iff_exists.mp
    (reflectedProduct names.code_exact (Option.isSome_of_eq_some cut.productRead))
  let before : SmallExternalSection source Γ := ⟨oldCode, member, old, erased, head, headRead⟩
  exact small_cover_of_section change source target products tokens reflectedToken before compare token accepted


end
end NatCubical.Glue.Sections.SignatureExternalClosureCoverage
