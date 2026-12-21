import CubicalSignatureNativeResolvedCodeIdentityExecution
import CubicalSignatureNativeRawLocalizedCodeJMethodGeometry

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityMotives

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center CallPath opened binder)
open SignatureNativeRawMemberSlotJ (MemberReader atGeometry)
open SignatureNativeMotiveMatching (Slots MatchingRead)
open SignatureNativeRawLocalizedCodeJPreparation
  (SupportedMotive opening openedCodes openedSupport slotMatching matchingSlots
    readWith methodMotion preparedMethod MethodLaws fromPrepared)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixResolvedCodeJ (Method)
open SignatureNativeRawLocalizedCodeJPositive (Backend)
open SignatureNativeRawLocalizedCodeJMethodGeometry (checkMethod_replays sameMethod)
open SignatureNativeOpenedMotiveSupport (findCarrier)
open SignatureNativeRawMemberSlotIdentityCompiler (guardCertificate)
open SignatureNativeScopedGuardCertificates (storedCode_replays)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (next header)
open SignatureNativeResolvedCodeIdentityPathGeometry (arity)
open SignatureNativeResolvedCodeIdentityRebinding (SignedNames rebound center callPath endpointRead)
open SignatureNativeResolvedCodeIdentityExecution (Prepared Return package)

universe u

noncomputable section
set_option maxHeartbeats 2600000

/-- The written external products carry only the domain lookup at each
    successive lexical scope. The leaf is the original retained code slot. -/
inductive ProductSpine (host : Host.{u}) (slot : Nat) : Scope.{u} → RawTerm → Type (u + 2) where
  | leaf (scope : Scope.{u}) : ProductSpine host slot scope (.variable slot)
  | step {scope : Scope.{u}} {token : Nat} {body : RawTerm} {domain : Fibrant.{u+1,u} scope.base}
      (selected : host.external.type scope.base token = some domain)
      (inner : ProductSpine host slot (scope.underExternal domain) body) :
      ProductSpine host slot scope (.infinitaryProduct token body)

namespace ProductSpine

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {slot : Nat} {scope : Scope.{u}}
  {site : Site P.paths scope} {source : RawTerm}

/-- Interpret all binders through the normal external product construction.
    No separate matching certificate for a product is an input. -/
def interpreted : {scope : Scope.{u}} → {site : Site P.paths scope} → {source : RawTerm} →
    ProductSpine host slot scope source → MatchingRead host site (.variable slot) → MatchingRead host site source
  | _, _, _, .leaf _, seed => seed
  | _, _, _, .step selected inner, seed => (interpreted inner (seed.external _)).product selected
termination_by structural _ _ _ spine _ => spine

/-- The ordinary recursive checker returns exactly the constructed
    dependent code family on the opened product telescope. -/
theorem replays (spine : ProductSpine host slot scope source)
    (slots : Slots host site) (leaf : MatchingRead host site (.variable slot))
    (reads : slots slot = some leaf) :
    SignatureNativeMotiveMatching.read slots source = some (spine.interpreted leaf) := by
  induction spine with
  | leaf _ => simpa only [SignatureNativeMotiveMatching.read, interpreted] using reads
  | @step current token body domain selected inner ih =>
    rw [interpreted]
    exact SignatureNativeMotiveMatching.read_product_replays slots selected
      (ih (fun i => (slots i).map (·.external domain)) (leaf.external domain)
        (congrArg (Option.map (·.external domain)) reads))

end ProductSpine

section MethodRead

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {U : Universe P} {start motive method reached proof : RawTerm}
  (found : Elimination host scope start motive method reached proof)
  (center : Center host site U start found.first) (path : CallPath found center)
  (members : MemberReader host site) (prepared : SupportedMotive found center)
  (chosen : Method found center prepared.read.tree.evaluate (prepared.read.tree.motions prepared.read.leaves))

private def preparedBackend : (backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint :=
  ⟨⟨U, center, prepared.read.tree.evaluate, prepared.read.tree.motions prepared.read.leaves, chosen, path⟩,
    prepared.matching⟩

/-- Both the retained-method route and the kernel-only route produce the
    same actual method, because its checked payload determines the whole lift. -/
private theorem readWith_replays :
    readWith found center path members prepared = some (preparedBackend found center path prepared chosen) := by
  have kernel := checkMethod_replays found center prepared.read.tree.evaluate
    (prepared.read.tree.motions prepared.read.leaves) chosen
  cases member : members method with
  | none => simp only [readWith, member, Option.bind_none, Option.orElse_none, kernel, preparedBackend]
  | some stored =>
    cases aligned : atGeometry
        (methodMotion found center prepared.read.tree.evaluate (prepared.read.tree.motions prepared.read.leaves)) stored with
    | none =>
      simp only [readWith, member, Option.bind_some, aligned, Option.map_none, Option.orElse_none, kernel, preparedBackend]
    | some previous =>
      have same := sameMethod found center prepared.read.tree.evaluate (prepared.read.tree.motions prepared.read.leaves)
        (preparedMethod found center prepared.read.tree.evaluate (prepared.read.tree.motions prepared.read.leaves)
          previous.val previous.property) chosen
      simp only [readWith, member, Option.bind_some, aligned, Option.map_some, Option.orElse_some, same, preparedBackend]

end MethodRead

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  (built : Generated (next lower upper).paths (arity lower upper)) (names : SignedNames lower upper)
  {start motive method reached : RawTerm}
  (found : Elimination host (scope.bind (header lower upper).type) start motive method reached (.variable 0))

private abbrev atCenter := center lower upper built names found
private abbrev atSite := rebound lower upper built names
private abbrev atPath := callPath lower upper built names found

variable (choices : Choices B host) (codes : CodeSlots host (atSite lower upper built names))
  (supported : Option (SupportedSlots codes))
  (members : MemberReader host (atSite lower upper built names))

/-- Open the actual motive slots. Slot one uses the moving endpoint
    of the retained common line. Old code slots pass through the normal
    two-binder opening and matching search. -/
def slots : Slots host (opened (atCenter lower upper built names found)) :=
  matchingSlots found (atCenter lower upper built names found) choices codes supported
    (endpointRead lower upper built names found)

theorem moving_slot :
    slots lower upper built names found choices codes supported 1 = some (endpointRead lower upper built names found) :=
  rfl

/-- The older code is weakened through the actual fresh endpoint and proof
    binders. Its raw address increases by two. -/
def retainCode (slot : Nat) (code : Read host (atSite lower upper built names) (.variable slot)) :
    Read host (opened (atCenter lower upper built names found)) (.variable (slot + 2)) :=
  Read.retain slot (opening found (atCenter lower upper built names found))
    (ScopeWeakening.motive (scope.bind (header lower upper).type) (binder (code := found.first))) rfl code

set_option backward.isDefEq.respectTransparency false in
theorem retained_slot {slot : Nat} {code : Read host (atSite lower upper built names) (.variable slot)}
    (stored : codes.variableAt slot = some code)
    {support : EndpointSupport (next lower upper) (retainCode lower upper built names found slot code).tree.evaluate.endpoint}
    (checked : slotMatching choices (openedCodes found (atCenter lower upper built names found) codes none)
      (supported.map (openedSupport found (atCenter lower upper built names found) codes))
      (retainCode lower upper built names found slot code) = some (@support)) :
    slots lower upper built names found choices codes supported (slot + 2) =
      some ⟨retainCode lower upper built names found slot code, @support⟩ := by
  simp only [slots, matchingSlots, openedCodes, stored]
  change (slotMatching choices (openedCodes found (atCenter lower upper built names found) codes none)
    (supported.map (openedSupport found (atCenter lower upper built names found) codes))
    (retainCode lower upper built names found slot code)).map _ = _
  exact congrArg (Option.map fun matching =>
    (⟨retainCode lower upper built names found slot code, @matching⟩ :
      MatchingRead host (opened (atCenter lower upper built names found)) (.variable (slot + 2)))) checked

set_option backward.isDefEq.respectTransparency false in
/-- Retained code evidence suffices for the ordinary matching search.
    A missing carrier or freshly inferred guard certificate is covered by
    the original supported slot through the two-binder opening. -/
theorem retained_slot_available (known : SupportedSlots codes) {slot : Nat}
    {code : Read host (atSite lower upper built names) (.variable slot)}
    (stored : codes.variableAt slot = some code) :
    (slots lower upper built names found choices codes (some known) (slot + 2)).isSome := by
  let current := atCenter lower upper built names found
  let moved := openedCodes found current codes none
  let evidence := openedSupport found current codes known
  let entry := retainCode lower upper built names found slot code
  have moved_reads : moved.variableAt (slot + 2) = some entry := by
    change (codes.variableAt slot).map _ = some entry
    rw [stored]
    rfl
  have fallback := storedCode_replays moved (some evidence) moved_reads rfl
  have available : (slotMatching choices moved (some evidence) entry).isSome := by
    unfold slotMatching
    cases carrier : findCarrier entry.tree.evaluate.endpoint with
    | some support => simp only [Option.orElse_some, Option.isSome_some]
    | none =>
      cases guarded : guardCertificate choices entry with
      | some guard => simp only [Option.orElse_none, Option.orElse_some, Option.map_some, Option.isSome_some]
      | none => simp only [Option.orElse_none, fallback, Option.map_some, Option.isSome_some]
  obtain ⟨support, selected⟩ := Option.isSome_iff_exists.mp available
  exact Option.isSome_iff_exists.mpr
    ⟨⟨entry, @support⟩, retained_slot lower upper built names found choices codes (some known) stored selected⟩

/-- Run the ordinary motive reader over the complete common resolution. -/
def readMotive : Option (SupportedMotive found (atCenter lower upper built names found)) :=
  (SignatureNativeMotiveMatching.read (slots lower upper built names found choices codes supported) motive).map
    fun actual => ⟨actual.code, actual.matching⟩

/-- Products over earlier code slots are read through the same recursive
    motive checker, with matching recovered from the retained slot evidence. -/
theorem retained_products_read (known : SupportedSlots codes) {slot : Nat}
    {code : Read host (atSite lower upper built names) (.variable slot)}
    (stored : codes.variableAt slot = some code)
    (spine : ProductSpine host (slot + 2)
      ((scope.bind (header lower upper).type).underMotive (binder (code := found.first))) motive) :
    (readMotive lower upper built names found choices codes (some known)).isSome := by
  obtain ⟨seed, reads⟩ := Option.isSome_iff_exists.mp
    (retained_slot_available lower upper built names found choices codes known stored)
  unfold readMotive
  rw [spine.replays (slots lower upper built names found choices codes (some known)) seed reads]
  rfl

/-- Prepare a read motive by running the existing reached method checker
    at its reflexivity display. -/
def prepare : Option (Prepared lower upper built names found) :=
  (readMotive lower upper built names found choices codes supported).bind
    (readWith found (atCenter lower upper built names found) (atPath lower upper built names found) members)

theorem prepare_endpoint (same : motive = .variable 1) :
    prepare lower upper built names found choices codes supported members =
      SignatureNativeResolvedCodeIdentityRebinding.prepareEndpoint lower upper built names found members same := by
  subst motive
  unfold prepare readMotive SignatureNativeResolvedCodeIdentityRebinding.prepareEndpoint
  rw [SignatureNativeMotiveMatching.read, moving_slot]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Localize the computed result of a successfully prepared dependent motive. -/
def execute : Option (Return lower upper) :=
  @Option.map (Prepared lower upper built names found) (Return lower upper)
    (package lower upper built names found) (prepare lower upper built names found choices codes supported members)

theorem execute_reads (ready : Prepared lower upper built names found)
    (obtained : prepare lower upper built names found choices codes supported members = some ready) :
    execute lower upper built names found choices codes supported members =
      some (package lower upper built names found ready) :=
  congrArg (Option.map (package lower upper built names found)) obtained

section Products

variable (spine : ProductSpine host 1
  ((scope.bind (header lower upper).type).underMotive (binder (code := found.first))) motive)

/-- The endpoint family inside a finite written external product spine
    is computed from the actual whole path, with its exact endpoint matching. -/
def products : SupportedMotive found (atCenter lower upper built names found) :=
  let actual := spine.interpreted (endpointRead lower upper built names found)
  ⟨actual.code, actual.matching⟩

theorem products_read :
    readMotive lower upper built names found choices codes supported =
      some (products lower upper built names found spine) := by
  unfold readMotive products
  rw [spine.replays (slots lower upper built names found choices codes supported)
    (endpointRead lower upper built names found) (moving_slot lower upper built names found choices codes supported)]
  rfl

theorem products_prepare :
    prepare lower upper built names found choices codes supported members =
      readWith found (atCenter lower upper built names found) (atPath lower upper built names found) members
        (products lower upper built names found spine) := by
  unfold prepare
  rw [products_read lower upper built names found choices codes supported spine]
  rfl

private abbrev body := (products lower upper built names found spine).read.tree.evaluate
private abbrev motion := (products lower upper built names found spine).read.tree.motions
    (products lower upper built names found spine).read.leaves

/-- The actual reflexivity method constructed from its two structural
    laws determines the result roof, including its entire filler read. -/
def productResult
    (methodLaws : MethodLaws found (atCenter lower upper built names found)
      (body lower upper built names found spine) (motion lower upper built names found spine)) :
    Prepared lower upper built names found :=
  preparedBackend found (atCenter lower upper built names found) (atPath lower upper built names found)
    (products lower upper built names found spine)
    (fromPrepared found (atCenter lower upper built names found) (body lower upper built names found spine)
      (motion lower upper built names found spine) methodLaws)

theorem products_prepare_reads
    (methodLaws : MethodLaws found (atCenter lower upper built names found)
      (body lower upper built names found spine) (motion lower upper built names found spine)) :
    prepare lower upper built names found choices codes supported members =
      some (productResult lower upper built names found spine methodLaws) :=
  (products_prepare lower upper built names found choices codes supported members spine).trans
    (readWith_replays found (atCenter lower upper built names found) (atPath lower upper built names found) members
      (products lower upper built names found spine)
      (fromPrepared found (atCenter lower upper built names found) (body lower upper built names found spine)
        (motion lower upper built names found spine) methodLaws))

/-- Every checked external Π spine over the moving endpoint executes when
    the actual kernel method has both its model-arrow and whole-motion laws
    in the computed reflexivity display. -/
theorem products_execute
    (methodLaws : MethodLaws found (atCenter lower upper built names found)
      (body lower upper built names found spine) (motion lower upper built names found spine)) :
    execute lower upper built names found choices codes supported members =
      some (package lower upper built names found (productResult lower upper built names found spine methodLaws)) :=
  execute_reads lower upper built names found choices codes supported members
    (productResult lower upper built names found spine methodLaws)
    (products_prepare_reads lower upper built names found choices codes supported members spine methodLaws)

end Products

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityMotives
