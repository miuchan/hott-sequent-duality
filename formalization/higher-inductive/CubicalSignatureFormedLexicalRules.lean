import CubicalSignatureFormedIdentityReplay
import CubicalSignatureMovingPositiveApplicationReplay
import CubicalSignatureMovingExternalApplicationReplay
import CubicalSignatureFormedBasedSourceReplay
import CubicalSignatureStrictExternalFormationReplay
import CubicalSignatureFormedSmallExternalApplyReplay

namespace NatCubical.Glue.Sections.SignatureFormedLexicalRules

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open InfinitaryOperands (Slot)
open SignatureSurface
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap)
open SignatureCompleteTerms (Raw Supplier OutputReader)
open SignatureLexicalRecheckAssembly (Rules PrimitiveRules ReadAgrees ExternalFormationReplay occurrences_of_children)
open SignatureNestedInfinitary (Resolved Attempts)
open SignatureFormedValueReplay (ValueChart CoreChart)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureMovingExternalApplicationReplay (ArgumentReplay)
open SignatureStrictExternalFormationReplay (CanonicalDomains)
open SignatureFormedSmallExternalApplyReplay (ProductReplay TokenReplay nativeSmallApply_replay)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget records (domains.templates C))
  (supplier : Supplier registry environment Value) (output : OutputReader environment Value)

set_option hygiene false in
local notation "Identity" => environment.localCompiler.identity

/-- The constant and constructor queries fixed by a native host. -/
structure ConstructorQueries : Prop where
  global : ∀ {old next : State.{u} Value} (scope : ScopeMap ValueChart old next) name,
    ReadAgrees (CoreChart scope.change) ((Identity).lookup old.context name) ((Identity).lookup next.context name)
  finiteCall : ∀ {old next : State.{u} Value} (scope : ScopeMap ValueChart old next) (head : Nat) (labels : List Nat) {count : Nat}
    (first : Fin count → Synthesized old.context) (shifted : Fin count → Synthesized next.context),
    (∀ slot, CoreChart scope.change (first slot) (shifted slot)) →
    ReadAgrees (CoreChart scope.change) (environment.localCompiler.constructor old.context ⟨head, labels, count, first⟩)
      (environment.localCompiler.constructor next.context ⟨head, labels, count, shifted⟩)
  call : ∀ {old next : State.{u} Value} (scope : ScopeMap ValueChart old next) {head labels} (resolved : Resolved registry head labels)
    (written : Slot resolved.val → Raw registry) (first : Attempts old.context resolved.val) (shifted : Attempts next.context resolved.val),
    (∀ slot, ReadAgrees (CoreChart scope.change) (first slot) (shifted slot)) →
    ReadAgrees (ValueChart scope.change)
      ((supplier.node old.context old.locals head labels resolved written first).bind output)
      ((supplier.node next.context next.locals head labels resolved written shifted).bind output)

/-- The remaining queries concern the configurable native host.
Formation, weakening, identity and the large cuts use geometric replay. -/
structure HostQueries : Prop extends ConstructorQueries registry environment supplier output where
  externalFormation : ExternalFormationReplay external ValueChart CoreChart
  externalApply : ∀ {old next : State.{u} Value} (scope : ScopeMap ValueChart old next)
    {first : Value old.context} {shifted : Value next.context}, ValueChart scope.change first shifted → ∀ token,
      ReadAgrees (ValueChart scope.change) (SignatureSymbolicClosures.nativeSmallApply external first token)
        (SignatureSymbolicClosures.nativeSmallApply external shifted token)
  externalArgument : ∀ {old next : State.{u} Value} (scope : ScopeMap ValueChart old next),
    ArgumentReplay scope.change external external

/-- The canonical domain policy discharges strict small product
formation. Small applications only query the actual product choice
and the external argument at the reached token. -/
theorem HostQueries.of_native_external (constructors : ConstructorQueries registry environment supplier output)
    (domainsRead : CanonicalDomains external)
    (products : ∀ {old next : State.{u} Value} (scope : ScopeMap ValueChart old next),
      ProductReplay external external scope.change)
    (large : ∀ {old next : State.{u} Value} (scope : ScopeMap ValueChart old next),
      ArgumentReplay scope.change external external) : HostQueries registry environment external supplier output where
  toConstructorQueries := constructors
  externalFormation := SignatureStrictExternalFormationReplay.externalFormation external domainsRead
  externalApply := by
    intro old next scope first shifted related token
    exact nativeSmallApply_replay external external scope.change (products scope)
      (TokenReplay.of_large external external scope.change (large scope)) related token
  externalArgument := large

private theorem primitives (host : HostQueries registry environment external supplier output)
    (converts : ConversionReplay (Identity) (Identity)) :
    PrimitiveRules registry environment external supplier output ValueChart CoreChart where
  core := SignatureFormedValueReplay.coreReads
  weakening := SignatureFormedValueReplay.respectsWeakening
  externalFormation := host.externalFormation
  global := host.global
  finiteCall := host.finiteCall
  call := host.call
  memberIdentity := by
    intro old next scope first last newFirst newLast lower upper
    exact SignatureFormedIdentityReplay.memberIdentity_replay (Identity) (Identity) converts lower upper
  reflexivity := by
    intro old next scope first nextPoint chart
    exact SignatureFormedIdentityReplay.reflexivity_replay chart
  externalApply := host.externalApply
  positiveApply := by
    intro old next scope first argument shifted nextArgument fn input
    exact SignatureMovingPositiveApplicationReplay.positiveApply_replay (Identity) (Identity) converts scope.change fn input
  externalLargeApply := by
    intro old next scope first shifted chart token
    exact SignatureMovingExternalApplicationReplay.externalLargeApply_replay scope.change external external
      (host.externalArgument scope) chart token

/-- The actual native rule assembly derives all based occurrence
rechecks by proper-child recursion. The two large cuts retain their
independently formed codomain for subsequent applications. -/
theorem rules (host : HostQueries registry environment external supplier output)
    (converts : ConversionReplay (Identity) (Identity)) :
    Rules registry environment external full supplier output ValueChart CoreChart :=
  let operative := primitives registry environment external supplier output host converts
  ⟨operative, occurrences_of_children registry environment external full supplier output ValueChart CoreChart operative
    (SignatureFormedBasedSourceReplay.basedRecursion (registry := registry) (environment := environment)
      (external := external) (full := full) (supplier := supplier) (output := output) converts)⟩

end

end NatCubical.Glue.Sections.SignatureFormedLexicalRules
