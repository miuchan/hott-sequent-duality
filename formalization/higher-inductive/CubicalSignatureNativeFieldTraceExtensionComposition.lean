import CubicalSignatureNativeFieldTraceExtensionCubical
import CubicalSignatureNativeFieldTraceComposition
import CubicalSignatureNativeRelativeTraceComposition

namespace NatCubical.Glue.Sections.SignatureNativeFieldTraceExtension

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawType)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeFieldAnchors (Environment)
open SignatureMixedDependentChoices (OverMap)

universe u

noncomputable section

variable (rule : FieldRule.{u}) (laws : Cubical rule)

abbrev StepComposition :=
  ∀ {X Y Z : Context.{u}} {first middle last : Scope.{u}} {sourceHost middleHost targetHost : Host.{u}}
    {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
    {move : Map X Y} {after : Map Y Z} {rank : Nat}
    {incoming : Environment p q move rank} {outgoing : Environment q r after rank}
    {written : RawType} {l : TypeForm first.total} {m : TypeForm middle.total} {n : TypeForm last.total}
    {source : Graph l p} {shared : Graph m q} {target : Graph n r},
    Step rule (sourceHost := sourceHost) (targetHost := middleHost) incoming written source shared →
    Step rule (sourceHost := middleHost) (targetHost := targetHost) outgoing written shared target →
    Step rule (sourceHost := sourceHost) (targetHost := targetHost) (incoming.thenMap outgoing middleHost) written source target

structure Composable where
  thenStep : StepComposition rule
  nextEnvironment :
    ∀ {X Y Z : Context.{u}} {first middle last : Scope.{u}} {sourceHost middleHost targetHost : Host.{u}}
      {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
      {move : Map X Y} {after : Map Y Z} {rank : Nat}
      {incoming : Environment p q move rank} {outgoing : Environment q r after rank}
      {written : RawType} {l : TypeForm first.total} {m : TypeForm middle.total} {n : TypeForm last.total}
      {source : Graph l p} {shared : Graph m q} {target : Graph n r}
      (one : Step rule (sourceHost := sourceHost) (targetHost := middleHost) incoming written source shared)
      (two : Step rule (sourceHost := middleHost) (targetHost := targetHost) outgoing written shared target),
      (thenStep one two).nextEnvironment = one.nextEnvironment.thenMap two.nextEnvironment middleHost
  restrict :
    ∀ {X Y Z : Context.{u}} {first middle last : Scope.{u}} {sourceHost middleHost targetHost : Host.{u}}
      {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
      {move : Map X Y} {after : Map Y Z} {rank degree : Nat}
      {incoming : Environment p q move rank} {outgoing : Environment q r after rank}
      {written : RawType} {l : TypeForm first.total} {m : TypeForm middle.total} {n : TypeForm last.total}
      {source : Graph l p} {shared : Graph m q} {target : Graph n r}
      (one : Step rule (sourceHost := sourceHost) (targetHost := middleHost) incoming written source shared)
      (two : Step rule (sourceHost := middleHost) (targetHost := targetHost) outgoing written shared target)
      (sub : CubeSub rank degree), HEq ((thenStep one two).restrict laws sub)
        (thenStep (one.restrict laws sub) (two.restrict laws sub))

namespace Trace

variable {rule laws} (composition : Composable rule laws)
  {X Y Z : Context.{u}} {sourceHost middleHost targetHost : Host.{u}}
  {move : Map X Y} {after : Map Y Z} {rank : Nat} {first middle : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {middleFields : Fields middleHost middle written}
  {p : Map X first.total} {q : Map Y middle.total}
  {left : OverMap (basePrefix leftFields) p} {shared : OverMap (basePrefix middleFields) q}
  {incoming : Environment p q move rank}

/-- Recursive composition uses the actual common model at every native or admitted additional field. -/
def thenMap (firstMap : Trace rule leftFields middleFields left shared incoming) :
    ∀ {last : Scope.{u}} {r : Map Z last.total} {rightFields : Fields targetHost last written}
      {right : OverMap (basePrefix rightFields) r} {outgoing : Environment q r after rank},
    Trace rule middleFields rightFields shared right outgoing →
      Trace rule leftFields rightFields left right (incoming.thenMap outgoing middleHost) := by
  induction firstMap with
  | empty left shared incoming =>
    intro _ _ _ right outgoing nextMap
    cases nextMap with
    | empty => exact .empty left right (incoming.thenMap outgoing middleHost)
  | extend firstStep firstTail recurse =>
    intro _ _ _ _ _ nextMap
    cases nextMap with
    | extend nextStep nextTail =>
      exact .extend (composition.thenStep firstStep nextStep)
        ((composition.nextEnvironment firstStep nextStep).symm ▸ recurse nextTail)

variable {last : Scope.{u}} {r : Map Z last.total} {rightFields : Fields targetHost last written}
  {right : OverMap (basePrefix rightFields) r} {outgoing : Environment q r after rank}
  (firstMap : Trace rule leftFields middleFields left shared incoming)
  (nextMap : Trace rule middleFields rightFields shared right outgoing)

theorem finalEnvironment_thenMap :
    (firstMap.thenMap composition nextMap).finalEnvironment =
      firstMap.finalEnvironment.thenMap nextMap.finalEnvironment middleHost := by
  induction firstMap generalizing last with
  | empty left shared incoming =>
    cases nextMap with
    | empty =>
      rcases left with ⟨left, leftEq⟩
      rcases shared with ⟨shared, sharedEq⟩
      rcases right with ⟨right, rightEq⟩
      change left = _ at leftEq
      change shared = _ at sharedEq
      change right = _ at rightEq
      cases leftEq
      cases sharedEq
      cases rightEq
      rfl
  | extend firstStep firstTail induction =>
    cases nextMap with
    | extend nextStep nextTail =>
      have finalTail := induction nextTail
      exact (finalEnvironment_transport (firstTail.thenMap composition nextTail)
        (composition.nextEnvironment firstStep nextStep).symm).trans finalTail

theorem thenMap_transport {incoming' : Environment p q move rank} {outgoing' : Environment q r after rank}
    (firstEq : incoming = incoming') (nextEq : outgoing = outgoing') :
    HEq ((firstEq ▸ firstMap : Trace rule leftFields middleFields left shared incoming').thenMap composition
      (nextEq ▸ nextMap : Trace rule middleFields rightFields shared right outgoing')) (firstMap.thenMap composition nextMap) := by
  cases firstEq
  cases nextEq
  rfl

theorem thenMap_restrict {degree : Nat} (sub : CubeSub rank degree) :
    HEq ((firstMap.thenMap composition nextMap).restrict laws sub)
      ((firstMap.restrict laws sub).thenMap composition (nextMap.restrict laws sub)) := by
  induction firstMap generalizing last with
  | empty left shared incoming =>
    cases nextMap with
    | empty => exact empty_congr left right (incoming.thenMap_restrict outgoing middleHost sub)
  | extend firstStep firstTail induction =>
    cases nextMap with
    | extend nextStep nextTail =>
      let joined := composition.thenStep firstStep nextStep
      let joinedTail := firstTail.thenMap composition nextTail
      let joinedEq := (composition.nextEnvironment firstStep nextStep).symm
      let before := joinedEq ▸ joinedTail
      let afterFirst := (firstStep.nextEnvironment_restrict laws sub).symm ▸ firstTail.restrict laws sub
      let afterNext := (nextStep.nextEnvironment_restrict laws sub).symm ▸ nextTail.restrict laws sub
      let afterJoin := afterFirst.thenMap composition afterNext
      refine extend_congr (Environment.thenMap_restrict _ _ middleHost sub)
        (composition.restrict firstStep nextStep sub) ?_
      refine (transport_heq (before.restrict laws sub) (joined.nextEnvironment_restrict laws sub).symm).trans ?_
      refine (restrict_transport_heq laws joinedTail joinedEq sub).trans ?_
      refine (induction nextTail).trans ?_
      refine (thenMap_transport composition (firstTail.restrict laws sub) (nextTail.restrict laws sub)
        (firstStep.nextEnvironment_restrict laws sub).symm (nextStep.nextEnvironment_restrict laws sub).symm).symm.trans ?_
      exact (transport_heq afterJoin (composition.nextEnvironment (firstStep.restrict laws sub) (nextStep.restrict laws sub)).symm).symm

end Trace

section Spaces

variable {rule laws} (composition : Composable rule laws) {X Y Z : Context.{u}} {sourceHost middleHost targetHost : Host.{u}}
  {first middle last : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {middleFields : Fields middleHost middle written}
  {rightFields : Fields targetHost last written}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
  (left : OverMap (basePrefix leftFields) p) (shared : OverMap (basePrefix middleFields) q)
  (right : OverMap (basePrefix rightFields) r) (move : Map X Y) (after : Map Y Z)

def composeTraces : Map (SignatureNativeFieldCubes.pairPresheaves (traces laws left shared move) (traces laws shared right after))
    (traces laws left right (move.thenMap after)) where
  apply pair := ⟨pair.1.1.thenMap pair.2.1 middleHost, pair.1.2.thenMap composition pair.2.2⟩
  natural pair sub := Sigma.ext (pair.1.1.thenMap_restrict pair.2.1 middleHost sub)
    (pair.1.2.thenMap_restrict composition pair.2.2 sub)

variable (initial : SignatureNativeAlgebraFieldMaps.Environment p q move)
  (following : SignatureNativeAlgebraFieldMaps.Environment q r after)

def composeTracesOver : Map
    (SignatureNativeFieldCubes.pairPresheaves (tracesOver laws left shared move initial)
      (tracesOver laws shared right after following))
    (tracesOver laws left right (move.thenMap after) (Environment.thenMapFixed initial following middleHost)) where
  apply {rank} pair :=
    ⟨(composeTraces composition left shared right move after).apply (pair.1.val, pair.2.val),
      (congrArg (fun environment => environment.thenMap pair.2.val.1 middleHost) pair.1.property).trans
        ((congrArg (fun environment => (Environment.ofFixed rank initial).thenMap environment middleHost) pair.2.property).trans
          (Environment.ofFixed_thenMapFixed initial following middleHost rank))⟩
  natural pair sub := Subtype.ext ((composeTraces composition left shared right move after).natural (pair.1.val, pair.2.val) sub)

end Spaces

end
end NatCubical.Glue.Sections.SignatureNativeFieldTraceExtension
