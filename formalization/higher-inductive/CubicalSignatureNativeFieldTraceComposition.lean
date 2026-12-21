import CubicalSignatureNativeFieldCubeLaws
import CubicalSignatureNativeFieldStepComposition
import CubicalSignatureNativeFieldStepCompositionNaturality

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureNativeFieldAnchors (Environment)
open SignatureMixedDependentChoices (OverMap)

universe u

noncomputable section

namespace Trace

variable {X Y Z : Context.{u}} {sourceHost middleHost targetHost : Host.{u}}
  {move : Map X Y} {after : Map Y Z} {rank : Nat} {first middle : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {middleFields : Fields middleHost middle written}
  {p : Map X first.total} {q : Map Y middle.total}
  {left : OverMap (basePrefix leftFields) p} {shared : OverMap (basePrefix middleFields) q}
  {incoming : Environment p q move rank}

/-- Compose complete comparison traces on the same actual middle telescope and model.
Each step computes the composed environment at the original checked prefix. -/
def thenMap (firstMap : Trace leftFields middleFields left shared incoming) :
    ∀ {last : Scope.{u}} {r : Map Z last.total} {rightFields : Fields targetHost last written}
      {right : OverMap (basePrefix rightFields) r} {outgoing : Environment q r after rank},
    Trace middleFields rightFields shared right outgoing →
      Trace leftFields rightFields left right (incoming.thenMap outgoing middleHost) := by
  induction firstMap with
  | empty left shared incoming =>
    intro _ _ _ right outgoing nextMap
    cases nextMap with
    | empty => exact .empty left right (incoming.thenMap outgoing middleHost)
  | extend firstStep firstTail recurse =>
    intro _ _ _ _ _ nextMap
    cases nextMap with
    | extend nextStep nextTail =>
      exact .extend (firstStep.thenMap nextStep)
        ((firstStep.nextEnvironment_thenMap nextStep).symm ▸ recurse nextTail)

variable {last : Scope.{u}} {r : Map Z last.total} {rightFields : Fields targetHost last written}
  {right : OverMap (basePrefix rightFields) r} {outgoing : Environment q r after rank}
  (firstMap : Trace leftFields middleFields left shared incoming)
  (nextMap : Trace middleFields rightFields shared right outgoing)

private theorem final_cast
    {last : Scope.{u}} {r : Map Z last.total} {rightFields : Fields targetHost last written}
    {right : OverMap (basePrefix rightFields) r}
    {before updated : Environment p r (move.thenMap after) rank} (same : before = updated)
    (trace : Trace leftFields rightFields left right before) :
    (same ▸ trace : Trace leftFields rightFields left right updated).finalEnvironment = trace.finalEnvironment := by
  cases same
  rfl

/-- The final lexical environment is exactly the composition of the original final ones. -/
theorem finalEnvironment_thenMap :
    (firstMap.thenMap nextMap).finalEnvironment =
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
      exact (final_cast (firstStep.nextEnvironment_thenMap nextStep).symm (firstTail.thenMap nextTail)).trans finalTail

theorem thenMap_cast {incoming' : Environment p q move rank} {outgoing' : Environment q r after rank}
    (firstEq : incoming = incoming') (nextEq : outgoing = outgoing') :
    HEq ((firstEq ▸ firstMap : Trace leftFields middleFields left shared incoming').thenMap
      (nextEq ▸ nextMap : Trace middleFields rightFields shared right outgoing')) (firstMap.thenMap nextMap) := by
  cases firstEq
  cases nextEq
  rfl

private theorem restrict_cast {updated : Environment p r (move.thenMap after) rank}
    (trace : Trace leftFields rightFields left right (incoming.thenMap outgoing middleHost))
    (same : incoming.thenMap outgoing middleHost = updated) {degree : Nat} (sub : CubeSub rank degree) :
    HEq ((same ▸ trace : Trace leftFields rightFields left right updated).restrict sub) (trace.restrict sub) := by
  cases same
  rfl

theorem thenMap_restrict {degree : Nat} (sub : CubeSub rank degree) :
    HEq ((firstMap.thenMap nextMap).restrict sub) ((firstMap.restrict sub).thenMap (nextMap.restrict sub)) := by
  induction firstMap generalizing last with
  | empty left shared incoming =>
    cases nextMap with
    | empty =>
      exact empty_congr left right (incoming.thenMap_restrict outgoing middleHost sub)
  | extend firstStep firstTail induction =>
    cases nextMap with
    | extend nextStep nextTail =>
      let joined := firstStep.thenMap nextStep
      let joinedTail := firstTail.thenMap nextTail
      let joinedEq := (firstStep.nextEnvironment_thenMap nextStep).symm
      let before := joinedEq ▸ joinedTail
      let afterFirst := (firstStep.nextEnvironment_restrict sub).symm ▸ firstTail.restrict sub
      let afterNext := (nextStep.nextEnvironment_restrict sub).symm ▸ nextTail.restrict sub
      let afterJoin := afterFirst.thenMap afterNext
      refine extend_congr (Environment.thenMap_restrict _ _ middleHost sub)
        (firstStep.thenMap_restrict nextStep sub) ?_
      refine (transport_heq (before.restrict sub) (joined.nextEnvironment_restrict sub).symm).trans ?_
      refine (restrict_cast joinedTail joinedEq sub).trans ?_
      refine (induction nextTail).trans ?_
      refine (thenMap_cast (firstTail.restrict sub) (nextTail.restrict sub)
        (firstStep.nextEnvironment_restrict sub).symm (nextStep.nextEnvironment_restrict sub).symm).symm.trans ?_
      exact (transport_heq afterJoin ((firstStep.restrict sub).nextEnvironment_thenMap (nextStep.restrict sub)).symm).symm

end Trace

def pairPresheaves (first next : Presheaf.{u+2}) : Presheaf.{u+2} where
  At rank := first.At rank × next.At rank
  restrict pair sub := (first.restrict pair.1 sub, next.restrict pair.2 sub)
  identity pair := Prod.ext (first.identity pair.1) (next.identity pair.2)
  compose pair one two := Prod.ext (first.compose pair.1 one two) (next.compose pair.2 one two)
  congruent := by
    intro d e pair one two same
    exact Prod.ext (first.congruent pair.1 same) (next.congruent pair.2 same)

section Spaces

variable {X Y Z : Context.{u}} {sourceHost middleHost targetHost : Host.{u}}
  {first middle last : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {middleFields : Fields middleHost middle written}
  {rightFields : Fields targetHost last written}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
  (left : OverMap (basePrefix leftFields) p) (shared : OverMap (basePrefix middleFields) q)
  (right : OverMap (basePrefix rightFields) r) (move : Map X Y) (after : Map Y Z)

/-- The two whole comparison cubes at the fixed actual middle model. -/
def composableTraces : Presheaf.{u+2} :=
  pairPresheaves (traces left shared move) (traces shared right after)

/-- Recursive composition is a map of the actual cubical comparison presheaves. -/
def composeTraces : Map (composableTraces left shared right move after) (traces left right (move.thenMap after)) where
  apply pair := ⟨pair.1.1.thenMap pair.2.1 middleHost, pair.1.2.thenMap pair.2.2⟩
  natural pair sub := Sigma.ext (pair.1.1.thenMap_restrict pair.2.1 middleHost sub)
    (pair.1.2.thenMap_restrict pair.2.2 sub)

end Spaces

end
end NatCubical.Glue.Sections.SignatureNativeFieldCubes
