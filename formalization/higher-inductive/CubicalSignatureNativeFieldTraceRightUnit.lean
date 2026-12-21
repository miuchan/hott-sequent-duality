import CubicalSignatureNativeFieldTraceComposition
import CubicalSignatureNativeFieldTraceTargetIdentities
import CubicalSignatureCodeIdentityMapUnits

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeFieldAnchors (Environment)
open SignatureMixedDependentChoices (OverMap)

universe u

noncomputable section

variable {X Y : Context.{u}} {first next : Scope.{u}} {rank : Nat}
  {p : Map X first.total} {q : Map Y next.total} {change : Map X Y}
  {sourceHost targetHost : Host.{u}} {environment : Environment p q change rank}

private theorem environment_weaken_close (environment : Environment p q change rank) (side : Bool) :
    (environment.restrict (CubeSub.weaken : CubeSub rank (rank+1))).restrict (CubeSub.close side) = environment :=
  (environment.restrict_compose CubeSub.weaken (CubeSub.close side)).trans environment.restrict_id

private theorem environment_weaken_restrict {degree : Nat} (environment : Environment p q change rank)
    (sub : CubeSub rank degree) :
    (environment.restrict CubeSub.weaken).restrict sub.lift = (environment.restrict sub).restrict CubeSub.weaken :=
  (environment.restrict_compose CubeSub.weaken sub.lift).trans
    ((congrArg environment.restrict (weaken_lift sub)).trans
      (environment.restrict_compose sub CubeSub.weaken).symm)

section CodeIdentity

variable {lower upper : Nat}
  {firstLow firstHigh : Term first.total russellUniverse.{u}}
  {nextLow nextHigh : Term next.total russellUniverse.{u}}
  {source : Graph (.codeIdentity firstLow firstHigh) p}
  {target : Graph (.codeIdentity nextLow nextHigh) q}

def CodeComparison.rightUnit
    (comparison : CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) environment source target lower upper) :
    CodeComparison (sourceHost := sourceHost) (targetHost := targetHost)
      (environment.restrict (CubeSub.weaken : CubeSub rank (rank+1))) source target lower upper :=
  { comparison.restrict CubeSub.weaken with square := SignatureCodeIdentityMapCubes.rightUnit comparison.square }

end CodeIdentity

namespace Step

variable {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total}
  {source : Graph l p} {target : Graph r q}
  (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target)

/-- The right unit holds by degeneracy for the fields with strict preservation laws and by
    the relative unit square for an actual code identity. -/
def rightUnit : Step (sourceHost := sourceHost) (targetHost := targetHost)
    (environment.restrict (CubeSub.weaken : CubeSub rank (rank+1))) written source target := by
  cases step with
  | «universe» fibres => exact (Step.universe fibres).restrict CubeSub.weaken
  | point anchor found left right preserves => exact (Step.point anchor found left right preserves).restrict CubeSub.weaken
  | identity anchor found left right preserves => exact (Step.identity anchor found left right preserves).restrict CubeSub.weaken
  | codeIdentity comparison => exact .codeIdentity comparison.rightUnit

theorem rightUnit_nextEnvironment : step.rightUnit.nextEnvironment = step.nextEnvironment.restrict CubeSub.weaken := by
  refine Eq.trans ?_ (step.nextEnvironment_restrict CubeSub.weaken)
  cases step <;> rfl

private theorem weaken_close (side : Bool) :
    HEq ((step.restrict (CubeSub.weaken : CubeSub rank (rank+1))).restrict (CubeSub.close side)) step :=
  (step.restrict_compose CubeSub.weaken (CubeSub.close side)).trans step.restrict_id

private theorem compose_environment :
    environment = environment.thenMap environment.targetIdentity targetHost :=
  (environment.thenMap_targetIdentity targetHost).symm

theorem rightUnit_one : HEq (step.rightUnit.restrict (CubeSub.close true : CubeSub (rank+1) rank)) step := by
  cases step with
  | «universe» fibres => exact (Step.universe fibres).weaken_close true
  | point anchor found left right preserves => exact (Step.point anchor found left right preserves).weaken_close true
  | identity anchor found left right preserves => exact (Step.identity anchor found left right preserves).weaken_close true
  | codeIdentity comparison =>
    exact code_congr (environment_weaken_close environment true)
      (SignatureCodeIdentityMapCubes.rightUnit_one comparison.square)

theorem rightUnit_zero :
    HEq (step.rightUnit.restrict (CubeSub.close false : CubeSub (rank+1) rank)) (step.thenMap step.targetIdentity) := by
  have environments := compose_environment (targetHost := targetHost) (environment := environment)
  cases step with
  | «universe» fibres =>
    refine ((Step.universe fibres).weaken_close false).trans ?_
    exact universe_congr environments (FamilyMap.equal_of_value_eq fun _ => rfl)
  | point anchor found left right preserves =>
    refine ((Step.point anchor found left right preserves).weaken_close false).trans ?_
    refine point_congr left right found _ preserves ?_ environments
    rw [show anchor.thenMap anchor.targetIdentity targetHost = anchor from anchor.thenMap_identity targetHost]
    exact preserves
  | identity anchor found left right preserves =>
    refine ((Step.identity anchor found left right preserves).weaken_close false).trans ?_
    refine identity_congr left right found _ preserves ?_ environments
    rw [show anchor.thenMap anchor.targetIdentity targetHost = anchor from anchor.thenMap_identity targetHost]
    exact preserves
  | codeIdentity comparison =>
    exact code_congr ((environment_weaken_close environment false).trans environments)
      (SignatureCodeIdentityMapCubes.rightUnit_zero comparison.square)

theorem rightUnit_restrict {degree : Nat} (sub : CubeSub rank degree) :
    HEq (step.rightUnit.restrict sub.lift) (step.restrict sub).rightUnit := by
  have first := step.restrict_compose CubeSub.weaken sub.lift
  rw [weaken_lift] at first
  have commute := first.trans (step.restrict_compose sub CubeSub.weaken).symm
  cases step with
  | «universe» fibres => exact commute
  | point anchor found left right preserves => exact commute
  | identity anchor found left right preserves => exact commute
  | codeIdentity comparison =>
    exact code_congr (environment_weaken_restrict environment sub)
      (SignatureCodeIdentityMapCubes.rightUnit_restrict comparison.square sub)

end Step

namespace Trace

variable {written : RawSignature}
  {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
  {source : OverMap (basePrefix sourceFields) p} {target : OverMap (basePrefix targetFields) q}
  (checked : Trace sourceFields targetFields source target environment)

/-- Form the right unit simultaneously at all checked fields. Every tail uses the exact
    environment obtained by weakening the original outgoing environment. -/
def rightUnit : Trace sourceFields targetFields source target
    (environment.restrict (CubeSub.weaken : CubeSub rank (rank+1))) := by
  induction checked with
  | empty source target current => exact .empty source target (current.restrict CubeSub.weaken)
  | extend morphism _ induct => exact .extend morphism.rightUnit (morphism.rightUnit_nextEnvironment.symm ▸ induct)

theorem rightUnit_one : HEq (checked.rightUnit.restrict (CubeSub.close true : CubeSub (rank+1) rank)) checked := by
  induction checked with
  | empty source target current => exact empty_congr source target (environment_weaken_close current true)
  | extend morphism tail induct =>
    let face := (CubeSub.close true : CubeSub (rank+1) rank)
    let aligned := morphism.rightUnit_nextEnvironment.symm
    let movedTail := aligned ▸ tail.rightUnit
    refine extend_congr (environment_weaken_close _ true) morphism.rightUnit_one ?_
    refine (transport_heq (movedTail.restrict face) (morphism.rightUnit.nextEnvironment_restrict face).symm).trans ?_
    exact (restrict_transport_heq tail.rightUnit aligned face).trans induct

theorem rightUnit_zero :
    HEq (checked.rightUnit.restrict (CubeSub.close false : CubeSub (rank+1) rank))
      (checked.thenMap checked.targetIdentity) := by
  induction checked with
  | empty source target current =>
    exact empty_congr source target ((environment_weaken_close current false).trans
      (current.thenMap_targetIdentity targetHost).symm)
  | extend morphism tail induct =>
    let face := (CubeSub.close false : CubeSub (rank+1) rank)
    let aligned := morphism.rightUnit_nextEnvironment.symm
    let movedTail := aligned ▸ tail.rightUnit
    let identityTail := morphism.targetIdentity_nextEnvironment.symm ▸ tail.targetIdentity
    let joinedTail := tail.thenMap identityTail
    let joinedEq := (morphism.nextEnvironment_thenMap morphism.targetIdentity).symm
    refine extend_congr ((environment_weaken_close _ false).trans (Environment.thenMap_targetIdentity _ targetHost).symm)
      morphism.rightUnit_zero ?_
    refine (transport_heq (movedTail.restrict face) (morphism.rightUnit.nextEnvironment_restrict face).symm).trans ?_
    refine (restrict_transport_heq tail.rightUnit aligned face).trans ?_
    refine induct.trans ((thenMap_cast tail tail.targetIdentity rfl morphism.targetIdentity_nextEnvironment.symm).symm.trans ?_)
    exact (transport_heq joinedTail joinedEq).symm

private theorem rightUnit_transport_heq {updated : Environment p q change rank}
    (same : environment = updated) :
    HEq (same ▸ checked : Trace sourceFields targetFields source target updated).rightUnit checked.rightUnit := by
  cases same
  rfl

/-- The extra unit coordinate is preserved by arbitrary restriction of the original axes. -/
theorem rightUnit_restrict {degree : Nat} (sub : CubeSub rank degree) :
    HEq (checked.rightUnit.restrict sub.lift) (checked.restrict sub).rightUnit := by
  induction checked with
  | empty source target current => exact empty_congr source target (environment_weaken_restrict current sub)
  | extend morphism tail induct =>
    let aligned := morphism.rightUnit_nextEnvironment.symm
    let movedTail := aligned ▸ tail.rightUnit
    let shifted := morphism.restrict sub
    let shiftedEq := (morphism.nextEnvironment_restrict sub).symm
    let shiftedTail := shiftedEq ▸ tail.restrict sub
    refine extend_congr (environment_weaken_restrict _ sub) (morphism.rightUnit_restrict sub) ?_
    refine (transport_heq (movedTail.restrict sub.lift) (morphism.rightUnit.nextEnvironment_restrict sub.lift).symm).trans ?_
    refine (restrict_transport_heq tail.rightUnit aligned sub.lift).trans ?_
    refine induct.trans ((rightUnit_transport_heq (tail.restrict sub) shiftedEq).symm.trans ?_)
    exact (transport_heq shiftedTail.rightUnit shifted.rightUnit_nextEnvironment.symm).symm

private theorem transport_finalEnvironment {updated : Environment p q change rank} (same : environment = updated) :
    (same ▸ checked : Trace sourceFields targetFields source target updated).finalEnvironment = checked.finalEnvironment := by
  cases same
  rfl

theorem rightUnit_finalEnvironment : checked.rightUnit.finalEnvironment = checked.finalEnvironment.restrict CubeSub.weaken := by
  induction checked with
  | empty source target current =>
    rcases source with ⟨original, sourceEq⟩
    rcases target with ⟨destination, targetEq⟩
    change original = _ at sourceEq
    change destination = _ at targetEq
    cases sourceEq
    cases targetEq
    rfl
  | extend morphism tail induct =>
    exact (transport_finalEnvironment tail.rightUnit morphism.rightUnit_nextEnvironment.symm).trans induct

end Trace

end
end NatCubical.Glue.Sections.SignatureNativeFieldCubes
