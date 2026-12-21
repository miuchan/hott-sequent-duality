import CubicalSignatureNativeFieldTraceComposition
import CubicalSignatureNativeFieldTraceIdentities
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

def CodeComparison.leftUnit
    (comparison : CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) environment source target lower upper) :
    CodeComparison (sourceHost := sourceHost) (targetHost := targetHost)
      (environment.restrict (CubeSub.weaken : CubeSub rank (rank+1))) source target lower upper :=
  { comparison.restrict CubeSub.weaken with square := SignatureCodeIdentityMapCubes.leftUnit comparison.square }

end CodeIdentity

namespace Step

variable {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total}
  {source : Graph l p} {target : Graph r q}
  (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target)

/-- The left unit holds by degeneracy for the fields with strict preservation laws and by
    the relative unit square for an actual code identity. -/
def leftUnit : Step (sourceHost := sourceHost) (targetHost := targetHost)
    (environment.restrict (CubeSub.weaken : CubeSub rank (rank+1))) written source target := by
  cases step with
  | «universe» fibres => exact (Step.universe fibres).restrict CubeSub.weaken
  | point anchor found left right preserves => exact (Step.point anchor found left right preserves).restrict CubeSub.weaken
  | identity anchor found left right preserves => exact (Step.identity anchor found left right preserves).restrict CubeSub.weaken
  | codeIdentity comparison => exact .codeIdentity comparison.leftUnit

theorem leftUnit_nextEnvironment : step.leftUnit.nextEnvironment = step.nextEnvironment.restrict CubeSub.weaken := by
  refine Eq.trans ?_ (step.nextEnvironment_restrict CubeSub.weaken)
  cases step <;> rfl

private theorem weaken_close (side : Bool) :
    HEq ((step.restrict (CubeSub.weaken : CubeSub rank (rank+1))).restrict (CubeSub.close side)) step :=
  (step.restrict_compose CubeSub.weaken (CubeSub.close side)).trans step.restrict_id

private theorem compose_environment :
    environment = environment.sourceIdentity.thenMap environment sourceHost :=
  (environment.sourceIdentity_thenMap sourceHost).symm

theorem leftUnit_one : HEq (step.leftUnit.restrict (CubeSub.close true : CubeSub (rank+1) rank)) step := by
  cases step with
  | «universe» fibres => exact (Step.universe fibres).weaken_close true
  | point anchor found left right preserves => exact (Step.point anchor found left right preserves).weaken_close true
  | identity anchor found left right preserves => exact (Step.identity anchor found left right preserves).weaken_close true
  | codeIdentity comparison =>
    exact code_congr (environment_weaken_close environment true)
      (SignatureCodeIdentityMapCubes.leftUnit_one comparison.square)

theorem leftUnit_zero :
    HEq (step.leftUnit.restrict (CubeSub.close false : CubeSub (rank+1) rank)) (step.sourceIdentity.thenMap step) := by
  have environments := compose_environment (sourceHost := sourceHost) (environment := environment)
  cases step with
  | «universe» fibres =>
    refine ((Step.universe fibres).weaken_close false).trans ?_
    exact universe_congr environments (FamilyMap.equal_of_value_eq fun _ => rfl)
  | point anchor found left right preserves =>
    refine ((Step.point anchor found left right preserves).weaken_close false).trans ?_
    refine point_congr left right found _ preserves ?_ environments
    rw [show anchor.sourceIdentity.thenMap anchor sourceHost = anchor from anchor.identity_thenMap sourceHost]
    exact preserves
  | identity anchor found left right preserves =>
    refine ((Step.identity anchor found left right preserves).weaken_close false).trans ?_
    refine identity_congr left right found _ preserves ?_ environments
    rw [show anchor.sourceIdentity.thenMap anchor sourceHost = anchor from anchor.identity_thenMap sourceHost]
    exact preserves
  | codeIdentity comparison =>
    exact code_congr ((environment_weaken_close environment false).trans environments)
      (SignatureCodeIdentityMapCubes.leftUnit_zero comparison.square)

theorem leftUnit_restrict {degree : Nat} (sub : CubeSub rank degree) :
    HEq (step.leftUnit.restrict sub.lift) (step.restrict sub).leftUnit := by
  have first := step.restrict_compose CubeSub.weaken sub.lift
  rw [weaken_lift] at first
  have commute := first.trans (step.restrict_compose sub CubeSub.weaken).symm
  cases step with
  | «universe» fibres => exact commute
  | point anchor found left right preserves => exact commute
  | identity anchor found left right preserves => exact commute
  | codeIdentity comparison =>
    exact code_congr (environment_weaken_restrict environment sub)
      (SignatureCodeIdentityMapCubes.leftUnit_restrict comparison.square sub)

end Step

namespace Trace

variable {written : RawSignature}
  {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
  {source : OverMap (basePrefix sourceFields) p} {target : OverMap (basePrefix targetFields) q}
  (checked : Trace sourceFields targetFields source target environment)

/-- Form the left unit simultaneously at all checked fields. Every tail uses the exact
    environment obtained by weakening the original outgoing environment. -/
def leftUnit : Trace sourceFields targetFields source target
    (environment.restrict (CubeSub.weaken : CubeSub rank (rank+1))) := by
  induction checked with
  | empty source target current => exact .empty source target (current.restrict CubeSub.weaken)
  | extend morphism _ induct => exact .extend morphism.leftUnit (morphism.leftUnit_nextEnvironment.symm ▸ induct)

theorem leftUnit_one : HEq (checked.leftUnit.restrict (CubeSub.close true : CubeSub (rank+1) rank)) checked := by
  induction checked with
  | empty source target current => exact empty_congr source target (environment_weaken_close current true)
  | extend morphism tail induct =>
    let face := (CubeSub.close true : CubeSub (rank+1) rank)
    let aligned := morphism.leftUnit_nextEnvironment.symm
    let movedTail := aligned ▸ tail.leftUnit
    refine extend_congr (environment_weaken_close _ true) morphism.leftUnit_one ?_
    refine (transport_heq (movedTail.restrict face) (morphism.leftUnit.nextEnvironment_restrict face).symm).trans ?_
    exact (restrict_transport_heq tail.leftUnit aligned face).trans induct

theorem leftUnit_zero :
    HEq (checked.leftUnit.restrict (CubeSub.close false : CubeSub (rank+1) rank))
      (checked.sourceIdentity.thenMap checked) := by
  induction checked with
  | empty source target current =>
    exact empty_congr source target ((environment_weaken_close current false).trans
      (current.sourceIdentity_thenMap sourceHost).symm)
  | extend morphism tail induct =>
    let face := (CubeSub.close false : CubeSub (rank+1) rank)
    let aligned := morphism.leftUnit_nextEnvironment.symm
    let movedTail := aligned ▸ tail.leftUnit
    let identityTail := morphism.sourceIdentity_nextEnvironment.symm ▸ tail.sourceIdentity
    let joinedTail := identityTail.thenMap tail
    let joinedEq := (morphism.sourceIdentity.nextEnvironment_thenMap morphism).symm
    refine extend_congr ((environment_weaken_close _ false).trans (Environment.sourceIdentity_thenMap _ sourceHost).symm)
      morphism.leftUnit_zero ?_
    refine (transport_heq (movedTail.restrict face) (morphism.leftUnit.nextEnvironment_restrict face).symm).trans ?_
    refine (restrict_transport_heq tail.leftUnit aligned face).trans ?_
    refine induct.trans ((thenMap_cast tail.sourceIdentity tail morphism.sourceIdentity_nextEnvironment.symm rfl).symm.trans ?_)
    exact (transport_heq joinedTail joinedEq).symm

private theorem leftUnit_transport_heq {updated : Environment p q change rank}
    (same : environment = updated) :
    HEq (same ▸ checked : Trace sourceFields targetFields source target updated).leftUnit checked.leftUnit := by
  cases same
  rfl

/-- The extra unit coordinate is preserved by arbitrary restriction of the original axes. -/
theorem leftUnit_restrict {degree : Nat} (sub : CubeSub rank degree) :
    HEq (checked.leftUnit.restrict sub.lift) (checked.restrict sub).leftUnit := by
  induction checked with
  | empty source target current => exact empty_congr source target (environment_weaken_restrict current sub)
  | extend morphism tail induct =>
    let aligned := morphism.leftUnit_nextEnvironment.symm
    let movedTail := aligned ▸ tail.leftUnit
    let shifted := morphism.restrict sub
    let shiftedEq := (morphism.nextEnvironment_restrict sub).symm
    let shiftedTail := shiftedEq ▸ tail.restrict sub
    refine extend_congr (environment_weaken_restrict _ sub) (morphism.leftUnit_restrict sub) ?_
    refine (transport_heq (movedTail.restrict sub.lift) (morphism.leftUnit.nextEnvironment_restrict sub.lift).symm).trans ?_
    refine (restrict_transport_heq tail.leftUnit aligned sub.lift).trans ?_
    refine induct.trans ((leftUnit_transport_heq (tail.restrict sub) shiftedEq).symm.trans ?_)
    exact (transport_heq shiftedTail.leftUnit shifted.leftUnit_nextEnvironment.symm).symm

private theorem transport_finalEnvironment {updated : Environment p q change rank} (same : environment = updated) :
    (same ▸ checked : Trace sourceFields targetFields source target updated).finalEnvironment = checked.finalEnvironment := by
  cases same
  rfl

theorem leftUnit_finalEnvironment : checked.leftUnit.finalEnvironment = checked.finalEnvironment.restrict CubeSub.weaken := by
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
    exact (transport_finalEnvironment tail.leftUnit morphism.leftUnit_nextEnvironment.symm).trans induct

end Trace

end
end NatCubical.Glue.Sections.SignatureNativeFieldCubes
