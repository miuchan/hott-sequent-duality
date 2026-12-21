import CubicalSignatureNativeCoherentExternalProduct
import CubicalSignatureNativeFieldTraceTargetIdentities

namespace NatCubical.Glue.Sections.SignatureNativeExternalFieldStep

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureNativeCoherentExternalProduct

universe u

noncomputable section

variable {X Y Z : Context.{u}} {first middle last : Scope.{u}} {rank : Nat}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
  {change : Map X Y} {after : Map Y Z} {sourceHost targetHost finalHost : Host.{u}}
  {firstDomain : Fibrant.{u+1,u} first.base} {middleDomain : Fibrant.{u+1,u} middle.base}
  {lastDomain : Fibrant.{u+1,u} last.base}
  {firstBody : TypeForm (first.underExternal firstDomain).total}
  {middleBody : TypeForm (middle.underExternal middleDomain).total}
  {lastBody : TypeForm (last.underExternal lastDomain).total}

abbrev externalAt (scope : Scope.{u}) (domain : Fibrant.{u+1,u} scope.base) := domain.reindex scope.parameters

/-- The actual checked external-product field on two native models. The same written type
    token is read in both external zones, and the whole body is checked in each opened scope. -/
structure Step (_environment : Environment p q change rank) (token : Nat) (bodyRaw : RawType)
    (source : Graph (.externalProduct (externalAt first firstDomain) firstBody) p)
    (target : Graph (.externalProduct (externalAt middle middleDomain) middleBody) q) where
  sourceDomainRead : sourceHost.external.type first.base token = some firstDomain
  targetDomainRead : targetHost.external.type middle.base token = some middleDomain
  sourceBodyRead : RawType.Derives sourceHost (first.underExternal firstDomain) bodyRaw firstBody
  targetBodyRead : RawType.Derives targetHost (middle.underExternal middleDomain) bodyRaw middleBody
  arguments : DomainMap (externalAt first firstDomain) (externalAt middle middleDomain) p q change rank
  bodyMap : DependentMap arguments firstBody middleBody
  preserves : Preserves arguments bodyMap source target

namespace Step

variable {environment : Environment p q change rank} {token : Nat} {bodyRaw : RawType}
  {source : Graph (.externalProduct (externalAt first firstDomain) firstBody) p}
  {target : Graph (.externalProduct (externalAt middle middleDomain) middleBody) q}
  (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment token bodyRaw source target)

include step in
theorem sourceDerives : RawType.Derives sourceHost first (.externalProduct token bodyRaw)
    (.externalProduct (externalAt first firstDomain) firstBody) :=
  .externalProduct step.sourceDomainRead step.sourceBodyRead

include step in
theorem targetDerives : RawType.Derives targetHost middle (.externalProduct token bodyRaw)
    (.externalProduct (externalAt middle middleDomain) middleBody) :=
  .externalProduct step.targetDomainRead step.targetBodyRead

include step in
theorem sourceChecks : RawType.elaborate sourceHost first (.externalProduct token bodyRaw) =
    some (.externalProduct (externalAt first firstDomain) firstBody) :=
  (RawType.elaborate_iff sourceHost).mpr step.sourceDerives

include step in
theorem targetChecks : RawType.elaborate targetHost middle (.externalProduct token bodyRaw) =
    some (.externalProduct (externalAt middle middleDomain) middleBody) :=
  (RawType.elaborate_iff targetHost).mpr step.targetDerives

def nextEnvironment (_selected : Step (sourceHost := sourceHost) (targetHost := targetHost) environment token bodyRaw source target) :=
  environment.extend source target none

theorem nextEnvironment_zero : step.nextEnvironment 0 = none := rfl

theorem nextEnvironment_previous {ordinal : Nat} {anchor : Anchor p q change rank ordinal}
    (found : environment ordinal = some anchor) : step.nextEnvironment (ordinal+1) = some (anchor.weaken source target) :=
  environment.extend_previous source target none anchor found

def restrict {d : Nat} (sub : CubeSub rank d) :
    Step (sourceHost := sourceHost) (targetHost := targetHost) (environment.restrict sub) token bodyRaw source target where
  sourceDomainRead := step.sourceDomainRead
  targetDomainRead := step.targetDomainRead
  sourceBodyRead := step.sourceBodyRead
  targetBodyRead := step.targetBodyRead
  arguments := restrictDomain step.arguments sub
  bodyMap := restrictBody step.arguments step.bodyMap sub
  preserves := preserves_restrict step.arguments step.bodyMap source target sub step.preserves

theorem nextEnvironment_restrict {d : Nat} (sub : CubeSub rank d) :
    (step.restrict sub).nextEnvironment = step.nextEnvironment.restrict sub :=
  (environment.restrict_extend source target none sub).symm

theorem congr {updated : Environment p q change rank}
    (other : Step (sourceHost := sourceHost) (targetHost := targetHost) updated token bodyRaw source target)
    (same : environment = updated) (argumentNames : step.arguments = other.arguments)
    (resultNames : step.bodyMap.value = other.bodyMap.value) : HEq step other := by
  cases same
  rcases step with ⟨leftRead, rightRead, leftBody, rightBody, firstArguments, firstMap, firstLaw⟩
  rcases other with ⟨_, _, _, _, nextArguments, nextMap, nextLaw⟩
  cases argumentNames
  have values : firstMap = nextMap := FamilyMap.equal_of_value_eq fun point => congrArg (fun name => name.apply point) resultNames
  cases values
  rfl

theorem restrict_id : HEq (step.restrict CubeSub.identity) step := by
  refine (step.restrict CubeSub.identity).congr step environment.restrict_id (restrictDomain_id step.arguments) ?_
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg step.bodyMap.value.apply (Prod.ext rfl
    (congrArg (fun map => map.apply point.2) (cubeMap_identity rank)))

theorem restrict_compose {d e : Nat} (one : CubeSub rank d) (two : CubeSub d e) :
    HEq ((step.restrict one).restrict two) (step.restrict (one.thenDo two)) := by
  refine ((step.restrict one).restrict two).congr (step.restrict (one.thenDo two))
    (environment.restrict_compose one two) (restrictDomain_compose step.arguments one two) ?_
  apply Map.equal_of_apply_eq
  intro n point
  exact congrArg step.bodyMap.value.apply (Prod.ext rfl
    (congrArg (fun map => map.apply point.2) (cubeMap_compose one two)).symm)

theorem restrict_congruent {d : Nat} {one two : CubeSub rank d} (same : CubeEquivalent one two) :
    HEq (step.restrict one) (step.restrict two) := by
  refine (step.restrict one).congr (step.restrict two) (environment.restrict_congruent same)
    (restrictDomain_congruent step.arguments same) ?_
  apply Map.equal_of_apply_eq
  intro n point
  exact congrArg step.bodyMap.value.apply (Prod.ext rfl (congrArg (fun map => map.apply point.2) (cubeMap_congruent same)))

section Composite

variable {outgoing : Environment q r after rank}
  {final : Graph (.externalProduct (externalAt last lastDomain) lastBody) r}
  (next : Step (sourceHost := targetHost) (targetHost := finalHost) outgoing token bodyRaw target final)

def thenMap : Step (sourceHost := sourceHost) (targetHost := finalHost)
    (environment.thenMap outgoing targetHost) token bodyRaw source final where
  sourceDomainRead := step.sourceDomainRead
  targetDomainRead := next.targetDomainRead
  sourceBodyRead := step.sourceBodyRead
  targetBodyRead := next.targetBodyRead
  arguments := thenDomain step.arguments next.arguments
  bodyMap := thenBody step.arguments step.bodyMap next.arguments next.bodyMap
  preserves := preserves_then step.arguments step.bodyMap source target next.arguments next.bodyMap final step.preserves next.preserves

theorem nextEnvironment_thenMap : (step.thenMap next).nextEnvironment = step.nextEnvironment.thenMap next.nextEnvironment targetHost :=
  (environment.thenMap_extend outgoing targetHost source target final none none).symm

theorem thenMap_restrict {d : Nat} (sub : CubeSub rank d) :
    HEq ((step.thenMap next).restrict sub) ((step.restrict sub).thenMap (next.restrict sub)) :=
  ((step.thenMap next).restrict sub).congr ((step.restrict sub).thenMap (next.restrict sub))
    (environment.thenMap_restrict outgoing targetHost sub) (thenDomain_restrict step.arguments next.arguments sub)
    (Map.equal_of_apply_eq fun _ => rfl)

end Composite

def sourceIdentity : Step (sourceHost := sourceHost) (targetHost := sourceHost) environment.sourceIdentity token bodyRaw
    source source where
  sourceDomainRead := step.sourceDomainRead
  targetDomainRead := step.sourceDomainRead
  sourceBodyRead := step.sourceBodyRead
  targetBodyRead := step.sourceBodyRead
  arguments := identityDomain (externalAt first firstDomain) p rank
  bodyMap := identityBody (externalAt first firstDomain) firstBody p rank
  preserves := preserves_identity source

def targetIdentity : Step (sourceHost := targetHost) (targetHost := targetHost) environment.targetIdentity token bodyRaw
    target target where
  sourceDomainRead := step.targetDomainRead
  targetDomainRead := step.targetDomainRead
  sourceBodyRead := step.targetBodyRead
  targetBodyRead := step.targetBodyRead
  arguments := identityDomain (externalAt middle middleDomain) q rank
  bodyMap := identityBody (externalAt middle middleDomain) middleBody q rank
  preserves := preserves_identity target

theorem sourceIdentity_nextEnvironment : step.sourceIdentity.nextEnvironment = step.nextEnvironment.sourceIdentity :=
  (environment.sourceIdentity_extend source target none).symm

theorem targetIdentity_nextEnvironment : step.targetIdentity.nextEnvironment = step.nextEnvironment.targetIdentity :=
  (environment.targetIdentity_extend source target none).symm

theorem sourceIdentity_thenMap : HEq (step.sourceIdentity.thenMap step) step :=
  (step.sourceIdentity.thenMap step).congr step (environment.sourceIdentity_thenMap sourceHost)
    (FamilyMap.equal_of_value_eq fun _ => rfl) (Map.equal_of_apply_eq fun _ => rfl)

theorem thenMap_targetIdentity : HEq (step.thenMap step.targetIdentity) step :=
  (step.thenMap step.targetIdentity).congr step (environment.thenMap_targetIdentity targetHost)
    (FamilyMap.equal_of_value_eq fun _ => rfl) (Map.equal_of_apply_eq fun _ => rfl)

section Associative

variable {W : Context.{u}} {finish : Scope.{u}} {finishHost : Host.{u}} {s : Map W finish.total} {later : Map Z W}
  {finishDomain : Fibrant.{u+1,u} finish.base} {finishBody : TypeForm (finish.underExternal finishDomain).total}
  {outgoing : Environment q r after rank} {following : Environment r s later rank}
  {final : Graph (.externalProduct (externalAt last lastDomain) lastBody) r}
  {destination : Graph (.externalProduct (externalAt finish finishDomain) finishBody) s}
  (next : Step (sourceHost := targetHost) (targetHost := finalHost) outgoing token bodyRaw target final)
  (subsequent : Step (sourceHost := finalHost) (targetHost := finishHost) following token bodyRaw final destination)

theorem thenMap_assoc : HEq ((step.thenMap next).thenMap subsequent) (step.thenMap (next.thenMap subsequent)) :=
  ((step.thenMap next).thenMap subsequent).congr (step.thenMap (next.thenMap subsequent))
    (environment.thenMap_assoc outgoing targetHost following finalHost) (FamilyMap.equal_of_value_eq fun _ => rfl)
    (Map.equal_of_apply_eq fun _ => rfl)

end Associative
end Step

end
end NatCubical.Glue.Sections.SignatureNativeExternalFieldStep
