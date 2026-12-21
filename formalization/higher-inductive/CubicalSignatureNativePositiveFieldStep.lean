import CubicalSignatureNativeCoherentProductComposition
import CubicalSignatureNativeFieldAnchorComposition
import CubicalSignatureNativeFieldTraceTargetIdentities

namespace NatCubical.Glue.Sections.SignatureNativePositiveFieldStep

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDecodedFields (Decoded)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureNativeFieldCubes (readMap readMap_restrict readMap_thenMap readMap_sourceIdentity readMap_targetIdentity)
open SignatureNativeCoherentProduct (Total domainAt DependentMap Preserves restrictBody)
open SignatureNativeCoherentProductComposition (thenBody preserves_then identityBody preserves_identity)

universe u

noncomputable section

variable {X Y Z : Context.{u}} {first middle last : Scope.{u}} {rank : Nat}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
  {change : Map X Y} {after : Map Y Z} {sourceHost targetHost finalHost : Host.{u}}
  {firstDomain : Term first.total russellUniverse.{u}} {middleDomain : Term middle.total russellUniverse.{u}}
  {lastDomain : Term last.total russellUniverse.{u}}
  {firstBody : Term (Decoded firstDomain).total russellUniverse.{u}}
  {middleBody : Term (Decoded middleDomain).total russellUniverse.{u}}
  {lastBody : Term (Decoded lastDomain).total russellUniverse.{u}}

/-- Compare a checked positive product with decoded result. Its domain is the actual earlier
    lexical code, and its result map can depend on the transported argument and exterior time. -/
structure Step (environment : Environment p q change rank) (index : Nat) (bodyRaw : RawTerm)
    (source : Graph (.inductiveProduct firstDomain (.decoded firstBody)) p)
    (target : Graph (.inductiveProduct middleDomain (.decoded middleBody)) q) where
  anchor : Anchor p q change rank index
  found : environment index = some anchor
  sourceDomainRead : RawTerm.code sourceHost first (.variable index) = some firstDomain
  targetDomainRead : RawTerm.code targetHost middle (.variable index) = some middleDomain
  sourceBodyRead : RawTerm.code sourceHost (first.decoded firstDomain) bodyRaw = some firstBody
  targetBodyRead : RawTerm.code targetHost (middle.decoded middleDomain) bodyRaw = some middleBody
  bodyMap : DependentMap (sourceBody := firstBody) (targetBody := middleBody) (readMap anchor sourceDomainRead targetDomainRead)
  preserves : Preserves (readMap anchor sourceDomainRead targetDomainRead) bodyMap source target

section Rebase

open SignatureAlgebraMapCubes (At)

variable {original updated : At (source := domainAt firstDomain p) (target := domainAt middleDomain q) change rank}

private def rebaseBody (same : original = updated)
    (body : DependentMap (sourceBody := firstBody) (targetBody := middleBody) original) :
    DependentMap (sourceBody := firstBody) (targetBody := middleBody) updated :=
  ⟨body.value, fun point => (body.over point).trans
    (congrArg (fun arguments => arguments.value.apply ((SignatureDecodedFieldCubes.keepTime
      (SignatureNativeCoherentProduct.bodyAt firstDomain firstBody p).over rank).apply point)) same)⟩

private theorem preserves_rebase (same : original = updated)
    (body : DependentMap (sourceBody := firstBody) (targetBody := middleBody) original)
    {source : Graph (.inductiveProduct firstDomain (.decoded firstBody)) p}
    {target : Graph (.inductiveProduct middleDomain (.decoded middleBody)) q}
    (law : Preserves original body source target) : Preserves updated (rebaseBody same body) source target := by
  cases same
  exact law

end Rebase

namespace Step

variable {environment : Environment p q change rank} {index : Nat} {bodyRaw : RawTerm}
  {source : Graph (.inductiveProduct firstDomain (.decoded firstBody)) p}
  {target : Graph (.inductiveProduct middleDomain (.decoded middleBody)) q}
  (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment index bodyRaw source target)

abbrev arguments := readMap step.anchor step.sourceDomainRead step.targetDomainRead

include step in
theorem sourceDerives : RawType.Derives sourceHost first (.positiveProduct (.variable index) (.decode bodyRaw))
    (.inductiveProduct firstDomain (.decoded firstBody)) :=
  .positiveProduct step.sourceDomainRead (.decode step.sourceBodyRead)

include step in
theorem targetDerives : RawType.Derives targetHost middle (.positiveProduct (.variable index) (.decode bodyRaw))
    (.inductiveProduct middleDomain (.decoded middleBody)) :=
  .positiveProduct step.targetDomainRead (.decode step.targetBodyRead)

include step in
theorem sourceChecks : RawType.elaborate sourceHost first (.positiveProduct (.variable index) (.decode bodyRaw)) =
    some (.inductiveProduct firstDomain (.decoded firstBody)) :=
  (RawType.elaborate_iff sourceHost).mpr step.sourceDerives

include step in
theorem targetChecks : RawType.elaborate targetHost middle (.positiveProduct (.variable index) (.decode bodyRaw)) =
    some (.inductiveProduct middleDomain (.decoded middleBody)) :=
  (RawType.elaborate_iff targetHost).mpr step.targetDerives

def nextEnvironment (_selected : Step (sourceHost := sourceHost) (targetHost := targetHost) environment index bodyRaw source target) :=
  environment.extend source target none

theorem nextEnvironment_zero : step.nextEnvironment 0 = none := rfl

theorem nextEnvironment_previous {ordinal : Nat} {anchor : Anchor p q change rank ordinal}
    (found : environment ordinal = some anchor) :
    step.nextEnvironment (ordinal+1) = some (anchor.weaken source target) :=
  environment.extend_previous source target none anchor found

def restrict {degree : Nat} (sub : CubeSub rank degree) :
    Step (sourceHost := sourceHost) (targetHost := targetHost) (environment.restrict sub) index bodyRaw source target where
  anchor := step.anchor.restrict sub
  found := environment.restrict_at step.found sub
  sourceDomainRead := step.sourceDomainRead
  targetDomainRead := step.targetDomainRead
  sourceBodyRead := step.sourceBodyRead
  targetBodyRead := step.targetBodyRead
  bodyMap := rebaseBody (readMap_restrict step.anchor step.sourceDomainRead step.targetDomainRead sub)
    (restrictBody step.arguments step.bodyMap sub)
  preserves := preserves_rebase _ _ (SignatureNativeCoherentProduct.preserves_restrict step.arguments step.bodyMap source
    target sub step.preserves)

theorem arguments_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (step.restrict sub).arguments = SignatureAlgebraMapCubes.restrict step.arguments sub :=
  (readMap_restrict step.anchor step.sourceDomainRead step.targetDomainRead sub).symm

theorem bodyValue_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (step.restrict sub).bodyMap.value = (restrictBody step.arguments step.bodyMap sub).value := rfl

theorem nextEnvironment_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (step.restrict sub).nextEnvironment = step.nextEnvironment.restrict sub :=
  (environment.restrict_extend source target none sub).symm

/-- Once the lexical environment is aligned, only the actual result-value map remains. -/
theorem congr {updated : Environment p q change rank}
    (other : Step (sourceHost := sourceHost) (targetHost := targetHost) updated index bodyRaw source target)
    (same : environment = updated) (values : step.bodyMap.value = other.bodyMap.value) : HEq step other := by
  cases same
  have anchor := Option.some.inj (step.found.symm.trans other.found)
  rcases step with ⟨firstAnchor, firstFound, firstRead, middleRead, firstBodyRead, middleBodyRead, firstMap, firstLaw⟩
  rcases other with ⟨nextAnchor, nextFound, _, _, _, _, nextMap, nextLaw⟩
  cases anchor
  have body : firstMap = nextMap := FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun name => name.apply point) values
  cases body
  rfl

theorem restrict_id : HEq (step.restrict CubeSub.identity) step := by
  apply (step.restrict CubeSub.identity).congr step environment.restrict_id
  apply Map.equal_of_apply_eq
  intro rankAt point
  exact congrArg step.bodyMap.value.apply (Prod.ext rfl
    (congrArg (fun map => map.apply point.2) (cubeMap_identity rank)))

theorem restrict_compose {degree finalDegree : Nat} (one : CubeSub rank degree) (two : CubeSub degree finalDegree) :
    HEq ((step.restrict one).restrict two) (step.restrict (one.thenDo two)) := by
  apply ((step.restrict one).restrict two).congr (step.restrict (one.thenDo two)) (environment.restrict_compose one two)
  apply Map.equal_of_apply_eq
  intro rankAt point
  exact congrArg step.bodyMap.value.apply (Prod.ext rfl
    (congrArg (fun map => map.apply point.2) (cubeMap_compose one two)).symm)

theorem restrict_congruent {degree : Nat} {one two : CubeSub rank degree} (same : CubeEquivalent one two) :
    HEq (step.restrict one) (step.restrict two) := by
  apply (step.restrict one).congr (step.restrict two) (environment.restrict_congruent same)
  apply Map.equal_of_apply_eq
  intro rankAt point
  exact congrArg step.bodyMap.value.apply (Prod.ext rfl (congrArg (fun map => map.apply point.2) (cubeMap_congruent same)))

section Compose

variable {outgoing : Environment q r after rank}
  {final : Graph (.inductiveProduct lastDomain (.decoded lastBody)) r}
  (next : Step (sourceHost := targetHost) (targetHost := finalHost) outgoing index bodyRaw target final)

def thenMap : Step (sourceHost := sourceHost) (targetHost := finalHost)
    (environment.thenMap outgoing targetHost) index bodyRaw source final where
  anchor := step.anchor.thenMap next.anchor targetHost
  found := environment.thenMap_at outgoing targetHost step.found next.found
  sourceDomainRead := step.sourceDomainRead
  targetDomainRead := next.targetDomainRead
  sourceBodyRead := step.sourceBodyRead
  targetBodyRead := next.targetBodyRead
  bodyMap := rebaseBody (readMap_thenMap step.anchor next.anchor targetHost step.sourceDomainRead step.targetDomainRead
    next.targetDomainRead).symm (thenBody step.arguments next.arguments step.bodyMap next.bodyMap)
  preserves := preserves_rebase _ _ (preserves_then step.arguments next.arguments step.bodyMap next.bodyMap source target
    final step.preserves next.preserves)

theorem arguments_thenMap : (step.thenMap next).arguments = SignatureAlgebraMapCubes.thenMap step.arguments next.arguments :=
  readMap_thenMap step.anchor next.anchor targetHost step.sourceDomainRead step.targetDomainRead next.targetDomainRead

theorem bodyValue_thenMap : (step.thenMap next).bodyMap.value =
    (thenBody step.arguments next.arguments step.bodyMap next.bodyMap).value := rfl

theorem nextEnvironment_thenMap :
    (step.thenMap next).nextEnvironment = step.nextEnvironment.thenMap next.nextEnvironment targetHost :=
  (environment.thenMap_extend outgoing targetHost source target final none none).symm

theorem thenMap_restrict {degree : Nat} (sub : CubeSub rank degree) :
    HEq ((step.thenMap next).restrict sub) ((step.restrict sub).thenMap (next.restrict sub)) :=
  ((step.thenMap next).restrict sub).congr ((step.restrict sub).thenMap (next.restrict sub))
    (environment.thenMap_restrict outgoing targetHost sub) (Map.equal_of_apply_eq fun _ => rfl)

end Compose

def sourceIdentity : Step (sourceHost := sourceHost) (targetHost := sourceHost) environment.sourceIdentity index bodyRaw
    source source where
  anchor := step.anchor.sourceIdentity
  found := environment.sourceIdentity_at step.found
  sourceDomainRead := step.sourceDomainRead
  targetDomainRead := step.sourceDomainRead
  sourceBodyRead := step.sourceBodyRead
  targetBodyRead := step.sourceBodyRead
  bodyMap := rebaseBody (readMap_sourceIdentity step.anchor step.sourceDomainRead).symm (identityBody firstDomain firstBody p rank)
  preserves := preserves_rebase _ _ (preserves_identity source)

def targetIdentity : Step (sourceHost := targetHost) (targetHost := targetHost) environment.targetIdentity index bodyRaw
    target target where
  anchor := step.anchor.targetIdentity
  found := environment.targetIdentity_at step.found
  sourceDomainRead := step.targetDomainRead
  targetDomainRead := step.targetDomainRead
  sourceBodyRead := step.targetBodyRead
  targetBodyRead := step.targetBodyRead
  bodyMap := rebaseBody (readMap_targetIdentity step.anchor step.targetDomainRead).symm (identityBody middleDomain middleBody q rank)
  preserves := preserves_rebase _ _ (preserves_identity target)

theorem sourceIdentity_nextEnvironment : step.sourceIdentity.nextEnvironment = step.nextEnvironment.sourceIdentity :=
  (environment.sourceIdentity_extend source target none).symm

theorem targetIdentity_nextEnvironment : step.targetIdentity.nextEnvironment = step.nextEnvironment.targetIdentity :=
  (environment.targetIdentity_extend source target none).symm

theorem sourceIdentity_thenMap : HEq (step.sourceIdentity.thenMap step) step :=
  (step.sourceIdentity.thenMap step).congr step (environment.sourceIdentity_thenMap sourceHost)
    (Map.equal_of_apply_eq fun _ => rfl)

theorem thenMap_targetIdentity : HEq (step.thenMap step.targetIdentity) step :=
  (step.thenMap step.targetIdentity).congr step (environment.thenMap_targetIdentity targetHost)
    (Map.equal_of_apply_eq fun _ => rfl)

section Associativity

variable {W : Context.{u}} {finish : Scope.{u}} {finishHost : Host.{u}} {s : Map W finish.total} {later : Map Z W}
  {finishDomain : Term finish.total russellUniverse.{u}} {finishBody : Term (Decoded finishDomain).total russellUniverse.{u}}
  {outgoing : Environment q r after rank} {following : Environment r s later rank}
  {final : Graph (.inductiveProduct lastDomain (.decoded lastBody)) r}
  {destination : Graph (.inductiveProduct finishDomain (.decoded finishBody)) s}
  (next : Step (sourceHost := targetHost) (targetHost := finalHost) outgoing index bodyRaw target final)
  (subsequent : Step (sourceHost := finalHost) (targetHost := finishHost) following index bodyRaw final destination)

theorem thenMap_assoc : HEq ((step.thenMap next).thenMap subsequent) (step.thenMap (next.thenMap subsequent)) :=
  ((step.thenMap next).thenMap subsequent).congr (step.thenMap (next.thenMap subsequent))
    (environment.thenMap_assoc outgoing targetHost following finalHost) (Map.equal_of_apply_eq fun _ => rfl)

end Associativity
end Step

section Applications

open SignatureKaposiKovacsTerminalSpines (Cursor PositiveInput)
open SignatureNativeCoherentProduct (nativeArgument opened originalGraph positivePair_preserves probe transportedArgument)

variable {sourceScope targetScope : Scope.{u}} {sourceReader targetReader : Host.{u}}
  {leftHead rightHead leftWord rightWord : RawTerm}
  {leftCursor : Cursor sourceReader sourceScope (.inductiveProduct firstDomain (.decoded firstBody)) leftHead}
  {rightCursor : Cursor targetReader targetScope (.inductiveProduct middleDomain (.decoded middleBody)) rightHead}
  {move : Map sourceScope.total targetScope.total}
  {environment : Environment leftCursor.sectionValue.parameter rightCursor.sectionValue.parameter move rank}
  {index : Nat} {bodyRaw : RawTerm}
  (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment index bodyRaw
    (originalGraph leftCursor) (originalGraph rightCursor))
  (left : PositiveInput leftCursor leftWord) (right : PositiveInput rightCursor rightWord)
  (time : Map sourceScope.total (representable rank))

/-- Compare the actual lexical applications of the two sections of this field whenever
    the selected input on the right is the image of the independently checked left input. -/
theorem Step.nativeCuts
    (input : transportedArgument step.arguments left.checked.term.name time = move.thenMap right.checked.term.name) :
    let firstResult := left.checked.term.name.thenMap (opened (originalGraph leftCursor)).value
    let nextResult := right.checked.term.name.thenMap (opened (originalGraph rightCursor)).value
    (probe firstResult time).thenMap step.bodyMap.value = move.thenMap nextResult ∧
      firstResult.thenMap (SignatureLexical.decodedMap (nativeArgument firstDomain leftCursor.sectionValue.parameter).value
        firstBody.name).value = left.result.term.name ∧
      nextResult.thenMap (SignatureLexical.decodedMap (nativeArgument middleDomain rightCursor.sectionValue.parameter).value
        middleBody.name).value = right.result.term.name ∧
      RawTerm.elaborate sourceReader sourceScope (.positiveApply leftHead leftWord) = some left.result.value ∧
      RawTerm.elaborate targetReader targetScope (.positiveApply rightHead rightWord) = some right.result.value :=
  positivePair_preserves step.arguments step.bodyMap left right time step.preserves input

end Applications

end
end NatCubical.Glue.Sections.SignatureNativePositiveFieldStep
