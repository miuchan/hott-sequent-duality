import CubicalSignatureNativeSupportedCodeJMethod

namespace NatCubical.Glue.Sections.SignatureNativeSupportedCodeJMethod

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism Shape)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeSupportedBasedCodeMotive (Site Universe Center CallPath opened refl)
open SignatureNativeSupportedCodeJResolution (Body Prepared)
open SignatureNativePrefixEndpointTotals (total projection)
open SignatureNativePrefixDecodedMemberSites (includeTotal liftValue_reads)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativeCommonArgumentSpine (LocalPayload rechartLocal checkMorphism)
open SignatureBasedSourceReindex (universeRead)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

private theorem self_rechart {A : Shape P.paths} (value : LocalPayload A) :
    rechartLocal value value.family value.motion = some value.value := by
  classical
  unfold rechartLocal
  rw [dite_eq_left (fun _ => rfl : ∀ X, value.family.family X = value.family.family X)]
  change checkMorphism (fun X => (value.value.map X).thenMap (Map.identityMap _)) = _
  have maps : (fun X => (value.value.map X).thenMap (Map.identityMap _)) = value.value.map := by
    funext X
    exact Map.equal_of_apply_eq fun _ => rfl
  rw [maps]
  unfold checkMorphism
  exact dite_eq_left ⟨value.value.natural, value.value.preserves⟩

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P scope} {U : Universe P}
  {start motive method reached proof : RawTerm}
  (found : Elimination host scope start motive method reached proof)
  (center : Center site U found.first) (body : Body host (opened center) motive)
  (path : CallPath found center)
  (value : Morphism site.input (total body.endpoint body.motion))
  (over : value.thenMap (projection body.endpoint body.motion) = refl center)

abbrev methodPayload : LocalPayload site.input :=
  LocalPayload.ofResolved body.endpoint body.motion (refl center) value over

private theorem prepared_ext (first last : Prepared found center body)
    (pathExact : first.path.value = last.path.value) (methodExact : first.method = last.method) : first = last := by
  obtain ⟨⟨firstPath, firstStarts⟩, firstMethod, firstOver⟩ := first
  obtain ⟨⟨lastPath, lastStarts⟩, lastMethod, lastOver⟩ := last
  dsimp only at pathExact methodExact
  cases pathExact
  cases methodExact
  rfl

/-- The ordinary preparation recovers a supplied native method exactly,
    including the chosen whole path, when its original observation agrees. -/
theorem prepare_ofNative
    (observes : ∀ X, (value.map X).thenMap (Russell.classifyTotal (body.endpoint.family X)).value =
      (site.chart X).thenMap (found.fixed.premises.data.method.thenMap (universeRead found.fixed.premises.data.code))) :
    ∃ accepted, prepare found center body path (methodPayload found center body value over) = some accepted ∧
      accepted.native = ⟨⟨path.value, path.starts⟩, value, over⟩ := by
  classical
  let payload := methodPayload found center body value over
  have rechart : rechartLocal (methodPayload found center body value over) (reindex body.endpoint (refl center))
      (reindexMotions body.endpoint (refl center) body.motion) = some payload.value := self_rechart payload
  have meets : payload.value.thenMap (includeTotal body.endpoint body.motion (refl center)) = value :=
    liftValue_reads body.endpoint body.motion (refl center) (Morphism.id _) value over
  unfold prepare
  dsimp only
  erw [Option.attach_eq_some _ ⟨payload.value, rechart⟩, Option.bind_some]
  have checked : ∀ X, ((payload.value.thenMap (includeTotal body.endpoint body.motion (refl center))).map X).thenMap
      (Russell.classifyTotal (body.endpoint.family X)).value =
      (site.chart X).thenMap (found.fixed.premises.data.method.thenMap (universeRead found.fixed.premises.data.code)) := by
    rw [meets]
    exact observes
  dsimp only
  erw [dite_eq_left checked]
  exact ⟨_, rfl, prepared_ext found center body _ _ rfl meets⟩

end
end NatCubical.Glue.Sections.SignatureNativeSupportedCodeJMethod
