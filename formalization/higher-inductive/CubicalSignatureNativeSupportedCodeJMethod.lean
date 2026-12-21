import CubicalSignatureNativeSupportedCodeJResolution
import CubicalSignatureNativeCommonArgumentSpine

namespace NatCubical.Glue.Sections.SignatureNativeSupportedCodeJMethod

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeSupportedBasedCodeMotive (Site Universe Center CallPath opened refl)
open SignatureNativeSupportedCodeJResolution (Body Prepared)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (includeTotal includeTotal_over)
open SignatureNativeCommonArgumentSpine (LocalPayload rechartLocal rechartLocal_section)
open SignatureBasedSourceReindex (universeRead)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P scope}
    {U : Universe P} {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof)
    (center : Center site U found.first) (body : Body host (opened center) motive)

/-- A native method and its exact lexical observation on the caller. -/
structure Checked where
  native : Prepared found center body
  path : ∀ X d (point : (site.input.space X).At d), Prepared.PathObserved native X point
  method : ∀ X d (point : (site.input.space X).At d), Prepared.MethodObserved native X point

/-- Rechart the stored method at the actual reflexivity point of the
    based motive. The path is the whole path supplied by its checked source. -/
def prepare (path : CallPath found center) (stored : LocalPayload site.input) : Option (Checked found center body) := by
  classical
  let atRefl := refl center
  let family := reindex body.endpoint atRefl
  let motion := reindexMotions body.endpoint atRefl body.motion
  exact (rechartLocal stored family motion).attach.bind fun method =>
    let lift := includeTotal body.endpoint body.motion atRefl
    let over := (congrArg method.val.thenMap (includeTotal_over body.endpoint body.motion atRefl)).trans
      (congrArg (fun map => map.thenMap atRefl) (rechartLocal_section stored method.property))
    let native : Prepared found center body := ⟨⟨path.value, path.starts⟩, method.val.thenMap lift, over⟩
    if observes : ∀ X, (native.method.map X).thenMap (Russell.classifyTotal (body.endpoint.family X)).value =
        (site.chart X).thenMap (found.fixed.premises.data.method.thenMap (universeRead found.fixed.premises.data.code)) then
      some ⟨native, fun X _ point => path.observation X point,
        fun X _ point => congrArg (fun map => map.apply point) (observes X)⟩
    else none

theorem path_exact (path : CallPath found center) (stored : LocalPayload site.input)
    {prepared : Checked found center body} (accepted : prepare found center body path stored = some prepared) :
    prepared.native.path.value = path.value := by
  unfold prepare at accepted
  obtain ⟨_, _, reached⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at reached
  split at reached
  · cases Option.some.inj reached
    rfl
  · cases reached

end
end NatCubical.Glue.Sections.SignatureNativeSupportedCodeJMethod
