import CubicalSignatureNativeCheckedTorusFifthCoherentTransport
import CubicalSignatureMemberIdentityProofSubstitution

namespace NatCubical.Glue.Sections.SignatureNativeTorusLoopProjection

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (MemberAt)
open SignatureSurface.Binding (memberMeaning)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureFormedIdentityReplay (memberMeaning_along)
open SignatureKaposiKovacsDisplayedPathOverChange (ambientMap ambientLift)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths constant)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {A Γ : Context.{u}} {oldCode : Map Γ russellUniverse.{u}} {localCode : Map A russellUniverse.{u}}
  (chart : Map A Γ) (oldPoint : MemberAt oldCode) (localPoint : MemberAt localCode)
  (point : MemberChart chart oldPoint localPoint)

private abbrev identity := memberMeaning oldPoint oldPoint
private abbrev localIdentity := memberMeaning localPoint localPoint
private abbrev identityExact := memberMeaning_along point point

variable (F : Fibrant.{u+1,u} A) (display : (identity oldPoint).ambient.reindex chart = F)
  (named : Map A (Russell.decodeFibrant (identity oldPoint).code).family.total)
  (atSite : ∀ {d} (entry : A.At d), (named.apply entry).1 = chart.apply entry)
  (whole : Map A (paths F.family.total))
  (wholeOver : whole.thenMap (applyPaths F.family.projection) = constant A)
  (reads : ∀ {d} (entry : A.At d),
    (((identity oldPoint).proofDecode).apply (named.apply entry)).2.value =
      (ambientMap (identity oldPoint).ambient F chart display).value.apply (whole.apply entry))
  (localProof : MemberAt (localIdentity localPoint).code)
  (sees : observeMember localProof = named.thenMap (Russell.decoded.reindexFamilyMap (identity oldPoint).code).value)

private abbrev local_to_display :
    (localIdentity localPoint).ambient = F :=
  ((identity oldPoint).named_ambient_eq chart (localIdentity localPoint) (identityExact chart oldPoint localPoint point)).symm.trans display

private theorem retag_projection {E : Context.{u}} {start next : Fibrant.{u+1,u} E} (same : start = next) :
    (readSame same.symm).thenMap next.family.projection = start.family.projection := by
  cases same
  rfl

private theorem project_retag (old : Fibrant.{u+1,u} Γ)
    (F G : Fibrant.{u+1,u} A) (chart : Map A Γ)
    (next : old.reindex chart = F) (after : old.reindex chart = G) :
    (readSame (next.symm.trans after).symm).thenMap (ambientMap old G chart after).value =
      (ambientMap old F chart next).value := by
  cases next
  cases after
  rfl

include atSite sees in
private theorem original_proof_read {d : Nat} (entry : A.At d) :
    ((identity oldPoint).namedProofProjection chart (localIdentity localPoint)
      (identityExact chart oldPoint localPoint point)).value.apply (localProof.term.name.apply entry) =
      named.apply entry := by
  let projected := (identity oldPoint).namedProofProjection chart (localIdentity localPoint)
      (identityExact chart oldPoint localPoint point)
  apply (Russell.decoded.reindexLift (identity oldPoint).code).ext
  · exact (projected.over _).trans ((congrArg chart.apply (localProof.atParameter entry)).trans (atSite entry).symm)
  · exact (congrArg (fun map => map.apply (localProof.term.name.apply entry))
      ((identity oldPoint).named_proof_projection_read chart (localIdentity localPoint)
        (identityExact chart oldPoint localPoint point))).trans (congrArg (fun map => map.apply entry) sees)

private abbrev local_loop : Map A (paths (localIdentity localPoint).ambient.family.total) where
  apply entry := ((localIdentity localPoint).proofDecode.apply (localProof.term.name.apply entry)).2.value
  natural entry sub := congrArg (fun value : (localIdentity localPoint).line.displayed.total.At _ => value.2.value)
    ((localProof.term.name.thenMap (localIdentity localPoint).proofDecode).natural entry sub)

include atSite wholeOver reads sees in
/-- Universal proof observation and the exact projected native
    line identify the whole path after transporting both endpoint
    readings to the same evaluated display. -/
theorem whole_agrees :
    (local_loop localPoint localProof).thenMap (applyPaths (readSame (local_to_display chart oldPoint localPoint point F display).symm)) =
      whole := by
  let meaning := identity oldPoint
  let localMeaning := localIdentity localPoint
  let namedType := identityExact chart oldPoint localPoint point
  let localFits := meaning.named_ambient_eq chart localMeaning namedType
  let change := readSame (local_to_display chart oldPoint localPoint point F display).symm
  apply Map.equal_of_apply_eq
  intro d entry
  let moved := (local_loop localPoint localProof).apply entry
  let raw := localProof.term.name.apply entry
  let atLocal := localMeaning.proofDecode.apply raw
  apply (ambientLift meaning.ambient F chart display).ext
  · have localIndex : atLocal.1 = entry :=
      (localMeaning.proof_decode_parameter raw).trans (localProof.atParameter entry)
    have valueOver : localMeaning.ambient.family.projection.apply moved = A.restrict entry CubeSub.weaken :=
      atLocal.2.atLine.trans (congrArg (fun parameter => A.restrict parameter CubeSub.weaken) localIndex)
    exact (congrArg (fun map => map.apply moved) (retag_projection (local_to_display chart oldPoint localPoint point F display))).trans
      (valueOver.trans (congrArg (fun map => map.apply entry) wholeOver).symm)
  · exact (congrArg (fun map => map.apply moved) (project_retag meaning.ambient localMeaning.ambient F chart localFits display)).trans
      (((meaning.named_proof_projection_cube chart localMeaning namedType raw).symm).trans
        ((congrArg (fun value => (meaning.proofDecode.apply value).2.value)
          (original_proof_read chart oldPoint localPoint point named atSite localProof sees entry)).trans (reads entry)))

end
end NatCubical.Glue.Sections.SignatureNativeTorusLoopProjection
