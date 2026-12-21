import CubicalSignatureNativeConstantAttachmentRoofTelescope
import CubicalSignatureNativeTorusAfterCheckedLoop

namespace NatCubical.Glue.Sections.SignatureNativeTorusAfterInhabitedLoopRoofs

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeCheckedTwoPointsFree (inhabitedSite)
open SignatureNativePrefixPointedUniverseFree (pointProfile)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed)
open SignatureNativeCodeLineInitiality (emptyFamily)
open SignatureNativeDependentSortInitiality (emptyOver emptyInitial)
open SignatureNativeCheckedLoopAttachmentModels
  (attached candidate_eq readFunctor writeFunctor read_write read_then_write readMap_marked writeMap_marked)
open SignatureNativeTorusAfterCheckedLoop (checkedLoopThenRawTorus)
open SignatureNativeRawTorusProduct (Torus)
open SignatureNativeRawTorusInitiality (torusSmall)
open SignatureNativeSmallAttachmentModels (Marked)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeAttachmentRoofCompletion (contractCandidate)
open SignatureCocycleNerveInitiality (InitialAt transfer)
open SignatureNativeConstantAttachmentRoofTelescope (Declaration install)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u

noncomputable section

private abbrev parameters := pointProfile.{u}
private abbrev earlier := Prefix.native parameters
private abbrev seed : earlier.models.Obj := emptyOver (emptyFamily parameters)
private theorem pointSmall : Small.{u} parameters :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, by rintro ⟨⟩; exact ⟨PUnit.unit, rfl⟩⟩⟩
private abbrev base (_ : earlier.models.Obj) := pointSmall
private abbrev rawCircle := SignatureNativeSmallAttachmentCompletion.candidate (attached := attached inhabitedSite)
  base (SignatureNativeCheckedLoopKanCompletion.raw_small inhabitedSite seed pointSmall)

variable (host : Host.{u}) (accepted : AdmitsPoint inhabitedSite host)
private abbrev written := installed inhabitedSite host accepted
private abbrev freeLoop := SignatureNativeInhabitedLoopInitiality.model host accepted
private abbrev readBack := readFunctor inhabitedSite host accepted
private abbrev writeDown := writeFunctor inhabitedSite host accepted

private def identityTransformation :
    Transformation (Nerve.identity (written host accepted).models) (Nerve.identity (written host accepted).models) where
  component X := (written host accepted).models.id X
  natural arrow := ((written host accepted).models.then_id arrow).trans
    ((written host accepted).models.id_then arrow).symm

private def counit :
    Transformation ((readBack host accepted).comp (writeDown host accepted)) (Nerve.identity (written host accepted).models) :=
  (read_then_write inhabitedSite host accepted).symm ▸ identityTransformation host accepted

private theorem identityTransport_marked
    {F : Functor (written host accepted).models (written host accepted).models}
    (same : Nerve.identity (written host accepted).models = F)
    (X : (written host accepted).models.Obj) :
    (written host accepted).Marked ((same ▸ identityTransformation host accepted :
      Transformation F (Nerve.identity (written host accepted).models)).component X) := by
  cases same
  exact (written host accepted).identityMarked X

set_option maxHeartbeats 900000 in
/-- The previously installed checked model has contracted actual roof
    nerves at every target, via the original read/write equivalence. -/
def loopOutgoing : InitialAt (written host accepted).Marked (freeLoop host accepted) := by
  intro target
  have equality : (writeDown host accepted).obj rawCircle = freeLoop host accepted :=
    candidate_eq inhabitedSite host accepted base
  have centre : (readBack host accepted).obj (freeLoop host accepted) = rawCircle :=
    (congrArg (readBack host accepted).obj equality.symm).trans (read_write inhabitedSite host accepted rawCircle)
  exact transfer (Marked (attached inhabitedSite)) (written host accepted).Marked
    (written host accepted).hypercovers (writeDown host accepted) (readBack host accepted)
    (fun f mark => (writeMap_marked inhabitedSite host accepted f).mpr mark)
    (fun f mark => (readMap_marked inhabitedSite host accepted f).mpr mark)
    (counit host accepted) (freeLoop host accepted) target
    (identityTransport_marked host accepted (read_then_write inhabitedSite host accepted).symm _)
    (centre.symm ▸ contractCandidate base (emptyInitial parameters)
      (SignatureNativeCheckedLoopKanCompletion.raw_small inhabitedSite seed pointSmall)
      ((readBack host accepted).obj target))

private abbrev torusDecl : Declaration.{u} :=
  ⟨parameters, Torus.{u}, pointSmall, torusSmall⟩

/-- The original checked inhabited loop followed by the literal raw
    torus now has the complete contraction at the original native marks. -/
def outgoing : InitialAt
    (Marked (SignatureNativeRawTorusInitiality.attached
      (SignatureNativePrefixExpressions.external (written host accepted).paths parameters)))
    (checkedLoopThenRawTorus host accepted) :=
  (install (written host accepted) torusDecl ⟨freeLoop host accepted, loopOutgoing host accepted⟩).outgoing

end
end NatCubical.Glue.Sections.SignatureNativeTorusAfterInhabitedLoopRoofs
