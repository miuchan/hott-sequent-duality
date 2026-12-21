import CubicalSignatureNativeRawTorusInitiality
import CubicalSignatureNativeSmallAttachmentInitialPrefix
import CubicalSignatureNativeInhabitedLoopInitiality

namespace NatCubical.Glue.Sections.SignatureNativeTorusAfterCheckedLoop

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (external)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed)
open SignatureNativeCheckedTwoPointsFree (inhabitedSite)
open SignatureNativePrefixPointedUniverseFree (pointProfile)
open SignatureNativeRawTorusInitiality (attached attachedSmall)
open SignatureNativeSmallAttachmentModels (Marked)
open SignatureNativeSmallAttachmentHomotopy (Localized includeMaps)
open SignatureNativeSmallAttachmentCompletion (raw candidate candidates)
open SignatureNativeSmallKanForward (forward_id)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixUniverseMatchingComposition (identityUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B) {K : Context.{u}} (size : Small.{u} K)

private abbrev arity := external P.paths K
private abbrev torus := attached (arity P (K := K))
private abbrev based (_ : P.models.Obj) := size
private abbrev small (X : P.models.Obj) := attachedSmall (arity P (K := K)) X size

private abbrev choose := candidates (attached := torus P (K := K)) (based P size) (small P size)

theorem candidate_preserves_mark {X Y : P.models.Obj} (f : P.models.Hom X Y) (certified : P.Marked f) :
    Marked (torus P (K := K)) ((choose P size).map f) := by
  let first := (choose P size).obj X
  let next := (choose P size).map f
  let identity := SignatureNativePrefixUniverseModels.Arrow.id first.display
  have reads : next.value = Map.identityMap first.total :=
    congrArg FamilyMap.value (forward_id (X := (raw (torus P (K := K)) X).carrier) size (small P size X))
  have same : matchingMap next.display = matchingMap identity :=
    Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) reads) rfl)
  exact ⟨certified, ⟨same.symm ▸ identityUniform first.display⟩⟩

/-- A constant raw torus attachment may follow a prefix that is
    initial in its original localization. Its forward maps over old
    marked arrows retain a literal identity on the selected display. -/
def initialFromLocalization {X : P.models.Obj}
    (earlier : Initial (D := Localization.category (D := P.models) P.Marked) X) :
    Initial (D := Localized (torus P (K := K))) ((choose P size).obj X) :=
  SignatureNativeSmallAttachmentInitialPrefix.localizedInitial (torus P (K := K)) (based P size) (small P size)
    (fun f proof => Localization.inverts (D := SignatureNativeSmallAttachmentModels.category (torus P (K := K)))
      (fun {_ _} map => Marked (torus P (K := K)) map) ((choose P size).map f)
      (candidate_preserves_mark P size f proof)) earlier

section CheckedExample

private abbrev point : Context.{u} := pointProfile.{u}

private theorem pointSmall : Small.{u} point :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, by rintro ⟨⟩; exact ⟨PUnit.unit, rfl⟩⟩⟩

variable (host : Host.{u}) (accepted : AdmitsPoint inhabitedSite host)

private abbrev old := installed inhabitedSite host accepted

/-- This first uses the actual checked point–loop model and then
    freely selects a new display for the independent raw torus. -/
def checkedLoopThenRawTorus := (choose (old host accepted) pointSmall).obj
  (SignatureNativeInhabitedLoopInitiality.model host accepted)

def checkedLoopThenRawTorusInitial : Initial (D := Localized (torus (old host accepted) (K := point)))
    (checkedLoopThenRawTorus host accepted) :=
  initialFromLocalization (old host accepted) pointSmall (SignatureNativeInhabitedLoopInitiality.initial host accepted)

end CheckedExample
end
end NatCubical.Glue.Sections.SignatureNativeTorusAfterCheckedLoop
