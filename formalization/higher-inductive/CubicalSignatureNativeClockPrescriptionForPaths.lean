import CubicalSignatureNativeClockGraphPrescription
import CubicalSignatureNativeThinIndexClockSections

namespace NatCubical.Glue.Sections.SignatureNativeClockPrescriptionForPaths

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeSignedClockFilling (SignedData)
open SignatureNativeThinIndexClockSections (signedBase signedMap signed_base_read)
open SignatureNativePiClockComparison (clockLower GraphArguments SignedChoiceAgreement)
open SignatureNativeClockGraphPrescription (exists_choice_iff_compatible)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open DependentProduct (ArgumentSection matchingArgument)

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B) {M N : P.models.Obj} (f : P.models.Hom M N)

private abbrev S := indices P.paths
private abbrev E := native P.paths
private abbrev base := (S P).motion f
private abbrev lower := (E P).motions.value f
private abbrev ending := (E P).endpoint.change f
private abbrev drawer := (E P).endpoint.change (P.paths f).graph
private abbrev start := (S P).change (P.paths f).graph
private abbrev baseGraph := (S P).motion_graph f

private theorem graphBase_injective {d : Nat} {first next : ((S P).space M).At d}
    (same : (start P f).apply first = (start P f).apply next) : first = next := by
  have retraction : (start P f).thenMap ((S P).change (P.paths f).left) = Map.identityMap ((S P).space M) :=
    ((S P).change_comp (P.paths f).graph (P.paths f).left).symm.trans
      ((congrArg (S P).change (P.paths f).graph_left).trans ((S P).change_id M))
  have firstRead := congrArg (fun map => map.apply first) retraction
  have nextRead := congrArg (fun map => map.apply next) retraction
  exact firstRead.symm.trans ((congrArg ((S P).change (P.paths f).left).apply same).trans nextRead)

variable (ordinary : ArgumentSection (ending P f))
  (atEnd : ∀ side, ArgumentSection (signedMap (E P).endpoint f side))

/-- Both signed comparisons are the declared native legs of the same
    actual trajectory. Only their selected argument sections are inputs. -/
def signedData (side : Bool) : SignedData (base P f) (lower P f) side where
  baseMap := signedBase f side
  comparison := signedMap (E P).endpoint f side
  baseRead := signed_base_read f side
  lowerRead := by
    cases side
    · exact (E P).motions.lower f
    · exact (E P).motions.upper f
  choice := atEnd side

abbrev cofibrations := SignatureNativeClockGraphPrescription.cofibrations
  (V := (E P).family N) (base P f) (baseGraph P f)

abbrev Compatible := SignatureNativeClockGraphPrescription.Compatible (base P f) (lower P f) (drawer P f) (ending P f)
  (baseGraph P f) ordinary (signedData P f atEnd)

/-- On each actual native mapping path, the chosen graph and signed
    sections extend together precisely when their endpoint reads agree,
    given uniform matching lifts on the admitted graph extents. -/
theorem exists_choice_iff
    (uniform : UniformFillers (over := matchingArgument (clockLower (base P f) (lower P f) ((E P).motions.projects f)))
      (cofibrations P f)) :
    (∃ choice : ArgumentSection (clockLower (base P f) (lower P f) ((E P).motions.projects f)),
      GraphArguments (base P f) (lower P f) ((E P).motions.projects f) (drawer P f) (ending P f) choice ordinary ∧
      ∀ side, SignedChoiceAgreement (base P f) (lower P f) ((E P).motions.projects f) side
        (signedMap (E P).endpoint f side) (signed_base_read f side) choice (atEnd side)) ↔
      Compatible P f ordinary atEnd :=
  exists_choice_iff_compatible (base P f) (lower P f) ((E P).motions.projects f) (drawer P f) (ending P f)
    (baseGraph P f) ((E P).motions.graph f) ordinary (signedData P f atEnd) (graphBase_injective P f) uniform

end
end NatCubical.Glue.Sections.SignatureNativeClockPrescriptionForPaths
