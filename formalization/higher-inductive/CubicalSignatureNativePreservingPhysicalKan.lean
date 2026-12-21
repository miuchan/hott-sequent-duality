import CubicalSignatureNativePreservingPathChart
import CubicalSignatureNativeJointPairKanPreservation

namespace NatCubical.Glue.Sections.SignatureNativePreservingPhysicalKan

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow)
open SignatureNativePreservingPathFactorization (model finish forget_keeps finish_keeps)
open SignatureNativePreservingPathChart (physical physical_index physical_forget physical_finish)
open SignatureNativeJointMappingPathFactorization (Apex refinedLeft refinedRight)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} (attached : Attachment arity)
  {X Y : Model attached} (f : Arrow X Y) (keeps : f.display.value.Preserves X.family.kan Y.family.kan)

abbrev raw := Apex f.display.value
abbrev project := (SignatureNativeJointMappingPathFactorization.forget f.display.value).thenMap X.project
private abbrev realized := model attached f keeps
private abbrev chart := physical attached f keeps

def family : FamilyMap (project attached f) (realized attached f keeps).project (Map.identityMap _) :=
  ⟨(chart attached f keeps).forward, fun p => congrArg (fun map => map.apply p) (physical_index attached f keeps)⟩

def cartesian : (family attached f keeps).Lift where
  lift _ value _ := (chart attached f keeps).backward.apply value
  lift_parameter _parameter value atParameter :=
    (congrArg (fun map => map.apply ((chart attached f keeps).backward.apply value))
      (physical_index attached f keeps)).symm.trans
      ((congrArg (realized attached f keeps).project.apply ((chart attached f keeps).forward_backward value)).trans atParameter)
  lift_value _ value _ := (chart attached f keeps).forward_backward value
  ext _ reads :=
    ((chart attached f keeps).backward_forward _).symm.trans
      ((congrArg (chart attached f keeps).backward.apply reads).trans ((chart attached f keeps).backward_forward _))

/-- Read the pointwise chosen operation on the very same stock
    unencoded path carrier. -/
def physicalKan : Kan Cofibrations.original (project attached f) :=
  (cartesian attached f keeps).liftKan (realized attached f keeps).family.kan

theorem family_keeps :
    (family attached f keeps).Preserves (physicalKan attached f keeps) (realized attached f keeps).family.kan :=
  (cartesian attached f keeps).liftKan_preserves (realized attached f keeps).family.kan

private theorem via_chart {Z : Model attached} {firstBase nextBase : Map (arity.space X.old) (arity.space Z.old)}
    (rawMove : FamilyMap (project attached f) Z.project firstBase)
    (actualMove : FamilyMap (realized attached f keeps).project Z.project nextBase)
    (sameBase : nextBase = firstBase)
    (sameTotal : (chart attached f keeps).forward.thenMap actualMove.value = rawMove.value)
    (preserves : actualMove.Preserves (realized attached f keeps).family.kan Z.family.kan) :
    rawMove.Preserves (physicalKan attached f keeps) Z.family.kan := by
  intro d box allowed
  have maps : (family attached f keeps).value.thenMap actualMove.value = rawMove.value := sameTotal
  have boxes : actualMove.mapBox ((family attached f keeps).mapBox box) = rawMove.mapBox box :=
    Box.ext_components (congrArg (fun map => map.apply box.parameter) sameBase) rfl
      (congrArg (fun map => map.apply box.cap) maps)
      (fun sub active _ => congrArg (fun map => map.apply (box.side.value sub active)) maps)
  exact (congrArg (fun map => map.apply ((physicalKan attached f keeps).compose box allowed)) maps).symm.trans
    ((congrArg actualMove.value.apply (family_keeps attached f keeps box allowed)).trans
      ((preserves ((family attached f keeps).mapBox box) allowed).trans
        (Z.family.kan.compose_equal boxes allowed allowed)))

abbrev left : FamilyMap (project attached f) X.project (Map.identityMap (arity.space X.old)) :=
  refinedLeft (FamilyMap.identityFamily X.project) f.display.value

abbrev right : FamilyMap (project attached f) Y.project (arity.change f.old) :=
  refinedRight f.display.value

theorem left_keeps :
    (left attached f).Preserves (physicalKan attached f keeps) X.family.kan :=
  via_chart attached f keeps (left attached f) (SignatureNativePreservingPathFactorization.forget attached f keeps).display.value
    (arity.change_id X.old) (physical_forget attached f keeps) (forget_keeps attached f keeps)

theorem right_keeps :
    (right attached f).Preserves (physicalKan attached f keeps) Y.family.kan :=
  via_chart attached f keeps (right attached f) (finish attached f keeps).display.value
    (congrArg (fun g => arity.change g) (P.models.then_id f.old))
    (physical_finish attached f keeps) (finish_keeps attached f keeps)

end
end NatCubical.Glue.Sections.SignatureNativePreservingPhysicalKan
