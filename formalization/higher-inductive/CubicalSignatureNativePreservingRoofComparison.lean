import CubicalSignatureNativePreservingPhysicalKan
import CubicalSignatureNativeSmallAttachmentRoofConnectorModels
import CubicalSignatureNativeSmallAttachmentPhysicalRefinement
import CubicalSignatureNativeSameCarrierNamedConnector

namespace NatCubical.Glue.Sections.SignatureNativePreservingRoofComparison

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeSmallAttachmentRoofConnector
  (Roof Normalization physical paired geometricName rawName normalKan normalProject physicalKan towardLeft towardRight)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalModel normalRoof)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeJointMappingPathFactorization (Pair pairIndex pairKan graph_forget joint)
open SignatureNativeJointPairKanPreservation (combined)
open SignatureNativeSameCarrierNamedConnector (Endpoint ofIdentity identityLift identity_keeps)
open SignatureNativeSmallKanDisplay (iso encode decode encode_decode decode_preserves)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} (R : Roof arity cell (X := X) (Y := Y))
  (motion : ReifiedMotion arity cell R)
  (leftKeeps : R.left.display.value.Preserves R.apex.family.kan X.family.kan)
  (rightKeeps : R.right.display.value.Preserves R.apex.family.kan Y.family.kan)

abbrev input := R.apex.old

abbrev pairProject :=
  pairIndex (leftBase := arity.change R.left.old) (leftOver := X.project)
    (rightBase := arity.change R.right.old) (rightOver := Y.project)

abbrev pairChoice : Kan Cofibrations.original (pairProject arity cell R) := pairKan X.family.kan Y.family.kan

abbrev stock := normalModel arity cell motion.physicalLine motion.small

abbrev alternate := SignatureNativePreservingPathFactorization.model (attachment arity cell) R.right rightKeeps

private abbrev physicalOver := normalProject arity cell R
private abbrev samePair := paired arity cell R

abbrev sideStock := SignatureNativeSmallAttachmentRoofConnector.physicalKan arity cell R

abbrev sideAlternate :=
  SignatureNativePreservingPhysicalKan.physicalKan (attachment arity cell) R.right rightKeeps

theorem sideStock_keeps :
    (DependentSum.projectsFirst (pairProject arity cell R) (samePair arity cell R)).Preserves
      (sideStock arity cell R) (pairChoice arity cell R) :=
  DependentSum.projectsFirst_preserves (pairChoice arity cell R) (normalKan arity cell R)

include leftKeeps in
theorem sideAlternate_keeps :
    (DependentSum.projectsFirst (pairProject arity cell R) (samePair arity cell R)).Preserves
      (sideAlternate arity cell R rightKeeps) (pairChoice arity cell R) :=
  SignatureNativeJointPairKanPreservation.preserves (towardLeft arity cell R) (towardRight arity cell R)
    (sideAlternate arity cell R rightKeeps) X.family.kan Y.family.kan
    (FamilyMap.Preserves.thenFamily (SignatureNativePreservingPhysicalKan.left_keeps (attachment arity cell) R.right rightKeeps) leftKeeps)
    (SignatureNativePreservingPhysicalKan.right_keeps (attachment arity cell) R.right rightKeeps)

abbrev stockTerm :
    FamilyMap (snd cell (arity.space R.apex.old)) (physicalOver arity cell R) (Map.identityMap _) where
  value := (motion.physicalLine.atEnd true).value
  over p := (congrArg (fun pair => pair.val.2.val.2) ((motion.physicalLine.atEnd true).over p)).trans
    (R.apex.name.over p.swap)

abbrev alternateTerm :
    FamilyMap (snd cell (arity.space R.apex.old)) (physicalOver arity cell R) (Map.identityMap _) where
  value := geometricName arity cell R
  over p := (congrArg (fun (map : Map R.apex.total R.apex.total) =>
      R.apex.project.apply (map.apply ((rawName arity cell R.apex).apply p)))
    (graph_forget R.right.display.value)).trans (R.apex.name.over p.swap)

private abbrev stockIso := (iso (physicalOver arity cell R) motion.small).symm
private abbrev nextIso := SignatureNativePreservingPathChart.physical (attachment arity cell) R.right rightKeeps

private theorem stock_index :
    (stockIso arity cell R motion).forward.thenMap (stock arity cell R motion).project = physicalOver arity cell R := rfl

private theorem next_index :
    (nextIso arity cell R rightKeeps).forward.thenMap (alternate arity cell R rightKeeps).project = physicalOver arity cell R :=
  SignatureNativePreservingPathChart.physical_index (attachment arity cell) R.right rightKeeps

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

private theorem stock_name :
    (stockTerm arity cell R motion).value.thenMap (stockIso arity cell R motion).forward =
      swap.thenMap (stock arity cell R motion).name.value := by
  apply Map.equal_of_apply_eq
  rintro d ⟨shape, param⟩
  rfl

private theorem next_name :
    (alternateTerm arity cell R).value.thenMap (nextIso arity cell R rightKeeps).forward =
      swap.thenMap (alternate arity cell R rightKeeps).name.value := by
  have readName := SignatureNativePreservingPathChart.physical_name (attachment arity cell) R.right rightKeeps
  apply Map.equal_of_apply_eq
  rintro d ⟨shape, param⟩
  let point := (alternate arity cell R rightKeeps).name.value.apply (param, shape)
  have reads := congrArg (fun f => f.apply (param, shape)) readName
  exact (congrArg (nextIso arity cell R rightKeeps).forward.apply reads.symm).trans
    ((nextIso arity cell R rightKeeps).forward_backward point)

abbrev stockEndpoint :
    Endpoint arity cell R.apex.old (samePair arity cell R) (pairProject arity cell R)
      (stock arity cell R motion) (stockTerm arity cell R motion) :=
  ofIdentity arity cell (stock arity cell R motion) (samePair arity cell R) (pairProject arity cell R)
    (stockIso arity cell R motion) (stock_index arity cell R motion) (stockTerm arity cell R motion) (stock_name arity cell R motion)

abbrev alternateEndpoint :
    Endpoint arity cell R.apex.old (samePair arity cell R) (pairProject arity cell R)
      (alternate arity cell R rightKeeps) (alternateTerm arity cell R) :=
  ofIdentity arity cell (alternate arity cell R rightKeeps) (samePair arity cell R) (pairProject arity cell R)
    (nextIso arity cell R rightKeeps) (next_index arity cell R rightKeeps) (alternateTerm arity cell R)
    (next_name arity cell R rightKeeps)

private theorem stock_encode_keeps :
    (encode (physicalOver arity cell R) motion.small).Preserves (sideStock arity cell R) (stock arity cell R motion).family.kan := by
  intro d box allowed
  let over := physicalOver arity cell R
  let encodeMap := encode over motion.small
  let decodeMap := decode over motion.small
  let iso := stockIso arity cell R motion
  let rawKan := sideStock arity cell R
  have preserving : decodeMap.Preserves (stock arity cell R motion).family.kan rawKan :=
    decode_preserves over motion.small rawKan
  have inverse (p : (physical arity cell R).At d) : decodeMap.value.apply (encodeMap.value.apply p) = p := iso.backward_forward p
  have allBox : decodeMap.mapBox (encodeMap.mapBox box) = box :=
    Box.ext_components rfl rfl (inverse box.cap) (fun _ _ _ => iso.backward_forward _)
  have same : decodeMap.value.apply (encodeMap.value.apply (rawKan.compose box allowed)) =
      decodeMap.value.apply ((stock arity cell R motion).family.kan.compose (encodeMap.mapBox box) allowed) :=
    (inverse _).trans ((rawKan.compose_equal allBox allowed allowed).symm.trans (preserving (encodeMap.mapBox box) allowed).symm)
  exact (iso.forward_backward _).symm.trans
    ((congrArg iso.forward.apply same).trans (iso.forward_backward _))

theorem stock_read_keeps :
    (stockEndpoint arity cell R motion).family.Preserves (sideStock arity cell R) (stock arity cell R motion).family.kan :=
  identity_keeps arity cell (stock arity cell R motion) (samePair arity cell R) (pairProject arity cell R)
    (stockIso arity cell R motion) (stock_index arity cell R motion) (stockTerm arity cell R motion) (stock_name arity cell R motion)
    (stock_encode_keeps arity cell R motion)

theorem alternate_read_keeps :
    (alternateEndpoint arity cell R rightKeeps).family.Preserves (sideAlternate arity cell R rightKeeps)
      (alternate arity cell R rightKeeps).family.kan :=
  identity_keeps arity cell (alternate arity cell R rightKeeps) (samePair arity cell R) (pairProject arity cell R)
    (nextIso arity cell R rightKeeps) (next_index arity cell R rightKeeps) (alternateTerm arity cell R)
    (next_name arity cell R rightKeeps) (SignatureNativePreservingPhysicalKan.family_keeps (attachment arity cell) R.right rightKeeps)

def stock_cartesian : (stockEndpoint arity cell R motion).family.Lift :=
  identityLift arity cell (stock arity cell R motion) (samePair arity cell R) (pairProject arity cell R)
    (stockIso arity cell R motion) (stock_index arity cell R motion) (stockTerm arity cell R motion) (stock_name arity cell R motion)

/-- Reverse the stock normalization over the same complete matching
    request. Its upper name is the preserving stationary graph. -/
def track : RelativeMapHomotopy ((stockTerm arity cell R motion).value.thenMap (samePair arity cell R)) (samePair arity cell R) where
  line := motion.physicalLine.reverse.line
  natural := motion.physicalLine.reverse.natural
  lineAt p := (motion.physicalLine.reverse.lineAt p).trans
    (congrArg (fun q => (Pair (leftBase := arity.change R.left.old) (leftOver := X.project)
      (rightBase := arity.change R.right.old) (rightOver := Y.project)).restrict q CubeSub.weaken)
      ((motion.physicalLine.atEnd true).over p).symm)

theorem track_start : ((track arity cell R motion).atEnd false).value = (stockTerm arity cell R motion).value :=
  Map.equal_of_apply_eq fun p => motion.physicalLine.reverse_end p false

theorem track_finish : ((track arity cell R motion).atEnd true).value = (alternateTerm arity cell R).value :=
  (Map.equal_of_apply_eq fun p => motion.physicalLine.reverse_end p true).trans motion.physicalStarts

end
end NatCubical.Glue.Sections.SignatureNativePreservingRoofComparison
