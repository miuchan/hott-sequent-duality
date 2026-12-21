import CubicalSignatureNativeClockGraphChoice

namespace NatCubical.Glue.Sections.SignatureNativeSplitLabelGraphChoice

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixExpressions (indices)
open SignatureNativeSplitLabelClock (source sourcePath target base forget)
open SignatureNativePiClockReindex (originalClock)
open SignatureNativePiClockComparison (GraphArguments SignedChoiceAgreement)
open SignatureNativeThinIndexClockSections (signedMap signed_base_read)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (endpoint)
open DependentProduct (ArgumentSection)

noncomputable section
set_option maxHeartbeats 1500000

variable {B : Context.{0}} (I : Fibrant.{1,0} B)

private abbrev display := native (base (B := B)).paths
private abbrev S := indices (base (B := B)).paths
private abbrev draw := (display (B := B)).endpoint.change (sourcePath I).graph
private abbrev finish := (display (B := B)).endpoint.change (forget I)
private abbrev clock := originalClock (display (B := B)).endpoint (display (B := B)).motions (forget I)
private abbrev line := (S (B := B)).motion (forget I)
private abbrev trajectory := (display (B := B)).motions.value (forget I)
private abbrev projects := (display (B := B)).motions.projects (forget I)
private abbrev baseGraph := (S (B := B)).motion_graph (forget I)
private abbrev lowerGraph := (display (B := B)).motions.graph (forget I)

private theorem nativeGraph_mono {d : Nat} {first next : I.family.total.At d}
    (same : ((S (B := B)).change (sourcePath I).graph).apply first =
      ((S (B := B)).change (sourcePath I).graph).apply next) : first = next := by
  let shape := S (B := B)
  have split : (shape.change (sourcePath I).graph).thenMap (shape.change (sourcePath I).left) =
      Map.identityMap I.family.total :=
    (shape.change_comp (sourcePath I).graph (sourcePath I).left).symm.trans
      ((congrArg shape.change (sourcePath I).graph_left).trans (shape.change_id (source I)))
  have old := congrArg (fun map => map.apply first) split
  have new := congrArg (fun map => map.apply next) split
  exact old.symm.trans ((congrArg (shape.change (sourcePath I).left).apply same).trans new)

private abbrev uniform := SignatureNativeSplitLabelClocked.clockUniform I
  (SignatureNativeClockGraphPrescription.cofibrations
    (V := (display (B := B)).family (target I)) (line I) (baseGraph I))

/-- For any actual ordinary section of the nonidentity split-label arrow,
    fill its stationary graph using the native clock matching operation. -/
def chosen (ordinary : ArgumentSection (finish I)) : ArgumentSection (clock I) :=
  SignatureNativeClockGraphChoice.choose (line I) (trajectory I) (projects I) (draw I) (finish I)
    (baseGraph I) (lowerGraph I) ordinary (nativeGraph_mono I) (uniform I)

theorem chosen_graph (ordinary : ArgumentSection (finish I)) :
    GraphArguments (line I) (trajectory I) (projects I) (draw I) (finish I) (chosen I ordinary) ordinary :=
  SignatureNativeClockGraphChoice.choose_graph (line I) (trajectory I) (projects I) (draw I) (finish I)
    (baseGraph I) (lowerGraph I) ordinary (nativeGraph_mono I) (uniform I)

private abbrev signBase := signed_base_read (S := S (B := B)) (forget I)
private abbrev signLower := signedMap (display (B := B)).endpoint (forget I)

private theorem rawEnd (side : Bool) :
    (trajectory I).thenMap (endpoint ((display (B := B)).family (target I)).family.total side) =
      (signLower I side).value := by
  cases side
  · exact (display (B := B)).motions.lower (forget I)
  · exact (display (B := B)).motions.upper (forget I)

/-- Both signed choices are the actual restrictions of the same graph
    filler on the original native path. -/
def chosenSigned (ordinary : ArgumentSection (finish I)) (side : Bool) : ArgumentSection (signLower I side) :=
  SignatureNativeClockGraphChoice.restrictSigned (line I) (trajectory I) (projects I)
    (chosen I ordinary) side (signLower I side) (signBase I side) (rawEnd I side)

theorem chosen_signed (ordinary : ArgumentSection (finish I)) (side : Bool) :
    SignedChoiceAgreement (line I) (trajectory I) (projects I)
      side (signLower I side) (signBase I side) (chosen I ordinary) (chosenSigned I ordinary side) :=
  SignatureNativeClockGraphChoice.restrictSigned_agrees (line I) (trajectory I) (projects I)
    (chosen I ordinary) side (signLower I side) (signBase I side) (rawEnd I side)

end
end NatCubical.Glue.Sections.SignatureNativeSplitLabelGraphChoice
