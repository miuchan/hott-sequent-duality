import CubicalSignatureNativeProfileMotionReadback
import CubicalSignatureNativeTorusMotionCharts

namespace NatCubical.Glue.Sections.SignatureNativeTorusProfileMotionReadback

open SignatureIdentityCompiler (Context)
open ConstructorIdentityIntegration (NamedLine)
open SignatureMixedFramePullbacks (constantLine)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_display recovered_family checkedArrow)
open SignatureNativeCheckedTorusGraphCharts (chartIso_forward baseIso baseIso_forward indices)
open SignatureNativeCheckedTorusChartRetag (recoveredIso)
open SignatureNativeCheckedTorusRoofRetag (original)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusAnchorNameReadback (Name geometricName keepsDisplay lexical_original_reads)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeRoofExteriorProfiles (category Profile request profile_ext)
open SignatureNativeExteriorRoofCompletion (Completion completed projection Move)
open SignatureNativeTorusRoofLexicalProfile (lexical totalChart parameterChart charts)
open SignatureNativeTorusMotionCharts (Lex domain swap original_reads selected_reads renderedName)
open SignatureNativeSmallKanDisplay (decode encode iso)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeSmallAttachmentReselectedAnchor (readName)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

private abbrev applied := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)
private abbrev roofs (X Y : Model (applied site)) := category site.input Globular.{u} X Y

variable {X Y : Model (applied site)} (R : (roofs site X Y).Obj)

private abbrev old := recovered site host converts R.apex


variable (done : Completion site.input Globular.{u} R)

abbrev completedRoof := completed site.input Globular.{u} done

private abbrev decoded := decode (projection site.input Globular.{u} done) done.small

abbrev rawChart : Map (Lex site host converts (completedRoof site R done)).E done.total :=
  (totalChart site host converts (completedRoof site R done)).forward.thenMap (decoded site R done).value

abbrev lexicalRequest : Map (Lex site host converts (completedRoof site R done)).E (Profile site.input Globular.{u} R) :=
  (totalChart site host converts (completedRoof site R done)).forward.thenMap (request site.input Globular.{u} (completedRoof site R done))

theorem request_reads : request site.input Globular.{u} (completedRoof site R done) =
    (decoded site R done).value.thenMap done.over :=
  Map.equal_of_apply_eq fun p => profile_ext site.input Globular.{u} (roof := R) ((decoded site R done).over p).symm rfl rfl

theorem lexicalRequest_raw : lexicalRequest site host converts R done = (rawChart site host converts R done).thenMap done.over :=
  congrArg (totalChart site host converts (completedRoof site R done)).forward.thenMap (request_reads site R done)

theorem raw_start :
    ((domain site host converts (completedRoof site R done)).thenMap
      (original site host converts (completedRoof site R done).apex).map.value).thenMap (rawChart site host converts R done) =
      (SignatureNativeExteriorRoofCompletion.name site.input Globular.{u} done).value :=
  (congrArg (fun m => m.thenMap (decoded site R done).value) (original_reads site host converts (completedRoof site R done))).trans
    (Map.equal_of_apply_eq fun p => (iso (projection site.input Globular.{u} done) done.small).forward_backward
      ((SignatureNativeExteriorRoofCompletion.name site.input Globular.{u} done).value.apply p))

variable (line : NamedLine (Product Globular.{u} (Lex site host converts (completedRoof site R done)).scope.total)
    (Lex site host converts (completedRoof site R done)).E)
  (fixed : line.map (lexicalRequest site host converts R done) = constantLine
    ((original site host converts (completedRoof site R done).apex).map.value.thenMap (lexicalRequest site host converts R done)))

include fixed in
private theorem fixedRaw : line.map ((rawChart site host converts R done).thenMap done.over) = constantLine
    ((original site host converts (completedRoof site R done).apex).map.value.thenMap ((rawChart site host converts R done).thenMap done.over)) :=
  let read := lexicalRequest_raw site host converts R done
  (congrArg (fun m : Map (Lex site host converts (completedRoof site R done)).E (Profile site.input Globular.{u} R) =>
    line.map m) read.symm).trans
    (fixed.trans (congrArg (fun m => constantLine ((original site host converts (completedRoof site R done).apex).map.value.thenMap m)) read))

def physical := SignatureNativeProfileMotionReadback.read line (domain site host converts (completedRoof site R done))
  (rawChart site host converts R done) done.over (original site host converts (completedRoof site R done).apex).map.value
  (SignatureNativeExteriorRoofCompletion.name site.input Globular.{u} done).value (raw_start site host converts R done)
  (fixedRaw site host converts R done line fixed)

theorem physical_end (side : Bool) : ((physical site host converts R done line fixed).atEnd side).value =
    ((domain site host converts (completedRoof site R done)).thenMap (line.endpoint side)).thenMap (rawChart site host converts R done) :=
  SignatureNativeProfileMotionReadback.endpoint line (domain site host converts (completedRoof site R done))
    (rawChart site host converts R done) done.over (original site host converts (completedRoof site R done).apex).map.value
    (SignatureNativeExteriorRoofCompletion.name site.input Globular.{u} done).value (raw_start site host converts R done)
    (fixedRaw site host converts R done line fixed) side

theorem starts (atStart : line.endpoint false = (original site host converts (completedRoof site R done).apex).map.value) :
    ((physical site host converts R done line fixed).atEnd false).value =
      (SignatureNativeExteriorRoofCompletion.name site.input Globular.{u} done).value :=
  (physical_end site host converts R done line fixed false).trans
    ((congrArg (fun m => ((domain site host converts (completedRoof site R done)).thenMap m).thenMap
      (rawChart site host converts R done)) atStart).trans (raw_start site host converts R done))

/-- Reifying a raw endpoint recovers precisely the selected checker name
    on the original completed display. -/
theorem endpoint_reifies (side : Bool) (named : Name site host converts (completedRoof site R done).apex)
    (reads : line.endpoint side = named.value) :
    (swap.thenMap ((physical site host converts R done line fixed).atEnd side).value).thenMap
        (encode (projection site.input Globular.{u} done) done.small).value =
      (renderedName site host converts (completedRoof site R done) named).value := by
  have atRaw : ((physical site host converts R done line fixed).atEnd side).value =
      ((domain site host converts (completedRoof site R done)).thenMap named.value).thenMap (rawChart site host converts R done) :=
    (physical_end site host converts R done line fixed side).trans
      (congrArg (fun m => ((domain site host converts (completedRoof site R done)).thenMap m).thenMap
        (rawChart site host converts R done)) reads)
  have readRaw := congrArg (fun m => m.thenMap (decoded site R done).value)
    (selected_reads site host converts (completedRoof site R done) named)
  have exactRaw := atRaw.trans readRaw
  apply Map.equal_of_apply_eq
  intro d point
  let encoded := (encode (projection site.input Globular.{u} done) done.small).value
  let swapped : (Product Globular.{u} (site.input.space R.apex.old)).At d := (point.2, point.1)
  exact (congrArg (fun m : Map (Product Globular.{u} (site.input.space R.apex.old)) done.total =>
    encoded.apply (m.apply swapped)) exactRaw).trans
    ((iso (projection site.input Globular.{u} done) done.small).backward_forward
      ((renderedName site host converts (completedRoof site R done) named).value.apply point))

section Natural

variable {T : (roofs site X Y).Obj} (next : Completion site.input Globular.{u} T)
  (edge : (roofs site X Y).Hom R T) (step : Move site.input Globular.{u} done next edge)

abbrev completedMove : (roofs site X Y).Hom (completedRoof site R done) (completedRoof site T next) :=
  SignatureNativeExteriorRoofCompletion.map site.input Globular.{u} done next edge step

abbrev lexicalChange : Map (Product Globular.{u} (Lex site host converts (completedRoof site R done)).scope.total)
    (Product Globular.{u} (Lex site host converts (completedRoof site T next)).scope.total) :=
  tensor (Map.identityMap Globular.{u}) ((lexical site host converts X Y).base (completedMove site R done next edge step))

abbrev lexicalMove := ((lexical site host converts X Y).family (completedMove site R done next edge step)).value

private theorem decoded_move :
    (completedMove site R done next edge step).value.value.thenMap (decoded site T next).value =
      (decoded site R done).value.thenMap step.value :=
  congrArg (fun m => ((decoded site R done).value.thenMap step.value).thenMap m)
    (SignatureNativeSmallKanDisplay.encode_decode (projection site.input Globular.{u} next) next.small)

theorem raw_chart_square : (rawChart site host converts R done).thenMap step.value =
    (lexicalMove site host converts R done next edge step).thenMap (rawChart site host converts T next) := by
  apply Map.equal_of_apply_eq
  intro d p
  let chosen : (roofs site X Y).Hom (completedRoof site R done) (completedRoof site T next) :=
    completedMove site R done next edge step
  let sourceChart := (totalChart site host converts (completedRoof site R done)).forward
  exact (congrArg (fun m => m.apply (sourceChart.apply p)) (decoded_move site R done next edge step)).symm.trans
    (congrArg (decoded site T next).value.apply ((charts site host converts X Y).natural chosen p))

abbrev physicalChange : Map (Product Globular.{u} (site.input.space R.apex.old))
    (Product Globular.{u} (site.input.space T.apex.old)) :=
  tensor (Map.identityMap Globular.{u}) (site.input.change edge.value.old)

theorem domain_square : (domain site host converts (completedRoof site R done)).thenMap
      (lexicalChange site host converts R done next edge step) =
    (physicalChange site R (T := T) edge).thenMap (domain site host converts (completedRoof site T next)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let A := completedRoof site R done
  let B := completedRoof site T next
  let f := completedMove site R done next edge step
  let first := parameterChart site host converts A
  let last := parameterChart site host converts B
  let lex := (lexical site host converts X Y).base f
  let geo := site.input.change edge.value.old
  have input := @baseIso_forward K P scope site host (@converts) (old site host converts A) A.apex.display
    (recovered_display site host converts A.apex)
  have output := @baseIso_forward K P scope site host (@converts) (old site host converts B) B.apex.display
    (recovered_display site host converts B.apex)
  have square := @indices K P scope site host (@converts) (old site host converts A) A.apex.display
    (recovered_display site host converts A.apex) (old site host converts B) B.apex.display
    (recovered_display site host converts B.apex) (checkedArrow site host converts f.value) f.value.display
    (recovered_family site host converts f.value)
  have agrees : first.forward.thenMap geo = lex.thenMap last.forward :=
    (congrArg (fun m => m.thenMap geo) input).trans (square.trans (congrArg lex.thenMap output.symm))
  have read : last.forward.apply (lex.apply (first.backward.apply point.2)) = geo.apply point.2 :=
    (congrArg (fun m => m.apply (first.backward.apply point.2)) agrees).symm.trans
      (congrArg geo.apply (first.forward_backward point.2))
  exact Prod.ext rfl ((last.backward_forward _).symm.trans (congrArg last.backward.apply read))

variable (nextLine : NamedLine (Product Globular.{u} (Lex site host converts (completedRoof site T next)).scope.total)
    (Lex site host converts (completedRoof site T next)).E)
  (nextFixed : nextLine.map (lexicalRequest site host converts T next) = constantLine
    ((original site host converts (completedRoof site T next).apex).map.value.thenMap (lexicalRequest site host converts T next)))

theorem physical_natural (agrees : line.map (lexicalMove site host converts R done next edge step) =
      nextLine.substitute (lexicalChange site host converts R done next edge step))
    {d : Nat} (point : (Product Globular.{u} (site.input.space R.apex.old)).At d) :
    step.value.apply ((physical site host converts R done line fixed).line point) =
      (physical site host converts T next nextLine nextFixed).line ((physicalChange site R (T := T) edge).apply point) :=
  SignatureNativeProfileMotionReadback.natural line (domain site host converts (completedRoof site R done))
    (rawChart site host converts R done) done.over (original site host converts (completedRoof site R done).apex).map.value
    (SignatureNativeExteriorRoofCompletion.name site.input Globular.{u} done).value (raw_start site host converts R done)
    (fixedRaw site host converts R done line fixed) nextLine (domain site host converts (completedRoof site T next))
    (rawChart site host converts T next) next.over (original site host converts (completedRoof site T next).apex).map.value
    (SignatureNativeExteriorRoofCompletion.name site.input Globular.{u} next).value (raw_start site host converts T next)
    (fixedRaw site host converts T next nextLine nextFixed) (lexicalChange site host converts R done next edge step)
    (physicalChange site R (T := T) edge) (lexicalMove site host converts R done next edge step) step.value
    (domain_square site host converts R done next edge step) (raw_chart_square site host converts R done next edge step) agrees point

end Natural

end
end NatCubical.Glue.Sections.SignatureNativeTorusProfileMotionReadback
