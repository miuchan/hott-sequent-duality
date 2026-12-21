import CubicalSignatureNativeProfileMotionReadback
import CubicalSignatureNativeTorusMotionCharts
import CubicalSignatureNativeRelativeRoofRenderingMaps

namespace NatCubical.Glue.Sections.SignatureNativeRelativeProfileMotionReadback

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open ConstructorIdentityIntegration (NamedLine)
open SignatureMixedFramePullbacks (constantLine)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeRoofExteriorProfiles (category Profile request index profile_ext)
open SignatureNativeRelativeRoofRendering (Rendering roofOf)
open SignatureNativeRelativeRoofRenderingMaps (Move map_decode)
open SignatureNativeTorusRoofLexicalProfile (lexical totalChart parameterChart charts)
open SignatureNativeTorusMotionCharts (Lex domain swap original_reads)
open SignatureNativeCheckedTorusGraphCharts (baseIso_forward indices)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_display checkedArrow recovered_family)
open SignatureNativeCheckedTorusRoofRetag (original)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private abbrev closed (X Y : Model (attachment site.input Globular.{u})) := category site.input Globular.{u} X Y

variable {X Y : Model (attachment site.input Globular.{u})} {R : (closed site X Y).Obj}
  {E : Context.{u}} {project : Map E (Profile site.input Globular.{u} R)}
  {chosen : Kan Cofibrations.original (project.thenMap (index site.input Globular.{u} R))}
  {seed : Map R.apex.total E} {reads : seed.thenMap project = request site.input Globular.{u} R}
  (render : Rendering site.input Globular.{u} R project chosen seed reads)

abbrev geometric := roofOf site.input Globular.{u} seed reads render

abbrev rawName (insert : Map R.apex.total E) : Map (Product Globular.{u} (site.input.space R.apex.old)) E :=
  (swap.thenMap R.apex.name.value).thenMap insert

abbrev lexicalName := (original site host converts (geometric site render).apex).map.value

abbrev rawChart : Map (Lex site host converts (geometric site render)).E E :=
  (totalChart site host converts (geometric site render)).forward.thenMap render.chart.decode.value

abbrev lexicalRequest : Map (Lex site host converts (geometric site render)).E (Profile site.input Globular.{u} R) :=
  (totalChart site host converts (geometric site render)).forward.thenMap (request site.input Globular.{u} (geometric site render))

theorem request_reads :
    request site.input Globular.{u} (geometric site render) = render.chart.decode.value.thenMap project :=
  Map.equal_of_apply_eq fun p => profile_ext site.input Globular.{u} (roof := R) (render.chart.decode.over p).symm rfl rfl

theorem lexicalRequest_raw :
    lexicalRequest site host converts render = (rawChart site host converts render).thenMap project :=
  congrArg (totalChart site host converts (geometric site render)).forward.thenMap (request_reads site render)

theorem raw_start :
    ((domain site host converts (geometric site render)).thenMap (lexicalName site host converts render)).thenMap
      (rawChart site host converts render) = rawName site (R := R) seed :=
  (congrArg (fun m => m.thenMap render.chart.decode.value) (original_reads site host converts (geometric site render))).trans
    (congrArg (rawName site (R := R) seed).thenMap render.chart.encode_decode)

variable (line : NamedLine (Product Globular.{u} (Lex site host converts (geometric site render)).scope.total)
    (Lex site host converts (geometric site render)).E)
  (held : line.map (lexicalRequest site host converts render) =
    constantLine ((lexicalName site host converts render).thenMap (lexicalRequest site host converts render)))

include held in
private theorem held_raw : line.map ((rawChart site host converts render).thenMap project) =
    constantLine ((lexicalName site host converts render).thenMap ((rawChart site host converts render).thenMap project)) :=
  let tag := lexicalRequest_raw site host converts render
  (congrArg (fun m : Map (Lex site host converts (geometric site render)).E (Profile site.input Globular.{u} R) =>
    line.map m) tag.symm).trans
    (held.trans (congrArg (fun m => constantLine ((lexicalName site host converts render).thenMap m)) tag))

/-- Read the complete lexical motion in the actual raw completion chart. -/
def physical : RelativeMapHomotopy ((rawName site (R := R) seed).thenMap project) project :=
  SignatureNativeProfileMotionReadback.read line (domain site host converts (geometric site render))
    (rawChart site host converts render) project (lexicalName site host converts render)
    (rawName site (R := R) seed) (raw_start site host converts render) (held_raw site host converts render line held)

theorem starts (atStart : line.endpoint false = lexicalName site host converts render) :
    ((physical site host converts render line held).atEnd false).value = rawName site (R := R) seed :=
  SignatureNativeProfileMotionReadback.starts line (domain site host converts (geometric site render))
    (rawChart site host converts render) project (lexicalName site host converts render)
    (rawName site (R := R) seed) (raw_start site host converts render) (held_raw site host converts render line held) atStart

theorem endpoint (side : Bool) :
    ((physical site host converts render line held).atEnd side).value =
      ((domain site host converts (geometric site render)).thenMap (line.endpoint side)).thenMap (rawChart site host converts render) :=
  SignatureNativeProfileMotionReadback.endpoint line (domain site host converts (geometric site render))
    (rawChart site host converts render) project (lexicalName site host converts render)
    (rawName site (R := R) seed) (raw_start site host converts render) (held_raw site host converts render line held) side

/-- An exactly constant lexical line stays constant at its original raw name. -/
theorem constant_at (fixed : line = constantLine (lexicalName site host converts render))
    {d : Nat} (p : (Product Globular.{u} (site.input.space R.apex.old)).At d) :
    (physical site host converts render line held).line p = E.restrict ((rawName site (R := R) seed).apply p) CubeSub.weaken := by
  let change := domain site host converts (geometric site render)
  let write := rawChart site host converts render
  let initial := (lexicalName site host converts render).apply (change.apply p)
  exact (congrArg write.apply (congrArg (fun m => m.value (change.apply p)) fixed)).trans
    ((write.natural initial CubeSub.weaken).symm.trans
      (congrArg (fun q => E.restrict q CubeSub.weaken) (congrArg (fun m => m.apply p) (raw_start site host converts render))))

section Natural

variable {T : (closed site X Y).Obj} {F : Context.{u}} {targetProject : Map F (Profile site.input Globular.{u} T)}
  {targetChosen : Kan Cofibrations.original (targetProject.thenMap (index site.input Globular.{u} T))}
  {targetSeed : Map T.apex.total F} {targetReads : targetSeed.thenMap targetProject = request site.input Globular.{u} T}
  (target : Rendering site.input Globular.{u} T targetProject targetChosen targetSeed targetReads)
  (edge : (closed site X Y).Hom R T) (move : Move site.input Globular.{u} edge project targetProject seed targetSeed)

abbrev renderedEdge : (closed site X Y).Hom (geometric site render) (geometric site target) :=
  SignatureNativeRelativeRoofRenderingMaps.map site.input Globular.{u} render target edge move

abbrev lexicalChange := tensor (Map.identityMap Globular.{u})
  ((lexical site host converts X Y).base (renderedEdge site render target edge move))

abbrev lexicalMove := ((lexical site host converts X Y).family (renderedEdge site render target edge move)).value

abbrev physicalChange : Map (Product Globular.{u} (site.input.space R.apex.old))
    (Product Globular.{u} (site.input.space T.apex.old)) :=
  tensor (Map.identityMap Globular.{u}) (site.input.change edge.value.old)

theorem raw_chart_square : (rawChart site host converts render).thenMap move.value =
    (lexicalMove site host converts render target edge move).thenMap (rawChart site host converts target) := by
  apply Map.equal_of_apply_eq
  intro d p
  let toe := (totalChart site host converts (geometric site render)).forward
  exact (congrArg (fun m => m.apply (toe.apply p)) (map_decode site.input Globular.{u} render target edge move)).symm.trans
    (congrArg target.chart.decode.value.apply ((charts site host converts X Y).natural (renderedEdge site render target edge move) p))

theorem domain_square : (domain site host converts (geometric site render)).thenMap
      (lexicalChange site host converts render target edge move) =
    (physicalChange site (R := R) (T := T) edge).thenMap (domain site host converts (geometric site target)) := by
  apply Map.equal_of_apply_eq
  intro d p
  let A := geometric site render
  let B := geometric site target
  let f := renderedEdge site render target edge move
  let first := parameterChart site host converts A
  let last := parameterChart site host converts B
  let lex := (lexical site host converts X Y).base f
  let geo := site.input.change edge.value.old
  have input := @baseIso_forward K P scope site host (@converts) (recovered site host converts A.apex) A.apex.display
    (recovered_display site host converts A.apex)
  have output := @baseIso_forward K P scope site host (@converts) (recovered site host converts B.apex) B.apex.display
    (recovered_display site host converts B.apex)
  have square := @indices K P scope site host (@converts) (recovered site host converts A.apex) A.apex.display
    (recovered_display site host converts A.apex) (recovered site host converts B.apex) B.apex.display
    (recovered_display site host converts B.apex) (checkedArrow site host converts f.value) f.value.display
    (recovered_family site host converts f.value)
  have agrees : first.forward.thenMap geo = lex.thenMap last.forward :=
    (congrArg (fun m => m.thenMap geo) input).trans (square.trans (congrArg lex.thenMap output.symm))
  have read : last.forward.apply (lex.apply (first.backward.apply p.2)) = geo.apply p.2 :=
    (congrArg (fun m => m.apply (first.backward.apply p.2)) agrees).symm.trans
      (congrArg geo.apply (first.forward_backward p.2))
  exact Prod.ext rfl ((last.backward_forward _).symm.trans (congrArg last.backward.apply read))

variable (nextLine : NamedLine (Product Globular.{u} (Lex site host converts (geometric site target)).scope.total)
    (Lex site host converts (geometric site target)).E)
  (nextHeld : nextLine.map (lexicalRequest site host converts target) =
    constantLine ((lexicalName site host converts target).thenMap (lexicalRequest site host converts target)))

theorem physical_natural (agrees : line.map (lexicalMove site host converts render target edge move) =
      nextLine.substitute (lexicalChange site host converts render target edge move))
    {d : Nat} (p : (Product Globular.{u} (site.input.space R.apex.old)).At d) :
    move.value.apply ((physical site host converts render line held).line p) =
      (physical site host converts target nextLine nextHeld).line ((physicalChange site (R := R) (T := T) edge).apply p) :=
  SignatureNativeProfileMotionReadback.natural line (domain site host converts (geometric site render))
    (rawChart site host converts render) project (lexicalName site host converts render)
    (rawName site (R := R) seed) (raw_start site host converts render) (held_raw site host converts render line held) nextLine
    (domain site host converts (geometric site target)) (rawChart site host converts target) targetProject
    (lexicalName site host converts target) (rawName site (R := T) targetSeed) (raw_start site host converts target)
    (held_raw site host converts target nextLine nextHeld) (lexicalChange site host converts render target edge move)
    (physicalChange site (R := R) (T := T) edge) (lexicalMove site host converts render target edge move) move.value
    (domain_square site host converts render target edge move) (raw_chart_square site host converts render target edge move) agrees p

end Natural
end
end NatCubical.Glue.Sections.SignatureNativeRelativeProfileMotionReadback
