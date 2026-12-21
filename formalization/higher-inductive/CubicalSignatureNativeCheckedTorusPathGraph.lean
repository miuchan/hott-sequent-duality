import CubicalSignatureNativeCheckedTorusPathReification

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPathGraph

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeJointMappingPathFactorization (graph graph_left graph_right graph_forget)
open SignatureNativeCheckedTorusPathReification (apex leftLeg rightLeg rawProjection smallApex)
open SignatureNativeSmallKanDisplay (encode decode encode_decode)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)

private abbrev attached := attachment site.input Globular.{u}
variable {old left right : Model (attached site)} (f : Arrow old left) (g : Arrow old right)
  (marked : Marked (attached site) f) (smallOld : Small.{u} old.total) (smallRight : Small.{u} right.total)

private abbrev incoming := (encode (rawProjection site g) (smallApex site g smallOld smallRight)).value

/-- The original roof's apex maps to the reified apex by the strict
    mapping-path graph, retaining the whole recorded name. -/
def graphArrow : Arrow old (apex site f g marked smallOld smallRight) where
  display :=
    ⟨P.models.id old.old, ⟨(graph g.display.value).thenMap (incoming site g smallOld smallRight), fun point =>
      (congrArg (fun (map : Map old.total old.total) => old.project.apply (map.apply point)) (graph_forget g.display.value)).trans
        (congrArg (fun map => map.apply (old.project.apply point)) (site.input.change_id old.old)).symm⟩⟩
  reads :=
    (congrArg (fun map => map.thenMap (apex site f g marked smallOld smallRight).name.value)
      ((attached site).map_id old.old)).symm

theorem graph_leftLeg : (graphArrow site f g marked smallOld smallRight).thenDo (leftLeg site f g marked smallOld smallRight) = f :=
  Arrow.ext (P.models.id_then _) (
    (congrArg (fun map => ((graph g.display.value).thenMap map).thenMap
      (SignatureNativeCheckedTorusPathReification.rawLeft site f g).value)
      (encode_decode (rawProjection site g) (smallApex site g smallOld smallRight))).trans
        (graph_left f.display.value g.display.value))

theorem graph_rightLeg : (graphArrow site f g marked smallOld smallRight).thenDo (rightLeg site f g marked smallOld smallRight) = g :=
  Arrow.ext (P.models.id_then _) (
    (congrArg (fun map => ((graph g.display.value).thenMap map).thenMap
      (SignatureNativeCheckedTorusPathReification.rawRight site g).value)
      (encode_decode (rawProjection site g) (smallApex site g smallOld smallRight))).trans
        (graph_right g.display.value))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPathGraph
