import CubicalSignatureNativeSignedPathEvaluationPullback

namespace NatCubical.Glue.Sections.SignatureNativeVaryingSignedPathSection

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category)
open SignatureNativeCodeLineFixedFibre (read installMove)
open SignatureNativeSignedPathFunctor (identity)
open SignatureNativeSignedMappingPathFactor (graphMove_reads read_injective graph_left graph_right)
open SignatureNativeVaryingSignedPathNaming (readPath)
open SignatureNativeVaryingSignedPathFunctor (paths map_reads triplesMap_graph triplesMap)
open SignatureNativeSignedPathEvaluationPullback (evaluation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open RoofNerves
open SignatureNativeUniverseMappingPaths (graph)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev constant (Y : Model ends) : Arrow Y ((paths ends).obj Y) :=
  (installMove (SignatureNativeSignedPathFunctor.constant (read ends Y))).val

private theorem constant_reads (Y : Model ends) {d : Nat} (point : Y.native.total.At d) :
    (readPath Y).value.apply ((constant ends Y).native.value.value.apply point) =
      (graph (identity (read ends Y)).whole).value.apply point :=
  congrArg (fun a => a.value.apply point) (graphMove_reads (identity (read ends Y)))

/-- The actual constant path of a varying signed line is strictly
    natural under every original earlier arrow. -/
def sectionMap : Transformation (Nerve.identity (category ends)) (paths ends) where
  component := constant ends
  natural {X Y} f := by
    apply Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext
      ((P.models.then_id f.native.old).trans (P.models.id_then f.native.old).symm) (Map.equal_of_apply_eq ?_))
    intro d p
    apply read_injective (identity (read ends Y))
    exact ((constant_reads ends Y (f.native.value.value.apply p)).trans
      (triplesMap_graph f p).symm).trans
        ((congrArg (triplesMap f).value.apply (constant_reads ends X p).symm).trans
          (map_reads f ((constant ends X).native.value.value.apply p)).symm)

/-- Both actual path evaluations split using that same natural
    constant section. -/
theorem section_evaluation (Y : Model ends) (side : Bool) :
    ((sectionMap ends).component Y).thenMap ((evaluation ends side).component Y) = Arrow.id Y := by
  cases side
  · exact Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext (P.models.id_then _)
      (congrArg (fun a => a.whole.value) (graph_left (identity (read ends Y)))))
  · exact Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext (P.models.id_then _)
      (congrArg (fun a => a.whole.value) (graph_right (identity (read ends Y)))))

end
end NatCubical.Glue.Sections.SignatureNativeVaryingSignedPathSection
