import CubicalSignatureNativeBasedJWholeComparison
import CubicalSignatureNativeCodeLineGeometry

namespace NatCubical.Glue.Sections.BasedIdentity.UnderlyingMotiveMap

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (CodeIdentity)
open SignatureSurface (LargePathAt)
open SignatureNativeCodeLineGeometry (Realized signed read_nameLine)
open SignatureNativeCodeLinePullbacks (lineFamily lineFamily_endpoint nameLine readLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (endpoint)

universe u

noncomputable section

variable {C D : Presheaf.{u+1}} {source : PointedFamily.{u+1,u+1} C}
  {target : PointedFamily.{u+1,u+1} D} {change : Map C D} {base : PointedMap source target change}
  {before : Motive.{u+1,u+1,u+1} source} {after : Motive.{u+1,u+1,u+1} target}
  (comparison : Comparison base before after) (producer : Map after.total russellUniverse.{u})

private def memberLine : NamedLine source.based after.total where
  value point := (jLine comparison).apply point
  natural point sub := (jLine comparison).natural point sub
  endpoint side := (jLine comparison).thenMap (endpoint after.total side)
  end_at _ _ := rfl

/-- Apply an actual universe-valued operation to the whole relative J comparison. -/
def codeLine : NamedLine source.based russellUniverse.{u} :=
  (memberLine comparison).map producer

/-- The two code terms read the recomputed target and the image of the
    original result at the actual based input. -/
def codeType : CodeIdentity source.based where
  first := (base.basedMap.thenMap after.eliminateMap).thenMap producer
  next := (before.eliminateMap.thenMap comparison.values.value).thenMap producer

theorem codeLine_end (side : Bool) : (codeLine comparison producer).endpoint side =
    signed (codeType comparison producer) side := by
  cases side
  · exact congrArg (fun path => path.thenMap producer) (jLine_false comparison)
  · exact congrArg (fun path => path.thenMap producer) (jLine_true comparison)

/-- The code comparison is an actual displayed cylinder, retaining the
    classifiers of both J evaluations as its exact signed endpoint families. -/
def realizedCodeLine : Realized (codeType comparison producer) where
  family := lineFamily (codeLine comparison producer)
  atEnd side := (lineFamily_endpoint (codeLine comparison producer) side).trans
    (congrArg Russell.decodeFibrant (codeLine_end comparison producer side))

theorem realizedCodeLine_reads : (realizedCodeLine comparison producer).line = codeLine comparison producer :=
  (congrArg readLine (Russell.classify_decodeFibrant (nameLine (codeLine comparison producer)))).trans
    (read_nameLine (codeLine comparison producer))

def codeProof : LargePathAt (codeType comparison producer) := (realizedCodeLine comparison producer).toProof

theorem codeProof_reads : SignatureLexical.largeLine (codeType comparison producer) (codeProof comparison producer) =
    codeLine comparison producer :=
  ((realizedCodeLine comparison producer).toProof_line).trans (realizedCodeLine_reads comparison producer)

/-- This entire comparison supplies the native transport between the two
    decoded code families. -/
def codeTransport := (realizedCodeLine comparison producer).transportRoof

end
end NatCubical.Glue.Sections.BasedIdentity.UnderlyingMotiveMap
