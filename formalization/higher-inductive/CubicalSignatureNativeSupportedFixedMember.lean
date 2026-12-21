import CubicalSignatureNativeSupportedCodeBeta

namespace NatCubical.Glue.Sections.SignatureNativeSupportedFixedMember

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativeSupportedBasedCodeMotive (Site)
open SignatureNativeSupportedCodeBeta (FixedChart detectFixed)
open SignatureNativePrefixRawCodeElimination (fixedFamily fixedMotion)
open SignatureNativePrefixEndpointTotals (projection total)
open SignatureNativeCommonArgumentSpine (LocalPayload)
open SignatureNativePrefixDecodedMemberSites (liftValue liftValue_over lifted_name)
open SignatureKaposiKovacsDisplayedPathOverChange (classify_decoded)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P scope}
  {code : Map scope.total russellUniverse.{u}} (fixed : FixedChart site) (member : MemberAt code)

private abbrev native : Morphism site.input (total (fixedFamily P code) (fixedMotion P code)) :=
  fixed.lexical.thenMap (externalMap member.term.name)

private theorem over :
    (native fixed member).thenMap (projection (fixedFamily P code) (fixedMotion P code)) =
      (Morphism.id site.input).thenMap fixed.lexical :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point => member.atParameter ((fixed.lexical.map X).apply point))

/-- Pull the actual lexical member to a supported caller when its
    complete chart is strict into the fixed lexical shape. -/
def atChart : LocalPayload site.input where
  family := SignatureNativePrefixCodeLineEndpointSubstitution.reindex (fixedFamily P code) fixed.lexical
  motion := SignatureNativePrefixEndpointMotionSubstitution.reindexMotions (fixedFamily P code) fixed.lexical (fixedMotion P code)
  value := liftValue (fixedFamily P code) (fixedMotion P code) fixed.lexical (Morphism.id _) (native fixed member) (over fixed member)
  over := liftValue_over (fixedFamily P code) (fixedMotion P code) fixed.lexical (Morphism.id _) (native fixed member) (over fixed member)

theorem atChart_observes (X : P.models.Obj) :
    (((atChart fixed member).value).map X).thenMap (Russell.classifyTotal ((atChart fixed member).family.family X)).value =
      (site.chart X).thenMap (observeMember member) := by
  refine (lifted_name (fixedFamily P code) (fixedMotion P code) fixed.lexical (Morphism.id _)
    (native fixed member) (over fixed member) X).trans ?_
  exact (congrArg ((native fixed member).map X).thenMap (classify_decoded code)).trans
    (congrArg (fun map => map.thenMap (observeMember member)) (fixed.names X))

def read (host : Host.{u}) (site : Site P scope) (source : RawTerm) : Option (LocalPayload site.input) :=
  (detectFixed site).bind fun fixed =>
    ((RawTerm.elaborate host scope source).bind Value.eraseCore).bind fun erased =>
      match erased with
      | .member _ read => some (atChart fixed read)
      | _ => none

theorem read_replays {source : RawTerm}
    (chosen : detectFixed site = some fixed)
    (accepted : (RawTerm.elaborate host scope source).bind Value.eraseCore = some (.member code member)) :
    read host site source = some (atChart fixed member) := by
  simp only [read, chosen, Option.bind_some, accepted]

end
end NatCubical.Glue.Sections.SignatureNativeSupportedFixedMember
