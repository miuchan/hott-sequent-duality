import CubicalSignatureNativeResolvedCodeJMember

namespace NatCubical.Glue.Sections.SignatureNativeResolvedMemberOpening

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixEndpointTotals (projection)
open SignatureNativeResolvedCodeJMember (ResolvedMember)
open SignatureBasedSourceReindex (universeRead)
open SignatureLexicalChartReindex (observeMember)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source : RawTerm} (resolved : ResolvedMember host site source)

abbrev lexicalScope := scope.decoded (Term.named resolved.code)

private abbrev decoder := Russell.decodeFibrant resolved.code

private theorem decoder_reads (X : P.models.Obj) :
    (decoder resolved).reindex (site.chart X) = resolved.payload.family.family X :=
  (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg Russell.decodeFibrant (resolved.names X).symm).trans (Russell.decodeFibrant_classify _))

private def readValue (X : P.models.Obj) :=
  (decoder resolved).family.realizedMap (site.chart X) (congrArg Fibrant.family (decoder_reads resolved X))

/-- Interpret the earlier member as a new lexical local on the whole
    resolved arity, using both coordinates of its actual decoded value. -/
def chart (X : P.models.Obj) : Map (resolved.chosen.resolution.arity.space X) (lexicalScope resolved).total :=
  (resolved.payload.value.map X).thenMap (readValue resolved X).value

theorem chart_prior (X : P.models.Obj) :
    (chart resolved X).thenMap (decoder resolved).family.projection =
      (resolved.chosen.resolution.toArgument.map X).thenMap (site.chart X) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((readValue resolved X).over ((resolved.payload.value.map X).apply point)).trans
    (congrArg (site.chart X).apply (congrArg (fun map => (map.map X).apply point) resolved.payload.over))

theorem chart_payload (X : P.models.Obj) :
    (chart resolved X).thenMap (universeRead resolved.code) =
      (resolved.payload.value.map X).thenMap (Russell.classifyTotal (resolved.payload.family.family X)).value :=
  congrArg (resolved.payload.value.map X).thenMap
    ((congrArg (readValue resolved X).value.thenMap (classify_decoded resolved.code).symm).trans
      (ambient_universal _ _ _ (decoder_reads resolved X)))

/-- Pulling the new lexical chart to the selected section is precisely
    substitution of the original kernel member. -/
theorem chart_selected (X : P.models.Obj) :
    (resolved.chosen.select X).thenMap (chart resolved X) = (site.chart X).thenMap resolved.member.term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  let sampled := (resolved.chosen.select X).apply point
  apply (Russell.decoded.reindexLift resolved.code).ext
  · exact (congrArg (fun map => map.apply sampled) (chart_prior resolved X)).trans
      ((congrArg (site.chart X).apply (congrArg (fun map => map.apply point) (resolved.chosen.over X))).trans
        (resolved.member.atParameter ((site.chart X).apply point)).symm)
  · have observed := (congrArg (resolved.chosen.select X).thenMap (chart_payload resolved X)).trans
        (resolved.observations X)
    exact congrArg (fun map => map.apply point) observed

theorem chart_parameters (X : P.models.Obj) :
    (chart resolved X).thenMap (lexicalScope resolved).parameters =
      (resolved.chosen.resolution.toArgument.map X).thenMap (site.parameter.map X) :=
  (congrArg (fun map => map.thenMap scope.parameters) (chart_prior resolved X)).trans
    (congrArg (resolved.chosen.resolution.toArgument.map X).thenMap (site.over X))

end
end NatCubical.Glue.Sections.SignatureNativeResolvedMemberOpening
