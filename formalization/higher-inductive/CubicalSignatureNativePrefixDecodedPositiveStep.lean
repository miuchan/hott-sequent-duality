import CubicalSignatureNativePrefixDecodedMemberSites
import CubicalSignatureNativePrefixPositiveCodeProducers

namespace NatCubical.Glue.Sections.SignatureNativePrefixDecodedPositiveStep

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixPositiveCodeProducers (Producer)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixDecodedMemberSites (openSite lexicalArgument substitute)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixCodeMeaningSubstitution (along along_endpoint along_paths)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- A positive cut may take a represented value of any interpreted
    decoded domain, including a function or an identity type. -/
structure Step (host : Host.{u}) (site : Site P.paths scope) (function argument source : RawTerm) where
  domainSource : RawTerm
  domain : Meaning host site domainSource
  motion : Motions domain.endpoint
  generated : Generated P.paths (total domain.endpoint motion)
  producer : Producer host scope function
  fits : producer.change.thenMap producer.domain.name = domain.code.name
  generic : ∀ code : Term (scope.decoded domain.code).total russellUniverse.{u},
    RawTerm.code host (scope.decoded domain.code) source = some code →
      code.name = (producer.genericCode domain.code fits).name
  lexical : Value scope.total
  checked : RawTerm.elaborate host scope argument = some lexical
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  erased : lexical.eraseCore = some (.member code member)
  chosen : MemberAt domain.code.name
  converted : host.identity.member member = some chosen
  value : Morphism site.input (total domain.endpoint motion)
  over : value.thenMap (projection domain.endpoint motion) = Morphism.id site.input
  reads : ∀ X, (value.map X).thenMap (Russell.classifyTotal (domain.endpoint.family X)).value =
    (site.chart X).thenMap (observeMember chosen)

namespace Step

variable {function argument source : RawTerm} (step : Step host site function argument source)

abbrev binder := openSite step.domain step.motion step.generated

def substitution : Substitution site step.binder :=
  substitute step.domain step.motion (Substitution.id site) step.chosen step.value step.generated step.over step.reads

private theorem lexical_exact : step.substitution.lexical = step.chosen.term.name := by
  change (lexicalArgument step.domain (Substitution.id site) step.chosen) = step.chosen.term.name
  apply Map.equal_of_apply_eq
  intro d point
  let name := step.chosen.term.name.apply point
  apply (Russell.decoded.reindexLift step.domain.code.name).ext
  · exact (SignatureLexical.decodedMap (Map.identityMap scope.total) step.domain.code.name).over name
  · exact congrArg (fun map => map.apply name)
      (SignatureBasedSourceReindex.decoded_map_read (Map.identityMap scope.total) step.domain.code.name)

private abbrev outputCode := step.producer.resultCode step.domain.code step.fits step.chosen

private theorem checks : RawTerm.code host scope (.positiveApply function argument) = some step.outputCode :=
  step.producer.result_checked step.domain.code step.fits step.chosen step.checked step.erased step.converted

variable (body : Meaning host step.binder source)

private theorem arguments : step.outputCode.name = step.substitution.lexical.thenMap body.code.name :=
  (step.producer.specializes step.domain.code step.fits step.chosen).trans
    ((congrArg step.chosen.term.name.thenMap (step.generic body.code body.checked).symm).trans
      (congrArg (fun map => map.thenMap body.code.name) step.lexical_exact.symm))

/-- Evaluate the generic body's actual lexical and cubical substitution. -/
def interpret : Meaning host site (.positiveApply function argument) :=
  along body step.substitution step.checks (step.arguments body)

theorem name : (step.interpret body).code.name = step.substitution.lexical.thenMap body.code.name :=
  step.arguments body

theorem family (X : P.models.Obj) :
    (step.interpret body).endpoint.family X =
      (body.endpoint.family X).reindex (step.substitution.arity.map X) :=
  congrArg (fun entry => entry.family X) (along_endpoint body step.substitution step.checks (step.arguments body))

theorem preservesPaths (exact : ExactPaths body.endpoint) : ExactPaths (step.interpret body).endpoint :=
  along_paths body step.substitution step.checks (step.arguments body) exact

def motions (motion : Motions body.endpoint) : Motions (step.interpret body).endpoint :=
  (along_endpoint body step.substitution step.checks (step.arguments body)).symm ▸
    reindexMotions body.endpoint step.substitution.arity motion

end Step

end
end NatCubical.Glue.Sections.SignatureNativePrefixDecodedPositiveStep
