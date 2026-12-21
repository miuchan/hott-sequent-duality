import CubicalSignatureNativePrefixEndpointMotionSubstitution
import CubicalSignatureNativePrefixEvaluatedFibreLifts
import CubicalSignatureNativePrefixTermExpressions
import CubicalSignatureNativePrefixInfinitaryCodeSemantics
import CubicalSignatureBasedSourceReindex

namespace NatCubical.Glue.Sections.SignatureNativePrefixDecodedMemberSites

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions reindexMotions_reads)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEvaluatedFibreLifts (Cartesian)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureBasedSourceReindex (decoded_map_read)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

section Display

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S T : Shape P} (entry : Endpoint T) (motion : Motions entry) (sub : Morphism S T)

abbrev pulledTotal := total (reindex entry sub) (reindexMotions entry sub motion)
abbrev pulledProjection := projection (reindex entry sub) (reindexMotions entry sub motion)

/-- Reindexing a decoded display preserves the entire evaluated motion.
    The inclusion is the original chosen Cartesian map on each model. -/
def includeTotal : Morphism (pulledTotal entry motion sub) (total entry motion) where
  map X := (includeFamily entry sub X).value
  natural f := (change_reads entry sub f).symm
  preserves f := (reindexMotions_reads entry sub motion f).symm

theorem includeTotal_over :
    (includeTotal entry motion sub).thenMap (projection entry motion) =
      (pulledProjection entry motion sub).thenMap sub :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq (includeFamily entry sub X).over)

/-- This is the actual Cartesian square in evaluated shapes. Its universal
    property compares both the base and the complete payload. -/
def includeCartesian :
    Cartesian (pulledProjection entry motion sub) (projection entry motion)
      sub (includeTotal entry motion sub) where
  square := includeTotal_over entry motion sub
  lifts X := (entry.family X).family.reindexLift (sub.map X)

variable {R : Shape P} (base : Morphism R S) (payload : Morphism R (total entry motion))
  (fits : payload.thenMap (projection entry motion) = base.thenMap sub)

/-- A section with a substituted base is obtained from the existing
    evaluated payload. No separate motion of this section is supplied. -/
def liftValue : Morphism R (pulledTotal entry motion sub) :=
  SignatureNativePrefixEvaluatedFibreLifts.lift (includeCartesian entry motion sub) base payload fits

theorem liftValue_over :
    (liftValue entry motion sub base payload fits).thenMap (pulledProjection entry motion sub) = base :=
  SignatureNativePrefixEvaluatedFibreLifts.lift_parameter (includeCartesian entry motion sub) base payload fits

theorem liftValue_reads :
    (liftValue entry motion sub base payload fits).thenMap (includeTotal entry motion sub) = payload :=
  SignatureNativePrefixEvaluatedFibreLifts.lift_payload (includeCartesian entry motion sub) base payload fits

theorem lifted_name (X : C.Obj) :
    ((liftValue entry motion sub base payload fits).map X).thenMap
      (Russell.classifyTotal ((reindex entry sub).family X)).value =
      (payload.map X).thenMap (Russell.classifyTotal (entry.family X)).value := by
  have classify := ambient_universal (entry.family X) ((reindex entry sub).family X) (sub.map X) rfl
  have reads := congrArg (fun map => map.map X) (liftValue_reads entry motion sub base payload fits)
  exact (congrArg ((liftValue entry motion sub base payload fits).map X).thenMap classify.symm).trans
    (congrArg (fun map => map.thenMap (Russell.classifyTotal (entry.family X)).value) reads)

end Display

section Lexical

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {written : RawTerm}
  (meaning : Meaning host site written) (motion : Motions meaning.endpoint)

abbrev domain := Russell.decodeFibrant meaning.code.name

private theorem decoded_reindex (X : P.models.Obj) :
    (domain meaning).reindex (site.chart X) = meaning.endpoint.family X :=
  (Russell.decodeFibrant_reindex _ _).trans (meaning.decodes X).symm

/-- Read a value of any interpreted small code in the original decoded
    lexical scope. The decoded family need not be a native carrier. -/
def lexicalDisplay (X : P.models.Obj) :
    FamilyMap (meaning.endpoint.family X).family.projection (domain meaning).family.projection (site.chart X) :=
  (domain meaning).family.realizedMap (site.chart X) (congrArg Fibrant.family (decoded_reindex meaning X))

theorem lexicalDisplay_name (X : P.models.Obj) :
    (lexicalDisplay meaning X).value.thenMap (Russell.decoded.reindexFamilyMap meaning.code.name).value =
      (Russell.classifyTotal (meaning.endpoint.family X)).value :=
  (congrArg (lexicalDisplay meaning X).value.thenMap (classify_decoded meaning.code.name).symm).trans
    (ambient_universal (domain meaning) (meaning.endpoint.family X) (site.chart X) (decoded_reindex meaning X))

/-- Opening a decoded binder uses its interpreted total, rather than
    imposing that its domain be a pullback of the active native carrier. -/
def openSite (generated : Generated P.paths (total meaning.endpoint motion)) : Site P.paths (scope.decoded meaning.code) where
  input := total meaning.endpoint motion
  generated := generated
  parameter := (projection meaning.endpoint motion).thenMap site.parameter
  chart X := (lexicalDisplay meaning X).value
  over X :=
    (congrArg (fun map => map.thenMap scope.parameters)
      (Map.equal_of_apply_eq (lexicalDisplay meaning X).over :
        (lexicalDisplay meaning X).value.thenMap (domain meaning).family.projection =
          (meaning.endpoint.family X).family.projection.thenMap (site.chart X))).trans
      (congrArg (meaning.endpoint.family X).family.projection.thenMap (site.over X))

variable {source : Scope.{u}} {atSource : Site P.paths source}
  (prior : Substitution atSource site)
  (argument : MemberAt (prior.lexical.thenMap meaning.code.name))
  (value : Morphism atSource.input (total meaning.endpoint motion))

/-- The lexical argument is reinserted into the decoded scope of its
    original binder, keeping the outer lexical substitution. -/
def lexicalArgument : Map source.total (scope.decoded meaning.code).total :=
  argument.term.name.thenMap (SignatureLexical.decodedMap prior.lexical meaning.code.name).value

include prior in
private theorem lexicalArgument_over :
    (lexicalArgument meaning prior argument).thenMap (domain meaning).family.projection = prior.lexical := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((SignatureLexical.decodedMap prior.lexical meaning.code.name).over (argument.term.name.apply point)).trans
    (congrArg prior.lexical.apply (argument.atParameter point))

private theorem lexicalArgument_name :
    (lexicalArgument meaning prior argument).thenMap (Russell.decoded.reindexFamilyMap meaning.code.name).value =
      argument.term.name.thenMap (Russell.decoded.reindexFamilyMap (prior.lexical.thenMap meaning.code.name)).value :=
  congrArg argument.term.name.thenMap (decoded_map_read prior.lexical meaning.code.name)

/-- Comparing whole decoded names and the prior lexical parameter
    suffices to compare the actual lexical charts of this typed cut. -/
theorem argument_chart (over : value.thenMap (projection meaning.endpoint motion) = prior.arity)
    (reads : ∀ X, (value.map X).thenMap (Russell.classifyTotal (meaning.endpoint.family X)).value =
      (atSource.chart X).thenMap
        (argument.term.name.thenMap (Russell.decoded.reindexFamilyMap (prior.lexical.thenMap meaning.code.name)).value))
    (X : P.models.Obj) :
    (atSource.chart X).thenMap (lexicalArgument meaning prior argument) =
      (value.map X).thenMap (lexicalDisplay meaning X).value := by
  apply Map.equal_of_apply_eq
  intro d point
  apply ((Russell.decoded.reindexLift meaning.code.name).ext)
  · exact (congrArg (fun map => map.apply ((atSource.chart X).apply point)) (lexicalArgument_over meaning prior argument)).trans
      ((congrArg (fun map => map.apply point) (prior.chart X)).trans
        ((congrArg (site.chart X).apply (congrArg (fun map => (map.map X).apply point) over)).symm.trans
          ((lexicalDisplay meaning X).over ((value.map X).apply point)).symm))
  · exact (congrArg (fun map => map.apply ((atSource.chart X).apply point)) (lexicalArgument_name meaning prior argument)).trans
      ((congrArg (fun map => map.apply point) (reads X)).symm.trans
        (congrArg (fun map => map.apply ((value.map X).apply point)) (lexicalDisplay_name meaning X).symm))

/-- Evaluate an arbitrary decoded argument in the genuinely opened body.
    This substitutes the original chart, including the whole payload. -/
def substitute (generated : Generated P.paths (total meaning.endpoint motion))
    (over : value.thenMap (projection meaning.endpoint motion) = prior.arity)
    (reads : ∀ X, (value.map X).thenMap (Russell.classifyTotal (meaning.endpoint.family X)).value =
      (atSource.chart X).thenMap
        (argument.term.name.thenMap (Russell.decoded.reindexFamilyMap (prior.lexical.thenMap meaning.code.name)).value)) :
    Substitution atSource (openSite meaning motion generated) :=
  ⟨value, lexicalArgument meaning prior argument, argument_chart meaning motion prior argument value over reads⟩

end Lexical

end
end NatCubical.Glue.Sections.SignatureNativePrefixDecodedMemberSites
