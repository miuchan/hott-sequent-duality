import CubicalSignatureNativeSupportedBasedCodeMotive
import CubicalSignatureNativeLocalizedPointSelection
import CubicalSignatureNativeCommonArgumentSpine
import CubicalSignatureNativeResolvedCodeJMember
import CubicalSignatureKaposiKovacsDisplayedPathOverChange

namespace NatCubical.Glue.Sections.SignatureNativeLocalLexicalFrame

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeSupportedBasedCodeMotive (Site)
open SignatureNativeCommonArgumentSpine (LocalPayload)
open SignatureNativeResolvedCodeJMember (ResolvedMember)
open SignatureBasedSourceReindex (universeRead)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureNativeCodeLineGeometry (classify_reindex)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : SignatureNativePrefixLexicalSites.Site P.paths scope}

/-- A lexical scope over the actual accumulated resolution, with the
    spelling of original expressions under its additional bindings. -/
structure Frame (chosen : Selection site) where
  scope : Scope.{u}
  parameter : Morphism chosen.resolution.arity (external P.paths scope.base)
  chart : ∀ X, Map (chosen.resolution.arity.space X) scope.total
  over : ∀ X, (chart X).thenMap scope.parameters = parameter.map X
  locals : List (RawTerm × LocalPayload chosen.resolution.arity)
  translate : RawTerm → RawTerm

namespace Frame

variable {chosen : Selection site} (frame : Frame chosen)

def supportedSite : Site P frame.scope :=
  ⟨chosen.resolution.arity, chosen.supported, frame.parameter, frame.chart, frame.over⟩

abbrev depth := frame.locals.length

def lookup (source : RawTerm) : Option (LocalPayload chosen.resolution.arity) :=
  (frame.locals.find? (fun (written, _) => written == source)).map Prod.snd

def reindex (later : Selection site) (along : Morphism later.resolution.arity chosen.resolution.arity) :
    Frame later :=
  ⟨frame.scope, along.thenMap frame.parameter, fun X => (along.map X).thenMap (frame.chart X),
    fun X => congrArg (along.map X).thenMap (frame.over X), frame.locals.map (fun (written, value) => ⟨written, value.pull along⟩),
    frame.translate⟩

theorem reindex_depth (later : Selection site) (along : Morphism later.resolution.arity chosen.resolution.arity) :
    (frame.reindex later along).depth = frame.depth := List.length_map ..

end Frame

/-- A local value may have a type that varies over the full preceding
    resolution. Its lexical code belongs to the actual scoped chart. -/
structure LocalMember (chosen : Selection site) where
  frame : Frame chosen
  code : Term frame.scope.total russellUniverse.{u}
  value : LocalPayload chosen.resolution.arity
  names : ∀ X, (value.family.family X).classify = (frame.chart X).thenMap code.name

namespace LocalMember

variable {chosen : Selection site} (member : LocalMember chosen)

private abbrev decoder := Russell.decodeFibrant member.code.name

private theorem decoded (X : P.models.Obj) :
    (decoder member).reindex (member.frame.chart X) = member.value.family.family X :=
  (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg Russell.decodeFibrant (member.names X).symm).trans (Russell.decodeFibrant_classify _))

private def display (X : P.models.Obj) :=
  (decoder member).family.realizedMap (member.frame.chart X) (congrArg Fibrant.family (decoded member X))

def openedChart (X : P.models.Obj) :
    Map (chosen.resolution.arity.space X) (member.frame.scope.decoded member.code).total :=
  (member.value.value.map X).thenMap (display member X).value

theorem openedChart_prior (X : P.models.Obj) :
    (openedChart member X).thenMap (decoder member).family.projection = member.frame.chart X := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((display member X).over ((member.value.value.map X).apply point)).trans
    (congrArg (member.frame.chart X).apply (congrArg (fun map => (map.map X).apply point) member.value.over))

theorem openedChart_observes (X : P.models.Obj) :
    (openedChart member X).thenMap (universeRead member.code.name) =
      (member.value.value.map X).thenMap (Russell.classifyTotal (member.value.family.family X)).value :=
  congrArg (member.value.value.map X).thenMap
    ((congrArg (display member X).value.thenMap (classify_decoded member.code.name).symm).trans
      (ambient_universal _ _ _ (decoded member X)))

/-- Bind the local value on this very resolved arity. Older lexical
    names continue to read through the actual dependent projection. -/
def bind (source : RawTerm) (translate : RawTerm → RawTerm) : Frame chosen :=
  ⟨member.frame.scope.decoded member.code, member.frame.parameter, openedChart member,
    fun X => (congrArg (fun map => map.thenMap member.frame.scope.parameters) (openedChart_prior member X)).trans (member.frame.over X),
    (source, member.value) :: member.frame.locals, translate⟩

theorem bind_fresh (source : RawTerm) (translate : RawTerm → RawTerm) :
    (member.bind source translate).locals[0]? = some (source, member.value) := rfl

def ofResolved {source : RawTerm} (resolved : ResolvedMember host site source) : LocalMember resolved.chosen where
  frame := (Frame.mk scope site.parameter site.chart site.over [] id :
    Frame ⟨⟨site.input, Morphism.id _, fun X =>
      PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators.UniformFillers.identity
        (site.input.space X) Cofibrations.original⟩, P.generated_supported site.generated, fun _ => Map.identityMap _, fun _ => rfl⟩).reindex
      resolved.chosen resolved.chosen.resolution.toArgument
  code := Term.named resolved.code
  value := LocalPayload.ofPayload resolved.chosen.resolution.toArgument resolved.payload
  names X := (classify_reindex _ _).trans (congrArg (resolved.chosen.resolution.toArgument.map X).thenMap (resolved.names X))

end LocalMember
end
end NatCubical.Glue.Sections.SignatureNativeLocalLexicalFrame
