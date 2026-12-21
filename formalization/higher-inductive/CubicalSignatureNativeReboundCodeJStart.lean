import CubicalSignatureNativeResolvedMemberOpening
import CubicalSignatureNativeResolvedInstalledCode
import CubicalSignatureNativeSupportedBasedCodeMotive
import CubicalSignatureKaposiKovacsDeclarativeFormations

namespace NatCubical.Glue.Sections.SignatureNativeReboundCodeJStart

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Term Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixArityLimits (constantMorphism)
open SignatureNativeCodeJArgumentSpine (Occurrence)
open SignatureNativeInstalledUniverseSpines (Functions Operands Operand parse)
open SignatureNativeRawLocalizedCodeJInstalledProducer (genericSource)
open SignatureNativeResolvedCodeJMember (ResolvedMember)
open SignatureNativeResolvedMemberOpening (lexicalScope chart chart_parameters chart_selected)
open SignatureNativeSupportedBasedCodeMotive (Site Universe Center CallPath)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureLexicalReflexivityRecheck (codeReflexivity code_cube)
open ConstructorIdentityIntegration (NamedLine)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : SignatureNativePrefixLexicalSites.Site P.paths scope}

/-- The actual supported site obtained by binding a resolved member.
    The earlier output is read at every generalized input. -/
def openedSite {source : RawTerm} (earlier : ResolvedMember host site source) : Site P (lexicalScope earlier) :=
  ⟨earlier.chosen.resolution.arity, earlier.chosen.supported,
    earlier.chosen.resolution.toArgument.thenMap site.parameter, chart earlier, chart_parameters earlier⟩

variable {source : RawTerm} (occurrence : Occurrence source) (earlier : ResolvedMember host site occurrence.argument)

/-- One checked installed code family, with the earlier argument bound
    in the lifted scope and the original code checked at its section. -/
structure Read where
  original : SignatureNativeResolvedInstalledCode.Read (host := host) earlier.chosen source
  code : Term (lexicalScope earlier).total russellUniverse.{u}
  checked : RawTerm.code host (lexicalScope earlier) (genericSource occurrence) = some code
  names : ∀ X, (original.display.family X).classify = (chart earlier X).thenMap code.name

def argumentCuts (before : List Operand) : List (SignatureNativeCommonArgumentSpine.Cut earlier.chosen.resolution.toArgument) :=
  before.map SignatureNativeCommonArgumentSpine.Cut.ordinary ++
    SignatureNativeCommonArgumentSpine.Cut.localized occurrence.argument earlier.payload ::
      occurrence.suffix.map SignatureNativeCommonArgumentSpine.Cut.ordinary

def read (functions : Functions host site) (operands : Operands host site) :
    Option (Read occurrence earlier) := by
  classical
  exact (parse occurrence.prefix).bind fun (_, before) =>
    (SignatureNativeResolvedInstalledCode.readWithCuts earlier.chosen functions operands source
      (argumentCuts occurrence earlier before)).bind fun actual =>
      (RawTerm.code host (lexicalScope earlier) (genericSource occurrence)).attach.bind fun generic =>
        if names : ∀ X, (actual.display.family X).classify = (chart earlier X).thenMap generic.val.name then
          some ⟨actual, generic.val, generic.property, names⟩
        else none

namespace Read

variable {occurrence earlier} (accepted : Read occurrence earlier)

abbrev codes : Universe P :=
  ⟨earlier.chosen.resolution.arity, earlier.chosen.supported, accepted.original.observe⟩

theorem selected_code (X : P.models.Obj) :
    (site.chart X).thenMap (earlier.member.term.name.thenMap accepted.code.name) =
      (site.chart X).thenMap accepted.original.code.name := by
  have generic := (congrArg (fun map => map.thenMap accepted.code.name) (chart_selected earlier X)).symm
  exact generic.trans
    ((congrArg (earlier.chosen.select X).thenMap (accepted.names X).symm).trans
      ((SignatureNativeCodeLineGeometry.classify_reindex _ _).symm.trans (accepted.original.observes X)))

variable {motive method reached proof : RawTerm}
  (found : Elimination host (lexicalScope earlier) (genericSource occurrence) motive method reached proof)

/-- The checked starting point varies with the actual earlier value. -/
def center : Center (openedSite earlier) accepted.codes found.first where
  native := Morphism.id _
  observes X := (accepted.names X).trans
    (congrArg (chart earlier X).thenMap (congrArg Term.name (Option.some.inj (accepted.checked.symm.trans found.startAt))))

end Read

section ReflexiveProof

variable {occurrence earlier} (accepted : Read occurrence earlier)
  {motive method reached : RawTerm}
  (found : Elimination host (lexicalScope earlier) (genericSource occurrence) motive method reached
    (.codeRefl (genericSource occurrence)))

private def lineOf {A : Context.{u}} : Synthesized A → Option (NamedLine A russellUniverse.{u})
  | .codePath type value => some (SignatureLexical.largeLine type value)
  | _ => none

theorem reflexive_line :
    found.selected.line = SignatureLexical.largeLine (CodeIdentity.reflexive found.first.name) (codeReflexivity found.first) := by
  have original : RawTerm.elaborate host (lexicalScope earlier) (.codeRefl (genericSource occurrence)) =
      some (.core (.codePath (CodeIdentity.reflexive found.first.name) (codeReflexivity found.first))) :=
    (SignatureKaposiKovacsDeclarativeFormations.codeRefl_exact host (lexicalScope earlier)).mpr ⟨found.first, found.startAt, rfl⟩
  have erased : (RawTerm.elaborate host (lexicalScope earlier) (.codeRefl (genericSource occurrence))).bind
      SignatureLexicalTypeClosure.Value.eraseCore =
        some (.codePath (CodeIdentity.reflexive found.first.name) (codeReflexivity found.first)) := by
    rw [original]
    rfl
  exact Option.some.inj (congrArg (fun read => read.bind lineOf) (found.selected_path_checked.symm.trans erased))

/-- The literal reflexive proof is constant at each earlier resolved
    draw and follows the motion of that draw's checked start. -/
def reflexivePath : CallPath found (accepted.center found) where
  value := constantMorphism _
  starts := SignatureNativePrefixExpressions.Morphism.ext
    (funext fun _ => Map.equal_of_apply_eq fun point => restrict_weaken_close _ point false)
  observation X {_} point := by
    let native := accepted.original.observe X
    have naming : native.apply point = found.first.name.apply ((chart earlier X).apply point) :=
      congrArg (fun map => map.apply point) ((accepted.center found).observes X)
    exact ((native.natural point CubeSub.weaken).symm.trans
      (congrArg (fun value => russellUniverse.restrict value CubeSub.weaken) naming)).trans
        ((code_cube found.first ((chart earlier X).apply point)).symm.trans
          (congrArg (fun line => line.value ((chart earlier X).apply point)) (reflexive_line found).symm))

end ReflexiveProof

end
end NatCubical.Glue.Sections.SignatureNativeReboundCodeJStart
