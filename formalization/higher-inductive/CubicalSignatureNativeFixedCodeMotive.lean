import CubicalSignatureNativeRawLocalizedCodeJPreparation
import CubicalSignatureNativeScopedBetaReader

namespace NatCubical.Glue.Sections.SignatureNativeFixedCodeMotive

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context Binder)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixArityLimits (pathShape)
open SignatureNativePrefixBasedCodeMotiveSite
  (Center Universe arity chart opened prior line refl chart_reflexivity externalCenter externalCallPath)
open SignatureNativePrefixRawCodeElimination (FixedChart fixedFamily fixedMotion)
open SignatureNativeArityMotionPaths (motion_constant)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixShapePullbacks (external_pullback)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixResolvedCodeJ (Method readMotive chosen_family)
open SignatureNativePrefixDecodedMemberSites (liftValue liftValue_over liftValue_reads includeTotal)
open SignatureNativeRawLocalizedCodeJPositive (Backend)
open BasedIdentity (PointedFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

private def externalPaths :
    Morphism (pathShape (Universe.external P).arity) (external P.paths (paths russellUniverse.{u})) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves _ := (motion_constant (Map.identityMap russellUniverse.{u})).symm

variable {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
  (center : Center host site (Universe.external P) source code) (earlier : FixedChart site)

private abbrev parameters := (prior center).thenMap earlier.lexical
private abbrev proof := (line center).thenMap (externalPaths (P := P))

private theorem parameter_at (X : P.models.Obj) {d : Nat} (point : ((arity center).space X).At d) :
    ((parameters center earlier).map X).apply point = (site.chart X).apply point.val.1 :=
  congrArg (fun map => map.apply point.val.1) (earlier.names X)

private theorem chart_equal {X Y : P.models.Obj} {d : Nat}
    {left : ((arity center).space X).At d} {right : ((arity center).space Y).At d}
    (atParameter : ((parameters center earlier).map X).apply left = ((parameters center earlier).map Y).apply right)
    (atProof : ((proof center).map X).apply left = ((proof center).map Y).apply right) :
    (chart center X).apply left = (chart center Y).apply right := by
  have parameter := (parameter_at center earlier X left).symm.trans
    (atParameter.trans (parameter_at center earlier Y right))
  have whole : left.val.2 = right.val.2 := atProof
  exact PointedFamily.Based.equal parameter (Sigma.ext
    (congrArg (fun point => scope.total.restrict point CubeSub.weaken) parameter) (heq_of_eq whole))

/-- The opened lexical argument is fixed whenever both its original
    parameter and its whole Russell proof read through fixed shapes. -/
def openedChart : FixedChart (opened center) where
  lexical := {
    map := chart center
    natural f := Map.equal_of_apply_eq fun point =>
      chart_equal center earlier
        (congrArg (fun map => map.apply point) ((parameters center earlier).natural f))
        (congrArg (fun map => map.apply point) ((proof center).natural f))
    preserves f := Map.equal_of_apply_eq fun point =>
      ((chart center (P.paths f).apex).natural point CubeSub.weaken).trans
        (chart_equal center earlier
          ((((parameters center earlier).map (P.paths f).apex).natural point CubeSub.weaken).symm.trans
            (congrArg (fun map => map.apply point) ((parameters center earlier).preserves f)))
          ((((proof center).map (P.paths f).apex).natural point CubeSub.weaken).symm.trans
            (congrArg (fun map => map.apply point) ((proof center).preserves f)))) }
  names _ := rfl

section Elimination

variable {start motive method reached witness : RawTerm}
  (found : Elimination host scope start motive method reached witness) (fixed : FixedChart site)

private abbrev startCenter := externalCenter found fixed.lexical fixed.names
private abbrev openedLexical := (openedChart (startCenter found fixed) fixed).lexical
private abbrev checked := found.fixed.premises
private abbrev data := (checked found).data
private abbrev base := fixedFamily (scope := scope.underMotive found.binder) P (data found).code
private abbrev baseMotion := fixedMotion (scope := scope.underMotive found.binder) P (data found).code
private abbrev pulled := reindex (base found (P := P)) (openedLexical found fixed)
private abbrev pulledMotion := reindexMotions (base found (P := P)) (openedLexical found fixed) (baseMotion found)

private theorem names (X : P.models.Obj) :
    ((pulled found fixed).family X).classify =
      (chart (startCenter found fixed) X).thenMap (checked found).code.name :=
  (SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
    (congrArg (chart (startCenter found fixed) X).thenMap
      ((Russell.classify_decodeFibrant _).trans (checked found).code_exact))

private def motiveMeaning : Meaning host (opened (startCenter found fixed)) motive :=
  ⟨(checked found).code, (checked found).codeAt,
    Action.ofEndpoint (opened (startCenter found fixed)) (pulled found fixed) (names found fixed)⟩

private theorem motiveEndpoint : (motiveMeaning found fixed).endpoint = pulled found fixed :=
  Action.ofEndpoint_exact _ _ (names found fixed)

private def fixedPayload : Morphism site.input (total (base found (P := P)) (baseMotion found)) :=
  fixed.lexical.thenMap (externalMap (data found).method)

private theorem payloadAtReflexivity :
    (fixedPayload found fixed).thenMap (projection (base found (P := P)) (baseMotion found)) =
      (refl (startCenter found fixed)).thenMap (openedLexical found fixed) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  have original := (data found).method_at ((fixed.lexical.map X).apply point)
  have chartAt := congrArg (fun map => map.apply point) (chart_reflexivity (startCenter found fixed) X)
  exact original.trans ((congrArg (fun (map : Map (site.input.space X) scope.total) =>
    (Binder.codes found.first.name).refl.apply (map.apply point))
    (fixed.names X)).trans chartAt.symm)

private abbrev chosenValue :=
  liftValue (base found (P := P)) (baseMotion found) (openedLexical found fixed)
    (refl (startCenter found fixed)) (fixedPayload found fixed) (payloadAtReflexivity found fixed)

private theorem chosenValue_over :
    (chosenValue found fixed).thenMap (projection (pulled found fixed) (pulledMotion found fixed)) =
      refl (startCenter found fixed) :=
  liftValue_over _ _ _ _ _ _

private theorem chosenValue_reads (X : P.models.Obj) :
    ((chosenValue found fixed).map X).thenMap
      ((includeTotal (base found (P := P)) (baseMotion found) (openedLexical found fixed)).map X) =
        (site.chart X).thenMap (data found).method :=
  (congrArg (fun map => map.map X) (liftValue_reads (base found (P := P)) (baseMotion found)
    (openedLexical found fixed) (refl (startCenter found fixed)) (fixedPayload found fixed) (payloadAtReflexivity found fixed))).trans
      (congrArg (fun chart => chart.thenMap (data found).method) (fixed.names X))

private def retagMethod (meaning : Meaning host (opened (startCenter found fixed)) motive)
    (same : pulled found fixed = meaning.endpoint) :
    Method found (startCenter found fixed) meaning (same ▸ pulledMotion found fixed) := by
  let toEndpoint {endpoint : Endpoint (arity (startCenter found fixed))} (move : pulled found fixed = endpoint) :
      Morphism site.input (total endpoint (move ▸ pulledMotion found fixed)) := by
    cases move
    exact chosenValue found fixed
  have overAt {endpoint : Endpoint (arity (startCenter found fixed))} (move : pulled found fixed = endpoint) :
      (toEndpoint move).thenMap (projection endpoint (move ▸ pulledMotion found fixed)) =
        refl (startCenter found fixed) := by
    cases move
    exact chosenValue_over found fixed
  have readsAt {endpoint : Endpoint (arity (startCenter found fixed))} (move : pulled found fixed = endpoint)
      (X : P.models.Obj) (fits : (data found).family.reindex (chart (startCenter found fixed) X) = endpoint.family X) :
      ((toEndpoint move).map X).thenMap ((data found).family.family.realizedMap (chart (startCenter found fixed) X)
        (congrArg Fibrant.family fits)).value = (site.chart X).thenMap (data found).method := by
    cases move
    exact chosenValue_reads found fixed X
  exact ⟨toEndpoint same, overAt same, fun X =>
    readsAt same X (chosen_family found (startCenter found fixed) meaning X)⟩

private def matching : EndpointSupport P (motiveMeaning found fixed).endpoint :=
  (motiveEndpoint found fixed).symm ▸ reindexSupport (openedLexical found fixed) (base found (P := P))
    (P.generated_supported (opened (startCenter found fixed)).generated) (P.generated_supported (.fixed _))
    (fun a b fib => external_pullback (P := P.paths) (P.pullback a b fib).1.cone (data found).family.family.total)

/-- Any checked code motive on a fixed caller chart can use its original
    lexical family. Opening both binders and lifting the prepared method
    preserve the complete model motion. -/
def prepareAt : (backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint :=
  ⟨⟨Universe.external P, startCenter found fixed, motiveMeaning found fixed,
      (motiveEndpoint found fixed).symm ▸ pulledMotion found fixed,
      retagMethod found fixed (motiveMeaning found fixed) (motiveEndpoint found fixed).symm,
      externalCallPath found fixed.lexical fixed.names⟩, matching found fixed⟩

def prepare : Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint) :=
  (SignatureNativeScopedBetaReader.detectFixed site).map (prepareAt found)

theorem prepare_replays : prepare found = some (prepareAt found fixed) := by
  rw [prepare, SignatureNativeScopedBetaReader.detectFixed_replays fixed, Option.map_some]

end Elimination

end
end NatCubical.Glue.Sections.SignatureNativeFixedCodeMotive
