import CubicalSignatureNativeExternalProductAlongStrict
import CubicalSignatureNativeGuardedResultSynthesis
import CubicalSignatureNativeCheckedEndpointGeometry

namespace NatCubical.Glue.Sections.SignatureNativeSingletonExternalProductGeometry

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureExternalProducts (Argument)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product product_endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixExternalPiMotions (productMotions)
open SignatureNativePrefixExternalEndpointArguments (lower upper opened readOpened)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativePrefixExternalBindings (atModel)
open SignatureNativeCheckedEndpointGeometry (Source)
open SignatureNativeRoofResolutionGeometry (Geometry)
open SignatureNativeGuardedResultSynthesis (Result)
open SignatureNativeSupportedCodeJResolution (Body)
open SignatureNativeSupportedInfinitaryMember (enter enter_prior)
open SignatureNativeExternalProductAlong (strictGraph)
open SmallDisplayedProducts (encodeMap decodeMap decodeMap_encodeMap)
open DependentProduct (Section displayed evaluate evaluate_at)

universe u

noncomputable section

section Probe

variable {K A E : Context.{u}} {a : Map A K} {b : Map E A}
  (thin : ∀ {d : Nat}, Function.Injective (@a.apply d))

private theorem cubeEquivalent {d e : Nat} {first next : CubeSub d e} (same : first = next) :
    CubeEquivalent first next := by
  cases same
  exact fun _ _ => rfl

include thin in
private theorem probeValue {d e : Nat} (table : (displayed a b).total.At d) (argument : A.At d)
    (fits : a.apply argument = table.1) (sub : CubeSub d e) (probe : A.At e)
    (probeFits : a.apply probe = K.restrict table.1 sub) :
    table.2.apply sub probe probeFits = E.restrict (evaluate table argument fits) sub := by
  let pulled := A.restrict argument sub
  have pulledFits : a.apply pulled = K.restrict table.1 sub :=
    (a.natural argument sub).symm.trans (congrArg (fun point => K.restrict point sub) fits)
  have early : a.apply pulled = K.restrict table.1 (CubeSub.identity.thenDo sub) :=
    pulledFits.trans (congrArg (K.restrict table.1) (cube_left_identity sub).symm)
  exact (table.2.apply_arg_eq sub (thin (probeFits.trans pulledFits.symm)) probeFits pulledFits).trans
    ((table.2.congruent (cubeEquivalent (cube_left_identity sub).symm) pulled pulledFits early).trans
      (table.2.natural CubeSub.identity argument (fits.trans (K.identity table.1).symm) sub early).symm)

include thin in
/-- Evaluation at one full argument determines a dependent section when
    its external argument has a unique cube at every generalized probe. -/
theorem evaluate_injective {d : Nat} {first next : (displayed a b).total.At d}
    {left right : A.At d} (leftFits : a.apply left = first.1) (rightFits : a.apply right = next.1)
    (same : evaluate first left leftFits = evaluate next right rightFits) : first = next := by
  have arguments : left = right :=
    (evaluate_at first left leftFits).symm.trans ((congrArg b.apply same).trans (evaluate_at next right rightFits))
  have base := leftFits.symm.trans ((congrArg a.apply arguments).trans rightFits)
  apply Sigma.ext base
  apply Section.dependent_ext base
  intro e sub probe here there
  exact (probeValue (a := a) (b := b) (fun {rank} {_ _} eq => @thin rank _ _ eq) first left leftFits sub probe here).trans
    ((congrArg (fun value => E.restrict value sub) same).trans (probeValue (a := a) (b := b) (fun {rank} {_ _} eq => @thin rank _ _ eq) next right rightFits sub probe there).symm)

end Probe

section Singleton

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  (site : Site P.paths scope) {domain : Fibrant.{u+1,u} scope.base} {token : Nat}
  (lookup : host.external.type scope.base token = some domain)
  {source : RawTerm} (body : Meaning host (opened site domain) source) (motion : Motions body.endpoint)
  (matching : EndpointSupport P body.endpoint)
  (argument : SingletonAlong domain.family.projection (Map.identityMap scope.base))

private abbrev supportedSite := SignatureNativeSupportedBasedCodeMotive.Site.ofGenerated site

private def nativeBody : Body host (SignatureNativeSupportedExternalMotive.opened (supportedSite site) domain) source where
  code := body.code
  checked := body.checked
  endpoint := body.endpoint
  motion := motion
  names _ := Russell.classify_decodeFibrant _
  matching := matching

private abbrev frame := SignatureNativeSupportedExternalMotive.frame (supportedSite site)
private abbrev compact := SignatureNativeExternalProductAlong.product (supportedSite site) (nativeBody site body motion matching)
private abbrev compactMotion := SignatureNativeExternalProductAlong.motion (supportedSite site) (nativeBody site body motion matching)
private abbrev compactTotal := total (compact site body motion matching) (compactMotion site body motion matching)
private abbrev productProjection := projection (compact site body motion matching) (compactMotion site body motion matching)

private def namedArgument : Argument domain :=
  ⟨Term.named argument.sectionMap, fun point => (argument.chosen point).property⟩

private abbrev chosenArgument :=
  (productProjection site body motion matching).thenMap (enter (supportedSite site) (namedArgument argument))

private theorem evaluates_over :
    (chosenArgument site body motion matching argument).thenMap
      (SignatureNativeSupportedExternalMotive.prior (supportedSite site) domain) =
        (Morphism.id (compactTotal site body motion matching)).thenMap (productProjection site body motion matching) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun move => (Morphism.map move X).apply ((productProjection site body motion matching).map X |>.apply point))
    (enter_prior (supportedSite site) (namedArgument argument))

/-- Evaluation follows the actual chosen external slot and preserves
    the full motion of the original compact product. -/
def evaluateSingleton : Morphism (compactTotal site body motion matching) (total body.endpoint motion) :=
  (strictGraph (supportedSite site) (nativeBody site body motion matching) (Morphism.id _)
    (chosenArgument site body motion matching argument) (evaluates_over site body motion matching argument)).val

theorem evaluateSingleton_reads :
    (evaluateSingleton site body motion matching argument).thenMap (projection body.endpoint motion) =
      chosenArgument site body motion matching argument :=
  (strictGraph (supportedSite site) (nativeBody site body motion matching) (Morphism.id _)
    (chosenArgument site body motion matching argument) (evaluates_over site body motion matching argument)).property

private abbrev lo (X : P.models.Obj) := ((lower site domain).family X).family
private abbrev hi (X : P.models.Obj) := ((upper site domain body.endpoint).family X).family

include argument in
private theorem lower_thin (X : P.models.Obj) {d : Nat} : Function.Injective (@(lo (domain := domain) site X).projection.apply d) := by
  intro first next same
  let pulled := domain.family.reindexLift (site.parameter.map X)
  let read := (domain.family.reindexFamilyMap (site.parameter.map X)).value
  apply pulled.ext same
  exact argument.thin ((site.parameter.map X).apply ((lo site X).projection.apply first))
    ((domain.family.reindexFamilyMap (site.parameter.map X)).over first)
    (((domain.family.reindexFamilyMap (site.parameter.map X)).over next).trans
      (congrArg (site.parameter.map X).apply same.symm))

theorem evaluateSingleton_injective (X : P.models.Obj) {d : Nat} :
    Function.Injective (@((evaluateSingleton site body motion matching argument).map X).apply d) := by
  intro first next same
  let lowerSlot (point : (compactTotal site body motion matching |>.space X).At d) :=
    (atModel site.parameter domain X).forward.apply ((chosenArgument site body motion matching argument).map X |>.apply point)
  let encode := encodeMap (lo (domain := domain) site X) (hi site body X)
  have atSlot (point : (compactTotal site body motion matching |>.space X).At d) :
      (lo (domain := domain) site X).projection.apply (lowerSlot point) = (encode.apply point).1 :=
    congrArg (fun move => (Morphism.map move X).apply point) (evaluates_over site body motion matching argument)
  have arguments : lowerSlot first = lowerSlot next := by
    have reads := evaluateSingleton_reads site body motion matching argument
    have firstAt := congrArg (fun move => (Morphism.map move X).apply first) reads
    have nextAt := congrArg (fun move => (Morphism.map move X).apply next) reads
    exact congrArg (atModel site.parameter domain X).forward.apply
      (firstAt.symm.trans ((congrArg (body.endpoint.family X).family.projection.apply same).trans nextAt))
  let firstValue := evaluate (encode.apply first) (lowerSlot first) (atSlot first)
  let nextValue := evaluate (encode.apply next) (lowerSlot next) (atSlot next)
  let read := (body.endpoint.family X).family.reindexFamilyMap (readOpened site domain X)
  have valueEq : firstValue = nextValue := by
    apply ((body.endpoint.family X).family.reindexLift (readOpened site domain X)).ext
    · exact (evaluate_at (encode.apply first) (lowerSlot first) (atSlot first)).trans
        (arguments.trans (evaluate_at (encode.apply next) (lowerSlot next) (atSlot next)).symm)
    · exact same
  have raw := evaluate_injective (fun {_} => lower_thin site argument X) (atSlot first) (atSlot next) valueEq
  exact (decodeMap_encodeMap _ _ first).symm.trans
    ((congrArg (decodeMap (lo site X) (hi site body X)).apply raw).trans (decodeMap_encodeMap _ _ next))

private theorem rechartPreserves {shape : SignatureNativePrefixExpressions.Shape P.paths}
    {first next : SignatureNativePrefixCodeLineModels.Endpoint shape} (same : first = next)
    (preserves : SignatureNativeCheckedEndpointMatchingUniform.Preserves (P := P) first) :
    SignatureNativeCheckedEndpointMatchingUniform.Preserves (P := P) next := by
  cases same
  exact fun f marked => preserves f marked

variable (geometry : Geometry P)
  (sourceGeometry : Source geometry body.endpoint motion)

include matching argument sourceGeometry in
/-- A compact external product over a singleton domain inherits the
    body's path squares, reversal and marked matching fillers from
    its strict evaluation at the original argument. -/
theorem singletonProduct_source :
    Source geometry (product lookup body).endpoint (productMotions lookup body motion) := by
  let read := evaluateSingleton site body motion matching argument
  have exactEndpoint : (product lookup body).endpoint = compact site body motion matching :=
    SignatureNativePrefixInfinitaryCodeSemantics.product_endpoint lookup body
  have marks : SignatureNativeCheckedEndpointMatchingUniform.Preserves (P := P) (compact site body motion matching) :=
    rechartPreserves exactEndpoint (SignatureNativeCheckedEndpointMatchingUniform.product_preserves lookup body sourceGeometry.marked)
  have compactSource : Source geometry (compact site body motion matching) (compactMotion site body motion matching) :=
    ⟨fun square => Map.equal_of_apply_eq fun point => evaluateSingleton_injective site body motion matching argument _
        (congrArg (fun map => map.apply point) (SignatureNativeGeneratedPathSquares.observe read (sourceGeometry.square square))),
      fun X => Map.equal_of_apply_eq fun point => evaluateSingleton_injective site body motion matching argument X
        (congrArg (fun map => map.apply point) (SignatureNativeGeneratedPathReversal.observe read (sourceGeometry.reverse X))),
      marks⟩
  exact compactSource.transport (SignatureNativePrefixInfinitaryCodeSemantics.product_endpoint lookup body).symm

end Singleton
end
end NatCubical.Glue.Sections.SignatureNativeSingletonExternalProductGeometry
