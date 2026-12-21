import CubicalSignatureNativeRawLocalizedCodeJPoint
import CubicalSignatureNativeRawAutomaticDomains
import CubicalSignatureNativeCodeSlotResolver

namespace NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJDependentBody

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism totals projection)
open SignatureNativePrefixEndpointTotals (total)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixBasedCodeMotiveSite (actual_chart)
open SignatureNativePrefixResolvedCodeJOperand (operand_over)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixPositiveCodeProducers (Producer opened)
open SignatureNativePrefixNativePullbackDisplays (actual endpoint)
open SignatureNativePrefixTermExpressions (Substitution nativeObservation)
open SignatureNativePrefixArityLimits (lift lift_left lift_right)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureNativeRawCodeFrontend (Read CodeSlots readProducer)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativePrefixRawCodeElimination (jCode jMember)
open SignatureNativeRawLocalizedCodeJPositive
  (Backend ownCode resultDisplay resultTotal resultProjection resultSupported decodedRead operandMap Body Application resultBase)
open SignatureNativeRawAutomaticDomains (checkedDomainsAtIndices indexCandidates)
open SignatureNativeRawLocalizedCodeJPoint (decoded_read_base resolved)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (applyPaths)

universe u

noncomputable section
set_option maxHeartbeats 2000000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {start motive method reached proof : RawTerm} (found : Elimination host scope start motive method reached proof)
  (backend : Backend (site := site) found)

theorem result_classifies (X : P.models.Obj) :
    ((resultDisplay found backend).family X).classify = (site.chart X).thenMap (ownCode found).name := by
  let motive := backend.motiveRead
  have name := congrArg Term.name (Option.some.inj (found.fixed.premises.codeAt.symm.trans motive.checked))
  exact (classify_reindex _ _).trans
    ((congrArg ((SignatureNativeRawLocalizedCodeJPositive.resultBase found backend).map X).thenMap
      (Russell.classify_decodeFibrant _)).trans
      ((congrArg (fun map => map.thenMap motive.code.name) (actual_chart found backend.center backend.path X)).trans
        (congrArg (site.chart X).thenMap
          ((congrArg found.selected.arguments.identity.thenMap name.symm).trans found.result_code.symm))))

private abbrev originalDecoder := Russell.decodeFibrant (ownCode found).name

private theorem result_decoder (X : P.models.Obj) :
    (originalDecoder found).reindex (site.chart X) = (resultDisplay found backend).family X :=
  (Russell.decodeFibrant_reindex _ _).trans ((congrArg Russell.decodeFibrant (result_classifies found backend X).symm).trans
    (Russell.decodeFibrant_classify _))

/-- The lexical chart of the full result total, before selecting any
    individual Kan filler. -/
def resultChart (X : P.models.Obj) : Map ((resultTotal found backend).space X) (scope.decoded (ownCode found)).total :=
  ((originalDecoder found).family.realizedMap (site.chart X) (congrArg Fibrant.family (result_decoder found backend X))).value

theorem resultChart_reads (X : P.models.Obj) :
    ((operandMap found backend).map X).thenMap (resultChart found backend X) = decodedRead found backend X := rfl

private theorem resultChart_base (X : P.models.Obj) :
    (resultChart found backend X).thenMap (originalDecoder found).family.projection =
      ((resultProjection found backend).map X).thenMap (site.chart X) :=
  Map.equal_of_apply_eq fun point =>
    ((originalDecoder found).family.realizedMap (site.chart X) (congrArg Fibrant.family (result_decoder found backend X))).over point

theorem resultChart_payload (X : P.models.Obj) :
    (resultChart found backend X).thenMap (Russell.decoded.reindexFamilyMap (ownCode found).name).value =
      (Russell.classifyTotal ((resultDisplay found backend).family X)).value :=
  (congrArg (resultChart found backend X).thenMap (classify_decoded (ownCode found).name).symm).trans
    (ambient_universal _ _ _ (result_decoder found backend X))

section NativeBinder

variable {annotation : RawTerm} (target : CodeRead host site annotation)
  (named : target.code.name = (ownCode found).name)

private abbrev display := actual (P := P) target.index

include named in
private theorem same_family (X : P.models.Obj) :
    (resultDisplay found backend).family X = (endpoint (P := P) target.index).family X := by
  have same : ((resultDisplay found backend).family X).classify = ((endpoint (P := P) target.index).family X).classify :=
    (result_classifies found backend X).trans
      ((congrArg (site.chart X).thenMap named.symm).trans ((target.agrees X).trans (classify_reindex _ _).symm))
  exact (Russell.decodeFibrant_classify _).symm.trans ((congrArg Russell.decodeFibrant same).trans
    (Russell.decodeFibrant_classify _))

private def retag {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    Map first.family.total next.family.total :=
  same ▸ Map.identityMap _

private theorem retag_base {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    (retag same).thenMap next.family.projection = first.family.projection := by
  cases same
  rfl

private theorem retag_payload {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    (retag same).thenMap (Russell.classifyTotal next).value = (Russell.classifyTotal first).value := by
  cases same
  rfl

private abbrev retagCode := retag (congrArg Russell.decodeFibrant named)

private theorem native_chart_prior (X : P.models.Obj) :
    (((opened target).chart X).thenMap (retagCode found target named)).thenMap (originalDecoder found).family.projection =
      ((site.selectedOld target.index).map X).thenMap (site.chart X) :=
  (congrArg ((opened target).chart X).thenMap (retag_base (congrArg Russell.decodeFibrant named))).trans
    (site.positive_chart_old target.code target.index target.agrees X)

/-- Use the ordinary generated positive arity at the reached result
    index, with the original checked J decoder at its lexical chart. -/
def nativeSite : Site P.paths (scope.decoded (ownCode found)) where
  input := (opened target).input
  generated := (opened target).generated
  parameter := (opened target).parameter
  chart X := ((opened target).chart X).thenMap (retagCode found target named)
  over X := (congrArg (fun map => map.thenMap scope.parameters) (native_chart_prior found target named X)).trans
    (congrArg ((site.selectedOld target.index).map X).thenMap (site.over X))

theorem nativeSite_prior (X : P.models.Obj) :
    ((nativeSite found target named).chart X).thenMap (originalDecoder found).family.projection =
      ((site.selectedOld target.index).map X).thenMap (site.chart X) :=
  native_chart_prior found target named X

theorem nativeSite_payload (X : P.models.Obj) :
    ((nativeSite found target named).chart X).thenMap (Russell.decoded.reindexFamilyMap (ownCode found).name).value =
      ((site.selectedMember target.index).map X).thenMap (nativeObservation (P := P) X) :=
  (congrArg ((nativeSite found target named).chart X).thenMap (classify_decoded (ownCode found).name).symm).trans
    ((congrArg ((opened target).chart X).thenMap (retag_payload (congrArg Russell.decodeFibrant named))).trans
      ((congrArg ((opened target).chart X).thenMap (classify_decoded target.code.name)).trans
        (site.positive_chart_payload target.code target.index target.agrees X)))

/-- The canonical payload lift of every member of the full result
    total into its decoded native carrier. -/
def nativeMap (X : P.models.Obj) : Map ((resultTotal found backend).space X) ((totals P.paths).space X) :=
  (retag (same_family found backend target named X)).thenMap ((display target).read.map X)

private theorem nativeMap_index (X : P.models.Obj) :
    (nativeMap found backend target named X).thenMap ((projection P.paths).map X) =
      ((resultProjection found backend).map X).thenMap (target.index.map X) := by
  have square : ((display target).read.map X).thenMap ((projection P.paths).map X) =
      ((endpoint (P := P) target.index).family X).family.projection.thenMap (target.index.map X) :=
    congrArg (fun (m : Morphism _ _) => m.map X) (display target).cartesian.square
  exact (congrArg (retag (same_family found backend target named X)).thenMap square).trans
    (congrArg (fun m => m.thenMap (target.index.map X)) (retag_base (same_family found backend target named X)))

theorem nativeMap_payload (X : P.models.Obj) :
    (nativeMap found backend target named X).thenMap (nativeObservation (P := P) X) =
      (Russell.classifyTotal ((resultDisplay found backend).family X)).value :=
  (congrArg (retag (same_family found backend target named X)).thenMap ((display target).payload X)).trans
    (retag_payload (same_family found backend target named X))

structure LiftLaws : Prop where
  arrows : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (nativeMap found backend target named X).thenMap ((totals P.paths).change f) =
      ((resultTotal found backend).change f).thenMap (nativeMap found backend target named Y)
  motion : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (nativeMap found backend target named (P.paths f).apex).thenMap ((totals P.paths).motion f) =
      ((resultTotal found backend).motion f).thenMap (applyPaths (nativeMap found backend target named Y))

variable (laws : LiftLaws found backend target named)

private def nativeValue : Morphism (resultTotal found backend) (totals P.paths) :=
  ⟨nativeMap found backend target named, laws.arrows, laws.motion⟩

def argument : Morphism (resultTotal found backend) (opened target).input :=
  lift target.index (projection P.paths) (resultProjection found backend)
    (nativeValue found backend target named laws) (fun X => (nativeMap_index found backend target named X).symm)

theorem argument_prior (X : P.models.Obj) :
    ((argument found backend target named laws).map X).thenMap ((site.selectedOld target.index).map X) =
      (resultProjection found backend).map X :=
  lift_left _ _ _ _ _ X

theorem argument_payload (X : P.models.Obj) :
    ((argument found backend target named laws).map X).thenMap ((site.selectedMember target.index).map X) =
      nativeMap found backend target named X :=
  lift_right _ _ _ _ _ X

/-- The adapted binder agrees with the original J result on the old
    parameter and the entire universal payload throughout the full total. -/
theorem argument_chart (X : P.models.Obj) :
    ((argument found backend target named laws).map X).thenMap ((nativeSite found target named).chart X) =
      resultChart found backend X := by
  let binder := nativeSite found target named
  let transport := (argument found backend target named laws).map X
  have base : (transport.thenMap (binder.chart X)).thenMap (originalDecoder found).family.projection =
      (resultChart found backend X).thenMap (originalDecoder found).family.projection :=
    ((congrArg transport.thenMap (nativeSite_prior found target named X)).trans
      (congrArg (fun map => map.thenMap (site.chart X)) (argument_prior found backend target named laws X))).trans
      (resultChart_base found backend X).symm
  have payload : (transport.thenMap (binder.chart X)).thenMap (Russell.decoded.reindexFamilyMap (ownCode found).name).value =
      (resultChart found backend X).thenMap (Russell.decoded.reindexFamilyMap (ownCode found).name).value :=
    ((congrArg transport.thenMap (nativeSite_payload found target named X)).trans
      ((congrArg (fun map => map.thenMap (nativeObservation (P := P) X)) (argument_payload found backend target named laws X)).trans
        (nativeMap_payload found backend target named X))).trans (resultChart_payload found backend X).symm
  apply Map.equal_of_apply_eq
  intro d point
  exact (Russell.decoded.reindexLift (ownCode found).name).ext
    (congrArg (fun map => map.apply point) base) (congrArg (fun map => map.apply point) payload)

def opening : Substitution (nativeSite found target named) site :=
  ⟨site.selectedOld target.index, (originalDecoder found).family.projection, nativeSite_prior found target named⟩

/-- The result binder is an ordinary recursive argument. Its new member
    occupies slot zero and earlier code slots are read one position later. -/
def openedCodes (codes : CodeSlots host site) : CodeSlots host (nativeSite found target named) where
  variableAt
    | 0 => none
    | slot + 1 => (codes.variableAt slot).map
      (Read.retain slot (opening found target named) (ScopeWeakening.decoded scope (ownCode found)) rfl)

section Producer

variable {function bodySource : RawTerm} (producer : Producer host scope function)
  (fits : producer.change.thenMap producer.domain.name = (ownCode found).name)
  (read : Read host (nativeSite found target named) bodySource)
  (agrees : read.tree.evaluate.code.name = (producer.genericCode (ownCode found) fits).name)

/-- Specialize the complete dependent body on the full result of the
    localized call, before choosing any modelwise representative. -/
def body : Body found backend producer fits where
  endpoint := reindex read.tree.evaluate.endpoint (argument found backend target named laws)
  motion := reindexMotions read.tree.evaluate.endpoint (argument found backend target named laws)
    (read.tree.motions read.leaves)
  reads X := by
    let take := (operandMap found backend).map X
    let enter := (argument found backend target named laws).map X
    exact (classify_reindex _ _).trans
      ((congrArg take.thenMap ((classify_reindex _ _).trans
        ((congrArg enter.thenMap (Russell.classify_decodeFibrant _)).trans
          ((congrArg (fun map => map.thenMap read.tree.evaluate.code.name) (argument_chart found backend target named laws X)).trans
            (congrArg (resultChart found backend X).thenMap agrees))))).trans
        (congrArg (fun map => map.thenMap (producer.genericCode (ownCode found) fits).name) (resultChart_reads found backend X)))

def bodyCertificate (matching : EndpointSupport P backend.motiveRead.endpoint)
    (certified : FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)) :
    FibreCertificate (P := P) (body found backend target named laws producer fits read agrees).endpoint
      (body found backend target named laws producer fits read agrees).motion :=
  certified.reindex (argument found backend target named laws) (resultSupported found backend matching)
    (P.generated_supported (nativeSite found target named).generated)

end Producer
end NativeBinder

section Reader

variable (choices : Choices B host) (codes : CodeSlots host site)
  (certificates : ∀ {current : Scope.{u}} {location : Site P.paths current} {source : RawTerm} (original : Read host location source),
    Option (FibreCertificate (P := P) original.tree.evaluate.endpoint (original.tree.motions original.leaves)))
  (matching : EndpointSupport P backend.motiveRead.endpoint)

private def atBody {annotation function : RawTerm} (producer : Producer host scope function)
    (fits : producer.change.thenMap producer.domain.name = (ownCode found).name)
    {chosen : MemberAt (ownCode found).name} (converted : host.identity.member (jMember found) = some chosen)
    (target : CodeRead host site annotation) (named : target.code.name = (ownCode found).name)
    (lifts : LiftLaws found backend target named) (candidate : RawTerm) :
    Option (ResolvedEndpoint host site (.positiveApply function (.codeJ start motive method reached proof))) := by
  classical
  exact (choices.read (openedCodes found target named codes) candidate).bind fun original =>
    if same : original.tree.evaluate.code.name = (producer.genericCode (ownCode found) fits).name then
      (certificates original).map fun certified =>
        let checkedBody := body found backend target named lifts producer fits original same
        let application : Application found backend function := ⟨producer, fits, chosen, converted, checkedBody⟩
        resolved application matching (bodyCertificate found backend target named lifts producer fits original same matching certified)
    else none

private def atTarget {annotation function : RawTerm} (producer : Producer host scope function)
    (fits : producer.change.thenMap producer.domain.name = (ownCode found).name)
    {chosen : MemberAt (ownCode found).name} (converted : host.identity.member (jMember found) = some chosen)
    (bodySources : List RawTerm) (target : CodeRead host site annotation) :
    Option (ResolvedEndpoint host site (.positiveApply function (.codeJ start motive method reached proof))) := by
  classical
  exact if named : target.code.name = (ownCode found).name then
    if lifts : LiftLaws found backend target named then
      bodySources.findSome? (atBody found backend choices codes certificates matching producer fits converted target named lifts)
    else none
  else none

/-- Read written dependent bodies at the genuinely opened result binder.
    Each lexical candidate is independently checked and its whole
    interpreted action transported from the reached native arity. -/
def readWith (function : RawTerm) (domainSources bodySources : List RawTerm) :
    Option (ResolvedEndpoint host site (.positiveApply function (.codeJ start motive method reached proof))) := by
  classical
  exact (readProducer host scope function).bind fun producer =>
    if fits : producer.change.thenMap producer.domain.name = (ownCode found).name then
      (host.identity.member (jMember found)).attach.bind fun converted =>
        domainSources.findSome? fun source => (choices.read codes source).bind fun checked =>
          (checkedDomainsAtIndices checked.tree.checked (indexCandidates site.generated)).findSome?
            (atTarget found backend choices codes certificates matching producer fits converted.property bodySources)
    else none

end Reader
end
end NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJDependentBody
