import CubicalSignatureNativeRawLocalizedElaboration
import CubicalSignatureLexicalReflexivityRecheck
import CubicalSignatureKaposiKovacsDeclarativeFormations

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedJReflexivity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExpressions (Morphism totals)
open SignatureNativePrefixArityLimits (pathShape constantMorphism endpointMorphism)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeResolutionLocalization (Roof localized includeMaps)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized)
open SignatureNativePrefixNativeResolvedCall (chosen)
open SignatureNativePrefixTermExpressions (nativeObservation)
open SignatureLexicalReflexivityRecheck (memberIdentity memberReflexivity member_cube member_face)
open SignatureBasedSourceReindex (memberCoordinates kernel_output kernelMember universeRead)
open SignatureLexicalChartReindex (observeMember)
open SignaturePositiveApplicationRecheck (observed_conversion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (constant)
open GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)

private abbrev source := RawTerm.memberJ domain first motive method last proof

/-- Native reflexivity uses the actual annotation and converts the
    already checked kernel output in the original source scope. -/
structure CheckedRefl (annotation : RawTerm) where
  code : Term scope.total russellUniverse.{u}
  checked : RawTerm.code host scope annotation = some code
  point : MemberAt code.name
  selected : host.atMember code earlier.original.output = some point

def read (annotation : RawTerm) : Option (CheckedRefl earlier annotation) :=
  (RawTerm.code host scope annotation).attach.bind fun code =>
    (host.atMember code.val earlier.original.output).attach.map fun point =>
      ⟨code.val, code.property, point.val, point.property⟩

variable {annotation : RawTerm} (written : CheckedRefl earlier annotation)

theorem read_replays : read earlier annotation = some written := by
  unfold read
  rw [Option.attach_eq_some _ ⟨written.code, written.checked⟩]
  change (host.atMember written.code earlier.original.output).attach.map _ = _
  rw [Option.attach_eq_some _ ⟨written.point, written.selected⟩]
  cases written
  rfl

/-- The written continuation needs exactly the original host
    conversion from the code actually emitted by the successful J. -/
theorem read_exact (annotation : RawTerm) :
    (read earlier annotation).isSome ↔
      ∃ code : Term scope.total russellUniverse.{u}, RawTerm.code host scope annotation = some code ∧
        host.identity.converts (earlier.call.premises.data.atArguments earlier.call.result.arguments.identity) code.name := by
  constructor
  · intro accepted
    cases found : read earlier annotation with
    | none => simp [found] at accepted
    | some written =>
      refine ⟨written.code, written.checked, (host.identity.member_exists (kernelMember earlier.call.result)).mp ?_⟩
      refine ⟨written.point, ?_⟩
      have exactRead := written.selected
      unfold Host.atMember at exactRead
      change (some earlier.call.result.output).bind _ = _ at exactRead
      rw [kernel_output] at exactRead
      exact exactRead
  · rintro ⟨code, codeAt, compatible⟩
    obtain ⟨point, named⟩ := (host.identity.member_exists (kernelMember earlier.call.result)).mpr compatible
    have selected : host.atMember code earlier.original.output = some point := by
      unfold Host.atMember
      change (some earlier.call.result.output).bind _ = _
      rw [kernel_output]
      exact named
    have replay := read_replays earlier (⟨code, codeAt, point, selected⟩ : CheckedRefl earlier annotation)
    rw [replay]
    rfl

abbrev identity := memberIdentity written.code.name written.point
abbrev member := memberReflexivity written.code.name written.point
abbrev output : Value scope.total := .core (.member (identity earlier written).code (member earlier written))

/-- The original written reflexivity expression accepts with its
    computation as a proper subterm. -/
theorem checks :
    RawTerm.elaborate host scope (.memberRefl annotation (source (domain := domain) (first := first)
      (motive := motive) (method := method) (last := last) (proof := proof))) = some (output earlier written) :=
  (SignatureKaposiKovacsDeclarativeFormations.memberRefl_exact host scope).mpr
    ⟨written.code, written.point, written.checked,
      Option.bind_eq_some_iff.mpr ⟨earlier.original.output, earlier.original.checks, written.selected⟩, rfl⟩

theorem checked_face (side : Bool) {d : Nat} (parameter : scope.total.At d) :
    (Russell.decodeFibrant written.code.name).family.total.restrict
      (((identity earlier written).proofDecode.apply ((member earlier written).term.name.apply parameter)).2.value)
      (CubeSub.close side) = written.point.term.name.apply parameter :=
  member_face written.code.name written.point parameter side

/-- Reflexivity is a strict operation on the already resolved value.
    The original argument roof remains the denominator. -/
def roof : Roof site.input (pathShape (totals P.paths)) :=
  ⟨earlier.evaluate.resolution, earlier.evaluate.read.thenMap (constantMorphism (totals P.paths))⟩

theorem localized_reads :
    (roof earlier).localizedMap = (localized P.paths).thenDo earlier.evaluate.localizedMap
      ((includeMaps P.paths).map (constantMorphism (totals P.paths))) :=
  (Roof.localized_postcompose earlier.evaluate (constantMorphism (totals P.paths))).symm

/-- Both signed faces are the exact original computed member as
    localized morphisms of its original site. -/
theorem roof_face (side : Bool) :
    (localized P.paths).thenDo (roof earlier).localizedMap
      ((includeMaps P.paths).map (endpointMorphism (totals P.paths) side)) = earlier.evaluate.localizedMap := by
  have reads : (roof earlier).read.thenMap (endpointMorphism (totals P.paths) side) = earlier.evaluate.read := by
    apply Morphism.ext
    funext X
    exact Map.equal_of_apply_eq fun sample =>
      restrict_weaken_close ((totals P.paths).space X) ((earlier.evaluate.read.map X).apply sample) side
  exact (Roof.localized_postcompose (roof earlier) (endpointMorphism (totals P.paths) side)).trans
    (congrArg (fun morphism => (⟨earlier.evaluate.resolution, morphism⟩ : Roof site.input (totals P.paths)).localizedMap) reads)

theorem point_observation :
    observeMember written.point = observeMember (kernelMember earlier.call.result) := by
  have accepted := written.selected
  unfold Host.atMember at accepted
  change (some earlier.call.result.output).bind _ = _ at accepted
  rw [kernel_output] at accepted
  exact observed_conversion host.identity accepted

variable (X : P.models.Obj)

/-- Retain the actual kernel-selected J representative and compare its
    degenerate native path to the complete decoded proof of the later
    written reflexivity at the same original sample. -/
theorem evaluates :
    ∃ value : Map (site.input.space X) ((totals P.paths).space X),
      (evaluateLocalized X).map earlier.evaluate.localizedMap = Carrier.graph value ∧
      (evaluateLocalized X).map (roof earlier).localizedMap =
        Carrier.graph (value.thenMap (constant ((totals P.paths).space X))) ∧
      ∀ {d : Nat} (sample : (site.input.space X).At d),
        (nativeObservation (P := P) X).apply
          (((totals P.paths).space X).restrict (value.apply sample) CubeSub.weaken) =
          (universeRead written.code.name).apply
            (((identity earlier written).proofDecode.apply ((member earlier written).term.name.apply
              ((site.chart X).apply sample))).2.value) := by
  obtain ⟨value, computes, observes⟩ := SignatureNativeLocalizedMemberJ.reads type earlier.start earlier.call
    earlier.prepared.code.index (earlier.prepared.names (chosen type earlier.start earlier.call))
    earlier.prepared.method earlier.prepared.typed earlier.represented X
  have selected : (site.chart X).thenMap (observeMember written.point) = value.thenMap (nativeObservation X) := by
    rw [kernel_output] at observes
    exact (congrArg (site.chart X).thenMap (point_observation earlier written)).trans (Option.some.inj observes)
  have graph : (evaluateLocalized X).map (roof earlier).localizedMap =
      Carrier.graph (value.thenMap (constant ((totals P.paths).space X))) := by
    change (evaluateLocalized X).map earlier.evaluate.localizedMap = Carrier.graph value at computes
    let evaluator := evaluateLocalized (P := P.paths) X
    let step := (includeMaps P.paths).map (constantMorphism (totals P.paths))
    exact (congrArg evaluator.map (localized_reads earlier)).trans
      ((evaluator.map_comp earlier.evaluate.localizedMap step).trans
        (congrArg (fun prior => Carrier.thenDo prior (evaluator.map step)) computes))
  refine ⟨value, computes, graph, ?_⟩
  intro d sample
  let decoded := Russell.decoded.reindexFamilyMap written.code.name
  let original := written.point.term.name.apply ((site.chart X).apply sample)
  have chosen := congrArg (fun map => map.apply sample) selected
  exact ((nativeObservation X).natural (value.apply sample) CubeSub.weaken).symm.trans
    ((congrArg (fun cube => Russell.decoded.total.restrict cube CubeSub.weaken) chosen.symm).trans
      ((decoded.value.natural original CubeSub.weaken).trans
        (congrArg (universeRead written.code.name).apply
          (member_cube written.code.name written.point ((site.chart X).apply sample))).symm))

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedJReflexivity
