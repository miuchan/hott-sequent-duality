import CubicalSignatureNativeFullGuardedJBind
import CubicalSignatureKaposiKovacsRecursiveTermReplay
import CubicalSignatureKaposiKovacsGuardScopeCharts

namespace NatCubical.Glue.Sections.SignatureNativeInstalledJReflexivity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeFullGuardedJReflexivity (presentation)
open SignatureNativeFullGuardedJInstallation (install)
open SignatureNativeFullGuardedJBind (bound boundScope freshCode fresh fresh_checks fresh_reads freshRoof fresh_evaluates
  installedValue originalSelection formed old_lookup)
open SignatureNativeResolutionLocalization (Roof localized includeMaps)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized)
open SignatureNativePrefixArityLimits (pathShape constantMorphism endpointMorphism)
open SignatureNativePrefixExpressions (Morphism)
open SignatureLexicalReflexivityRecheck (memberIdentity memberReflexivity member_cube)
open SignaturePositiveApplicationRecheck (observed_conversion)
open SignatureLexicalChartReindex (observeMember)
open SignatureBasedSourceReindex (universeRead)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (constant)
open GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base) {annotation : RawTerm} (written : CheckedRefl earlier annotation)

private abbrev nextScope := boundScope earlier written

/-- The new proof consumes the actual fresh slot at the original bound
    site. Its annotation and conversion are independently checked. -/
structure Read (source : RawTerm) where
  code : Term (nextScope earlier written).total russellUniverse.{u}
  codeAt : RawTerm.code host (nextScope earlier written) source = some code
  point : MemberAt code.name
  pointAt : ((RawTerm.elaborate host (nextScope earlier written) (.variable 0)).bind (host.atMember code)) = some point

def read (source : RawTerm) : Option (Read earlier written source) :=
  (RawTerm.code host (nextScope earlier written) source).attach.bind fun code =>
    ((RawTerm.elaborate host (nextScope earlier written) (.variable 0)).bind (host.atMember code.val)).attach.map
      fun point => ⟨code.val, code.property, point.val, point.property⟩

variable {source : RawTerm} (accepted : Read earlier written source)

theorem read_replays : read earlier written source = some accepted := by
  unfold read
  rw [Option.attach_eq_some _ ⟨accepted.code, accepted.codeAt⟩]
  change (((RawTerm.elaborate host (nextScope earlier written) (.variable 0)).bind
    (host.atMember accepted.code)).attach.map _) = _
  rw [Option.attach_eq_some _ ⟨accepted.point, accepted.pointAt⟩]
  cases accepted
  rfl

abbrev identity := memberIdentity accepted.code.name accepted.point
abbrev member := memberReflexivity accepted.code.name accepted.point
abbrev output : Value (nextScope earlier written).total := .core (.member (identity earlier written accepted).code (member earlier written accepted))

theorem checks :
    RawTerm.elaborate host (nextScope earlier written) (.memberRefl source (.variable 0)) =
      some (output earlier written accepted) :=
  (SignatureKaposiKovacsDeclarativeFormations.memberRefl_exact host _).mpr
    ⟨accepted.code, accepted.point, accepted.codeAt, accepted.pointAt, rfl⟩

theorem selected_observes :
    observeMember accepted.point = observeMember (fresh earlier written) := by
  have selected : host.identity.member (fresh earlier written) = some accepted.point := accepted.pointAt
  exact observed_conversion host.identity selected

private abbrev baseRoof := freshRoof earlier face
private abbrev sourceShape := SignatureNativePrefixGuardedEndpoints.weaken
  (SignatureNativeFullGuardedJReflexivity.rule earlier face) (SignatureNativeFullGuardedJInstallation.names earlier face)
  site.input
private abbrev compactShape := SignatureNativePrefixGuardedEndpoints.weaken
  (SignatureNativeFullGuardedJReflexivity.rule earlier face) (SignatureNativeFullGuardedJInstallation.names earlier face)
  (presentation earlier face).packed

/-- The second reflection keeps the installed proof's original
    denominator and is strict on the whole compact proof it reads. -/
def roof : Roof (sourceShape earlier face) (pathShape (compactShape earlier face)) :=
  ⟨(baseRoof earlier face).resolution, (baseRoof earlier face).read.thenMap (constantMorphism (compactShape earlier face))⟩

theorem roof_face (side : Bool) :
    (localized (install earlier face).paths).thenDo (roof earlier face).localizedMap
      ((includeMaps (install earlier face).paths).map (endpointMorphism (compactShape earlier face) side)) =
      (baseRoof earlier face).localizedMap := by
  have reads : (roof earlier face).read.thenMap (endpointMorphism (compactShape earlier face) side) =
      (baseRoof earlier face).read :=
    Morphism.ext (funext fun X => Map.equal_of_apply_eq fun sample =>
      restrict_weaken_close ((compactShape earlier face).space X) (((baseRoof earlier face).read.map X).apply sample) side)
  exact (Roof.localized_postcompose _ _).trans
    (congrArg (fun move => (⟨(baseRoof earlier face).resolution, move⟩ : Roof _ _).localizedMap) reads)

variable (X : (install earlier face).models.Obj)

/-- The second reflexivity proof is the constant line at the installed
    proof, with its own highest coordinate in addition to the first. -/
theorem evaluates :
    (evaluateLocalized (P := (install earlier face).paths) X).map (roof earlier face).localizedMap =
      Carrier.graph ((installedValue earlier face (originalSelection earlier face) X).thenMap
        (constant ((compactShape earlier face).space X))) := by
  let evaluate := evaluateLocalized (P := (install earlier face).paths) X
  let step := (includeMaps (install earlier face).paths).map (constantMorphism (compactShape earlier face))
  have value := fresh_evaluates earlier face (originalSelection earlier face) X
  exact (congrArg evaluate.map (Roof.localized_postcompose (baseRoof earlier face) (constantMorphism (compactShape earlier face))).symm).trans
    ((evaluate.map_comp (baseRoof earlier face).localizedMap step).trans
      (congrArg (fun first => Carrier.thenDo first (evaluate.map step)) value))

/-- The whole native line above reads the exact original checked
    reflexivity of variable zero, in the ordinary lexical Russell chart. -/
theorem whole_read {d : Nat} (sample : (site.input.space X.old).At d) :
    (Russell.classifyTotal ((presentation earlier face).family X.old)).value.apply
      (((compactShape earlier face).space X).restrict
        ((installedValue earlier face (originalSelection earlier face) X).apply sample) CubeSub.weaken) =
      (universeRead accepted.code.name).apply
        (((identity earlier written accepted).proofDecode.apply ((member earlier written accepted).term.name.apply
          (((bound earlier face written).chart X).apply sample))).2.value) := by
  let native := (Russell.classifyTotal ((presentation earlier face).family X.old)).value
  let point := (installedValue earlier face (originalSelection earlier face) X).apply sample
  let chart := (bound earlier face written).chart X
  let decode := (Russell.decoded.reindexFamilyMap accepted.code.name).value
  let lexical := accepted.point.term.name.apply (chart.apply sample)
  have whole : (chart.thenMap (observeMember accepted.point)).apply sample = native.apply point :=
    congrArg (fun map => map.apply sample) ((congrArg chart.thenMap (selected_observes earlier written accepted)).trans
      (fresh_reads earlier face written (originalSelection earlier face) X))
  exact (native.natural point CubeSub.weaken).symm.trans
    ((congrArg (fun cube => Russell.decoded.total.restrict cube CubeSub.weaken) whole.symm).trans
      ((decode.natural lexical CubeSub.weaken).trans
        (congrArg (universeRead accepted.code.name).apply (member_cube accepted.code.name accepted.point (chart.apply sample))).symm))

open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsRecursiveSignatureReplay (CodeReplay)
open SignatureKaposiKovacsGuardScopeCharts (value_weakens)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)

/-- The raw proof slot shifts all previous signature addresses by one.
    The external zone keeps its original parameters. -/
def shift : ScopeChange scope (nextScope earlier written) where
  base := Map.identityMap scope.base
  rename := {
    change := baseProjection (scope := scope) (formed earlier written)
    index := fun slot => slot + 1
    lookup := fun found => ⟨_, (old_lookup earlier written _).trans
      (congrArg (Option.map (Value.weaken (baseProjection (scope := scope) (formed earlier written)))) found),
      value_weakens (baseProjection (scope := scope) (formed earlier written)) _⟩ }
  parameters := rfl

private abbrev originalCode := SignatureNativeGuardedLocalizedJReflexivity.identitySource
  (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof) annotation

/-- The second annotation is the original computed identity expression
    with its genuine bound-slot renaming, including under both J binders. -/
def shiftedCode : RawTerm :=
  term (shift earlier written).rename.index
    (originalCode (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof)
      (annotation := annotation))

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}

theorem shiftedCode_reads (replay : CodeReplay host host Admits) (admitted : Admits (shift earlier written).base) :
    ∃ code : Term (nextScope earlier written).total russellUniverse.{u},
      RawTerm.code host (nextScope earlier written) (shiftedCode earlier written) = some code ∧
      code.name = freshCode earlier written :=
  replay (shift earlier written) admitted _ (SignatureNativeGuardedLocalizedJReflexivity.declared_checks earlier written)

theorem read_shifted (replay : CodeReplay host host Admits) (admitted : Admits (shift earlier written).base)
    (self : host.identity.converts (freshCode earlier written) (freshCode earlier written)) :
    ∃ checked : Read earlier written (shiftedCode earlier written),
      read earlier written (shiftedCode earlier written) = some checked := by
  obtain ⟨code, codeAt, names⟩ := shiftedCode_reads earlier written replay admitted
  have converts : host.identity.converts (freshCode earlier written) code.name := names.symm ▸ self
  obtain ⟨value, selected⟩ := (host.identity.member_exists (fresh earlier written)).mpr converts
  have checked : ((RawTerm.elaborate host (nextScope earlier written) (.variable 0)).bind (host.atMember code)) = some value :=
    selected
  let result : Read earlier written (shiftedCode earlier written) := ⟨code, codeAt, value, checked⟩
  exact ⟨result, read_replays earlier written result⟩

/-- Rechecking the original shifted annotation lets the freshly
    installed field supply the actual operand of another written proof. -/
theorem shifted_reflexivity_checks (replay : CodeReplay host host Admits) (admitted : Admits (shift earlier written).base)
    (self : host.identity.converts (freshCode earlier written) (freshCode earlier written)) :
    ∃ checked : Read earlier written (shiftedCode earlier written),
      read earlier written (shiftedCode earlier written) = some checked ∧
      RawTerm.elaborate host (nextScope earlier written) (.memberRefl (shiftedCode earlier written) (.variable 0)) =
        some (output earlier written checked) := by
  obtain ⟨checked, readAt⟩ := read_shifted earlier written replay admitted self
  exact ⟨checked, readAt, checks earlier written checked⟩

open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads code_rechecks)

/-- Use the recursive native checker on the complete shifted expression.
    The only semantic input beyond the earlier checked declaration is
    the host's admissibility laws for that recheck. -/
theorem shifted_reflexivity_native (converts : ConversionReplay host.identity host.identity)
    (external : Kernel host host Admits) (applications : ApplicationReads host host Admits)
    (admitted : Admits (shift earlier written).base)
    (self : host.identity.converts (freshCode earlier written) (freshCode earlier written)) :
    ∃ checked : Read earlier written (shiftedCode earlier written),
      read earlier written (shiftedCode earlier written) = some checked ∧
      RawTerm.elaborate host (nextScope earlier written) (.memberRefl (shiftedCode earlier written) (.variable 0)) =
        some (output earlier written checked) :=
  shifted_reflexivity_checks earlier written (code_rechecks converts external applications) admitted self

end
end NatCubical.Glue.Sections.SignatureNativeInstalledJReflexivity
