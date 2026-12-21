import CubicalSignatureNativeFullGuardedJInstallation
import CubicalSignatureNativePrefixGuardedEndpointSource
import CubicalSignatureNativeFullGuardedJSections

namespace NatCubical.Glue.Sections.SignatureNativeFullGuardedJBind

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureSurface (Term MemberAt)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeFullGuardedJReflexivity (resolution argument point point_index index presentation rule)
open SignatureNativeFullGuardedJInstallation (install names)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixNativeResolvedCall (chosen chosen_at nativeValue)
open SignatureNativePrefixExpressions (Morphism indices totals projection)
open SignatureNativePrefixTermExpressions (nativeObservation Substitution)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedPathOverChange (ambientMap ambient_universal ambient_value_at reindex_fibrant classify_decoded)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureDeclaredVariableReplay (hereMap)
open SignatureLexicalChartReindex (observeMember observe_lift)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base)

private abbrev namesOfMotive := earlier.prepared.names (chosen type earlier.start earlier.call)

/-- The actual original kernel-selected J value at one model. -/
abbrev chosenValue (X : P.models.Obj) : Map (site.input.space X) ((totals P.paths).space X) :=
  (chosen_at type earlier.start earlier.call earlier.prepared.code.index (namesOfMotive earlier)
    earlier.prepared.method earlier.prepared.typed earlier.represented X).thenMap
  ((nativeValue type earlier.start earlier.call earlier.prepared.code.index (namesOfMotive earlier)
    earlier.prepared.method earlier.prepared.typed).map X)

/-- A modelwise name of the original argument in the full installed
    resolution selects the same J point as the original lexical kernel. -/
structure ChosenAt (X : P.models.Obj) where
  value : Map (site.input.space X) ((resolution earlier face).arity.space X)
  over : value.thenMap ((argument earlier face).map X) = Map.identityMap _
  original : value.thenMap ((point earlier face).map X) = chosenValue earlier X

/-- The full guard-table construction supplies the actual chosen
    modelwise section of the original lexical argument. -/
def originalSelection (X : P.models.Obj) : ChosenAt earlier face X where
  value := SignatureNativeFullGuardedJSections.selected earlier face X
  over := SignatureNativeFullGuardedJSections.selected_over earlier face X
  original := SignatureNativeFullGuardedJSections.selected_point earlier face X

variable {annotation : RawTerm} (written : CheckedRefl earlier annotation)

private abbrev identity := SignatureNativeLocalizedJReflexivity.identity earlier written

abbrev code : Term scope.total russellUniverse.{u} := Term.named (identity earlier written).code
abbrev formed : TypeForm scope.total := .decoded (code earlier written)
abbrev boundScope := scope.bind (formed earlier written)

theorem original_formation :
    RawType.elaborate host scope (.decode (SignatureNativeGuardedLocalizedJReflexivity.identitySource
      (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof) annotation)) =
      some (formed earlier written) := by
  change (RawTerm.code host scope _).map TypeForm.decoded = _
  rw [SignatureNativeGuardedLocalizedJReflexivity.declared_checks earlier written]
  rfl

section Model

variable (X : P.models.Obj) (selected : ChosenAt earlier face X)

private abbrev ambient := (native P.paths).family X
private abbrev oldAmbient := Russell.decodeFibrant written.code.name
private abbrev resultIndex := (SignatureNativeGuardedLocalizedJReflexivity.resultIndex earlier).map X
private abbrev chosenAmbient := (ambient (P := P) X).reindex (resultIndex earlier X)

private theorem ambient_agrees :
    (oldAmbient earlier written).reindex (site.chart X) = chosenAmbient earlier X :=
  (SignatureNativeGuardedLocalizedJReflexivity.readAnnotation earlier written).relativeFamily X

private abbrev unpacked := selected.value.thenMap ((point earlier face).map X)
private abbrev packedSelected := (unpacked earlier face X selected).thenMap ((native P.paths).read X).backward

private theorem selected_over :
    (packedSelected earlier face X selected).thenMap (ambient (P := P) X).family.projection = resultIndex earlier X := by
  have read := congrArg (unpacked earlier face X selected).thenMap ((native P.paths).backward_over X)
  have converts := congrArg (fun move => (selected.value).thenMap (move.map X)) (point_index earlier face)
  exact read.trans (converts.trans (congrArg (fun map => map.thenMap (resultIndex earlier X)) selected.over))

private abbrev operandLift := (ambient (P := P) X).family.reindexLift (resultIndex earlier X)

private theorem fits {d : Nat} (sample : (site.input.space X).At d) :
    (ambient (P := P) X).family.projection.apply ((packedSelected earlier face X selected).apply sample) =
      (resultIndex earlier X).apply sample :=
  congrArg (fun map => map.apply sample) (selected_over earlier face X selected)

private def endpoint : Map (site.input.space X) (chosenAmbient earlier X).family.total :=
  liftMap (operandLift earlier X) (Map.identityMap _) (packedSelected earlier face X selected) (fits earlier face X selected)

private theorem endpoint_over {d : Nat} (sample : (site.input.space X).At d) :
    (chosenAmbient earlier X).family.projection.apply ((endpoint earlier face X selected).apply sample) = sample :=
  (operandLift earlier X).lift_parameter _ _ (fits earlier face X selected sample)

private theorem endpoint_reads {d : Nat} (sample : (site.input.space X).At d) :
    (ambientMap (ambient (P := P) X) (chosenAmbient earlier X) (resultIndex earlier X) rfl).value.apply
      ((endpoint earlier face X selected).apply sample) = (packedSelected earlier face X selected).apply sample :=
  (operandLift earlier X).lift_value _ _ (fits earlier face X selected sample)

private def chosenLine : PathLine (site.input.space X) (chosenAmbient earlier X).family.projection where
  line cube := (site.input.space X).restrict cube CubeSub.weaken
  natural cube sub := restrict_weaken_lift _ cube sub
  endpoint _ := endpoint earlier face X selected
  endpoint_at side cube := (endpoint_over earlier face X selected cube).trans (restrict_weaken_close _ cube side).symm

private abbrev installedLine := SignatureNativePrefixMemberIdentitySemantics.line (native P.paths)
  (index earlier face) (fun _ => point earlier face) (fun _ => point_index earlier face) X

private theorem installed_line {d : Nat} (cube : (site.input.space X).At d) :
    (resultIndex earlier X).apply ((chosenLine earlier face X selected).line cube) =
      (installedLine earlier face X).line (selected.value.apply cube) := by
  have result := congrArg (fun map => map.apply cube) selected.over
  exact ((resultIndex earlier X).natural cube CubeSub.weaken).symm.trans
    (congrArg (fun point => ((indices P.paths).space X).restrict ((resultIndex earlier X).apply point) CubeSub.weaken) result.symm)

private theorem lexical_endpoint {d : Nat} (sample : (site.input.space X).At d) :
    (ambientMap (oldAmbient earlier written) (chosenAmbient earlier X) (site.chart X)
      (ambient_agrees earlier written X)).value.apply ((endpoint earlier face X selected).apply sample) =
      written.point.term.name.apply ((site.chart X).apply sample) := by
  apply ambient_value_at (oldAmbient earlier written) (chosenAmbient earlier X) (site.chart X) (ambient_agrees earlier written X)
  · exact (congrArg (site.chart X).apply (endpoint_over earlier face X selected sample)).trans
      (written.point.atParameter ((site.chart X).apply sample)).symm
  · let stored := (endpoint earlier face X selected).apply sample
    let point := written.point.term.name.apply ((site.chart X).apply sample)
    have universal := congrArg (fun map => map.apply stored)
      (ambient_universal (ambient (P := P) X) (chosenAmbient earlier X) (resultIndex earlier X) rfl)
    have payload := congrArg (fun map => map.apply sample)
      (SignatureNativeGuardedLocalizedJReflexivity.selected_observes earlier written X)
    have actual := congrArg (fun map => (nativeObservation (P := P) X).apply (map.apply sample)) selected.original
    exact universal.symm.trans
      ((congrArg (Russell.classifyTotal (ambient (P := P) X)).value.apply (endpoint_reads earlier face X selected sample)).trans
        (actual.trans (payload.symm.trans (congrArg (fun map => map.apply point) (classify_decoded written.code.name).symm))))

/-- On the original chosen modelwise section, the installed compact
    identity is literally the lexical proof family, including its Kan
    operation. Both are compared through the same ambient pullback. -/
theorem family_agrees :
    (Russell.decodeFibrant (code earlier written).name).reindex (site.chart X) =
      ((presentation earlier face).family X).reindex selected.value := by
  let middle := chosenLine earlier face X selected
  let chart := site.chart X
  have actual := reindex_fibrant (ambient (P := P) X) (chosenAmbient earlier X) (installedLine earlier face X)
    middle selected.value (resultIndex earlier X) rfl (installed_line earlier face X selected)
    (fun cube _ => endpoint_reads earlier face X selected cube)
  have lexical := reindex_fibrant (oldAmbient earlier written) (chosenAmbient earlier X) (identity earlier written).line
    middle chart chart (ambient_agrees earlier written X) (fun cube => (chart.natural cube CubeSub.weaken).symm)
    (fun cube side => by cases side <;> exact lexical_endpoint earlier face written X selected cube)
  exact ((congrArg (fun family => family.reindex chart) (identity earlier written).code_decodes).trans lexical).trans actual.symm

end Model

open SignatureNativePrefixGuardedEndpoints (weaken weakenGenerated weakenMap)
open SignatureNativePrefixTermExpressions (Member)

variable (select : ∀ X : P.models.Obj, ChosenAt earlier face X)

private abbrev upperShape := weaken (rule earlier face) (names earlier face) site.input
private abbrev upperParameter := weakenMap (rule earlier face) (names earlier face) site.parameter

/-- The earlier lexical scope is retained over the new constructor
    prefix on its original generated input. -/
def oldSite : Site (install earlier face).paths scope where
  input := upperShape earlier face
  generated := weakenGenerated (rule earlier face) (names earlier face) site.generated
  parameter := upperParameter earlier face
  chart X := site.chart X.old
  over X := site.over X.old

variable (X : (install earlier face).models.Obj)

private abbrev installedFamily := (presentation earlier face).family X.old

/-- The installed constructor evaluated at the original modelwise name. -/
def installedValue : Map (site.input.space X.old) (installedFamily earlier face X).family.total :=
  (select X.old).value.thenMap X.value

private abbrev selectedProjection := (installedFamily earlier face X).family.reindexLift (select X.old).value
private abbrev reindexedFamily := (installedFamily earlier face X).reindex (select X.old).value
private abbrev lexicalFamily := Russell.decodeFibrant (code earlier written).name

private theorem installedValue_over {d : Nat} (point : (site.input.space X.old).At d) :
    (installedFamily earlier face X).family.projection.apply ((installedValue earlier face select X).apply point) =
      (select X.old).value.apply point :=
  congrArg (fun map => map.apply ((select X.old).value.apply point)) X.over

private def pulledValue : Map (site.input.space X.old) (reindexedFamily earlier face select X).family.total :=
  liftMap (selectedProjection earlier face select X) (Map.identityMap _) (installedValue earlier face select X)
    (installedValue_over earlier face select X)

private abbrev lexicalProjection :=
  ambientMap (lexicalFamily earlier written) (reindexedFamily earlier face select X) (site.chart X.old)
    (family_agrees earlier face written X.old (select X.old))

private def installedGraph : Graph (formed earlier written) (site.chart X.old) where
  value := (pulledValue earlier face select X).thenMap (lexicalProjection earlier face written select X).value
  over := Map.equal_of_apply_eq fun point =>
    ((lexicalProjection earlier face written select X).over ((pulledValue earlier face select X).apply point)).trans
      (congrArg (site.chart X.old).apply
        ((selectedProjection earlier face select X).lift_parameter _ _ (installedValue_over earlier face select X point)))

/-- Bind the original decoded identity declaration on the original
    generated arity. The chart uses the actually installed constructor
    at a modelwise name of the written argument. -/
def bind : Site (install earlier face).paths (boundScope earlier written) where
  input := upperShape earlier face
  generated := weakenGenerated (rule earlier face) (names earlier face) site.generated
  parameter := upperParameter earlier face
  chart X := (installedGraph earlier face written select X).lift
  over X := (congrArg (fun map => map.thenMap scope.parameters)
    (installedGraph earlier face written select X).lift_over).trans (site.over X.old)

theorem bind_old :
    ((bind earlier face written select).chart X).thenMap (baseProjection (scope := scope) (formed earlier written)) =
      site.chart X.old :=
  (installedGraph earlier face written select X).lift_over

/-- Dropping the new proof slot is the original lexical substitution. -/
def forgetSlot : Substitution (bind earlier face written select) (oldSite earlier face) :=
  ⟨Morphism.id _, baseProjection (scope := scope) (formed earlier written), bind_old earlier face written select⟩

abbrev freshCode : Map (boundScope earlier written).total russellUniverse.{u} :=
  (baseProjection (scope := scope) (formed earlier written)).thenMap (code earlier written).name

def fresh : MemberAt (freshCode earlier written) :=
  SignatureLexical.member (baseProjection (scope := scope) (formed earlier written)) (code earlier written).name
    (hereMap (formed earlier written)).value (hereMap (formed earlier written)).over

theorem fresh_checks :
    (RawTerm.elaborate host (boundScope earlier written) (.variable 0)).bind Value.eraseCore =
      some (.member (freshCode earlier written) (fresh earlier written)) := rfl

/-- The fresh lexical variable observes the whole compact installed
    proof, in the same Russell universe, at every original cube. -/
theorem fresh_reads :
    ((bind earlier face written select).chart X).thenMap (observeMember (fresh earlier written)) =
      (installedValue earlier face select X).thenMap (Russell.classifyTotal (installedFamily earlier face X)).value := by
  let added := formed earlier written
  let body := (installedGraph earlier face written select X)
  let project := lexicalProjection earlier face written select X
  let decode := (Russell.decoded.reindexFamilyMap (code earlier written).name).value
  let chosen := pulledValue earlier face select X
  have read := observe_lift (baseProjection (scope := scope) added) (code earlier written).name
    (hereMap added).value (hereMap added).over
  have payload : body.value.thenMap decode = chosen.thenMap (Russell.classifyTotal (reindexedFamily earlier face select X)).value :=
    congrArg chosen.thenMap ((congrArg project.value.thenMap (classify_decoded (code earlier written).name)).symm.trans
      (ambient_universal (lexicalFamily earlier written) (reindexedFamily earlier face select X) (site.chart X.old)
        (family_agrees earlier face written X.old (select X.old))))
  have kept : chosen.thenMap (Russell.classifyTotal (reindexedFamily earlier face select X)).value =
      (installedValue earlier face select X).thenMap (Russell.classifyTotal (installedFamily earlier face X)).value := by
    have projected : chosen.thenMap (ambientMap (installedFamily earlier face X) (reindexedFamily earlier face select X)
        (select X.old).value rfl).value = installedValue earlier face select X :=
      Map.equal_of_apply_eq fun point =>
        (selectedProjection earlier face select X).lift_value _ _ (installedValue_over earlier face select X point)
    exact (congrArg chosen.thenMap (ambient_universal (installedFamily earlier face X) (reindexedFamily earlier face select X)
      (select X.old).value rfl)).symm.trans
      (congrArg (fun map => map.thenMap (Russell.classifyTotal (installedFamily earlier face X)).value) projected)
  exact (congrArg (bind earlier face written select |>.chart X).thenMap read).trans
    ((congrArg (fun map => map.thenMap decode) body.lift_value).trans (payload.trans kept))

theorem old_lookup (slot : Nat) :
    (boundScope earlier written).locals[slot + 1]? =
      (scope.locals[slot]?).map (Value.weaken (baseProjection (scope := scope) (formed earlier written))) :=
  (ScopeWeakening.bind scope (formed earlier written)).locals slot

def weakenMember {source : RawTerm} (prior : Member host site source) :
    Member host (oldSite earlier face) source where
  lexical := prior.lexical
  checked := prior.checked
  code := prior.code
  member := prior.member
  erased := prior.erased
  native := weakenMap (rule earlier face) (names earlier face) prior.native
  reads X := prior.reads X.old

/-- An earlier written slot rechecks at its shifted index with the
    original native member and the weakened lexical observation. -/
def retainMember {slot : Nat} (prior : Member host site (.variable slot)) :
    Member host (bind earlier face written select) (.variable (slot+1)) :=
  Member.shiftVariable (forgetSlot earlier face written select) slot (weakenMember earlier face prior)
    (ScopeWeakening.bind scope (formed earlier written)) rfl

/-- Earlier universe-code slots retain their actual source code and
    native classifier index at the shifted de Bruijn position. -/
def retainCode {slot : Nat} (prior : CodeRead host site (.variable slot)) :
    CodeRead host (bind earlier face written select) (.variable (slot+1)) := by
  let transferred := (ScopeWeakening.bind scope (formed earlier written)).variable_code prior.checked
  let result := Classical.choose transferred
  have resultAt := Classical.choose_spec transferred
  refine ⟨result, resultAt.1, weakenMap (rule earlier face) (names earlier face) prior.index, ?_⟩
  intro X
  exact (congrArg ((bind earlier face written select).chart X).thenMap resultAt.2).trans
    ((congrArg (fun map => map.thenMap prior.code.name) (bind_old earlier face written select X)).trans (prior.agrees X.old))

open SignatureNativeResolutionLocalization (Roof)
open SignatureNativePrefixGuardedEndpoints (constructorValue)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized evaluate_section)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

/-- The fresh field has the installed constructor's actual strict map
    on the weakened full resolution. Its denominator forgets only the
    chosen J lifts and guard table. -/
def freshRoof : Roof (upperShape earlier face)
    (weaken (rule earlier face) (names earlier face) (presentation earlier face).packed) where
  resolution := ⟨weaken (rule earlier face) (names earlier face) (resolution earlier face).arity,
    weakenMap (rule earlier face) (names earlier face) (argument earlier face),
    fun X => (resolution earlier face).uniform X.old⟩
  read := constructorValue (rule earlier face) (names earlier face)

set_option maxHeartbeats 1200000 in
theorem fresh_evaluates :
    (evaluateLocalized (P := (install earlier face).paths) X).map (freshRoof earlier face).localizedMap =
      Carrier.graph (installedValue earlier face select X) :=
  evaluate_section (freshRoof earlier face) X (select X.old).value (select X.old).over

/-- The actual lexical site of the installed written identity. -/
def bound : Site (install earlier face).paths (boundScope earlier written) :=
  bind earlier face written (originalSelection earlier face)

theorem bound_old :
    ((bound earlier face written).chart X).thenMap (baseProjection (scope := scope) (formed earlier written)) =
      site.chart X.old :=
  bind_old earlier face written (originalSelection earlier face) X

end
end NatCubical.Glue.Sections.SignatureNativeFullGuardedJBind
