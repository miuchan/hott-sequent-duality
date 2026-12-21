import CubicalSignatureNativeLocalizedJReflexivity
import CubicalSignatureNativePrefixCheckedBoundaries

namespace NatCubical.Glue.Sections.SignatureNativeGuardedLocalizedJReflexivity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExpressions (Morphism totals indices projection)
open SignatureNativePrefixArityLimits (pathShape pathMorphism constantMorphism endpointMorphism)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)
open SignatureNativePrefixResolvedMemberJCall (name)
open SignatureNativePrefixNativeResolvedCall (chosen nativeValue)
open SignatureNativeRawMemberJCoherence (carrierArgument result_over sections)
open SignatureNativeResolutionLocalization (Roof localized includeMaps)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized evaluate_roof evaluate evaluateInverts)
open SignatureNativePrefixTermExpressions (nativeObservation nativeObservation_code)
open SignatureBasedSourceReindex (kernel_output universeRead)
open SignatureLexicalChartReindex (observeMember)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (constant)
open GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)

abbrev jSource := RawTerm.memberJ domain first motive method last proof

abbrev identitySource (annotation : RawTerm) :=
  RawTerm.memberIdentity annotation
    (jSource (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof))
    (jSource (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof))

abbrev proofSource (annotation : RawTerm) :=
  RawTerm.memberRefl annotation
    (jSource (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof))
private abbrev names := earlier.prepared.names (chosen type earlier.start earlier.call)
private abbrev called := name type earlier.start earlier.call earlier.represented
private abbrev resolvedArgument := carrierArgument type earlier.start earlier.call earlier.prepared.code.index
  (names earlier) earlier.prepared.method earlier.prepared.typed
private abbrev chosenFiller := sections type earlier.start earlier.call earlier.prepared.code.index
  (names earlier) earlier.prepared.method earlier.prepared.typed
private abbrev emitted := nativeValue type earlier.start earlier.call earlier.prepared.code.index
  (names earlier) earlier.prepared.method earlier.prepared.typed

/-- The result index is independent of filler choice. It is the opened
    motive's actual index at the whole selected proof. -/
def resultIndex : Morphism site.input (indices P.paths) :=
  (called earlier).thenMap earlier.prepared.code.index

theorem result_over_resolution :
    earlier.evaluate.read.thenMap (projection P.paths) =
      earlier.evaluate.resolution.toArgument.thenMap (resultIndex earlier) := by
  let right := SignatureNativePrefixArityLimits.right (called earlier) (resolvedArgument earlier)
  have square : earlier.evaluate.resolution.toArgument.thenMap (called earlier) =
      right.thenMap (resolvedArgument earlier) :=
    Morphism.ext (funext (SignatureNativePrefixArityLimits.square (called earlier) (resolvedArgument earlier)))
  exact (congrArg right.thenMap (result_over type earlier.start earlier.call earlier.prepared.code.index
    (names earlier) earlier.prepared.method earlier.prepared.typed)).trans
    (congrArg (fun map => map.thenMap earlier.prepared.code.index) square.symm)

private abbrev selected (X : P.models.Obj) :=
  ((called earlier).map X).thenMap (((chosenFiller earlier).value X).thenMap ((emitted earlier).map X))

theorem selected_over (X : P.models.Obj) :
    (selected earlier X).thenMap ((projection P.paths).map X) = (resultIndex earlier).map X := by
  let input := (called earlier).map X
  let choice := (chosenFiller earlier).value X
  let index := earlier.prepared.code.index.map X
  have compare := congrArg (fun map => map.map X) (result_over type earlier.start earlier.call earlier.prepared.code.index
    (names earlier) earlier.prepared.method earlier.prepared.typed)
  exact (congrArg (fun map => input.thenMap (choice.thenMap map)) compare).trans
    (congrArg (fun map => (input.thenMap map).thenMap index) ((chosenFiller earlier).reads X))

variable {annotation : RawTerm} (written : CheckedRefl earlier annotation)

theorem selected_observes (X : P.models.Obj) :
    (site.chart X).thenMap (observeMember written.point) = (selected earlier X).thenMap (nativeObservation X) := by
  have observes := SignatureNativeRawMemberElimination.Eliminate.result_reads type earlier.start earlier.prepared
    earlier.call earlier.represented X
  rw [kernel_output] at observes
  exact (congrArg (site.chart X).thenMap (SignatureNativeLocalizedJReflexivity.point_observation earlier written)).trans
    (Option.some.inj observes)

/-- The ordinary annotation's original read is represented at the
    computed index without requiring a model-natural term section. -/
def readAnnotation : CodeRead host site annotation where
  code := written.code
  checked := written.checked
  index := resultIndex earlier
  agrees X := by
    have readType : (observeMember written.point).thenMap Russell.decoded.projection = written.code.name := by
      apply Map.equal_of_apply_eq
      intro d parameter
      exact ((Russell.decoded.reindexFamilyMap written.code.name).over (written.point.term.name.apply parameter)).trans
        (congrArg written.code.name.apply (written.point.atParameter parameter))
    exact (congrArg (site.chart X).thenMap readType).symm.trans
      ((congrArg (fun map => map.thenMap Russell.decoded.projection) (selected_observes earlier written X)).trans
        ((congrArg (selected earlier X).thenMap (nativeObservation_code (P := P) X)).trans
          (congrArg (fun map => map.thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X))) (selected_over earlier X))))

/-- Both operands in the declared reflexive identity are independently
    read by the ordinary formation rule at their original spelling. -/
theorem declared_checks :
    RawTerm.code host scope (identitySource (domain := domain) (first := first) (motive := motive)
      (method := method) (last := last) (proof := proof) annotation) =
      some (Term.named (SignatureNativeLocalizedJReflexivity.identity earlier written).code) := by
  unfold RawTerm.code
  rw [RawTerm.elaborate, earlier.original.checks]
  rw [show (RawTerm.elaborate host scope annotation).bind Host.asCode = some written.code from written.checked]
  simp only [Option.bind_eq_bind, Option.bind_some, written.selected, Option.pure_def]
  rfl

variable (face : Guard scope.base)

private abbrev enter := guardInclusion site.input site.parameter face

/-- Reindex the original annotation along the literal typed guard. -/
def annotationOnFace : CodeRead host (onFace site face) annotation where
  code := written.code
  checked := written.checked
  index := (enter (site := site) face).thenMap (resultIndex earlier)
  agrees X := congrArg ((enter (site := site) face).map X).thenMap ((readAnnotation earlier written).agrees X)

/-- The guard-local denominator is the pullback of the same all-filler
    roof. The right map reads the reflexivity of its chosen J member. -/
def roof : Roof (onFace site face).input (pathShape (totals P.paths)) :=
  (Roof.direct (enter (site := site) face)).compose (SignatureNativeLocalizedJReflexivity.roof earlier)

theorem roof_face (side : Bool) :
    (localized P.paths).thenDo (roof earlier face).localizedMap
      ((includeMaps P.paths).map (endpointMorphism (totals P.paths) side)) =
      (localized P.paths).thenDo (Roof.direct (enter (site := site) face)).localizedMap earlier.evaluate.localizedMap := by
  let C := localized P.paths
  let before := (Roof.direct (enter (site := site) face)).localizedMap
  let after := (SignatureNativeLocalizedJReflexivity.roof earlier).localizedMap
  let sign := (includeMaps P.paths).map (endpointMorphism (totals P.paths) side)
  have change := Roof.localized_compose (Roof.direct (enter (site := site) face))
    (SignatureNativeLocalizedJReflexivity.roof earlier)
  exact (congrArg (fun map => C.thenDo map sign) change).trans
    ((C.assoc before after sign).trans
      (congrArg (C.thenDo before) (SignatureNativeLocalizedJReflexivity.roof_face earlier side)))

private theorem constant_indexes :
    (constantMorphism (totals P.paths)).thenMap (pathMorphism (projection P.paths)) =
      (projection P.paths).thenMap (constantMorphism (indices P.paths)) :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun cube =>
    (((projection P.paths).map X).natural cube CubeSub.weaken).symm)

private theorem original_roof_index :
    (SignatureNativeLocalizedJReflexivity.roof earlier).read.thenMap (pathMorphism (projection P.paths)) =
      earlier.evaluate.resolution.toArgument.thenMap ((resultIndex earlier).thenMap (constantMorphism (indices P.paths))) :=
  (congrArg earlier.evaluate.read.thenMap (constant_indexes (P := P))).trans
    (congrArg (fun map => map.thenMap (constantMorphism (indices P.paths))) (result_over_resolution earlier))

/-- The strict whole guard read lies over the constant result index on
    the actual resolution, before applying localization. -/
theorem roof_index :
    (roof earlier face).read.thenMap (pathMorphism (projection P.paths)) =
      (roof earlier face).resolution.toArgument.thenMap
      ((annotationOnFace earlier written face).index.thenMap (constantMorphism (indices P.paths))) := by
  let incl := enter (site := site) face
  let toArgument := earlier.evaluate.resolution.toArgument
  let left := SignatureNativePrefixArityLimits.left incl toArgument
  let right := SignatureNativePrefixArityLimits.right incl toArgument
  have square : left.thenMap incl = right.thenMap toArgument :=
    Morphism.ext (funext (SignatureNativePrefixArityLimits.square incl toArgument))
  exact (congrArg right.thenMap (original_roof_index earlier)).trans
    (congrArg (fun map => map.thenMap ((resultIndex earlier).thenMap (constantMorphism (indices P.paths)))) square.symm)

theorem localized_index :
    (localized P.paths).thenDo (roof earlier face).localizedMap ((includeMaps P.paths).map (pathMorphism (projection P.paths))) =
      (includeMaps P.paths).map ((annotationOnFace earlier written face).index.thenMap (constantMorphism (indices P.paths))) :=
  (Roof.localized_postcompose (roof earlier face) (pathMorphism (projection P.paths))).trans
    (Roof.localized_prescribed _ _ (roof_index earlier written face))

/-- Read the guard-local roof with the original selected kernel filler.
    The proof is the exact checked proof on the whole original cube. -/
theorem evaluates (X : P.models.Obj) :
    ∃ value : Map ((onFace site face).input.space X) ((totals P.paths).space X),
      (evaluateLocalized X).map (roof earlier face).localizedMap =
        Carrier.graph (value.thenMap (constant ((totals P.paths).space X))) ∧
      value.thenMap ((projection P.paths).map X) = (annotationOnFace earlier written face).index.map X ∧
      ∀ {d : Nat} (sample : ((onFace site face).input.space X).At d),
        (nativeObservation (P := P) X).apply
          (((totals P.paths).space X).restrict (value.apply sample) CubeSub.weaken) =
          (universeRead written.code.name).apply
            (((SignatureNativeLocalizedJReflexivity.identity earlier written).proofDecode.apply
              ((SignatureNativeLocalizedJReflexivity.member earlier written).term.name.apply
                (((onFace site face).chart X).apply sample))).2.value) := by
  let guard := (enter (site := site) face).map X
  let op := SignatureNativeLocalizedJReflexivity.roof earlier
  let direct := Roof.direct (enter (site := site) face)
  let chosen := selected earlier X
  -- Use the original chosen model lift to retain the exact index, independently of localization.
  have chosenPoint : (evaluateLocalized (P := P.paths) X).map earlier.evaluate.localizedMap = Carrier.graph chosen :=
    SignatureNativeLocalizedMemberJ.evaluate_exact type earlier.start earlier.call earlier.prepared.code.index
      (names earlier) earlier.prepared.method earlier.prepared.typed earlier.represented X
  have selection : ∀ {d : Nat} (sample : (site.input.space X).At d),
      (nativeObservation (P := P) X).apply
        (((totals P.paths).space X).restrict (chosen.apply sample) CubeSub.weaken) =
      (universeRead written.code.name).apply
        (((SignatureNativeLocalizedJReflexivity.identity earlier written).proofDecode.apply
          ((SignatureNativeLocalizedJReflexivity.member earlier written).term.name.apply
            ((site.chart X).apply sample))).2.value) := by
    intro d sample
    have payload := selected_observes earlier written X
    let decoder := Russell.decoded.reindexFamilyMap written.code.name
    let original := written.point.term.name.apply ((site.chart X).apply sample)
    exact ((nativeObservation X).natural (chosen.apply sample) CubeSub.weaken).symm.trans
      ((congrArg (fun cube => Russell.decoded.total.restrict cube CubeSub.weaken)
        (congrArg (fun map => map.apply sample) payload).symm).trans
        ((decoder.value.natural original CubeSub.weaken).trans
          (congrArg (universeRead written.code.name).apply
            (SignatureLexicalReflexivityRecheck.member_cube written.code.name written.point ((site.chart X).apply sample))).symm))
  have reflect : (evaluateLocalized (P := P.paths) X).map op.localizedMap =
      Carrier.graph (chosen.thenMap (constant ((totals P.paths).space X))) := by
    let evaluator := evaluateLocalized (P := P.paths) X
    let step := (includeMaps P.paths).map (constantMorphism (totals P.paths))
    exact (congrArg evaluator.map (SignatureNativeLocalizedJReflexivity.localized_reads earlier)).trans
      ((evaluator.map_comp earlier.evaluate.localizedMap step).trans
        (congrArg (fun prior => Carrier.thenDo prior (evaluator.map step)) chosenPoint))
  have guarded : (evaluateLocalized (P := P.paths) X).map (roof earlier face).localizedMap =
      Carrier.graph ((guard.thenMap chosen).thenMap (constant ((totals P.paths).space X))) :=
    (evaluate_roof (roof earlier face) X).trans
      ((Roof.compose_reads (evaluate X) (evaluateInverts X) direct op).trans
        ((congrArg (fun read => Carrier.thenDo read (op.interpretation (evaluate X) (evaluateInverts X)))
          (Roof.direct_reads (evaluate X) (evaluateInverts X) (enter (site := site) face))).trans
          (congrArg (Carrier.thenDo (Carrier.graph guard)) ((evaluate_roof op X).symm.trans reflect))))
  exact ⟨guard.thenMap chosen, guarded, congrArg guard.thenMap (selected_over earlier X), fun sample => selection (guard.apply sample)⟩

/-- A written guard clause keeps the original host-selected proof and
    its guarded roof at the computed lexical index. -/
structure GuardRead (annotation : RawTerm) (face : Guard scope.base) where
  reflexive : CheckedRefl earlier annotation
  input : CodeRead host (onFace site face) annotation
  value : Roof (onFace site face).input (pathShape (totals P.paths))
  over : value.read.thenMap (pathMorphism (projection P.paths)) =
    value.resolution.toArgument.thenMap (input.index.thenMap (constantMorphism (indices P.paths)))

def ofChecked : GuardRead earlier annotation face :=
  ⟨written, annotationOnFace earlier written face, roof earlier face, roof_index earlier written face⟩

/-- The actual guard entry asks the ordinary checker once for the
    annotation and converts the previously accepted J output. -/
def read (annotation : RawTerm) (face : Guard scope.base) : Option (GuardRead earlier annotation face) :=
  (SignatureNativeLocalizedJReflexivity.read earlier annotation).map fun written => ofChecked earlier written face

theorem read_replays : read earlier annotation face = some (ofChecked earlier written face) := by
  rw [read, SignatureNativeLocalizedJReflexivity.read_replays earlier written]
  rfl

theorem read_exact : (read earlier annotation face).isSome ↔
    ∃ code : Term scope.total russellUniverse.{u}, RawTerm.code host scope annotation = some code ∧
      host.identity.converts (earlier.call.premises.data.atArguments earlier.call.result.arguments.identity) code.name := by
  rw [read, Option.isSome_map]
  exact SignatureNativeLocalizedJReflexivity.read_exact earlier annotation

variable (checked : GuardRead earlier annotation face)

theorem GuardRead.source_checks :
    RawTerm.elaborate host scope (proofSource (domain := domain) (first := first) (motive := motive)
      (method := method) (last := last) (proof := proof) annotation) =
      some (SignatureNativeLocalizedJReflexivity.output earlier checked.reflexive) :=
  SignatureNativeLocalizedJReflexivity.checks earlier checked.reflexive

theorem GuardRead.code_checks :
    RawTerm.code host scope (identitySource (domain := domain) (first := first) (motive := motive)
      (method := method) (last := last) (proof := proof) annotation) =
      some (Term.named (SignatureNativeLocalizedJReflexivity.identity earlier checked.reflexive).code) :=
  declared_checks earlier checked.reflexive

end
end NatCubical.Glue.Sections.SignatureNativeGuardedLocalizedJReflexivity
