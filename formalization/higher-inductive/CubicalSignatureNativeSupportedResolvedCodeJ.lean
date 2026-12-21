import CubicalSignatureNativeSupportedCodeJ
import CubicalSignatureNativeResolvedCodeIdentityRebinding

namespace NatCubical.Glue.Sections.SignatureNativeSupportedResolvedCodeJ

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsLargeGuardedFields (MatchingLine Graph codeIdentityLine codeIdentityLine_graph)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureKaposiKovacsTerminalFields (genericCodeLine)
open SignatureBoundUniverseReplay (namedCodeProof namedCodeProof_reads)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixCodeLineModels (Model Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixArityLimits (pathMorphism endpointMorphism constantMorphism)
open SignatureNativePrefixShapePullbacks (external_pullback)
open SignatureNativePrefixBasedContext (based argument whole name reflexivity contraction contraction_false contraction_true)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (next ends header bound select select_over earlierSite realized)
open SignatureNativeResolvedCodeIdentityPathGeometry
  (arity resolvedArguments resolvedSupported cylinderSupported genericClock genericClock_end lexicalJ selectedLine)
open SignatureNativeResolvedCodeIdentityRebinding (SignedNames priorChart wholeAt)
open SignatureNativeRawGroundCodePaths (resolvedFresh)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeCodeEndpointTransport (endpointCode endpoint_code_of_source)
open SignatureNativeSupportedCodeJ (Geometry Method fillerSupported)
open SignatureNativeResolutionLocalization (Roof extend)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized evaluate_section)
open SignatureNativePrefixCodeIdentitySource (matching)
open SignatureNativePrefixRawCodeElimination (jCode jMember)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open BasedIdentity (PointedFamily)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  (names : SignedNames lower upper)

private abbrev Q := next lower upper
private abbrev R := arity lower upper
private abbrev W := cylinder (R lower upper)

private def unit : Context.{u} where
  At _ := PUnit
  restrict _ _ := PUnit.unit
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private abbrev fixed := external (Q lower upper).paths unit.{u}

private def dismiss (S : Shape (Q lower upper).paths) : Morphism S (fixed lower upper) where
  map _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

private abbrev old := dismiss lower upper (R lower upper)
private abbrev over := dismiss lower upper (W lower upper)
private abbrev startNative := signed (R lower upper) false
private theorem startTyped : (startNative lower upper).thenMap (over lower upper) = old lower upper :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

abbrev opening := based (over lower upper) (old lower upper) (startNative lower upper) (startTyped lower upper)
private abbrev prior := argument (over lower upper) (old lower upper) (startNative lower upper) (startTyped lower upper)
private abbrev line := whole (over lower upper) (old lower upper) (startNative lower upper) (startTyped lower upper)
private abbrev refl := reflexivity (over lower upper) (old lower upper) (startNative lower upper) (startTyped lower upper)
private abbrev contract := contraction (over lower upper) (old lower upper) (startNative lower upper) (startTyped lower upper)

def openingSupported : (Q lower upper).Supported (opening lower upper) :=
  fillerSupported (over lower upper) (startNative lower upper) ((old lower upper).thenMap (constantMorphism _))
    (Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl))
    (resolvedSupported lower upper) (cylinderSupported lower upper)
    (fun a b fib => external_pullback ((Q lower upper).pullback a b fib).1.cone unit)

private abbrev named (X : Model (ends lower upper)) :
    MatchingLine (header lower upper).lower (header lower upper).upper (priorChart lower upper X) :=
  ⟨(wholeAt lower upper names X).line, (wholeAt lower upper names X).line_signed false,
    (wholeAt lower upper names X).line_signed true⟩

/-- The source is the original lexical code-identity binder on the
    entire common resolution. It only uses the two original signed names. -/
def sourceChart (X : Model (ends lower upper)) : Map ((R lower upper).space X) (scope.bind (header lower upper).type).total :=
  (named lower upper names X).graph.lift

private theorem line_ext {A : Context.{u}} {first last : NamedLine A russellUniverse.{u}}
    (whole : @first.value = @last.value) (ends : first.endpoint = last.endpoint) : first = last := by
  cases first
  cases last
  cases whole
  cases ends
  rfl

private theorem generic_reads {A : Context.{u}} {old : Map A scope.total}
    (graph : Graph (header lower upper).type old) :
    (genericCodeLine scope (header lower upper).lower (header lower upper).upper).substitute graph.lift =
      (codeIdentityLine (header lower upper).lower (header lower upper).upper graph).line := by
  apply line_ext
  · funext d point
    exact congrArg (fun value : (header lower upper).identity.family.total.At d => value.2.value.2)
      (congrArg (fun map => map.apply point) graph.lift_value)
  · funext side
    cases side with
    | false => exact congrArg (fun map => map.thenMap (header lower upper).lower.name) graph.lift_over
    | true => exact congrArg (fun map => map.thenMap (header lower upper).upper.name) graph.lift_over

theorem source_fresh (X : Model (ends lower upper)) :
    (resolvedFresh lower upper).line.substitute (sourceChart lower upper names X) = (wholeAt lower upper names X).line := by
  let header := header lower upper
  let field := named lower upper names X
  change (SignatureLexical.largeLine (genericCodeLine scope header.lower header.upper).codeIdentity
    (namedCodeProof (genericCodeLine scope header.lower header.upper))).substitute field.graph.lift = _
  rw [namedCodeProof_reads]
  exact (generic_reads lower upper field.graph).trans (congrArg MatchingLine.line
    (codeIdentityLine_graph header.lower header.upper field))

theorem source_old (X : Model (ends lower upper)) :
    (sourceChart lower upper names X).thenMap (baseProjection (scope := scope) (header lower upper).type) =
      priorChart lower upper X :=
  (named lower upper names X).graph.lift_over

private theorem lifts_eq {S A : Context.{u}} {left right : Map S A}
    {first last : SignatureSurface.Term A russellUniverse.{u}} (a : MatchingLine first last left)
    (b : MatchingLine first last right) (over : left = right) (same : a.line = b.line) : a.graph.lift = b.graph.lift := by
  subst right
  exact congrArg (fun line : MatchingLine first last left => line.graph.lift) (MatchingLine.ext same)

set_option backward.isDefEq.respectTransparency false in
/-- Selecting the original joint argument reads the exact original
    checker chart, including the full newly bound proof. -/
theorem selected_chart (X : Model (ends lower upper)) :
    (select lower upper X.old).thenMap (sourceChart lower upper names X) = (bound lower upper).chart X := by
  let old := matching (earlierSite lower upper) (header lower upper) (realized lower upper) X
  let fresh := named lower upper names X
  let chosen := select lower upper X.old
  change chosen.thenMap fresh.graph.lift = old.graph.lift
  rw [← Graph.lift_pull, ← MatchingLine.graph_pull]
  apply lifts_eq
  · exact congrArg (fun map => map.thenMap (site.chart X.old)) (select_over lower upper X.old)
  · exact (selectedLine lower upper X).trans (SignatureNativeRawGroundCodePaths.resolvedFresh_line lower upper X)

variable {start motive method reached : RawTerm}
  (found : Elimination host (scope.bind (header lower upper).type) start motive method reached (.variable 0))

private theorem source_line (X : Model (ends lower upper)) :
    (wholeAt lower upper names X).line = found.selected.line.substitute (sourceChart lower upper names X) :=
  (source_fresh lower upper names X).symm.trans
    (congrArg (fun line => line.substitute (sourceChart lower upper names X)) (lexicalJ lower upper found))

private theorem starts_at (X : Model (ends lower upper)) :
    ((startNative lower upper).map X).thenMap X.family.classify =
      (sourceChart lower upper names X).thenMap found.first.name :=
  (congrArg (fun line => line.endpoint false) (source_line lower upper names found X)).trans
    (congrArg (sourceChart lower upper names X).thenMap found.selected.left_face)

private theorem lowerName (X : Model (ends lower upper)) {d : Nat} (p : ((opening lower upper).space X).At d) :
    russellUniverse.restrict (X.family.classify.apply p.val.2) (CubeSub.close false) =
      found.first.name.apply ((sourceChart lower upper names X).apply p.val.1) :=
  (X.family.classify.natural p.val.2 (CubeSub.close false)).trans
    ((congrArg X.family.classify.apply (congrArg (fun value => value.val.1) p.property)).trans
      (congrArg (fun map => map.apply p.val.1) (starts_at lower upper names found X)))

/-- The native based opening of the written J records the entire
    classified proof and leaves the actual source chart untouched. -/
def motiveChart (X : Model (ends lower upper)) : Map ((opening lower upper).space X) found.binder.scope where
  apply p := PointedFamily.constantPath found.first.name ((sourceChart lower upper names X).apply p.val.1)
    (X.family.classify.apply p.val.2) (lowerName lower upper names found X p)
  natural p sub :=
    PointedFamily.Based.equal ((sourceChart lower upper names X).natural p.val.1 sub)
      (Sigma.ext ((restrict_weaken_lift _ ((sourceChart lower upper names X).apply p.val.1) sub).trans
        (congrArg (fun point => (scope.bind (header lower upper).type).total.restrict point CubeSub.weaken)
          ((sourceChart lower upper names X).natural p.val.1 sub)))
        (heq_of_eq (X.family.classify.natural p.val.2 sub.lift)))

theorem refl_chart (X : Model (ends lower upper)) :
    ((refl lower upper).map X).thenMap (motiveChart lower upper names found X) =
      (sourceChart lower upper names X).thenMap found.binder.refl := by
  apply Map.equal_of_apply_eq
  intro d point
  refine PointedFamily.Based.equal rfl (Sigma.ext rfl (heq_of_eq ?_))
  exact (X.family.classify.natural ((startNative lower upper).map X |>.apply point) CubeSub.weaken).symm.trans
    (congrArg (fun value => russellUniverse.restrict value CubeSub.weaken)
      (congrArg (fun map => map.apply point) (starts_at lower upper names found X)))

private theorem chart_contract (X : Model (ends lower upper)) {d : Nat} (p : ((opening lower upper).space X).At d) :
    (motiveChart lower upper names found X).apply (((contract lower upper).map X).apply p) =
      found.binder.pointed.contraction ((motiveChart lower upper names found X).apply p) := by
  let earlier := (sourceChart lower upper names X).apply p.val.1
  let base := (scope.bind (header lower upper).type).total
  have param := ((sourceChart lower upper names X).natural p.val.1 CubeSub.weaken).symm
  refine PointedFamily.Based.equal param (Sigma.ext ?_ ?_)
  · exact (congrArg (fun point => base.restrict point CubeSub.weaken) param).trans
      ((base.compose earlier CubeSub.weaken CubeSub.weaken).trans
        (base.compose earlier CubeSub.weaken (Connection.diagonal d)).symm)
  · exact heq_of_eq (X.family.classify.natural p.val.2 (Connection.diagonal d)).symm

private def call : Morphism (R lower upper) (opening lower upper) :=
  name (over lower upper) (old lower upper) (startNative lower upper) (startTyped lower upper)
    (Morphism.id _) (genericClock lower upper) (genericClock_end lower upper false)
    (Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl))

private theorem call_chart (X : Model (ends lower upper)) :
    ((call lower upper).map X).thenMap (motiveChart lower upper names found X) =
      (sourceChart lower upper names X).thenMap found.selected.arguments.identity := by
  apply Map.equal_of_apply_eq
  intro d point
  let lexical := (sourceChart lower upper names X).apply point
  let selected := found.selected.arguments.identity.apply lexical
  have same := found.selected.arguments.parameter_at lexical
  refine PointedFamily.Based.equal same.symm (Sigma.ext ?_ ?_)
  · exact (congrArg (fun base => (scope.bind (header lower upper).type).total.restrict base CubeSub.weaken)
      same.symm).trans selected.along.symm
  · exact heq_of_eq ((congrArg (fun line => line.value point) (source_line lower upper names found X)).trans
      (found.selected.arguments_whole lexical).symm)

section MovingEndpoint

private abbrev upperRead := (line lower upper).thenMap (endpointMorphism (W lower upper) true)
private abbrev sourceDisplay := SignatureNativeResolvedCodeIdentityPathGeometry.display lower upper

def movingDisplay : Endpoint (opening lower upper) :=
  reindex (sourceDisplay lower upper) (upperRead lower upper)

def movingMotion : Motions (movingDisplay lower upper) :=
  reindexMotions (sourceDisplay lower upper) (upperRead lower upper)
    (SignatureNativeResolvedCodeIdentityPathGeometry.motion lower upper)

def movingMatching : EndpointSupport (Q lower upper) (movingDisplay lower upper) :=
  reindexSupport (upperRead lower upper) (sourceDisplay lower upper) (openingSupported lower upper)
    (cylinderSupported lower upper) (SignatureNativeResolvedCodeIdentityPathGeometry.displaySupport lower upper)

private theorem chart_moving (X : Model (ends lower upper)) :
    ((movingDisplay lower upper).family X).classify =
      (motiveChart lower upper names found X).thenMap (endpointCode found) :=
  (classify_reindex X.family ((upperRead lower upper).map X)).trans
    (Map.equal_of_apply_eq fun p => (X.family.classify.natural p.val.2 (CubeSub.close true)).symm)

variable (atMotive : motive = .variable 1)

/-- Derive the actual motive and its chosen family on the supported
    common resolution. Neither the resolution arity nor the motive
    opening carries a generation derivation. -/
def geometry : Geometry (P := Q lower upper) found where
  input := R lower upper
  inputSupported := resolvedSupported lower upper
  sourceChart := sourceChart lower upper names
  opened := opening lower upper
  openedSupported := openingSupported lower upper
  motiveChart := motiveChart lower upper names found
  call := call lower upper
  call_reads := call_chart lower upper names found
  prior := prior lower upper
  prior_reads _ := rfl
  refl := refl lower upper
  contraction := contract lower upper
  contraction_lower := contraction_false _ _ _ _
  contraction_upper := contraction_true _ _ _ _
  contraction_reads := chart_contract lower upper names found
  display := movingDisplay lower upper
  motion := movingMotion lower upper
  matching := movingMatching lower upper
  chosen X := (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg Russell.decodeFibrant ((congrArg (motiveChart lower upper names found X).thenMap
      (endpoint_code_of_source found atMotive)).trans (chart_moving lower upper names found X).symm)).trans
        (Russell.decodeFibrant_classify _))

private abbrev preparedLift (X : Model (ends lower upper)) :=
  found.fixed.premises.data.family.family.realizedLift (motiveChart lower upper names found X)
    (congrArg Fibrant.family ((geometry lower upper names found atMotive).chosen X))

private theorem preparedFits (X : Model (ends lower upper)) {d : Nat} (p : ((R lower upper).space X).At d) :
    found.fixed.premises.data.family.family.projection.apply (found.fixed.premises.data.method.apply ((sourceChart lower upper names X).apply p)) =
      (motiveChart lower upper names found X).apply (((refl lower upper).map X).apply p) :=
  (found.fixed.premises.data.method_at ((sourceChart lower upper names X).apply p)).trans
    (congrArg (fun m => m.apply p) (refl_chart lower upper names found X)).symm

/-- Name the exact prepared lexical method in the actual displayed
    reflexivity fibre before testing its strict model-action laws. -/
def preparedMap (X : Model (ends lower upper)) :
    Map ((R lower upper).space X) ((movingDisplay lower upper).family X).family.total :=
  liftMap (preparedLift lower upper names found atMotive X) ((refl lower upper).map X)
    ((sourceChart lower upper names X).thenMap found.fixed.premises.data.method) (preparedFits lower upper names found X)

abbrev motiveTotal := SignatureNativeSupportedCodeJ.motiveTotal (geometry lower upper names found atMotive)

/-- The remaining two tests concern the actual prepared method under
    strict old model arrows and under their complete path motion. -/
structure MethodLaws : Prop where
  natural : ∀ {X Y : Model (ends lower upper)} (f : (Q lower upper).models.Hom X Y),
    (preparedMap lower upper names found atMotive X).thenMap ((motiveTotal lower upper names found atMotive).change f) =
      ((R lower upper).change f).thenMap (preparedMap lower upper names found atMotive Y)
  preserves : ∀ {X Y : Model (ends lower upper)} (f : (Q lower upper).models.Hom X Y),
    (preparedMap lower upper names found atMotive ((Q lower upper).paths f).apex).thenMap
      ((motiveTotal lower upper names found atMotive).motion f) =
      ((R lower upper).motion f).thenMap
        (PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths.applyPaths
          (preparedMap lower upper names found atMotive Y))

variable (laws : MethodLaws lower upper names found atMotive)

def preparedMethod : Method (geometry lower upper names found atMotive) where
  value := ⟨preparedMap lower upper names found atMotive, laws.natural, laws.preserves⟩
  over := Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    (preparedLift lower upper names found atMotive X).lift_parameter _ _
      (preparedFits lower upper names found X (p := point)))
  reads X := Map.equal_of_apply_eq fun point =>
    (preparedLift lower upper names found atMotive X).lift_value _ _
      (preparedFits lower upper names found X (p := point))

abbrev execution := SignatureNativeSupportedCodeJ.roof (geometry lower upper names found atMotive)
  (preparedMethod lower upper names found atMotive laws)

/-- Return the checked J computation through the original uniform
    common resolution to its written lexical arguments. -/
def returnRoof : Roof (bound lower upper).input
    (SignatureNativeSupportedCodeJ.resultTotal (geometry lower upper names found atMotive)) :=
  ⟨extend (resolvedArguments lower upper) (execution lower upper names found atMotive laws).resolution,
    (execution lower upper names found atMotive laws).read⟩

def returnSupported : (Q lower upper).Supported (returnRoof lower upper names found atMotive laws).resolution.arity :=
  SignatureNativeSupportedCodeJ.resolutionSupported (geometry lower upper names found atMotive)
    (preparedMethod lower upper names found atMotive laws)

abbrev returnSelection (X : Model (ends lower upper)) :=
  (select lower upper X.old).thenMap (SignatureNativeSupportedCodeJ.selection
    (geometry lower upper names found atMotive) (preparedMethod lower upper names found atMotive laws) X)

theorem returnSelection_over (X : Model (ends lower upper)) :
    (returnSelection lower upper names found atMotive laws X).thenMap
      ((returnRoof lower upper names found atMotive laws).resolution.toArgument.map X) = Map.identityMap _ := by
  change (select lower upper X.old).thenMap
    (((SignatureNativeSupportedCodeJ.selection (geometry lower upper names found atMotive)
      (preparedMethod lower upper names found atMotive laws) X).thenMap
      ((execution lower upper names found atMotive laws).resolution.toArgument.map X)).thenMap
        ((resolvedArguments lower upper).toArgument.map X)) = _
  exact (congrArg (fun map => (select lower upper X.old).thenMap
    (map.thenMap ((resolvedArguments lower upper).toArgument.map X)))
      (SignatureNativeSupportedCodeJ.selection_over (geometry lower upper names found atMotive)
        (preparedMethod lower upper names found atMotive laws) X)).trans (select_over lower upper X.old)

abbrev returnRead (X : Model (ends lower upper)) :=
  SignatureNativeSupportedCodeJ.read (geometry lower upper names found atMotive)
    (preparedMethod lower upper names found atMotive laws) X

/-- Every complete filler reads a result over the original earlier
    argument after erasing the new proof binder. -/
theorem return_old_base (X : Model (ends lower upper)) :
    (returnRead lower upper names found atMotive laws X).thenMap
      ((Russell.decodeFibrant (jCode found)).family.projection.thenMap (baseProjection (scope := scope) (header lower upper).type)) =
      ((returnRoof lower upper names found atMotive laws).resolution.toArgument.map X).thenMap (site.chart X.old) := by
  let erase := baseProjection (scope := scope) (header lower upper).type
  let prior := (execution lower upper names found atMotive laws).resolution.toArgument.map X
  change (((returnRead lower upper names found atMotive laws X).thenMap
    (Russell.decodeFibrant (jCode found)).family.projection).thenMap erase) = _
  exact (congrArg (fun map => map.thenMap erase)
    (SignatureNativeSupportedCodeJ.read_base (geometry lower upper names found atMotive)
      (preparedMethod lower upper names found atMotive laws) X)).trans
    (congrArg prior.thenMap (source_old lower upper names X))

/-- The selected return over the original written arguments is the
    complete original lexical J member. -/
theorem return_reads (X : Model (ends lower upper)) :
    (returnSelection lower upper names found atMotive laws X).thenMap (returnRead lower upper names found atMotive laws X) =
      ((bound lower upper).chart X).thenMap (jMember found).term.name :=
  (congrArg (select lower upper X.old).thenMap
    (SignatureNativeSupportedCodeJ.selected_read (geometry lower upper names found atMotive)
      (preparedMethod lower upper names found atMotive laws) X)).trans
    (congrArg (fun chart => chart.thenMap (jMember found).term.name) (selected_chart lower upper names X))

theorem return_evaluates (X : Model (ends lower upper)) :
    (evaluateLocalized X).map (returnRoof lower upper names found atMotive laws).localizedMap =
      Carrier.graph ((returnSelection lower upper names found atMotive laws X).thenMap
        ((returnRoof lower upper names found atMotive laws).read.map X)) :=
  evaluate_section (returnRoof lower upper names found atMotive laws) X
    (returnSelection lower upper names found atMotive laws X) (returnSelection_over lower upper names found atMotive laws X)

end MovingEndpoint

end
end NatCubical.Glue.Sections.SignatureNativeSupportedResolvedCodeJ
