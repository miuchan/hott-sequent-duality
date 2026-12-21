import CubicalSignatureNativePrefixRawCodeElimination
import CubicalSignatureNativePrefixResolvedBeta
import CubicalSignatureNativePrefixMemberIdentitySemantics
import CubicalSignatureKaposiKovacsDisplayedConstantMotiveBetaChart

namespace NatCubical.Glue.Sections.SignatureNativePrefixMovingCodeBeta

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context Binder)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism constantMorphism)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center arity opened refl chart chart_reflexivity)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixRawCodeElimination (Computation)
open SignatureNativePrefixFillerMotiveBaseChange (selected selectedBox selected_argument)
open SignatureBasedSourceReindex (universeRead)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureNativePrefixMemberJSource.BasedRead (lexical_method_chart)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {U : Universe P} {start motive method : RawTerm}
  (source : Computation host scope start motive method)
  (center : Center host site U start source.point)
  (meaning : Meaning host (opened center) motive) (motion : Motions meaning.endpoint)

private abbrev data := source.based.data
private abbrev over := projection meaning.endpoint motion

/-- Interpret the actual host motive in the already opened native code
    chart. The equality keeps the chosen decoder operations. -/
theorem chosen_family (X : P.models.Obj) : (data source).family.reindex (chart center X) = meaning.endpoint.family X :=
  let code := source.based.code_exact.trans (congrArg SignatureSurface.Term.name
    (Option.some.inj (source.based.codeAt.symm.trans meaning.checked)))
  (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg (fun name => Russell.decodeFibrant ((chart center X).thenMap name)) code).trans
      (meaning.decodes X).symm)

def readMotive (X : P.models.Obj) :
    FamilyMap (meaning.endpoint.family X).family.projection (data source).family.family.projection (chart center X) :=
  (data source).family.family.realizedMap (chart center X) (congrArg Fibrant.family (chosen_family source center meaning X))

private theorem respectsKan {A D : Context.{u}} (old : Fibrant.{u+1,u} D) (name : Map A D)
    {next : Fibrant.{u+1,u} A} (agrees : old.reindex name = next) :
    (old.family.realizedMap name (congrArg Fibrant.family agrees)).Preserves next.kan old.kan := by
  cases agrees
  exact (old.reindex_preserves name)

theorem readMotive_kan (X : P.models.Obj) :
    (readMotive source center meaning X).Preserves (meaning.endpoint.family X).kan (data source).family.kan :=
  respectsKan _ _ (chosen_family source center meaning X)

private theorem readMotive_observation (X : P.models.Obj) :
    (readMotive source center meaning X).value.thenMap (universeRead (data source).code) =
      (Russell.classifyTotal (meaning.endpoint.family X)).value :=
  (congrArg (readMotive source center meaning X).value.thenMap (classify_decoded (data source).code).symm).trans
    (ambient_universal _ _ _ (chosen_family source center meaning X))

variable (methodRead : ValueRead motion host site method) (atRefl : methodRead.index = refl center)

include atRefl in
/-- The native method is the actual recursively read child, at its real
    reflexive opening. Its lexical prepared value is uniquely determined. -/
theorem readMethod (X : P.models.Obj) :
    (methodRead.native.map X).thenMap (readMotive source center meaning X).value =
      (site.chart X).thenMap (data source).method := by
  have methodChecked := Option.bind_eq_some_iff.mpr ⟨methodRead.lexical, methodRead.checked, methodRead.erased⟩
  have lexical := lexical_method_chart source.based (Option.some.inj (source.based.methodAt.symm.trans methodChecked))
  apply Map.equal_of_apply_eq
  intro d point
  apply (Russell.classifyLift (data source).family).ext
  · let native := (methodRead.native.map X).apply point
    have openedAt := congrArg (fun map => (map.map X).apply point) atRefl
    have reflexivity := congrArg (fun map => map.apply point) (chart_reflexivity center X)
    exact ((readMotive source center meaning X).over native).trans
      ((congrArg (chart center X).apply openedAt).trans
        (reflexivity.trans ((data source).method_at ((site.chart X).apply point)).symm))
  · have observed := (congrArg ((methodRead.native.map X).thenMap (readMotive source center meaning X).value).thenMap
        (classify_decoded (data source).code)).trans
      ((congrArg (methodRead.native.map X).thenMap (readMotive_observation source center meaning X)).trans
        ((methodRead.observes X).symm.trans ((congrArg (site.chart X).thenMap lexical).trans
          (congrArg ((site.chart X).thenMap (data source).method).thenMap
            (classify_decoded (data source).code).symm))))
    exact congrArg (fun map => map.apply point) observed

private abbrev trace := (refl center).thenMap (constantMorphism (arity center))

include atRefl in
private theorem starts : methodRead.native.thenMap (over source center meaning motion) =
    (trace source center).thenMap (endpointMorphism (arity center) false) :=
  atRefl.trans ((Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    restrict_weaken_close ((arity center).space X) ((refl center).map X |>.apply point) false)).symm)

include atRefl

/-- Retain all actual fillings of the original reflexive method box. -/
abbrev input := SignatureNativePrefixResolvedBeta.Resolved (over source center meaning motion) (refl center) methodRead.native atRefl

abbrev forget := SignatureNativePrefixResolvedBeta.oldArgument (over source center meaning motion) (refl center) methodRead.native atRefl

abbrev whole := SignatureNativePrefixResolvedBeta.wholeBeta (over source center meaning motion) (refl center) methodRead.native atRefl

/-- Both actual faces are maps of evaluated shapes on the same refined
    arity and commute with the entire model motion. -/
theorem whole_face (side : Bool) :
    (whole source center meaning motion methodRead atRefl).thenMap (endpointMorphism (total meaning.endpoint motion) side) =
      SignatureNativePrefixResolvedBeta.ends (over source center meaning motion) (refl center) methodRead.native atRefl side :=
  SignatureNativePrefixResolvedBeta.wholeBeta_face _ _ _ _ side

variable (X : P.models.Obj)

/-- The actual Kan operation selects the canonical beta witness at each
    chosen model and commutes with all exterior cubical substitutions. -/
def atModel : Map (site.input.space X) ((input source center meaning motion methodRead atRefl).space X) :=
  selected (over source center meaning motion) methodRead.native (trace source center) (starts source center meaning motion methodRead atRefl)
    X (meaning.endpoint.family X).kan

theorem atModel_over :
    (atModel source center meaning motion methodRead atRefl X).thenMap ((forget source center meaning motion methodRead atRefl).map X) =
      Map.identityMap _ :=
  selected_argument _ _ _ _ _ _

include atRefl in
private theorem box_reads {d : Nat} (point : (site.input.space X).At d) :
    (readMotive source center meaning X).mapBox (selectedBox (over source center meaning motion) methodRead.native (trace source center)
      (starts source center meaning motion methodRead atRefl) X point) =
      (data source).decoded.motive.box ((Binder.codes source.point.name).refl.apply ((site.chart X).apply point)) := by
  apply Box.ext_components
  · change (chart center X).apply (((arity center).space X).restrict ((refl center).map X |>.apply point) CubeSub.weaken) = _
    rw [← (chart center X).natural]
    have opened := congrArg (fun map => map.apply point) (chart_reflexivity center X)
    exact (congrArg (fun value => (Binder.codes source.point.name).scope.restrict value CubeSub.weaken) opened).trans
      (((Binder.codes source.point.name).pointed.contraction_refl ((site.chart X).apply point)).symm)
  · rfl
  · exact congrArg (fun map => map.apply point) (readMethod source center meaning motion methodRead atRefl X)
  · intro e sub _ active
    exact (Extent.empty_elim active).elim

/-- Read the entire chosen reversed fill into the actual original decoded
    motive. No equation comparing proposed upper values is needed. -/
theorem chosen_whole {d : Nat} (point : (site.input.space X).At d) :
    (readMotive source center meaning X).value.apply
      (((whole source center meaning motion methodRead atRefl).map X).apply
        ((atModel source center meaning motion methodRead atRefl X).apply point)) =
      (data source).decoded.motive.beta ((site.chart X).apply point) := by
  let native := selectedBox (over source center meaning motion) methodRead.native (trace source center)
    (starts source center meaning motion methodRead atRefl) X point
  let fill := (meaning.endpoint.family X).kan.cchmFilling.fill native (Extent.empty_allowed d)
  let read := readMotive source center meaning X
  have selectedFill := (FamilyMap.Preserves.filling read (readMotive_kan source center meaning X)
      (fun _ => ⟨.literal 0 false, rfl⟩) native (Extent.empty_allowed d)).trans
    ((data source).family.kan.cchmFilling.fill_equal
      (box_reads source center meaning motion methodRead atRefl X point) (Extent.empty_allowed d) (Extent.empty_allowed d))
  change read.value.apply ((meaning.endpoint.family X).family.total.restrict fill (reverseLineSub d)) = _
  exact (read.value.natural fill (reverseLineSub d)).symm.trans
    (congrArg (fun cube => (data source).family.family.total.restrict cube (reverseLineSub d)) selectedFill)

/-- The entire moving beta cube agrees with the chosen compact computation
    actually emitted at the raw beta root. -/
theorem chosen_lexical_whole {d : Nat} (point : (site.input.space X).At d) :
    (readMotive source center meaning X).value.apply
      (((whole source center meaning motion methodRead atRefl).map X).apply
        ((atModel source center meaning motion methodRead atRefl X).apply point)) =
      (data source).betaLineValue ((data source).computation.apply ((site.chart X).apply point)) :=
  (chosen_whole source center meaning motion methodRead atRefl X point).trans
    ((data source).computation_line ((site.chart X).apply point)).symm

/-- Over a strict choice of the already determined canonical fills, the
    written beta has a strict whole evaluated line on the original arity. -/
structure KernelSelection where
  select : Morphism site.input (input source center meaning motion methodRead atRefl)
  exactAt : ∀ X, select.map X = atModel source center meaning motion methodRead atRefl X

variable (selection : KernelSelection source center meaning motion methodRead atRefl)

def evaluatedWhole : Morphism site.input (pathShape (total meaning.endpoint motion)) :=
  selection.select.thenMap (whole source center meaning motion methodRead atRefl)

theorem evaluatedWhole_reads {d : Nat} (point : (site.input.space X).At d) :
    (readMotive source center meaning X).value.apply
      (((evaluatedWhole source center meaning motion methodRead atRefl selection).map X).apply point) =
      (data source).betaLineValue ((data source).computation.apply ((site.chart X).apply point)) := by
  change (readMotive source center meaning X).value.apply
    (((whole source center meaning motion methodRead atRefl).map X).apply ((selection.select.map X).apply point)) = _
  rw [selection.exactAt X]
  exact chosen_lexical_whole source center meaning motion methodRead atRefl X point

section Compact

open SignatureNativePrefixArityLimits (pathMorphism lift)
open SignatureNativePrefixRelativeIdentityRequests (prescribed observe)
open SignatureNativePrefixMemberIdentitySemantics (evaluated line presentation proofLine)
open SignatureNativePrefixDisplayPresentation.Presentation (pack)
open SignatureKaposiKovacsDisplayedPathOverChange (reindex_fibrant encoded_reindex_coordinates)
open SignatureLexicalChartReindex (observeMember)
open SignatureSurface (SectionAt)

private abbrev nativeEnds (side : Bool) := selection.select.thenMap
  (SignatureNativePrefixResolvedBeta.ends (over source center meaning motion) (refl center) methodRead.native atRefl side)

private theorem select_over :
    selection.select.thenMap (forget source center meaning motion methodRead atRefl) = Morphism.id site.input := by
  apply Morphism.ext
  funext X
  exact (congrArg (fun map => map.thenMap ((forget source center meaning motion methodRead atRefl).map X))
    (selection.exactAt X)).trans (atModel_over source center meaning motion methodRead atRefl X)

include selection in
private theorem ends_over (side : Bool) :
    (nativeEnds source center meaning motion methodRead atRefl selection side).thenMap
      (over source center meaning motion) = refl center :=
  (congrArg selection.select.thenMap
    (SignatureNativePrefixResolvedBeta.ends_over (over source center meaning motion) (refl center) methodRead.native atRefl side)).trans
      (congrArg (fun move => move.thenMap (refl center))
        (select_over source center meaning motion methodRead atRefl selection))

private theorem evaluated_face (side : Bool) :
    (evaluatedWhole source center meaning motion methodRead atRefl selection).thenMap
      (endpointMorphism (total meaning.endpoint motion) side) =
        nativeEnds source center meaning motion methodRead atRefl selection side :=
  congrArg selection.select.thenMap (whole_face source center meaning motion methodRead atRefl side)

private theorem evaluated_index :
    (evaluatedWhole source center meaning motion methodRead atRefl selection).thenMap
      (pathMorphism (over source center meaning motion)) =
        (refl center).thenMap (constantMorphism (arity center)) :=
  (congrArg selection.select.thenMap
    (SignatureNativePrefixResolvedBeta.wholeBeta_index (over source center meaning motion) (refl center)
      methodRead.native atRefl)).trans
    (congrArg (fun move => (move.thenMap (refl center)).thenMap (constantMorphism (arity center)))
      (select_over source center meaning motion methodRead atRefl selection))

private abbrev oldLine := (data source).decoded.motive.betaLine
private abbrev newLine (X : P.models.Obj) :=
  line (evaluated meaning motion) (refl center) (nativeEnds source center meaning motion methodRead atRefl selection)
    (ends_over source center meaning motion methodRead atRefl selection) X

private theorem line_base {d : Nat} (point : (site.input.space X).At d) :
    (chart center X).apply ((newLine source center meaning motion methodRead atRefl selection X).line point) =
      (oldLine source).line ((site.chart X).apply point) :=
  ((chart center X).natural ((refl center).map X |>.apply point) CubeSub.weaken).symm.trans
    (congrArg (fun value => (Binder.codes source.point.name).scope.restrict value CubeSub.weaken)
      (congrArg (fun map => map.apply point) (chart_reflexivity center X)))

private theorem line_ends {d : Nat} (point : (site.input.space X).At d) (side : Bool) :
    (readMotive source center meaning X).value.apply
        (((newLine source center meaning motion methodRead atRefl selection X).endpoint side).apply point) =
      ((oldLine source).endpoint side).apply ((site.chart X).apply point) := by
  let moved := ((evaluatedWhole source center meaning motion methodRead atRefl selection).map X).apply point
  have actual := congrArg (fun map => (map.map X).apply point)
    (evaluated_face source center meaning motion methodRead atRefl selection side)
  change (readMotive source center meaning X).value.apply
    (((nativeEnds source center meaning motion methodRead atRefl selection side).map X).apply point) = _
  refine (congrArg (readMotive source center meaning X).value.apply actual.symm).trans ?_
  refine ((readMotive source center meaning X).value.natural moved (CubeSub.close side)).symm.trans ?_
  refine (congrArg (fun cube => (data source).family.family.total.restrict cube (CubeSub.close side))
    (evaluatedWhole_reads source center meaning motion methodRead atRefl X selection point)).trans ?_
  cases side
  · exact ((data source).computation_ends ((site.chart X).apply point)).1
  · exact ((data source).computation_ends ((site.chart X).apply point)).2

/-- The actual compact result display and its strict native motion. -/
abbrev betaDisplay :=
  presentation (evaluated meaning motion) (refl center) (nativeEnds source center meaning motion methodRead atRefl selection)
    (ends_over source center meaning motion methodRead atRefl selection)

/-- The chosen compact native identity family is the literal pullback of
    the original beta code, including its chosen Kan operations. -/
theorem betaFamily (X : P.models.Obj) :
    (data source).betaFamily.reindex (site.chart X) =
      (betaDisplay source center meaning motion methodRead atRefl selection).family X :=
  reindex_fibrant (data source).family (meaning.endpoint.family X)
    (oldLine source) (newLine source center meaning motion methodRead atRefl selection X)
    (site.chart X) (chart center X) (chosen_family source center meaning X)
    (line_base source center meaning motion methodRead atRefl X selection)
    (line_ends source center meaning motion methodRead atRefl X selection)

private def relativeName :=
  lift (prescribed (over source center meaning motion) (refl center)
      (nativeEnds source center meaning motion methodRead atRefl selection)
      (ends_over source center meaning motion methodRead atRefl selection))
    (observe (over source center meaning motion)) (Morphism.id site.input)
    (evaluatedWhole source center meaning motion methodRead atRefl selection) fun X => by
      apply Map.equal_of_apply_eq
      intro d point
      apply Subtype.ext
      apply Prod.ext
      · funext side
        exact (congrArg (fun map => (map.map X).apply point)
          (evaluated_face source center meaning motion methodRead atRefl selection side.down)).symm
      · exact (congrArg (fun map => (map.map X).apply point)
          (evaluated_index source center meaning motion methodRead atRefl selection)).symm

/-- The compact name of the moving beta keeps the entire original reversed
    line and both members in the native evaluated identity family. -/
def compactValue :=
  (relativeName source center meaning motion methodRead atRefl selection).thenMap
    (betaDisplay source center meaning motion methodRead atRefl selection).pack

private theorem compact_parameter {d : Nat} (point : (site.input.space X).At d) :
    ((compactValue source center meaning motion methodRead atRefl selection).map X |>.apply point).1 = point := by
  let presentation := betaDisplay source center meaning motion methodRead atRefl selection
  let request := ((relativeName source center meaning motion methodRead atRefl selection).map X).apply point
  have proj := congrArg (fun map => map.apply request) (presentation.backward_over X)
  exact proj

private theorem compact_line {d : Nat} (point : (site.input.space X).At d) :
    ((SmallDisplayedPaths.encodeMap (meaning.endpoint.family X)
      (newLine source center meaning motion methodRead atRefl selection X)).apply
        (((compactValue source center meaning motion methodRead atRefl selection).map X).apply point)).2.value =
      ((evaluatedWhole source center meaning motion methodRead atRefl selection).map X).apply point := by
  let chart := betaDisplay source center meaning motion methodRead atRefl selection
  let request := ((relativeName source center meaning motion methodRead atRefl selection).map X).apply point
  exact congrArg (fun item => item.val.2) ((chart.read X).forward_backward request)

private def lexicalMap (X : P.models.Obj) :=
  (data source).betaFamily.family.realizedMap (site.chart X)
    (congrArg Fibrant.family (betaFamily source center meaning motion methodRead atRefl selection X))

/-- The exact compact output projects to the very term selected by the
    original code beta kernel, at every generalized parameter. -/
theorem compact_reads (X : P.models.Obj) :
    ((compactValue source center meaning motion methodRead atRefl selection).map X).thenMap
      (lexicalMap source center meaning motion methodRead atRefl selection X).value =
        (site.chart X).thenMap (data source).computation := by
  apply Map.equal_of_apply_eq
  intro d point
  let native := ((compactValue source center meaning motion methodRead atRefl selection).map X).apply point
  let project := lexicalMap source center meaning motion methodRead atRefl selection X
  let actual := project.value.apply native
  let expected := (data source).computation.apply ((site.chart X).apply point)
  let encode := SmallDisplayedPaths.encodeMap (data source).family (oldLine source)
  let decode := SmallDisplayedPaths.decodeMap (data source).family (oldLine source)
  have index := (project.over native).trans
    (congrArg (site.chart X).apply (compact_parameter source center meaning motion methodRead atRefl X selection point))
  have coord := (encoded_reindex_coordinates (data source).family (meaning.endpoint.family X) (oldLine source)
    (newLine source center meaning motion methodRead atRefl selection X) (site.chart X) (chart center X)
    (chosen_family source center meaning X) (line_base source center meaning motion methodRead atRefl X selection)
    (line_ends source center meaning motion methodRead atRefl X selection) native).trans
      ((congrArg (readMotive source center meaning X).value.apply
        (compact_line source center meaning motion methodRead atRefl X selection point)).trans
        (evaluatedWhole_reads source center meaning motion methodRead atRefl X selection point))
  have encoded : encode.apply actual = encode.apply expected :=
    Sigma.ext index (PathLine.Member.heq_value index coord)
  have roundTrip (value : (data source).betaFamily.family.total.At d) : decode.apply (encode.apply value) = value :=
    Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.decode_encode value.2))
  exact (roundTrip actual).symm.trans ((congrArg decode.apply encoded).trans (roundTrip expected))

omit atRefl in
private theorem observe_transport {A : Context.{u}} {code : Map A russellUniverse.{u}} {type : Fibrant.{u+1,u} A}
    (same : Russell.decodeFibrant code = type) (member : SectionAt type) :
    observeMember (cast (congrArg SectionAt same.symm) member) =
      member.term.name.thenMap (Russell.classifyTotal type).value := by
  cases same
  exact congrArg member.term.name.thenMap (classify_decoded code).symm

/-- A strict read of the moving code beta consumes the actual raw host
    result and the compact proof determined by the selected whole fill. -/
def valueRead : ValueRead (betaDisplay source center meaning motion methodRead atRefl selection).motions host site
    (.codeBeta start motive method) where
  lexical := source.output
  checked := source.checks
  code := source.code
  member := source.member
  erased := source.erased
  native := compactValue source center meaning motion methodRead atRefl selection
  observes X := by
    have observation := (observe_transport (data source).betaCode_decodes
      (⟨⟨(data source).computation, .computation (data source) source.based.body source.based.converted⟩,
        (data source).computation_at⟩ : SectionAt (data source).betaFamily))
    refine (congrArg (site.chart X).thenMap observation).trans ?_
    exact (congrArg (fun map => map.thenMap (Russell.classifyTotal (data source).betaFamily).value)
      (compact_reads source center meaning motion methodRead atRefl selection X).symm).trans
      (congrArg ((compactValue source center meaning motion methodRead atRefl selection).map X).thenMap
        (ambient_universal _ _ _ (betaFamily source center meaning motion methodRead atRefl selection X)))

/-- The compact beta result is a section over its original checked arity. -/
theorem valueRead_section :
    (valueRead source center meaning motion methodRead atRefl selection).index = Morphism.id site.input := by
  apply Morphism.ext
  funext X
  exact Map.equal_of_apply_eq (compact_parameter source center meaning motion methodRead atRefl X selection)

end Compact

end
end NatCubical.Glue.Sections.SignatureNativePrefixMovingCodeBeta
