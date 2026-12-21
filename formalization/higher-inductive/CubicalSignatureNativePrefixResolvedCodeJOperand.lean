import CubicalSignatureNativePrefixDecodedMemberSites
import CubicalSignatureNativePrefixResolvedCodeJ
import CubicalSignatureNativePrefixPositiveCodeProducers

namespace NatCubical.Glue.Sections.SignatureNativePrefixResolvedCodeJOperand

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pullback left right square)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center CallPath opened actual actual_chart)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixResolvedCodeJ
  (Method motiveTotal resolved resolvedArgument resolvedUniform jValue jValue_over selectedCall
    selectedCall_over selected_observation)
open SignatureNativePrefixDecodedMemberSites
  (pulledTotal pulledProjection includeTotal liftValue liftValue_over lifted_name)
open SignatureNativePrefixPositiveCodeProducers (Producer)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureLexicalChartReindex (observeMember)
open SignaturePositiveApplicationRecheck (observed_conversion)
open SignatureBasedSourceReindex (kernelMember kernel_output memberCoordinates universeRead)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {U : Universe P} {start motive method endpoint proof : RawTerm}
  (found : Elimination host scope start motive method endpoint proof)
  (center : Center host site U start found.first)
  (meaning : Meaning host (opened center) motive) (motion : Motions meaning.endpoint)
  (methodRead : Method found center meaning motion)
  (path : CallPath found center)

private abbrev atCall := actual found center path
private abbrev earlier := resolvedArgument found center meaning motion methodRead

/-- At the particular source occurrence, keep all complete fillers of
    the checked call. This is a literal base change of the filler projection. -/
abbrev input : Shape P.paths :=
  pullback (atCall found center path) (earlier found center meaning motion methodRead)

abbrev forget : Morphism (input found center meaning motion methodRead path) site.input :=
  left (atCall found center path) (earlier found center meaning motion methodRead)

abbrev filler := right (atCall found center path) (earlier found center meaning motion methodRead)

def uniform (X : P.models.Obj) :
    UniformFillers (over := (forget found center meaning motion methodRead path).map X) Cofibrations.original :=
  (resolvedUniform found center meaning motion X methodRead).pullback ((atCall found center path).map X)

private abbrev evaluated := (filler found center meaning motion methodRead path).thenMap
  (jValue found center meaning motion methodRead)

private theorem evaluates_over :
    (evaluated found center meaning motion methodRead path).thenMap (projection meaning.endpoint motion) =
      (forget found center meaning motion methodRead path).thenMap (atCall found center path) := by
  refine (congrArg (filler found center meaning motion methodRead path).thenMap
    (jValue_over found center meaning motion methodRead)).trans ?_
  exact Morphism.ext (funext fun X => (square _ _ X).symm)

/-- The computed member is a strict evaluated value of the substituted
    motive, with the complete model motion inherited by Cartesian lifting. -/
def operand : Morphism (input found center meaning motion methodRead path)
    (pulledTotal meaning.endpoint motion (atCall found center path)) :=
  liftValue meaning.endpoint motion (atCall found center path) (forget found center meaning motion methodRead path)
    (evaluated found center meaning motion methodRead path) (evaluates_over found center meaning motion methodRead path)

theorem operand_over :
    (operand found center meaning motion methodRead path).thenMap
      (pulledProjection meaning.endpoint motion (atCall found center path)) =
        forget found center meaning motion methodRead path :=
  liftValue_over _ _ _ _ _ _

private abbrev result := found.fixed.result

/-- The original lexical type and value of the checked source are the
    actual names emitted by the kernel. -/
abbrev resultCode := found.fixed.premises.data.atArguments (result found).arguments.identity
abbrev resultMember : MemberAt (resultCode found) := kernelMember (result found)

private theorem result_member :
    found.output.eraseCore = some (.member (resultCode found) (resultMember found)) := by
  change some found.call.result.output = _
  rw [← found.fixed.same, kernel_output]

private theorem names :
    resultCode found = found.selected.arguments.identity.thenMap meaning.code.name :=
  found.result_code.trans (congrArg found.selected.arguments.identity.thenMap
    (congrArg Term.name (Option.some.inj (found.fixed.premises.codeAt.symm.trans meaning.checked))))

private abbrev family := reindex meaning.endpoint (atCall found center path)

private theorem family_reads (X : P.models.Obj) :
    (Russell.decodeFibrant (resultCode found)).reindex (site.chart X) =
      (family found center meaning path).family X := by
  let sub := (atCall found center path).map X
  exact (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg Russell.decodeFibrant
      ((congrArg (site.chart X).thenMap (names found center meaning)).trans
        (congrArg (fun map => map.thenMap meaning.code.name) (actual_chart found center path X).symm))).trans
      ((Russell.decodeFibrant_reindex (((opened center).chart X).thenMap meaning.code.name) sub).symm.trans
        (congrArg (fun entry => Fibrant.reindex entry sub) (meaning.decodes X).symm)))

private def lexicalDisplay (X : P.models.Obj) :
    FamilyMap ((family found center meaning path).family X).family.projection
      (Russell.decodeFibrant (resultCode found)).family.projection (site.chart X) :=
  (Russell.decodeFibrant (resultCode found)).family.realizedMap (site.chart X)
    (congrArg Fibrant.family (family_reads found center meaning path X))

private theorem lexicalDisplay_names (X : P.models.Obj) :
    (lexicalDisplay found center meaning path X).value.thenMap (universeRead (resultCode found)) =
      (Russell.classifyTotal ((family found center meaning path).family X)).value :=
  (congrArg (lexicalDisplay found center meaning path X).value.thenMap (classify_decoded (resultCode found)).symm).trans
    (ambient_universal _ _ _ (family_reads found center meaning path X))

/-- The operand can be read into its own actual decoded lexical binder,
    even when its motive is outside the active native carrier. -/
def read (X : P.models.Obj) :
    Map ((input found center meaning motion methodRead path).space X)
      (Russell.decodeFibrant (resultCode found)).family.total :=
  ((operand found center meaning motion methodRead path).map X).thenMap (lexicalDisplay found center meaning path X).value

/-- The lexical result retains the original parameter over the entire
filler resolution, as well as on the selected kernel representative. -/
theorem read_base (X : P.models.Obj) :
    (read found center meaning motion methodRead path X).thenMap (Russell.decodeFibrant (resultCode found)).family.projection =
      ((forget found center meaning motion methodRead path).map X).thenMap (site.chart X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let value := ((operand found center meaning motion methodRead path).map X).apply point
  exact ((lexicalDisplay found center meaning path X).over value).trans
    (congrArg (site.chart X).apply (congrArg (fun map => (map.map X).apply point)
      (operand_over found center meaning motion methodRead path)))

/-- Selection at a fixed model retains exactly the original chosen
    whole fill, lifted to the occurrence's own arity. -/
def select (X : P.models.Obj) : Map (site.input.space X) ((input found center meaning motion methodRead path).space X) where
  apply point := ⟨(point, (selectedCall found center meaning motion X methodRead path).apply point),
    congrArg (fun map => map.apply point) (selectedCall_over found center meaning motion X methodRead path)⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((selectedCall found center meaning motion X methodRead path).natural point sub))

private theorem selected_names (X : P.models.Obj) :
    ((select found center meaning motion methodRead path X).thenMap
      (read found center meaning motion methodRead path X)).thenMap (universeRead (resultCode found)) =
      (site.chart X).thenMap ((resultMember found).term.name.thenMap (universeRead (resultCode found))) := by
  rw [read]
  calc
    _ = (select found center meaning motion methodRead path X).thenMap
        (((operand found center meaning motion methodRead path).map X).thenMap
          (Russell.classifyTotal ((family found center meaning path).family X)).value) :=
      congrArg (fun map => (select found center meaning motion methodRead path X).thenMap
        (((operand found center meaning motion methodRead path).map X).thenMap map))
        (lexicalDisplay_names found center meaning path X)
    _ = (select found center meaning motion methodRead path X).thenMap
        (((evaluated found center meaning motion methodRead path).map X).thenMap
          (Russell.classifyTotal (meaning.endpoint.family X)).value) :=
      congrArg (select found center meaning motion methodRead path X).thenMap
        (lifted_name _ _ _ _ _ _ X)
    _ = (site.chart X).thenMap ((resultMember found).term.name.thenMap (universeRead (resultCode found))) := by
      have observed := selected_observation found center meaning motion X methodRead path
      have readsMotive :
          (SignatureNativePrefixResolvedCodeJ.readMotive found center meaning X).value.thenMap
            (universeRead found.fixed.premises.data.code) =
          (Russell.classifyTotal (meaning.endpoint.family X)).value :=
        (congrArg (SignatureNativePrefixResolvedCodeJ.readMotive found center meaning X).value.thenMap
          (classify_decoded found.fixed.premises.data.code).symm).trans
          (ambient_universal _ _ _ (SignatureNativePrefixResolvedCodeJ.chosen_family found center meaning X))
      rw [← found.fixed.same, kernel_output] at observed
      change some _ = some _ at observed
      rw [← readsMotive]
      exact (Option.some.inj observed).symm

/-- Both full lexical coordinates read the original raw J result after
    selecting its original filler. -/
theorem selected_read (X : P.models.Obj) :
    (select found center meaning motion methodRead path X).thenMap (read found center meaning motion methodRead path X) =
      (site.chart X).thenMap (resultMember found).term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  let value := (select found center meaning motion methodRead path X).apply point
  let evaluatedValue := (operand found center meaning motion methodRead path).map X
  apply (Russell.decoded.reindexLift (resultCode found)).ext
  · exact ((lexicalDisplay found center meaning path X).over (evaluatedValue.apply value)).trans
      ((congrArg (site.chart X).apply (congrArg (fun map => (map.map X).apply value)
        (operand_over found center meaning motion methodRead path))).trans
        ((resultMember found).atParameter ((site.chart X).apply point)).symm)
  · exact congrArg (fun map => map.apply point) (selected_names found center meaning motion methodRead path X)

section Positive

private abbrev current : Term scope.total russellUniverse.{u} := Term.named (resultCode found)

variable {function : RawTerm} (producer : Producer host scope function)
  (domainFits : producer.change.thenMap producer.domain.name = (current found).name)
  {chosen : MemberAt (current found).name} (conversion : host.identity.member (resultMember found) = some chosen)

include conversion in
private theorem chosen_name :
    chosen.term.name = (resultMember found).term.name := by
  have observed := observed_conversion host.identity conversion
  apply Map.equal_of_apply_eq
  intro d point
  apply (Russell.decoded.reindexLift (resultCode found)).ext
  · exact (chosen.atParameter point).trans ((resultMember found).atParameter point).symm
  · exact congrArg (fun map => map.apply point) observed

include conversion in
/-- A subsequent positive cut reads the same historical producer at the
    original chosen kernel argument. Its generic code can be dependent. -/
theorem positive_selected (X : P.models.Obj) :
    RawTerm.code host scope (.positiveApply function (.codeJ start motive method endpoint proof)) =
      some (producer.resultCode (current found) domainFits chosen) ∧
    ((select found center meaning motion methodRead path X).thenMap
      (read found center meaning motion methodRead path X)).thenMap
        (producer.genericCode (current found) domainFits).name =
      (site.chart X).thenMap (producer.resultCode (current found) domainFits chosen).name := by
  exact ⟨producer.result_checked (current found) domainFits chosen found.checks (result_member found) conversion,
    (congrArg (fun map => map.thenMap (producer.genericCode (current found) domainFits).name)
      (selected_read found center meaning motion methodRead path X)).trans
      (congrArg (site.chart X).thenMap
        ((congrArg (fun map : Map scope.total (Russell.decodeFibrant (resultCode found)).family.total =>
          map.thenMap (producer.genericCode (current found) domainFits).name)
          (chosen_name found conversion).symm).trans
          (producer.specializes (current found) domainFits chosen).symm))⟩

variable (body : Endpoint (pulledTotal meaning.endpoint motion (atCall found center path)))
  (bodyMotion : Motions body)

/-- The evaluated body itself is pulled along the actual operand on the
    whole decorated arity. The body contributes its original full motion. -/
abbrev applyBody := reindex body (operand found center meaning motion methodRead path)

def applyMotions : Motions (applyBody found center meaning motion methodRead path body) :=
  reindexMotions body (operand found center meaning motion methodRead path) bodyMotion

variable (reads : ∀ X, (body.family X).classify =
  (lexicalDisplay found center meaning path X).value.thenMap (producer.genericCode (current found) domainFits).name)

include reads conversion in
/-- At the selected fill, the interpreted dependent result has exactly
    the chosen decoder of the original checked enclosing application. -/
theorem positive_family (X : P.models.Obj) :
    ((applyBody found center meaning motion methodRead path body).family X).reindex
      (select found center meaning motion methodRead path X) =
      Russell.decodeFibrant ((site.chart X).thenMap (producer.resultCode (current found) domainFits chosen).name) := by
  let output := ((applyBody found center meaning motion methodRead path body).family X).reindex
    (select found center meaning motion methodRead path X)
  have naming : output.classify = (site.chart X).thenMap
      (producer.resultCode (current found) domainFits chosen).name :=
    (SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
      ((congrArg (select found center meaning motion methodRead path X).thenMap
        ((SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
          (congrArg ((operand found center meaning motion methodRead path).map X).thenMap (reads X)))).trans
        (positive_selected found center meaning motion methodRead path producer domainFits conversion X).2)
  exact (Russell.decodeFibrant_classify output).symm.trans (congrArg Russell.decodeFibrant naming)

end Positive

end
end NatCubical.Glue.Sections.SignatureNativePrefixResolvedCodeJOperand
