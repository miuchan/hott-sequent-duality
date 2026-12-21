import CubicalSignatureNativePrefixBasedCodeMotiveSite
import CubicalSignatureNativePrefixResolvedMemberJ

namespace NatCubical.Glue.Sections.SignatureNativePrefixResolvedCodeJ

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixArityLimits (endpointMorphism)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixBasedCodeMotiveSite
  (Universe Center CallPath arity prior refl contract chart chart_contraction opened actual actual_chart)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixFillerArities (fillers whole upper argument argumentUniform)
open SignatureNativePrefixFillerMotiveBaseChange (selected selectedBox selected_upper)
open SignatureBasedSourceReindex (memberCoordinates universeRead kernel_output kernel_member_chart)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {U : Universe P}
  {start motive method endpoint proof : RawTerm}
  (found : Elimination host scope start motive method endpoint proof)
  (center : Center host site U start found.first)
  (meaning : Meaning host (opened center) motive) (motion : Motions meaning.endpoint)

private abbrev checked := found.fixed.premises
private abbrev data := (checked found).data

abbrev motiveTotal := total meaning.endpoint motion
private abbrev over := projection meaning.endpoint motion

variable (X : P.models.Obj)

theorem chosen_family : (data found).family.reindex (chart center X) = meaning.endpoint.family X :=
  let codeEq := (checked found).code_exact.trans
    (congrArg Term.name (Option.some.inj ((checked found).codeAt.symm.trans meaning.checked)))
  (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg (fun code => Russell.decodeFibrant ((chart center X).thenMap code)) codeEq).trans
      (meaning.decodes X).symm)

/-- Read a complete evaluated motive member into the actual lexical
    kernel family, by the Cartesian reindexing of the chosen decoder. -/
def readMotive : FamilyMap (meaning.endpoint.family X).family.projection (data found).family.family.projection
    (chart center X) :=
  (data found).family.family.realizedMap (chart center X) (congrArg Fibrant.family (chosen_family found center meaning X))

private theorem realizesKan {A D : Context.{u}} (old : Fibrant.{u+1,u} D) (name : Map A D)
    {chosen : Fibrant.{u+1,u} A} (fits : old.reindex name = chosen) :
    (old.family.realizedMap name (congrArg Fibrant.family fits)).Preserves chosen.kan old.kan := by
  cases fits
  exact (old.family.reindexLift name).liftKan_preserves old.kan

theorem readMotive_preserves :
    (readMotive found center meaning X).Preserves (meaning.endpoint.family X).kan (data found).family.kan :=
  realizesKan (data found).family (chart center X) (chosen_family found center meaning X)

/-- An originally interpreted method may take values in any decoded
    motive. Its complete actual lexical value must agree with preparation. -/
structure Method where
  value : Morphism site.input (motiveTotal found center meaning motion)
  over : value.thenMap (over found center meaning motion) = refl center
  reads : ∀ X, (value.map X).thenMap (readMotive found center meaning X).value =
    (site.chart X).thenMap (data found).method

variable (methodRead : Method found center meaning motion)

private abbrev cap := (prior center).thenMap methodRead.value

private theorem starts :
    (cap found center meaning motion methodRead).thenMap (over found center meaning motion) =
      (contract center).thenMap (endpointMorphism (arity center) false) :=
  (congrArg (prior center).thenMap methodRead.over).trans
    (SignatureNativePrefixBasedContext.contraction_false _ _ _ _).symm

abbrev resolved := fillers (over found center meaning motion) (cap found center meaning motion methodRead)
  (contract center) (starts found center meaning motion methodRead)

abbrev full := whole (over found center meaning motion) (cap found center meaning motion methodRead)
  (contract center) (starts found center meaning motion methodRead)

abbrev jValue := upper (over found center meaning motion) (cap found center meaning motion methodRead)
  (contract center) (starts found center meaning motion methodRead)

abbrev resolvedArgument := argument (over found center meaning motion) (cap found center meaning motion methodRead)
  (contract center) (starts found center meaning motion methodRead)

/-- The terminal of every complete filler lies over the original based
    argument, because the upper end of the contraction is the identity. -/
theorem jValue_over :
    (jValue found center meaning motion methodRead).thenMap (over found center meaning motion) =
      resolvedArgument found center meaning motion methodRead :=
  (SignatureNativePrefixFillerArities.upper_over _ _ _ _).trans
    ((congrArg (resolvedArgument found center meaning motion methodRead).thenMap
      (SignatureNativePrefixBasedContext.contraction_true _ _ _ _)).trans
        (Morphism.ext (funext fun _ => rfl)))

def resolvedUniform : UniformFillers (over := (argument (over found center meaning motion)
    (cap found center meaning motion methodRead) (contract center) (starts found center meaning motion methodRead)).map X)
    Cofibrations.original :=
  argumentUniform (over found center meaning motion) (cap found center meaning motion methodRead)
    (contract center) (starts found center meaning motion methodRead) X (meaning.endpoint.family X).kan

def selectedAt : Map ((arity center).space X) ((resolved found center meaning motion methodRead).space X) :=
  selected (over found center meaning motion) (cap found center meaning motion methodRead)
    (contract center) (starts found center meaning motion methodRead) X (meaning.endpoint.family X).kan

private theorem box_reads {d : Nat} (point : ((arity center).space X).At d) :
    (readMotive found center meaning X).mapBox (selectedBox (over found center meaning motion)
      (cap found center meaning motion methodRead) (contract center)
      (starts found center meaning motion methodRead) X point) =
        (data found).decoded.motive.box ((chart center X).apply point) := by
  apply Box.ext_components
  · exact chart_contraction center X point
  · rfl
  · exact congrArg (fun map => map.apply (((prior center).map X).apply point)) (methodRead.reads X)
  · intro e sub _ visible
    exact (Extent.empty_elim visible).elim

/-- Read the entire selected fill. The original kernel box is recovered
    literally, so its chosen operation gives the actual whole J computation. -/
theorem selected_whole {d : Nat} (point : ((arity center).space X).At d) :
    (readMotive found center meaning X).value.apply
      (((full found center meaning motion methodRead).map X).apply
        ((selectedAt found center meaning motion X methodRead).apply point)) =
      (data found).decoded.motive.filler ((chart center X).apply point) := by
  let box := selectedBox (over found center meaning motion) (cap found center meaning motion methodRead)
    (contract center) (starts found center meaning motion methodRead) X point
  exact (FamilyMap.Preserves.filling (readMotive found center meaning X) (readMotive_preserves found center meaning X)
    (fun _ => ⟨.literal 0 false, rfl⟩) box (Extent.empty_allowed d)).trans
      ((data found).family.kan.cchmFilling.fill_equal (box_reads found center meaning motion X methodRead point) _ _)

theorem selected_value {d : Nat} (point : ((arity center).space X).At d) :
    (readMotive found center meaning X).value.apply
      (((jValue found center meaning motion methodRead).map X).apply
        ((selectedAt found center meaning motion X methodRead).apply point)) =
      (data found).decoded.motive.eliminate ((chart center X).apply point) := by
  let line := ((full found center meaning motion methodRead).map X).apply
    ((selectedAt found center meaning motion X methodRead).apply point)
  exact (((readMotive found center meaning X).value.natural line (CubeSub.close true)).symm.trans
    (congrArg (fun cube => (data found).family.family.total.restrict cube (CubeSub.close true))
      (selected_whole found center meaning motion X methodRead point))).trans
        ((data found).family.kan.cchmFilling.upper ((data found).decoded.motive.box ((chart center X).apply point))
          (Extent.empty_allowed d))

variable (path : CallPath found center)

def selectedCall : Map (site.input.space X) ((resolved found center meaning motion methodRead).space X) :=
  ((actual found center path).map X).thenMap (selectedAt found center meaning motion X methodRead)

theorem selectedCall_over :
    (selectedCall found center meaning motion X methodRead path).thenMap
      ((resolvedArgument found center meaning motion methodRead).map X) = (actual found center path).map X :=
  Map.equal_of_apply_eq fun _ => rfl

theorem selected_call_value {d : Nat} (point : (site.input.space X).At d) :
    (readMotive found center meaning X).value.apply
      (((jValue found center meaning motion methodRead).map X).apply
        ((selectedCall found center meaning motion X methodRead path).apply point)) =
      found.fixed.result.expression.compile.code.execute.apply ((site.chart X).apply point) := by
  let probe := ((actual found center path).map X).apply point
  let prior := (site.chart X).apply point
  have exactArgument := (congrArg (fun map => map.apply point) (actual_chart found center path X)).trans
    (congrArg (fun arguments => arguments.identity.apply prior) found.selected_arguments.symm)
  exact (selected_value found center meaning motion X methodRead probe).trans
    ((congrArg (data found).decoded.motive.eliminate exactArgument).trans
      (congrArg (fun map => map.apply prior) found.fixed.result.expression.compile.exactName).symm)

/-- The evaluated chosen result reads the original raw kernel output in
    the universal decoded carrier, including the actual motive payload. -/
theorem selected_observation :
    (memberCoordinates found.call.result.output).map (site.chart X).thenMap =
      some ((((selectedCall found center meaning motion X methodRead path).thenMap
        ((jValue found center meaning motion methodRead).map X)).thenMap
        (readMotive found center meaning X).value).thenMap (universeRead (data found).code)) := by
  rw [← found.fixed.same, kernel_output]
  apply congrArg some
  exact (congrArg (site.chart X).thenMap (kernel_member_chart found.fixed.result)).trans
    (Map.equal_of_apply_eq fun point => congrArg (universeRead (data found).code).apply
      (selected_call_value found center meaning motion X methodRead path point).symm)

end
end NatCubical.Glue.Sections.SignatureNativePrefixResolvedCodeJ
