import CubicalSignatureNativeResolutionArrowCoherence
import CubicalSignatureNativeResolvedCodeIdentityAnchoredJ

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityFixedArrowJ

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Binder Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (bound ends header select)
open SignatureNativeResolvedCodeIdentityPathGeometry (arity resolvedArguments selectedEndpoint)
open SignatureNativeResolutionArrowCoherence (selectedChoices)
open SignatureNativeResolvedCodeIdentityAnchoredJ (anchored anchored_cap anchored_upper result result_cap)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativeCodeLinePullbacks (endpointMap)
open SignatureNativeRelativeSectionCubes (evaluate_end)

universe u

noncomputable section
set_option maxHeartbeats 2000000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  {X Y : Model (ends lower upper)} (f : Arrow X Y)

private abbrev input (model : Model (ends lower upper)) := (bound lower upper).input.space model
private abbrev current := (scope.bind (header lower upper).type).total
private abbrev change := (bound lower upper).input.change f

/-- The written J context at the target is read after the actual
    original model change. It remains fixed along the independent clock. -/
def old : Map (input lower upper X) (current lower upper) :=
  (change lower upper f).thenMap ((bound lower upper).chart Y)

abbrev upperClassifier (Y : Model (ends lower upper)) : Map ((arity lower upper).space Y) russellUniverse.{u} :=
  ((ends lower upper true).family Y.old).classify

/-- Reverse the original relative choice comparison. Its lower end is
    the actual target section and its upper end is the transported source section. -/
def choiceTrack : RelativeMapHomotopy (change lower upper f) ((resolvedArguments lower upper).toArgument.map Y) :=
  ((selectedChoices lower upper).arrow f).reverse

theorem choiceTrack_end (side : Bool) :
    ((choiceTrack lower upper f).atEnd side).value =
      if side then (selectedChoices lower upper).transported f else (selectedChoices lower upper).goal f := by
  apply Map.equal_of_apply_eq
  intro d p
  refine (((selectedChoices lower upper).arrow f).reverse_end p side).trans ?_
  cases side <;> exact congrArg (fun map => map.apply p) ((selectedChoices lower upper).arrow_end f _)

/-- Evaluate the actual signed upper family at every probe of the
    reversed target choice comparison. -/
def upperLine : NamedLine (input lower upper X) russellUniverse.{u} where
  value p := (upperClassifier lower upper Y).apply ((choiceTrack lower upper f).line p)
  natural p sub := ((upperClassifier lower upper Y).natural _ sub.lift).trans
    (congrArg (upperClassifier lower upper Y).apply ((choiceTrack lower upper f).natural p sub))
  endpoint side := ((choiceTrack lower upper f).atEnd side).value.thenMap (upperClassifier lower upper Y)
  end_at p side := (upperClassifier lower upper Y).natural ((choiceTrack lower upper f).line p) (CubeSub.close side)

theorem upperLine_end (side : Bool) :
    (upperLine lower upper f).endpoint side =
      (if side then (selectedChoices lower upper).transported f else (selectedChoices lower upper).goal f).thenMap
        (upperClassifier lower upper Y) :=
  congrArg (fun map => map.thenMap (upperClassifier lower upper Y)) (choiceTrack_end lower upper f side)

variable {start motive method endpoint : RawTerm}
  (found : Elimination host (scope.bind (header lower upper).type) start motive method endpoint (.variable 0))

private theorem upper_selected :
    (select lower upper Y.old).thenMap (upperClassifier lower upper Y) =
      ((bound lower upper).chart Y).thenMap (found.selected.line.endpoint true) := by
  have physical : (upperClassifier lower upper Y) =
      (endpointMap ((arity lower upper).space Y) true).thenMap Y.family.classify :=
    (congrArg Fibrant.classify (Y.atEnd true)).symm.trans (classify_reindex Y.family _)
  exact (congrArg (select lower upper Y.old).thenMap physical).trans (selectedEndpoint lower upper found Y true)

theorem upperLine_original :
    (upperLine lower upper f).endpoint false = (old lower upper f).thenMap (found.selected.line.endpoint true) :=
  (upperLine_end lower upper f false).trans (congrArg (change lower upper f).thenMap
    (upper_selected lower upper (Y := Y) found))

/-- The lower cap is the simultaneously checked target J argument at
    the literal transported original context. -/
def cap : Map (input lower upper X) (Binder.codes found.first.name).scope :=
  (old lower upper f).thenMap found.selected.arguments.identity

theorem over : (cap lower upper f found).thenMap (Binder.codes found.first.name).forget = old lower upper f :=
  Map.equal_of_apply_eq fun p => found.selected.arguments.parameter_at ((old lower upper f).apply p)

theorem starts {d : Nat} (p : (input lower upper X).At d) :
    ((Binder.codes found.first.name).endpoint.apply ((cap lower upper f found).apply p)).2 =
      ((upperLine lower upper f).endpoint false).apply p := by
  let lexical := (old lower upper f).apply p
  change russellUniverse.restrict (found.selected.arguments.identity.apply lexical).path.2 (CubeSub.close true) = _
  exact (congrArg (fun name => russellUniverse.restrict name (CubeSub.close true))
    (found.selected.arguments_whole lexical)).trans
    ((found.selected.line.end_at lexical true).trans
      (congrArg (fun map => map.apply p) (upperLine_original lower upper f found)).symm)

/-- Transport the target's actual based proof with its written starting
    code and its entire old lexical context fixed. -/
def transportedProof : RelativeMapHomotopy (old lower upper f) (Binder.codes found.first.name).forget :=
  anchored (old lower upper f) (cap lower upper f found) (over lower upper f found)
    (upperLine lower upper f) (starts lower upper f found)

theorem transportedProof_original : ((transportedProof lower upper f found).atEnd false).value = cap lower upper f found :=
  anchored_cap (old lower upper f) (cap lower upper f found) (over lower upper f found)
    (upperLine lower upper f) (starts lower upper f found)

theorem transportedProof_target_upper {d : Nat} (p : (input lower upper X).At d) :
    ((Binder.codes found.first.name).endpoint.apply (((transportedProof lower upper f found).atEnd true).value.apply p)).2 =
      (upperClassifier lower upper Y).apply (((selectedChoices lower upper).transported f).apply p) := by
  have signed := congrArg Sigma.snd ((Binder.codes found.first.name).endpoint.natural
    ((transportedProof lower upper f found).line p) (CubeSub.close true))
  have actual := anchored_upper (old lower upper f) (cap lower upper f found) (over lower upper f found)
    (upperLine lower upper f) (starts lower upper f found) p
  exact signed.symm.trans ((congrArg (fun name => russellUniverse.restrict name (CubeSub.close true)) actual).trans
    (((upperLine lower upper f).end_at p true).trans
      (congrArg (fun map => map.apply p) (upperLine_end lower upper f true))))

private abbrev data := found.fixed.premises.data

/-- The original dependent target motive and reflexivity method operate
    on the fixed-anchor proof line without extension to a varying start. -/
def transportedResult : RelativeMapHomotopy (old lower upper f)
    ((data lower upper found).family.family.projection.thenMap (Binder.codes found.first.name).forget) :=
  result (old lower upper f) (cap lower upper f found) (over lower upper f found)
    (upperLine lower upper f) (starts lower upper f found) (data lower upper found)

theorem transportedResult_original :
    ((transportedResult lower upper f found).atEnd false).value =
      (old lower upper f).thenMap ((data lower upper found).elimination found.selected.arguments) :=
  result_cap (old lower upper f) (cap lower upper f found) (over lower upper f found)
    (upperLine lower upper f) (starts lower upper f found) (data lower upper found)

theorem transportedResult_argument (side : Bool) :
    ((transportedResult lower upper f found).atEnd side).value.thenMap (data lower upper found).family.family.projection =
      ((transportedProof lower upper f found).atEnd side).value := by
  have evaluated := evaluate_end
    (overV := (data lower upper found).family.family.projection.thenMap (Binder.codes found.first.name).forget)
    (old lower upper f) (transportedProof lower upper f found) (data lower upper found).decoded.motive.eliminateMap
    (Map.identityMap _) (Map.equal_of_apply_eq fun p =>
      congrArg (Binder.codes found.first.name).forget.apply ((data lower upper found).decoded.motive.eliminate_at p)) side
  refine (congrArg (fun read => read.thenMap (data lower upper found).family.family.projection) evaluated).trans ?_
  exact Map.equal_of_apply_eq fun p => (data lower upper found).decoded.motive.eliminate_at
    (((transportedProof lower upper f found).atEnd side).value.apply p)

theorem transportedResult_target_upper {d : Nat} (p : (input lower upper X).At d) :
    ((Binder.codes found.first.name).endpoint.apply ((data lower upper found).family.family.projection.apply
      (((transportedResult lower upper f found).atEnd true).value.apply p))).2 =
      (upperClassifier lower upper Y).apply (((selectedChoices lower upper).transported f).apply p) :=
  (congrArg (fun read => ((Binder.codes found.first.name).endpoint.apply (read.apply p)).2)
    (transportedResult_argument lower upper f found true)).trans
    (transportedProof_target_upper lower upper f found p)

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityFixedArrowJ
