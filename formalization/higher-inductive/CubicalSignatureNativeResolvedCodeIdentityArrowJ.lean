import CubicalSignatureNativeResolutionArrowCoherence
import CubicalSignatureNativeResolvedCodeIdentityVaryingCharts

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityArrowJ

open BasedIdentity (Motive MotiveMap)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (bound ends header)
open SignatureNativeResolvedCodeIdentityPathGeometry (resolvedArguments)
open SignatureNativeResolutionArrowCoherence (selectedChoices)
open SignatureNativeRelativeSectionCubes (evaluate evaluate_end)
open SignatureNativeResolvedCodeIdentityVaryingCharts (binder prior specialize varying varying_selected)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  {X Y : Model (ends lower upper)} (f : Arrow X Y)

private abbrev current := (scope.bind (header lower upper).type).total
private abbrev oldChart := (bound lower upper).chart Y
private abbrev base := (bound lower upper).input.change f
private abbrev targetChart := varying lower upper Y

private theorem chart_over :
    (targetChart lower upper (Y := Y)).thenMap (prior (current lower upper)) =
      ((resolvedArguments lower upper).toArgument.map Y).thenMap (oldChart lower upper (Y := Y)) := rfl

/-- The two objectwise choices related by an actual model arrow give a
    whole varying based argument. Its original lexical context stays
    fixed throughout the comparison. -/
def arguments : RelativeMapHomotopy ((base lower upper f).thenMap (oldChart lower upper)) (prior (current lower upper)) :=
  evaluate (base lower upper f) ((selectedChoices lower upper).arrow f)
    (targetChart lower upper) (oldChart lower upper) (chart_over lower upper)

theorem arguments_end (side : Bool) : ((arguments lower upper f).atEnd side).value =
    if side then ((selectedChoices lower upper).goal f).thenMap (targetChart lower upper)
    else ((selectedChoices lower upper).transported f).thenMap (targetChart lower upper) := by
  exact (evaluate_end (base lower upper f) ((selectedChoices lower upper).arrow f) (targetChart lower upper)
    (oldChart lower upper) (chart_over lower upper) side).trans (by
      cases side <;> exact congrArg (fun move => move.thenMap (targetChart lower upper))
        ((selectedChoices lower upper).arrow_end f _))

variable {start motive method endpoint : RawTerm}
  (found : Elimination host (scope.bind (header lower upper).type) start motive method endpoint (.variable 0))

/-- The reselected end reads the original checked J arguments at the
    literal target lexical chart, with its actual proof and endpoint. -/
theorem arguments_checked : ((arguments lower upper f).atEnd true).value =
    (((base lower upper f).thenMap (oldChart lower upper)).thenMap found.selected.arguments.identity).thenMap
      (specialize found.first.name).basedMap :=
  (arguments_end lower upper f true).trans
    (congrArg (base lower upper f).thenMap (varying_selected lower upper Y found))

variable (body : Motive.{u+1,u+1,u+1} (binder (current lower upper)).pointed)

/-- An interpreted motive on the varying based binder acts on the
    entire comparison, at the actual target of the old model arrow. -/
def results : RelativeMapHomotopy ((base lower upper f).thenMap (oldChart lower upper))
    (body.over.thenMap (prior (current lower upper))) :=
  evaluate ((base lower upper f).thenMap (oldChart lower upper)) (arguments lower upper f)
    body.eliminateMap (Map.identityMap _)
      (Map.equal_of_apply_eq fun point => congrArg (prior (current lower upper)).apply (body.eliminate_at point))

theorem results_project {d : Nat} (point : ((bound lower upper).input.space X).At d) :
    body.over.apply ((results lower upper f body).line point) = (arguments lower upper f).line point :=
  body.eliminate_at _

theorem results_transported : ((results lower upper f body).atEnd false).value =
    (((selectedChoices lower upper).transported f).thenMap (targetChart lower upper)).thenMap body.eliminateMap :=
  (evaluate_end (overV := body.over.thenMap (prior (current lower upper)))
    ((base lower upper f).thenMap (oldChart lower upper)) (arguments lower upper f)
    body.eliminateMap (Map.identityMap _)
    (Map.equal_of_apply_eq fun point => congrArg (prior (current lower upper)).apply (body.eliminate_at point)) false).trans
      (congrArg (fun move => move.thenMap body.eliminateMap) (arguments_end lower upper f false))

/-- A chosen-operation-preserving extension of the written motive and
    method recovers the actual lexical J result at the reselected end. -/
theorem results_checked (extension : MotiveMap (specialize found.first.name)
    found.fixed.premises.data.decoded.motive body) :
    ((results lower upper f body).atEnd true).value =
      (((base lower upper f).thenMap (oldChart lower upper)).thenMap
        (found.fixed.premises.data.elimination found.selected.arguments)).thenMap extension.values.value := by
  refine (evaluate_end (overV := body.over.thenMap (prior (current lower upper)))
    ((base lower upper f).thenMap (oldChart lower upper)) (arguments lower upper f)
    body.eliminateMap (Map.identityMap _)
    (Map.equal_of_apply_eq fun point => congrArg (prior (current lower upper)).apply (body.eliminate_at point)) true).trans ?_
  rw [arguments_checked lower upper f found]
  exact Map.equal_of_apply_eq fun point =>
    (extension.eliminate (found.selected.arguments.identity.apply
      ((oldChart lower upper).apply ((base lower upper f).apply point)))).symm

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityArrowJ
