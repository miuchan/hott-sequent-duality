import CubicalSignatureNativeResolvedCodeIdentityPathGeometry
import CubicalSignatureNativeRelativeSectionCubes

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityVaryingCharts

open BasedIdentity (PointedFamily PointedMap Motive MotiveMap)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Binder Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Model)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixRelativeMapSpaces (Product fst snd)
open SignatureNativeRelativeSectionCubes (join join_end evaluate evaluate_end)
open SignatureNativeCodeLinePullbacks (readLine)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (bound ends header select select_over)
open SignatureNativeResolvedCodeIdentityPathGeometry (arity display resolvedArguments selectedJ)

universe u

noncomputable section

abbrev parameters (G : Context.{u}) := Product G russellUniverse.{u}
abbrev binder (G : Context.{u}) : Binder (parameters G) := .codes (snd G russellUniverse.{u})

def prior (G : Context.{u}) : Map (binder G).scope G :=
  (binder G).forget.thenMap (fst G russellUniverse.{u})

/-- The universal based argument records the actual lower code in its base and the full line in its proof. -/
def chart {A G : Context.{u}} (old : Map A G) (line : NamedLine A russellUniverse.{u}) :
    Map A (binder G).scope where
  apply point := PointedFamily.constantPath (snd G russellUniverse.{u})
    (old.apply point, (line.endpoint false).apply point) (line.value point) (line.end_at point false)
  natural point sub := PointedFamily.Based.equal
    (Prod.ext (old.natural point sub) ((line.endpoint false).natural point sub))
    (Sigma.ext (restrict_weaken_lift (parameters G) _ sub |>.trans
      (congrArg (fun q => (parameters G).restrict q BoundSides.CubeSub.weaken)
        (Prod.ext (old.natural point sub) ((line.endpoint false).natural point sub))))
      (heq_of_eq (line.natural point sub)))

theorem chart_prior {A G : Context.{u}} (old : Map A G) (line : NamedLine A russellUniverse.{u}) :
    (chart old line).thenMap (prior G) = old := rfl

theorem chart_first {A G : Context.{u}} (old : Map A G) (line : NamedLine A russellUniverse.{u}) :
    ((chart old line).thenMap (binder G).forget).thenMap (snd G russellUniverse.{u}) = line.endpoint false := rfl

theorem chart_whole {A G : Context.{u}} (old : Map A G) (line : NamedLine A russellUniverse.{u})
    {d : Nat} (p : A.At d) : ((chart old line).apply p).path.2 = line.value p := rfl

theorem chart_last {A G : Context.{u}} (old : Map A G) (line : NamedLine A russellUniverse.{u})
    {d : Nat} (p : A.At d) : ((binder G).endpoint.apply ((chart old line).apply p)).2 = (line.endpoint true).apply p :=
  line.end_at p true

def specializeBase {G : Context.{u}} (code : Map G russellUniverse.{u}) : Map G (parameters G) :=
  ⟨fun x => (x, code.apply x), fun x sub => Prod.ext rfl (code.natural x sub)⟩

/-- Specializing the varying lower code embeds the literal original pointed family. -/
def specialize {G : Context.{u}} (code : Map G russellUniverse.{u}) :
    PointedMap (Binder.codes code).pointed (binder G).pointed (specializeBase code) where
  values :=
    ⟨⟨fun q => ⟨(specializeBase code).apply q.1, q.2⟩,
      fun q sub => Sigma.ext ((specializeBase code).natural q.1 sub) HEq.rfl⟩, fun _ => rfl⟩
  point _ := rfl

theorem chart_specialize {A G : Context.{u}} {code : Map G russellUniverse.{u}} (old : Map A G)
    (line : NamedLine A russellUniverse.{u}) (read : Map A (Binder.codes code).scope)
    (oldExact : read.thenMap (Binder.codes code).forget = old)
    (firstExact : line.endpoint false = old.thenMap code)
    (wholeExact : ∀ {d} (p : A.At d), (read.apply p).path.2 = line.value p) :
    read.thenMap (specialize code).basedMap = chart old line := by
  apply Map.equal_of_apply_eq
  intro d p
  have previous := congrArg (fun map => map.apply p) oldExact
  have lower := congrArg (fun map => map.apply p) firstExact
  have same : (specializeBase code).apply (read.apply p).parameter =
      (old.apply p, (line.endpoint false).apply p) :=
    Prod.ext previous ((congrArg code.apply previous).trans lower.symm)
  refine PointedFamily.Based.equal same (Sigma.ext ?_ (heq_of_eq (wholeExact p)))
  exact (congrArg (specializeBase code).apply (read.apply p).along).trans
    (((specializeBase code).natural (read.apply p).parameter BoundSides.CubeSub.weaken).symm.trans
      (congrArg (fun q => (parameters G).restrict q BoundSides.CubeSub.weaken) same))

section Resolution

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  (X : Model (ends lower upper))

private abbrev resolution := resolvedArguments lower upper
private abbrev space := (arity lower upper).space X
private abbrev projection := ((resolution lower upper).toArgument.map X)
private abbrev current := (scope.bind (header lower upper).type).total

/-- Keep the entire written context fixed in the comparison, including its retained original proof variable. -/
def old : Map (space lower upper X) (current lower upper) :=
  (projection lower upper X).thenMap ((bound lower upper).chart X)

def varying : Map (space lower upper X) (binder (current lower upper)).scope :=
  chart (old lower upper X) (readLine ((display lower upper).family X).classify)

def reselected : Map (space lower upper X) (space lower upper X) :=
  (projection lower upper X).thenMap (select lower upper X.old)

theorem reselected_over : (reselected lower upper X).thenMap (projection lower upper X) = projection lower upper X :=
  congrArg (projection lower upper X).thenMap (select_over lower upper X.old)

/-- Comparison with the chosen section keeps the original argument, even when the signed classifiers vary. -/
def arguments : RelativeMapHomotopy (old lower upper X) (prior (current lower upper)) :=
  evaluate (projection lower upper X)
    (join ((resolution lower upper).uniform X) (projection lower upper X) (reselected lower upper X)
      (Map.identityMap _) (reselected_over lower upper X) rfl)
    (varying lower upper X) ((bound lower upper).chart X) rfl

theorem arguments_end (side : Bool) :
    ((arguments lower upper X).atEnd side).value =
      if side then varying lower upper X else (reselected lower upper X).thenMap (varying lower upper X) := by
  let track := join ((resolution lower upper).uniform X) (projection lower upper X) (reselected lower upper X)
    (Map.identityMap _) (reselected_over lower upper X) rfl
  refine (evaluate_end (projection lower upper X) track (varying lower upper X) ((bound lower upper).chart X) rfl side).trans ?_
  have sides := join_end ((resolution lower upper).uniform X) (projection lower upper X)
    (reselected lower upper X) (Map.identityMap _) (reselected_over lower upper X) rfl side
  cases side <;> exact congrArg (fun change => change.thenMap (varying lower upper X)) sides

variable {start motive method endpoint : RawTerm}
  (found : Elimination host (scope.bind (header lower upper).type) start motive method endpoint (.variable 0))

/-- The exact simultaneous substitution of the accepted lexical call is the selected universal argument. -/
theorem varying_selected :
    (select lower upper X.old).thenMap (varying lower upper X) =
      (((bound lower upper).chart X).thenMap found.selected.arguments.identity).thenMap (specialize found.first.name).basedMap := by
  let chosen := select lower upper X.old
  let lexical := (bound lower upper).chart X
  let line := (readLine ((display lower upper).family X).classify).substitute chosen
  have original : chosen.thenMap (old lower upper X) = lexical :=
    congrArg (fun over => over.thenMap lexical) (select_over lower upper X.old)
  have selected : line = found.selected.line.substitute lexical := selectedJ lower upper found X
  have firstExact : line.endpoint false = (chosen.thenMap (old lower upper X)).thenMap found.first.name :=
    (congrArg (fun l => l.endpoint false) selected).trans
      ((congrArg lexical.thenMap found.selected.left_face).trans
        (congrArg (fun over => over.thenMap found.first.name) original.symm))
  have oldExact : (lexical.thenMap found.selected.arguments.identity).thenMap (Binder.codes found.first.name).forget =
      chosen.thenMap (old lower upper X) := by
    apply (Eq.trans _ original.symm)
    exact Map.equal_of_apply_eq fun p => found.selected.arguments.parameter_at (lexical.apply p)
  exact (chart_specialize _ line (lexical.thenMap found.selected.arguments.identity) oldExact firstExact
    (fun p => (found.selected.arguments_whole (lexical.apply p)).trans (congrArg (fun l => l.value p) selected.symm))).symm

theorem arguments_lexical : ((arguments lower upper X).atEnd false).value =
    ((old lower upper X).thenMap found.selected.arguments.identity).thenMap (specialize found.first.name).basedMap :=
  (arguments_end lower upper X false).trans (congrArg (projection lower upper X).thenMap
    (varying_selected lower upper X found))

variable (body : Motive.{u+1,u+1,u+1} (binder (current lower upper)).pointed)

/-- A motive on the varying lower code gives a dependent J line over the entire argument comparison. -/
def results : RelativeMapHomotopy (old lower upper X) (body.over.thenMap (prior (current lower upper))) :=
  evaluate (old lower upper X) (arguments lower upper X) body.eliminateMap (Map.identityMap _)
    (Map.equal_of_apply_eq fun p => congrArg (prior (current lower upper)).apply (body.eliminate_at p))

theorem results_project {d : Nat} (p : (space lower upper X).At d) :
    body.over.apply ((results lower upper X body).line p) = (arguments lower upper X).line p :=
  body.eliminate_at _

theorem results_actual : ((results lower upper X body).atEnd true).value =
    (varying lower upper X).thenMap body.eliminateMap :=
  (evaluate_end (overV := body.over.thenMap (prior (current lower upper)))
    (old lower upper X) (arguments lower upper X) body.eliminateMap (Map.identityMap _)
    (Map.equal_of_apply_eq fun p => congrArg (prior (current lower upper)).apply (body.eliminate_at p)) true).trans
    (congrArg (fun source => source.thenMap body.eliminateMap) (arguments_end lower upper X true))

/-- Any chosen-composition-preserving extension of the written motive and method transports its actual elimination. -/
theorem results_lexical (extendsBody : MotiveMap (specialize found.first.name)
    found.fixed.premises.data.decoded.motive body) : ((results lower upper X body).atEnd false).value =
    ((old lower upper X).thenMap (found.fixed.premises.data.elimination found.selected.arguments)).thenMap
      extendsBody.values.value := by
  refine (evaluate_end (overV := body.over.thenMap (prior (current lower upper)))
    (old lower upper X) (arguments lower upper X) body.eliminateMap (Map.identityMap _)
    (Map.equal_of_apply_eq fun p => congrArg (prior (current lower upper)).apply (body.eliminate_at p)) false).trans ?_
  rw [arguments_lexical lower upper X found]
  exact Map.equal_of_apply_eq fun p => (extendsBody.eliminate
    (found.selected.arguments.identity.apply ((old lower upper X).apply p))).symm

end Resolution

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityVaryingCharts
