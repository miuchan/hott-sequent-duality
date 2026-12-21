import CubicalSignatureNativeAnchoredJAllReturns
import CubicalSignatureNativeLocalizedFillerEvaluation
import CubicalSignatureNativePrefixExternalBindings
import CubicalSignatureNativeResolvedCodeIdentityFixedArrowJ

namespace NatCubical.Glue.Sections.SignatureNativeAnchoredJReturnRoof

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Binder Context MotiveJudgement)
open SignatureNativeAnchoredJAllReturns
open SignatureNativeResolvedCodeIdentityAnchoredJ (result)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativePrefixArityLimits (left right lift lift_left lift_right)
open SignatureNativeResolutionLocalization (Roof includeMaps localized)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized evaluate_section)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} (P : Paths carrier)
  {A G : Context.{u}} {code : Map G russellUniverse.{u}} (old : Map A G)
  (cap : Map A (Binder.codes code).scope) (over : cap.thenMap (Binder.codes code).forget = old)
  (upper : NamedLine A russellUniverse.{u})
  (starts : ∀ {d} (p : A.At d), ((Binder.codes code).endpoint.apply (cap.apply p)).2 = (upper.endpoint false).apply p)
  (motive : MotiveJudgement (Binder.codes code))

private abbrev target := external P motive.family.family.total

/-- The literal two-stage return is an actual uniform roof of native arities. -/
def fixedRoof : Roof (external P A) (target P motive) :=
  ⟨⟨external P (Returns old cap over upper starts motive),
    externalMap (returnInput old cap over upper starts motive), fun _ => returnUniform old cap over upper starts motive⟩,
    externalMap (returnValue old cap over upper starts motive)⟩

variable {S : Shape P} (request : Morphism S (external P A))

/-- Pull back the whole return over a strict request, carrying both its model maps and their whole path motion. -/
def native : Roof S (target P motive) :=
  (Roof.direct request).compose (fixedRoof P old cap over upper starts motive)

theorem native_index : (native P old cap over upper starts motive request).read.thenMap (externalMap (resultIndex motive)) =
    (native P old cap over upper starts motive request).resolution.toArgument.thenMap
      (request.thenMap (externalMap (inputIndex old upper))) := by
  let outcome := fixedRoof P old cap over upper starts motive
  let leftRead := left request outcome.resolution.toArgument
  let rightRead := right request outcome.resolution.toArgument
  have indices : outcome.read.thenMap (externalMap (resultIndex motive)) =
      outcome.resolution.toArgument.thenMap (externalMap (inputIndex old upper)) :=
    Morphism.ext (funext fun _ => returnValue_index old cap over upper starts motive)
  have pullSquare : leftRead.thenMap request = rightRead.thenMap outcome.resolution.toArgument :=
    Morphism.ext (funext (SignatureNativePrefixArityLimits.square request outcome.resolution.toArgument))
  refine (congrArg rightRead.thenMap indices).trans ?_
  exact congrArg (fun map => map.thenMap (externalMap (inputIndex old upper))) pullSquare.symm

private abbrev chosen := externalMap (P := P) (chosenReturn old cap over upper starts motive)

private theorem chosen_agrees (X : C.Obj) :
    (request.map X) = ((request.thenMap (chosen P old cap over upper starts motive)).map X).thenMap
      ((fixedRoof P old cap over upper starts motive).resolution.toArgument.map X) :=
  (congrArg (request.map X).thenMap (chosenReturn_input old cap over upper starts motive)).symm

/-- The original chosen computation is a strict section when the request itself has strict arrow and motion laws. -/
def nativeSection : Morphism S (native P old cap over upper starts motive request).resolution.arity :=
  lift request (fixedRoof P old cap over upper starts motive).resolution.toArgument (Morphism.id S)
    (request.thenMap (chosen P old cap over upper starts motive))
    (chosen_agrees P old cap over upper starts motive request)

theorem nativeSection_argument : (nativeSection P old cap over upper starts motive request).thenMap
    (native P old cap over upper starts motive request).resolution.toArgument = Morphism.id S :=
  Morphism.ext (funext (lift_left request (fixedRoof P old cap over upper starts motive).resolution.toArgument (Morphism.id S)
    (request.thenMap (chosen P old cap over upper starts motive)) (chosen_agrees P old cap over upper starts motive request)))

theorem nativeSection_reads : (nativeSection P old cap over upper starts motive request).thenMap
    (native P old cap over upper starts motive request).read =
      request.thenMap (externalMap ((result old cap over upper starts motive).atEnd true).value) := by
  let outcome := fixedRoof P old cap over upper starts motive
  apply Morphism.ext
  funext X
  exact (congrArg (fun map => map.thenMap (outcome.read.map X))
    (lift_right request outcome.resolution.toArgument (Morphism.id S)
      (request.thenMap (chosen P old cap over upper starts motive)) (chosen_agrees P old cap over upper starts motive request) X)).trans
    (congrArg (request.map X).thenMap (chosenReturn_value old cap over upper starts motive))

theorem native_evaluates (X : C.Obj) :
    (evaluateLocalized X).map (native P old cap over upper starts motive request).localizedMap =
      Carrier.graph ((request.map X).thenMap ((result old cap over upper starts motive).atEnd true).value) :=
  (evaluate_section (native P old cap over upper starts motive request) X
    ((nativeSection P old cap over upper starts motive request).map X)
    (congrArg (fun move => move.map X) (nativeSection_argument P old cap over upper starts motive request))).trans
    (congrArg Carrier.graph (congrArg (fun move => move.map X) (nativeSection_reads P old cap over upper starts motive request)))

private theorem direct_localized {T V : Shape P} (map : Morphism T V) :
    (Roof.direct map).localizedMap = (includeMaps P).map map :=
  Roof.localized_prescribed _ map (Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl))

/-- Changing the strict request before taking either lift has the same localization as precomposition afterwards. -/
theorem native_reindex {T : Shape P} (change : Morphism T S) :
    (native P old cap over upper starts motive (change.thenMap request)).localizedMap =
      (localized P).thenDo ((includeMaps P).map change) (native P old cap over upper starts motive request).localizedMap := by
  let fixed := fixedRoof P old cap over upper starts motive
  have before := Roof.localized_compose (Roof.direct (change.thenMap request)) fixed
  have after := Roof.localized_compose (Roof.direct request) fixed
  rw [direct_localized P (change.thenMap request)] at before
  rw [direct_localized P request] at after
  exact before.trans ((congrArg (fun value => (localized P).thenDo value fixed.localizedMap)
    ((includeMaps P).map_comp change request)).trans (((localized P).assoc _ _ _).trans
      (congrArg ((localized P).thenDo ((includeMaps P).map change)) after.symm)))

section ActualArrow

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (bound ends header next)
open SignatureNativeResolvedCodeIdentityFixedArrowJ

variable {B : Context.{u}} {Q : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site Q.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  {X Y : Model (ends lower upper)} (f : Arrow X Y) {start motive method endpoint : RawTerm}
  (found : Elimination host (scope.bind (header lower upper).type) start motive method endpoint (.variable 0))

private abbrev pathData : Paths (next lower upper).carrier := (next lower upper).paths

/-- The actual target J comparison on a resolved model arrow has the same uniform return roof. -/
def arrowRoof : Roof (external (pathData lower upper) ((bound lower upper).input.space X))
    (external (pathData lower upper) found.fixed.premises.data.family.family.total) :=
  fixedRoof (pathData lower upper) (SignatureNativeResolvedCodeIdentityFixedArrowJ.old lower upper f)
    (SignatureNativeResolvedCodeIdentityFixedArrowJ.cap lower upper f found) (SignatureNativeResolvedCodeIdentityFixedArrowJ.over lower upper f found)
    (upperLine lower upper f) (SignatureNativeResolvedCodeIdentityFixedArrowJ.starts lower upper f found) found.fixed.premises.data

theorem arrowRoof_evaluates (Z : Model (ends lower upper)) :
    (evaluateLocalized (P := pathData lower upper) Z).map (arrowRoof lower upper f found).localizedMap =
      Carrier.graph ((transportedResult lower upper f found).atEnd true).value :=
  (evaluate_section (arrowRoof lower upper f found) Z
    (chosenReturn (SignatureNativeResolvedCodeIdentityFixedArrowJ.old lower upper f)
      (SignatureNativeResolvedCodeIdentityFixedArrowJ.cap lower upper f found) (SignatureNativeResolvedCodeIdentityFixedArrowJ.over lower upper f found)
      (upperLine lower upper f) (SignatureNativeResolvedCodeIdentityFixedArrowJ.starts lower upper f found) found.fixed.premises.data) rfl).trans
    (congrArg Carrier.graph (chosenReturn_value (SignatureNativeResolvedCodeIdentityFixedArrowJ.old lower upper f)
      (SignatureNativeResolvedCodeIdentityFixedArrowJ.cap lower upper f found) (SignatureNativeResolvedCodeIdentityFixedArrowJ.over lower upper f found)
      (upperLine lower upper f) (SignatureNativeResolvedCodeIdentityFixedArrowJ.starts lower upper f found) found.fixed.premises.data))

end ActualArrow

end
end NatCubical.Glue.Sections.SignatureNativeAnchoredJReturnRoof
