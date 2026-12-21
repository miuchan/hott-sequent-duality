import CubicalSignatureNativeCheckedWholeProofAlignment
import CubicalSignatureNativeResolvedJMethodPathTransport
import CubicalSignatureAlgebraMapPathComposition

namespace NatCubical.Glue.Sections.SignatureNativeResolvedJCoherentProofTransport

open BoundSides (CubeSub)
open BasedIdentity (PointedMap)
open SignatureIdentityCompiler (Binder Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (bound ends header)
open SignatureNativeResolvedCodeIdentityFixedArrowJ (old transportedProof transportedProof_original)
open SignatureNativeResolvedJMethodPathTransport (sourceArgument sourceArgument_base)
open SignatureNativeBasedJMethodPathTransport (MethodPath ArgumentPath movingSquare movingJ movingJ_end movingJ_projects)
open SignatureNativeCheckedWholeProofAlignment (Alignment forgetUniform upper)
open SignatureNativeRelativeSectionCubes (evaluate evaluate_end pathMap)
open RelativeMapHomotopy (concatenate concatenate_left concatenate_right)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  {X Y : Model (ends lower upper)} (f : Arrow X Y)
  {start motive method endpoint nextStart nextMotive nextMethod nextEndpoint : RawTerm}
  (source : Elimination host (scope.bind (header lower upper).type) start motive method endpoint (.variable 0))
  (target : Elimination host (scope.bind (header lower upper).type) nextStart nextMotive nextMethod nextEndpoint (.variable 0))

private abbrev current := (scope.bind (header lower upper).type).total

variable {change : Map (current lower upper) (current lower upper)}
  {base : PointedMap source.binder.pointed target.binder.pointed change}
  (previous : ((bound lower upper).chart X).thenMap change = old lower upper f)
  (alignment : Alignment (old lower upper f)
    ((sourceArgument lower upper (X := X) source).thenMap base.basedMap)
    ((transportedProof lower upper f target).atEnd true).value)

private abbrev anchoredBack := (transportedProof lower upper f target).reverse

private theorem joins :
    alignment.line.atEnd true = (anchoredBack lower upper f target).atEnd false :=
  FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun map => map.apply point) alignment.toProof).trans
      ((transportedProof lower upper f target).reverse_end point false).symm

/-- Paste the checked whole-proof alignment to the reversed actual
    target lift, using the original uniform based-proof projection. -/
def proofPath : RelativeMapHomotopy (old lower upper f) target.binder.forget :=
  concatenate (forgetUniform target.first.name).kan alignment.line (anchoredBack lower upper f target)
    (joins lower upper f source target alignment)

theorem proofPath_source :
    ((proofPath lower upper f source target alignment).atEnd false).value =
      (sourceArgument lower upper (X := X) source).thenMap base.basedMap :=
  (congrArg FamilyMap.value (concatenate_left (forgetUniform target.first.name).kan alignment.line
    (anchoredBack lower upper f target) (joins lower upper f source target alignment))).trans alignment.fromProof

theorem proofPath_target :
    ((proofPath lower upper f source target alignment).atEnd true).value =
      (old lower upper f).thenMap target.selected.arguments.identity :=
  (congrArg FamilyMap.value (concatenate_right (forgetUniform target.first.name).kan alignment.line
    (anchoredBack lower upper f target) (joins lower upper f source target alignment))).trans
      ((Map.equal_of_apply_eq fun point => (transportedProof lower upper f target).reverse_end point true).trans
        (transportedProof_original lower upper f target))

private def rebase {A E G : Context.{u}} {first next : Map A G} {over : Map E G}
    (same : first = next) (line : RelativeMapHomotopy first over) : RelativeMapHomotopy next over := same ▸ line

private theorem rebase_end {A E G : Context.{u}} {first next : Map A G} {over : Map E G}
    (same : first = next) (line : RelativeMapHomotopy first over) (side : Bool) :
    ((rebase same line).atEnd side).value = (line.atEnd side).value := by
  cases same
  rfl

def arguments : ArgumentPath (change := change) (target := target.binder.pointed) (sourceArgument lower upper (X := X) source) :=
  rebase (sourceArgument_base lower upper f source previous).symm (proofPath lower upper f source target alignment)

theorem arguments_source :
    ((arguments lower upper f source target previous alignment).atEnd false).value =
      (sourceArgument lower upper (X := X) source).thenMap base.basedMap :=
  (rebase_end _ _ false).trans (proofPath_source lower upper f source target alignment)

theorem arguments_target :
    ((arguments lower upper f source target previous alignment).atEnd true).value =
      (old lower upper f).thenMap target.selected.arguments.identity :=
  (rebase_end _ _ true).trans (proofPath_target lower upper f source target alignment)

variable (comparison : MethodPath base source.fixed.premises.data.decoded.motive target.fixed.premises.data.decoded.motive)

private abbrev returned :=
  movingJ comparison (sourceArgument lower upper (X := X) source)
    (arguments lower upper f source target previous alignment) (arguments_source lower upper f source target previous alignment)

/-- Execute both genuinely checked J calls along the whole proof
    comparison. Their result path follows the pasted proof, while
    the original target lexical context is fixed. -/
def resultPath : RelativeMapHomotopy (old lower upper f)
    (target.fixed.premises.data.family.family.projection.thenMap target.binder.forget) where
  line point := (returned lower upper f source target previous alignment comparison).apply point
  lineAt point := by
    have tracks : target.fixed.premises.data.family.family.projection.apply
        ((returned lower upper f source target previous alignment comparison).apply point) =
        (arguments lower upper f source target previous alignment).line point :=
      congrArg (fun m => m.apply point) (movingJ_projects comparison (sourceArgument lower upper (X := X) source)
        (arguments lower upper f source target previous alignment) (arguments_source lower upper f source target previous alignment))
    exact (congrArg target.binder.forget.apply tracks).trans
      (((arguments lower upper f source target previous alignment).lineAt point).trans
        (congrArg (fun m => (current lower upper).restrict (m.apply point) CubeSub.weaken)
          (sourceArgument_base lower upper f source previous)))
  natural point sub := (returned lower upper f source target previous alignment comparison).natural point sub

theorem resultPath_argument {d : Nat} (point : ((bound lower upper).input.space X).At d) :
    target.fixed.premises.data.family.family.projection.apply
      ((resultPath lower upper f source target previous alignment comparison).line point) =
      (arguments lower upper f source target previous alignment).line point :=
  congrArg (fun m => m.apply point) (movingJ_projects comparison (sourceArgument lower upper (X := X) source)
    (arguments lower upper f source target previous alignment) (arguments_source lower upper f source target previous alignment))

theorem resultPath_source :
    ((resultPath lower upper f source target previous alignment comparison).atEnd false).value =
      (((bound lower upper).chart X).thenMap (source.fixed.premises.data.elimination source.selected.arguments)).thenMap
        comparison.values.value :=
  movingJ_end comparison (sourceArgument lower upper (X := X) source)
    (arguments lower upper f source target previous alignment) (arguments_source lower upper f source target previous alignment) false

theorem resultPath_target :
    ((resultPath lower upper f source target previous alignment comparison).atEnd true).value =
      (old lower upper f).thenMap (target.fixed.premises.data.elimination target.selected.arguments) :=
  (movingJ_end comparison (sourceArgument lower upper (X := X) source)
    (arguments lower upper f source target previous alignment) (arguments_source lower upper f source target previous alignment) true).trans
      (congrArg (fun m => m.thenMap target.fixed.premises.data.decoded.motive.eliminateMap)
        (arguments_target lower upper f source target previous alignment))

end
end NatCubical.Glue.Sections.SignatureNativeResolvedJCoherentProofTransport
