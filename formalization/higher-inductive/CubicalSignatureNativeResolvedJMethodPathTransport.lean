import CubicalSignatureNativeBasedJMethodPathTransport
import CubicalSignatureNativeResolvedCodeIdentityFixedArrowJ

namespace NatCubical.Glue.Sections.SignatureNativeResolvedJMethodPathTransport

open BasedIdentity (PointedMap)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (bound ends header)
open SignatureNativeResolvedCodeIdentityFixedArrowJ (old transportedProof transportedProof_original)
open SignatureNativeBasedJMethodPathTransport (MethodPath ArgumentPath movingJ movingJ_end movingJ_projects)
open SignatureNativeRelativeSectionCubes (pathMap)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  {X Y : Model (ends lower upper)} (f : Arrow X Y)
  {start motive method endpoint nextStart nextMotive nextMethod nextEndpoint : RawTerm}
  (source : Elimination host (scope.bind (header lower upper).type) start motive method endpoint (.variable 0))
  (target : Elimination host (scope.bind (header lower upper).type) nextStart nextMotive nextMethod nextEndpoint (.variable 0))

private abbrev current := (scope.bind (header lower upper).type).total

abbrev sourceArgument : Map ((bound lower upper).input.space X) source.binder.scope :=
  ((bound lower upper).chart X).thenMap source.selected.arguments.identity

variable {change : Map (current lower upper) (current lower upper)}
  {base : PointedMap source.binder.pointed target.binder.pointed change}
  (previous : ((bound lower upper).chart X).thenMap change = old lower upper f)

include previous in
theorem sourceArgument_base :
    (sourceArgument lower upper (X := X) source).thenMap (source.binder.forget.thenMap change) = old lower upper f := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg change.apply (source.selected.arguments.parameter_at (((bound lower upper).chart X).apply point))).trans
    (congrArg (fun m => m.apply point) previous)

private def rebase {A E D : Context.{u}} {first next : Map A D} {over : Map E D}
    (same : first = next) (line : RelativeMapHomotopy first over) : RelativeMapHomotopy next over := same ▸ line

private theorem rebase_end {A E D : Context.{u}} {first next : Map A D} {over : Map E D}
    (same : first = next) (line : RelativeMapHomotopy first over) (side : Bool) :
    ((rebase same line).atEnd side).value = (line.atEnd side).value := by
  cases same
  rfl

/-- Read the actual reversed target proof comparison over the image
    of the entire source lexical chart. Its upper end is the written
    checked target proof. -/
def targetArguments : ArgumentPath (change := change) (target := target.binder.pointed)
    (sourceArgument lower upper (X := X) source) :=
  rebase (sourceArgument_base lower upper f source previous).symm (transportedProof lower upper f target).reverse

theorem targetArguments_end (side : Bool) :
    ((targetArguments lower upper f source target previous).atEnd side).value =
      ((transportedProof lower upper f target).atEnd (!side)).value :=
  (rebase_end _ _ side).trans (Map.equal_of_apply_eq fun point =>
    (transportedProof lower upper f target).reverse_end point side)

variable (comparison : MethodPath base source.fixed.premises.data.decoded.motive target.fixed.premises.data.decoded.motive)
  (aligned : (sourceArgument lower upper (X := X) source).thenMap base.basedMap =
    ((transportedProof lower upper f target).atEnd true).value)

include aligned in
private theorem argumentAligned :
    ((targetArguments lower upper f source target previous).atEnd false).value =
      (sourceArgument lower upper (X := X) source).thenMap base.basedMap :=
  (targetArguments_end lower upper f source target previous false).trans aligned.symm

private abbrev resultMap :=
  movingJ comparison (sourceArgument lower upper (X := X) source)
    (targetArguments lower upper f source target previous) (argumentAligned lower upper f source target previous aligned)

/-- Compare the source J transported through the given motive map with
    the original target J. The cap is the supplied method path and the
    moving argument is the actual resolved-arrow path. -/
def resultPath : RelativeMapHomotopy (old lower upper f)
    (target.fixed.premises.data.family.family.projection.thenMap target.binder.forget) where
  line point := (resultMap lower upper f source target previous comparison aligned).apply point
  lineAt point := by
    have tracks : target.fixed.premises.data.family.family.projection.apply
        ((resultMap lower upper f source target previous comparison aligned).apply point) =
        (targetArguments lower upper f source target previous).line point :=
      congrArg (fun map => map.apply point)
        (movingJ_projects comparison (sourceArgument lower upper (X := X) source)
          (targetArguments lower upper f source target previous) (argumentAligned lower upper f source target previous aligned))
    exact (congrArg target.binder.forget.apply tracks).trans
      (((targetArguments lower upper f source target previous).lineAt point).trans
        (congrArg (fun map => (current lower upper).restrict (map.apply point) BoundSides.CubeSub.weaken)
          (sourceArgument_base lower upper f source previous)))
  natural point sub := (resultMap lower upper f source target previous comparison aligned).natural point sub

theorem resultPath_argument {d : Nat} (point : ((bound lower upper).input.space X).At d) :
    target.fixed.premises.data.family.family.projection.apply
      ((resultPath lower upper f source target previous comparison aligned).line point) =
      (targetArguments lower upper f source target previous).line point :=
  congrArg (fun map => map.apply point) (movingJ_projects comparison (sourceArgument lower upper (X := X) source)
    (targetArguments lower upper f source target previous) (argumentAligned lower upper f source target previous aligned))

theorem resultPath_source :
    ((resultPath lower upper f source target previous comparison aligned).atEnd false).value =
      (((bound lower upper).chart X).thenMap (source.fixed.premises.data.elimination source.selected.arguments)).thenMap
        comparison.values.value :=
  movingJ_end comparison (sourceArgument lower upper (X := X) source)
    (targetArguments lower upper f source target previous) (argumentAligned lower upper f source target previous aligned) false

theorem resultPath_target :
    ((resultPath lower upper f source target previous comparison aligned).atEnd true).value =
      (old lower upper f).thenMap (target.fixed.premises.data.elimination target.selected.arguments) :=
  (movingJ_end comparison (sourceArgument lower upper (X := X) source)
    (targetArguments lower upper f source target previous) (argumentAligned lower upper f source target previous aligned) true).trans
      (congrArg (fun map => map.thenMap target.fixed.premises.data.decoded.motive.eliminateMap)
        ((targetArguments_end lower upper f source target previous true).trans
          (transportedProof_original lower upper f target)))

end
end NatCubical.Glue.Sections.SignatureNativeResolvedJMethodPathTransport
