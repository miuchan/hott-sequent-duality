import CubicalSignatureNativePrefixFillerComparisons
import CubicalSignatureNativeResolvedCodeIdentityPathGeometry

namespace NatCubical.Glue.Sections.SignatureNativeResolutionArrowCoherence

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativePrefixFillerComparisons (Choices)
open SignatureNativeRelativeSectionCubes (evaluate evaluate_end parallel parallel_end pathMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths endpoint applyPaths)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap nameLine nameLine_endpoint)
open SignatureNativeCodeLineGeometry (cylinderMap cylinder_endpoint cylinder_comp)

universe u x y

noncomputable section

section Resolution

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (res : Resolution S)

/-- Use the original uniform lifts of the resolution and a family of
    independently selected sections. -/
def choices (select : ∀ X, Map (S.space X) (res.arity.space X))
    (over : ∀ X, (select X).thenMap (res.toArgument.map X) = Map.identityMap _) :
    Choices res.toArgument :=
  ⟨select, over, res.uniform⟩

end Resolution

section Motion

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S R : Shape P} {argument : Morphism R S} (chosen : Choices argument)
  {X Y : C.Obj} (f : C.Hom X Y)

/-- The actual arrow seen in a signed restriction of a native model
    trajectory. The lower sign includes the original final arrow. -/
def signedArrow : Bool → C.Hom (P f).apex Y
  | false => C.thenDo (P f).left f
  | true => (P f).right

theorem motion_signed (shape : Shape P) (side : Bool) :
    (shape.motion f).thenMap (endpoint (shape.space Y) side) = shape.change (signedArrow (P := P) f side) := by
  cases side with
  | false => exact (shape.motion_lower f).trans (shape.change_comp (P f).left f).symm
  | true => exact shape.motion_upper f

private theorem endpoint_square (side : Bool) :
    (endpoint (R.space Y) side).thenMap (argument.map Y) =
      (applyPaths (argument.map Y)).thenMap (endpoint (S.space Y) side) :=
  Map.equal_of_apply_eq fun point => ((argument.map Y).natural point (CubeSub.close side)).symm

private def mapBase {A E T : Context.{u}} {first next : Map A T} {over : Map E T}
    (same : first = next) (comparison : RelativeMapHomotopy first over) : RelativeMapHomotopy next over :=
  same ▸ comparison

private theorem mapBase_read {A E T : Context.{u}} {first next : Map A T} {over : Map E T}
    (same : first = next) (comparison : RelativeMapHomotopy first over) (side : Bool) :
    ((mapBase same comparison).atEnd side).value = (comparison.atEnd side).value := by
  cases same
  rfl

/-- Restrict the actual comparison of whole model trajectories at a
    signed end of the original model axis. The section-comparison axis
    and its whole path are retained. -/
def signedMotion (side : Bool) :
    RelativeMapHomotopy (S.change (signedArrow (P := P) f side)) (argument.map Y) :=
  mapBase (motion_signed f S side)
    (evaluate (S.motion f) (chosen.motion f) (endpoint (R.space Y) side) (endpoint (S.space Y) side)
      (endpoint_square (argument := argument) side))

theorem signedMotion_end (side endSide : Bool) : ((signedMotion chosen f side).atEnd endSide).value =
    if endSide then chosen.goal (signedArrow (P := P) f side) else chosen.transported (signedArrow (P := P) f side) := by
  unfold signedMotion
  rw [mapBase_read, evaluate_end, chosen.motion_end]
  cases endSide with
  | false =>
    exact congrArg (chosen.value (P f).apex).thenMap (motion_signed f R side)
  | true =>
    change (S.motion f).thenMap ((applyPaths (chosen.value Y)).thenMap (endpoint (R.space Y) side)) =
      (S.change (signedArrow (P := P) f side)).thenMap (chosen.value Y)
    have natural : (applyPaths (chosen.value Y)).thenMap (endpoint (R.space Y) side) =
        (endpoint (S.space Y) side).thenMap (chosen.value Y) :=
      Map.equal_of_apply_eq fun point => (chosen.value Y).natural point (CubeSub.close side)
    exact (congrArg (S.motion f).thenMap natural).trans
      (congrArg (fun map => map.thenMap (chosen.value Y)) (motion_signed f S side))

theorem signedMotion_agrees (side endSide : Bool) :
    ((signedMotion chosen f side).atEnd endSide).value =
      ((chosen.arrow (signedArrow (P := P) f side)).atEnd endSide).value :=
  (signedMotion_end chosen f side endSide).trans (chosen.arrow_end (signedArrow (P := P) f side) endSide).symm

/-- The path induced by the signed model motion and the independently
    constructed arrow path have a genuine square fixing both endpoints
    and their entire shared base trajectory. -/
def signedComparison (side : Bool) :=
  parallel (chosen.uniform Y) (S.change (signedArrow (P := P) f side)) (signedMotion chosen f side)
    (chosen.arrow (signedArrow (P := P) f side)) (signedMotion_agrees chosen f side)

theorem signedComparison_end (side clock : Bool) :
    ((signedComparison chosen f side).atEnd clock).value =
      if clock then pathMap _ (chosen.arrow (signedArrow (P := P) f side)) else pathMap _ (signedMotion chosen f side) :=
  parallel_end (chosen.uniform Y) (S.change (signedArrow (P := P) f side)) (signedMotion chosen f side)
    (chosen.arrow (signedArrow (P := P) f side)) (signedMotion_agrees chosen f side) clock

private abbrev lowerBase := (S.change (P f).left).thenMap (S.change f)

/-- At the lower sign compute over the two literal original arrows
    rather than the chosen map of their composite. -/
def lowerMotion : RelativeMapHomotopy (lowerBase (S := S) f) (argument.map Y) :=
  mapBase (S.change_comp (P f).left f) (signedMotion chosen f false)

private theorem lowerMotion_agrees (side : Bool) :
    ((lowerMotion chosen f).atEnd side).value = ((chosen.successive (P f).left f).atEnd side).value :=
  (mapBase_read _ _ side).trans ((signedMotion_agrees chosen f false side).trans
    ((mapBase_read (S.change_comp (P f).left f) (chosen.arrow (signedArrow (P := P) f false)) side).symm.trans
      (chosen.sameEnds (P f).left f side)))

/-- The lower face of the model-motion comparison agrees up to a
    fixed-endpoint square with the actual pasted two-arrow comparison. -/
def lowerComposition :=
  parallel (chosen.uniform Y) (lowerBase (S := S) f) (lowerMotion chosen f)
    (chosen.successive (P f).left f) (lowerMotion_agrees chosen f)

theorem lowerComposition_end (side : Bool) :
    ((lowerComposition chosen f).atEnd side).value =
      if side then pathMap _ (chosen.successive (P f).left f) else pathMap _ (lowerMotion chosen f) :=
  parallel_end (chosen.uniform Y) _ (lowerMotion chosen f) (chosen.successive (P f).left f)
    (lowerMotion_agrees chosen f) side

end Motion

section Tracking

variable {A E T : Context.{u}} {base : Map A T} {over : Map E T}
  (comparison : RelativeMapHomotopy base over)

private def asLine : NamedLine A E where
  value := comparison.line
  natural := comparison.natural
  endpoint side := (comparison.atEnd side).value
  end_at _ _ := rfl

/-- Name the independent comparison clock as a literal cylinder map. -/
def track : Map (Cylinder A) E := nameLine (asLine comparison)

theorem track_end (side : Bool) :
    (endpointMap A side).thenMap (track comparison) = (comparison.atEnd side).value :=
  nameLine_endpoint (asLine comparison) side

theorem track_over :
    (track comparison).thenMap over = ⟨fun point => base.apply point.1, fun point sub => base.natural point.1 sub⟩ := by
  apply Map.equal_of_apply_eq
  rintro d ⟨point, clock⟩
  induction clock using Quot.ind with
  | mk clock =>
    let step := substituteNewest (clock 0)
    change over.apply (E.restrict (comparison.line point) step) = base.apply point
    exact (over.natural (comparison.line point) step).symm.trans
      ((congrArg (fun value => T.restrict value step) (comparison.lineAt point)).trans
        ((T.compose (base.apply point) CubeSub.weaken step).trans
          ((congrArg (T.restrict (base.apply point)) (funext fun _ => rfl)).trans (T.identity _))))

end Tracking

section Installed

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (bound ends next realized select)
open SignatureNativeResolvedCodeIdentityPathGeometry (arity resolvedArguments selectedSection)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  {X Y : Model (ends lower upper)} (f : Arrow X Y)

/-- These are the original selected sections used by lexical binding
    of the actual whole resolved line, with no strict naturality claim. -/
def selectedChoices : Choices (resolvedArguments lower upper).toArgument :=
  choices (resolvedArguments lower upper) (fun model => select lower upper model.old) (selectedSection lower upper)

private abbrev originalInput (X : Model (ends lower upper)) := (bound lower upper).input.space X
private abbrev earlier := (bound lower upper).input.change f

def arrowTrack : Map (Cylinder (originalInput lower upper X)) ((arity lower upper).space Y) :=
  track ((selectedChoices lower upper).arrow f)

theorem arrowTrack_parameter :
    (arrowTrack lower upper f).thenMap ((resolvedArguments lower upper).toArgument.map Y) =
      ⟨fun point => (earlier lower upper f).apply point.1, fun point sub => (earlier lower upper f).natural point.1 sub⟩ :=
  track_over ((selectedChoices lower upper).arrow f)

theorem arrowTrack_end (side : Bool) :
    (endpointMap (originalInput lower upper X) side).thenMap (arrowTrack lower upper f) =
      if side then (selectedChoices lower upper).goal f else (selectedChoices lower upper).transported f :=
  (track_end ((selectedChoices lower upper).arrow f) side).trans
    ((selectedChoices lower upper).arrow_end f side)

/-- Re-evaluate the whole native line at the target of
    an actual old arrow. The comparison clock is independent of the
    original proof clock. -/
def arrowFamily : Fibrant.{u+1,u} (Cylinder (Cylinder (originalInput lower upper X))) :=
  Y.family.reindex (cylinderMap (arrowTrack lower upper f))

theorem arrowFamily_end (side : Bool) :
    (arrowFamily lower upper f).reindex (cylinderMap (endpointMap (originalInput lower upper X) side)) =
      Y.family.reindex (cylinderMap
        (if side then (selectedChoices lower upper).goal f else (selectedChoices lower upper).transported f)) :=
  (Fibrant.reindex_compose Y.family (cylinderMap (arrowTrack lower upper f))
    (cylinderMap (endpointMap (originalInput lower upper X) side))).trans
    (congrArg Y.family.reindex ((cylinder_comp (endpointMap (originalInput lower upper X) side)
      (arrowTrack lower upper f)).symm.trans (congrArg cylinderMap (arrowTrack_end lower upper f side))))

/-- The two original proof-clock faces of the comparison retain
    their prescribed signed families, with their chosen operations. -/
theorem arrowFamily_signed (side : Bool) :
    (arrowFamily lower upper f).reindex (endpointMap (Cylinder (originalInput lower upper X)) side) =
      ((ends lower upper side).family Y.old).reindex (arrowTrack lower upper f) :=
  (Fibrant.reindex_compose Y.family (cylinderMap (arrowTrack lower upper f))
      (endpointMap (Cylinder (originalInput lower upper X)) side)).trans
    ((congrArg Y.family.reindex (cylinder_endpoint (arrowTrack lower upper f) side)).trans
      ((Fibrant.reindex_compose Y.family (endpointMap ((arity lower upper).space Y) side)
        (arrowTrack lower upper f)).symm.trans
        (congrArg (fun family => family.reindex (arrowTrack lower upper f)) (Y.atEnd side))))

/- The original source family already maps to the transported lower
   family via the original strict whole model comparison. -/
abbrev transportedFamily :=
  Y.family.reindex (cylinderMap ((selectedChoices lower upper).transported f))

private abbrev sourceInclude := X.family.family.reindexFamilyMap (cylinderMap (select lower upper X.old))
private abbrev payload := (sourceInclude lower upper (X := X)).value.thenMap f.native.value.value

private theorem payload_parameter {d : Nat} (point : (realized lower upper X).family.family.total.At d) :
    Y.family.family.projection.apply ((payload lower upper f).apply point) =
      (cylinderMap ((selectedChoices lower upper).transported f)).apply point.1 :=
  f.native.value.over ((sourceInclude lower upper (X := X)).value.apply point)

/-- On the transported side, the actual whole line arrow is named in
    the selected family's literal pullback over the source argument. -/
def intoTransported : FamilyMap (realized lower upper X).family.family.projection
    (transportedFamily lower upper f).family.projection (Map.identityMap _) := by
  let change := cylinderMap ((selectedChoices lower upper).transported f)
  let lifted := Y.family.family.reindexLift change
  exact ⟨liftMap lifted (realized lower upper X).family.family.projection (payload lower upper f)
    (payload_parameter lower upper f), fun point => lifted.lift_parameter _ _ (payload_parameter lower upper f point)⟩

theorem intoTransported_reads :
    (intoTransported lower upper f).value.thenMap
      (Y.family.family.reindexFamilyMap (cylinderMap ((selectedChoices lower upper).transported f))).value =
      payload lower upper f :=
  Map.equal_of_apply_eq fun point =>
    (Y.family.family.reindexLift (cylinderMap ((selectedChoices lower upper).transported f))).lift_value
      _ _ (payload_parameter lower upper f point)

private theorem intoTransported_composite :
    (intoTransported lower upper f).thenFamily
      (Y.family.family.reindexFamilyMap (cylinderMap ((selectedChoices lower upper).transported f))) =
    (sourceInclude lower upper (X := X)).thenFamily f.native.value :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) (intoTransported_reads lower upper f)

/-- Comparison to the transported choice retains preservation of the
    chosen Kan operations whenever the original whole model map does. -/
theorem intoTransported_preserves (keeps : f.native.value.Preserves X.family.kan Y.family.kan) :
    (intoTransported lower upper f).Preserves (realized lower upper X).family.kan
      (transportedFamily lower upper f).kan := by
  let head := intoTransported lower upper f
  let change := cylinderMap ((selectedChoices lower upper).transported f)
  let tail := Y.family.family.reindexFamilyMap change
  let source := (realized lower upper X).family
  let goal := transportedFamily lower upper f
  have left : (sourceInclude lower upper (X := X)).Preserves source.kan X.family.kan :=
    X.family.reindex_preserves (cylinderMap (select lower upper X.old))
  have right : tail.Preserves goal.kan Y.family.kan := Y.family.reindex_preserves change
  have composite : (head.thenFamily tail).Preserves source.kan Y.family.kan :=
    (intoTransported_composite lower upper f).symm ▸ left.thenFamily keeps
  intro d box allowed
  apply (Y.family.family.reindexLift change).ext
  · exact (head.over (source.kan.compose box allowed)).trans
      ((source.kan.atUpper box allowed).trans ((head.mapBox_upper box).trans (goal.kan.atUpper (head.mapBox box) allowed).symm))
  · exact (composite box allowed).trans
      ((Y.family.kan.compose_equal (FamilyMap.mapBox_then head tail box).symm allowed allowed).trans
        (right (head.mapBox box) allowed).symm)

end Installed

end
end NatCubical.Glue.Sections.SignatureNativeResolutionArrowCoherence
