import CubicalSignatureNativeRawGroundCodePaths
import CubicalSignatureNativeResolvedCodeIdentityInstallation
import CubicalSignatureNativeResolutionLocalization

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityPathGeometry

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativePrefixCylinders (cylinder signed cylinder_pullback)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism constantMorphism)
open SignatureNativeCodeLinePullbacks (readLine endpointMap)
open SignatureNativeCodeLineGeometry (classify_reindex readLine_reindex)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineNamedPathComparison (displayIso realigned)
open SignatureNativePrefixUniversePaths (trajectory trajectory_projects)
open SignatureNativePrefixRestrictions (identity_motion)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (joint supported ends bound restriction realized select select_over)
open SignatureNativeRawGroundCodePaths (resolvedFresh resolvedFresh_line)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)

private abbrev installed := SignatureNativeResolvedCodeIdentityInstallation.next lower upper

/-- Retain the original whole-motion resolution over the new lexical
    arguments. Its chosen lifts are the original joint lifts. -/
def resolvedArguments : Resolution (bound lower upper).input where
  arity := (restriction lower upper).shape (joint lower upper).arity
  toArgument := (restriction lower upper).morphism (joint lower upper).toArgument
  uniform X := (joint lower upper).uniform X.old

abbrev arity := (resolvedArguments lower upper).arity

/-- The chosen regular pullbacks of the new prefix retain the earlier
    common resolution and its actual comparison maps. -/
def resolvedSupported : (installed lower upper).Supported (arity lower upper) :=
  SignatureNativeRegularRestriction.PreservesRegular.shapeSupport
    (SignatureNativeRegularRestriction.head (SignatureNativeRawTapeCompiler.Head.resolvedCodeLine lower upper))
    (supported lower upper)

def cylinderSupported : (installed lower upper).Supported (cylinder (arity lower upper)) :=
  fun a b fib => cylinder_pullback _ ((installed lower upper).pullback a b fib).1.cone
    (resolvedSupported lower upper a b fib)

/-- The actual installed whole family, with its original strict whole
    change, is displayed on the cylinder of the retained resolution. -/
def display : Endpoint (cylinder (arity lower upper)) :=
  ⟨fun X => X.family, fun f => f.native.value, fun _ => rfl, fun _ _ => rfl⟩

private abbrev nativeMotion := SignatureNativeResolvedCodeIdentityInstallation.motion lower upper
private abbrev nativeNames := SignatureNativeResolvedCodeIdentityInstallation.names lower upper
private abbrev wholeTotal := SignatureNativeMixedCodeLineNamedExtension.wholeTotal P (ends lower upper)
  (SignatureNativeResolvedCodeIdentityInstallation.terminal lower upper)
  (nativeMotion lower upper) (nativeNames lower upper) (SignatureNativeResolvedCodeIdentityInstallation.limits lower upper)

private theorem cylinderMotion_exact {X Y : (installed lower upper).models.Obj}
    (f : (installed lower upper).models.Hom X Y) :
    (cylinder (arity lower upper)).motion f = (cylinder (joint lower upper).arity).motion f.native.old := by
  apply Map.equal_of_apply_eq
  intro d p
  exact Prod.ext (congrArg (fun m => m.apply p.1) (identity_motion (S := (joint lower upper).arity) f.native.old)) rfl

/-- Path motion of the whole display uses the chosen named path in the
    actual installed category, retaining both signed endpoints. -/
def motion : Motions (display lower upper) where
  value := (wholeTotal lower upper).motion
  projects f :=
    let chart := displayIso f (nativeMotion lower upper) (nativeNames lower upper)
    (congrArg chart.backward.thenMap (trajectory_projects f.native)).trans
      (congrArg (fun m =>
        (realigned f (nativeMotion lower upper) (nativeNames lower upper)).native.projection.thenMap m)
        (cylinderMotion_exact lower upper f).symm)
  lower := (wholeTotal lower upper).motion_lower
  upper := (wholeTotal lower upper).motion_upper
  graph := (wholeTotal lower upper).motion_graph

def displaySupport : EndpointSupport (installed lower upper) (display lower upper) :=
  SignatureNativeMixedCodeLineNamedExtension.wholeSupported P (ends lower upper)
    (SignatureNativeResolvedCodeIdentityInstallation.terminal lower upper)
    (nativeMotion lower upper) (nativeNames lower upper) (SignatureNativeResolvedCodeIdentityInstallation.limits lower upper)

/-- Change only the proof clock. The exterior chosen model motion acts
    on the whole argument and leaves this independent clock intact. -/
def genericClock : Morphism (arity lower upper) (pathShape (cylinder (arity lower upper))) where
  map X :=
    let line := readLine (Map.identityMap ((cylinder (arity lower upper)).space X))
    ⟨line.value, line.natural⟩
  natural f := Map.equal_of_apply_eq fun point =>
    Prod.ext (((arity lower upper).change f).natural point CubeSub.weaken).symm rfl
  preserves f := Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun m => m.apply point) ((constantMorphism (arity lower upper)).preserves f)) rfl

theorem genericClock_end (side : Bool) :
    (genericClock lower upper).thenMap (endpointMorphism (cylinder (arity lower upper)) side) =
      signed (arity lower upper) side := by
  apply Morphism.ext
  funext X
  let line := readLine (Map.identityMap ((cylinder (arity lower upper)).space X))
  exact Map.equal_of_apply_eq fun point => line.end_at point side

/-- The strict whole proof from the installed line is read on the
    original uniform roof over the new lexical site. -/
def callRoof : Roof (bound lower upper).input (pathShape (cylinder (arity lower upper))) :=
  ⟨resolvedArguments lower upper, genericClock lower upper⟩

theorem callRoof_end (side : Bool) :
    (callRoof lower upper).read.thenMap (endpointMorphism (cylinder (arity lower upper)) side) =
      signed (arity lower upper) side :=
  genericClock_end lower upper side

/-- The installed classifier is the original whole line at the selected
    section. This compares the full natural lines, including both faces. -/
theorem selectedLine (X : Model (ends lower upper)) :
    (readLine ((display lower upper).family X).classify).substitute (select lower upper X.old) =
      (resolvedFresh lower upper).line.substitute ((bound lower upper).chart X) :=
  ((congrArg readLine (classify_reindex X.family _)).trans
    (readLine_reindex X.family.classify _)).symm.trans (resolvedFresh_line lower upper X).symm

private def proofLine {A : Context.{u}} : Synthesized A → Option (NamedLine A russellUniverse.{u})
  | .codePath type proof => some (SignatureLexical.largeLine type proof)
  | _ => none

variable {start motive method reached : RawTerm}
  (found : Elimination host (scope.bind (SignatureNativeResolvedCodeIdentityInstallation.header lower upper).type)
    start motive method reached (.variable 0))

theorem lexicalJ :
    (resolvedFresh lower upper).line = found.selected.line :=
  Option.some.inj (congrArg (fun value => value.bind proofLine)
    ((resolvedFresh lower upper).checked.symm.trans found.selected_path_checked))

/-- A checked J using the actual fresh variable observes the same
    complete line as the native resolved proof at the selected probes. -/
theorem selectedJ (X : Model (ends lower upper)) :
    (readLine ((display lower upper).family X).classify).substitute (select lower upper X.old) =
      found.selected.line.substitute ((bound lower upper).chart X) :=
  (selectedLine lower upper X).trans (congrArg (fun line => line.substitute ((bound lower upper).chart X))
    (lexicalJ lower upper found))

theorem callRoof_selected (X : Model (ends lower upper)) {d : Nat} (point : ((bound lower upper).input.space X).At d) :
    ((display lower upper).family X).classify.apply
      (((callRoof lower upper).read.map X).apply ((select lower upper X.old).apply point)) =
      found.selected.line.value (((bound lower upper).chart X).apply point) :=
  congrArg (fun line => line.value point) (selectedJ lower upper found X)

theorem selectedSection (X : Model (ends lower upper)) :
    (select lower upper X.old).thenMap ((callRoof lower upper).resolution.toArgument.map X) =
      Map.identityMap ((bound lower upper).input.space X) :=
  select_over lower upper X.old

theorem selectedEndpoint (X : Model (ends lower upper)) (side : Bool) :
    ((select lower upper X.old).thenMap ((signed (arity lower upper) side).map X)).thenMap
      ((display lower upper).family X).classify =
      ((bound lower upper).chart X).thenMap (found.selected.line.endpoint side) :=
  congrArg (fun line => line.endpoint side) (selectedJ lower upper found X)

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityPathGeometry
