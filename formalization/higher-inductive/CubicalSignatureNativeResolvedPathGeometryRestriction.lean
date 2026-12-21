import CubicalSignatureNativeRegularRestriction
import CubicalSignatureNativeResolutionLocalization
import CubicalSignatureNativePrefixCodeLineEndpointReindex
import CubicalSignatureNativePrefixEndpointMotionSubstitution

namespace NatCubical.Glue.Sections.SignatureNativeResolvedPathGeometryRestriction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativeRegularRestriction (PreservesRegular)
open SignatureNativePrefixCylinders (cylinder signed cylinder_pullback)
open SignatureNativePrefixShapePullbacks (compatibility_pullback)
open SignatureNativePrefixArityLimits (pathShape pathMorphism endpointMorphism left right)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativeCodeLineGeometry (cylinderMap cylinder_comp classify_reindex readLine_reindex)
open SignatureNativeCodeLinePullbacks (readLine)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} (r : Restriction P Q)

/-- Restricting the whole two-clock motion of a cylinder is literally
    the cylinder of the restricted shape. -/
theorem restrict_cylinder (S : Shape P.paths) :
    r.shape (cylinder S) = cylinder (r.shape S) := rfl

/-- The old path apex comparison maps through either order identically,
    including its independent newest coordinate. -/
theorem restrict_pathShape (S : Shape P.paths) :
    r.shape (pathShape S) = pathShape (r.shape S) := rfl

theorem restrict_endpoint (S : Shape P.paths) (side : Bool) :
    r.morphism (endpointMorphism S side) = endpointMorphism (r.shape S) side := rfl

theorem restrict_pathMorphism {S T : Shape P.paths} (map : Morphism S T) :
    r.morphism (pathMorphism map) = pathMorphism (r.morphism map) := rfl

/-- A strict arity comparison changes the argument of the cylinder
    and carries along its entire independent clock. -/
def cylinderMorphism {A D : Shape Q.paths} (map : Morphism A D) : Morphism (cylinder A) (cylinder D) where
  map X := cylinderMap (map.map X)
  natural f := Map.equal_of_apply_eq fun p => Prod.ext (congrArg (fun m => m.apply p.1) (map.natural f)) rfl
  preserves f := Map.equal_of_apply_eq fun p => Prod.ext (congrArg (fun m => m.apply p.1) (map.preserves f)) rfl

variable {S : Shape P.paths}

def restrictResolution (source : Resolution S) : Resolution (r.shape S) where
  arity := r.shape source.arity
  toArgument := r.morphism source.toArgument
  uniform X := source.uniform (r.functor.obj X)

section Pull

variable (source : Resolution S) {T : Shape Q.paths} (change : Morphism T (r.shape S))

/-- Pull the retained resolution back along the given later arity map.
    The denominator carries the actual original-face uniform fillers. -/
def pullResolution : Resolution T :=
  SignatureNativeResolutionLocalization.reindex (restrictResolution r source) change

def readArgument : Morphism (pullResolution r source change).arity (r.shape source.arity) :=
  right change (restrictResolution r source).toArgument

theorem readArgument_over :
    (readArgument r source change).thenMap (r.morphism source.toArgument) =
      (pullResolution r source change).toArgument.thenMap change :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => point.property)

/-- A strict roof is transported without changing the actual chosen
    earlier read. Its new apex is the genuine pulled resolution. -/
def pullRoof {D : Shape P.paths} (read : Morphism source.arity D) : Roof T (r.shape D) :=
  ⟨pullResolution r source change, (readArgument r source change).thenMap (r.morphism read)⟩

variable (selected : ∀ X : P.models.Obj, Map (S.space X) (source.arity.space X))
  (split : ∀ X, (selected X).thenMap (source.toArgument.map X) = Map.identityMap _)

/-- Objectwise selected old arguments give actual selected sections
    of the pulled denominator. They need no extra model naturality. -/
def selectedSection (X : Q.models.Obj) :
    Map (T.space X) ((pullResolution r source change).arity.space X) where
  apply p := ⟨(p, (selected (r.functor.obj X)).apply ((change.map X).apply p)),
    congrArg (fun m => m.apply ((change.map X).apply p)) (split (r.functor.obj X))⟩
  natural p sub := Subtype.ext (Prod.ext rfl
    (((selected (r.functor.obj X)).natural ((change.map X).apply p) sub).trans
      (congrArg (selected (r.functor.obj X)).apply ((change.map X).natural p sub))))

theorem selectedSection_over (X : Q.models.Obj) :
    (selectedSection r source change selected split X).thenMap ((pullResolution r source change).toArgument.map X) =
      Map.identityMap _ := rfl

theorem selectedSection_reads (X : Q.models.Obj) :
    (selectedSection r source change selected split X).thenMap ((readArgument r source change).map X) =
      (change.map X).thenMap (selected (r.functor.obj X)) := rfl

theorem pullRoof_selected {D : Shape P.paths} (read : Morphism source.arity D) (X : Q.models.Obj) :
    (selectedSection r source change selected split X).thenMap ((pullRoof r source change read).read.map X) =
      ((change.map X).thenMap (selected (r.functor.obj X))).thenMap (read.map (r.functor.obj X)) := rfl

section Display

variable (entry : Endpoint (cylinder source.arity))

/-- The whole original clock travels through the exact right projection
    of the later argument pullback. -/
def readCylinder :
    Morphism (cylinder (pullResolution r source change).arity) (r.shape (cylinder source.arity)) :=
  cylinderMorphism (readArgument r source change)

theorem readCylinder_signed (side : Bool) :
    (signed (pullResolution r source change).arity side).thenMap (readCylinder r source change) =
      (readArgument r source change).thenMap (r.morphism (signed source.arity side)) := rfl

def pullDisplay : Endpoint (cylinder (pullResolution r source change).arity) :=
  reindex (endpoint r entry) (readCylinder r source change)

def pullMotion (motion : Motions entry) : Motions (pullDisplay r source change entry) :=
  reindexMotions (endpoint r entry) (readCylinder r source change) (motions r motion)

/-- The same regular cone computes the retained resolution and the
    later pullback, preserving both profiled arguments at all probes. -/
def pullSupported (keeps : PreservesRegular r) (base : P.Supported S) (resolved : P.Supported source.arity)
    (current : Q.Supported T) : Q.Supported (pullResolution r source change).arity :=
  fun a b fib => compatibility_pullback (Q.pullback a b fib).1.cone change (restrictResolution r source).toArgument
    (current a b fib) (keeps.shapeSupport resolved a b fib) (keeps.shapeSupport base a b fib)

private def cylinderSupported {D : Shape Q.paths} (valid : Q.Supported D) : Q.Supported (cylinder D) :=
  fun a b fib => cylinder_pullback D (Q.pullback a b fib).1.cone (valid a b fib)

def pullDisplaySupport (keeps : PreservesRegular r) (base : P.Supported S) (resolved : P.Supported source.arity)
    (current : Q.Supported T) (matching : EndpointSupport P entry) :
    EndpointSupport Q (pullDisplay r source change entry) :=
  reindexSupport (readCylinder r source change) (endpoint r entry)
    (cylinderSupported (pullSupported r source change keeps base resolved current))
    (cylinderSupported (keeps.shapeSupport resolved)) (keeps.endpointSupport matching)

/-- Pulling the displayed whole line through the selected later section
    preserves the original chosen fibrant family and both signed faces. -/
theorem selectedDisplay (X : Q.models.Obj) :
    ((pullDisplay r source change entry).family X).reindex
      (cylinderMap (selectedSection r source change selected split X)) =
    (entry.family (r.functor.obj X)).reindex (cylinderMap
      ((change.map X).thenMap (selected (r.functor.obj X)))) := by
  let original := entry.family (r.functor.obj X)
  let across := (readArgument r source change).map X
  let choose := selectedSection r source change selected split X
  exact (Fibrant.reindex_compose original (cylinderMap across) (cylinderMap choose)).trans
    (congrArg original.reindex ((cylinder_comp choose across).symm.trans
      (congrArg cylinderMap (selectedSection_reads r source change selected split X))))

/-- The selected pullback recovers the original natural line after
    precomposing by the literal later argument then the old selection. -/
theorem selectedLine (X : Q.models.Obj) :
    (readLine ((pullDisplay r source change entry).family X).classify).substitute
      (selectedSection r source change selected split X) =
    (readLine (entry.family (r.functor.obj X)).classify).substitute
      ((change.map X).thenMap (selected (r.functor.obj X))) := by
  let original := entry.family (r.functor.obj X)
  let oldSelection := (change.map X).thenMap (selected (r.functor.obj X))
  let pulled := (pullDisplay r source change entry).family X
  let newSelection := selectedSection r source change selected split X
  have chosen := congrArg (fun F => readLine F.classify) (selectedDisplay r source change selected split entry X)
  exact ((congrArg readLine (classify_reindex pulled (cylinderMap newSelection))).trans
    (readLine_reindex pulled.classify newSelection)).symm.trans (chosen.trans
      ((congrArg readLine (classify_reindex original (cylinderMap oldSelection))).trans
        (readLine_reindex original.classify oldSelection)))

end Display

end Pull

end
end NatCubical.Glue.Sections.SignatureNativeResolvedPathGeometryRestriction
