import CubicalSignatureNativeSignedSpanCylinder
import CubicalSignatureNativeRelativeKanCompletionRows
import CubicalSignatureNativeVaryingReedySpans
import CubicalSignatureNativePrefixGeneratedUniformity

namespace NatCubical.Glue.Sections.SignatureNativeVaryingSpanCylinder

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingSignedSpanCategory (Span Move)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap cylinder_endpoint cylinder_id cylinder_comp)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeSignedSpanCylinder (Clock)
open SignatureNativeRelativeKanCompletionRows (Display)
open SignatureCubicalElementPushout (Weak elementMap)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialRealization (Simplicial)
open SignatureNativeAttachmentCylinder (atClock)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open BrownDenominators (UniformFillers)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev spans := SignatureNativeVaryingSignedSpanCategory.category ends
private abbrev raw := SignatureNativeRelativeKanCompletionRows.original.{u}

private abbrev base (X : Span ends) := S.space X.middle.old
private abbrev arm (X : Span ends) (side : Bool) := ((ends side).asModel X.middle.old).total
private abbrev armProject (X : Span ends) (side : Bool) := ((ends side).asModel X.middle.old).projection
private abbrev leg (X : Span ends) (side : Bool) := (X.leg side).value.value

private theorem fits (X : Span ends) (side : Bool) : (leg ends X side).thenMap (armProject ends X side) = X.middle.projection :=
  Map.equal_of_apply_eq fun point => ((X.leg side).value.over point).trans
    ((congrArg (fun m => (S.change m).apply (X.middle.projection.apply point)) (X.overId side)).trans
      (congrArg (fun m => m.apply (X.middle.projection.apply point)) (S.change_id X.middle.old)))

/-- The raw varying cylinder uses the original span and its exact
    earlier arity, with the original independent clock. -/
def display (X : Span ends) : Display.{u} :=
  ⟨Cylinder (base ends X),
    ⟨SignatureNativeSignedSpanCylinder.total (leg ends X),
      SignatureNativeSignedSpanCylinder.project (leg ends X) X.middle.projection (armProject ends X) (fits ends X)⟩⟩

/-- Each original signed endpoint, over its original earlier arity. -/
def endpointDisplay (X : Span ends) (side : Bool) : Display.{u} :=
  ⟨base ends X, ⟨arm ends X side, armProject ends X side⟩⟩

/-- The original endpoint injects into the raw cylinder along its
    actual signed clock map. -/
def signedArrow (X : Span ends) (side : Bool) : SignatureNativeRelativeKanCompletionRows.Arrow
    (endpointDisplay ends X side) (display ends X) :=
  ⟨endpointMap (base ends X) side,
    ⟨SignatureNativeSignedSpanCylinder.signed (leg ends X) side,
      fun point => congrArg (fun m => m.apply point) (SignatureNativeSignedSpanCylinder.project_signed
        (leg ends X) X.middle.projection (armProject ends X) (fits ends X) side)⟩⟩

/-- The literal signed pullback reads the old endpoint display,
    preserving both its actual projection and its whole value. -/
def signedPullback (X : Span ends) (side : Bool) :
    TotalPullback (display ends X).data.project (signedArrow ends X side).base
      (signedArrow ends X side).total.value (endpointDisplay ends X side).data.project :=
  SignatureNativeSignedSpanCylinder.signedPullback (leg ends X) X.middle.projection (armProject ends X) (fits ends X) side

variable {X Y Z : Span ends} (f : Move ends X Y)

private abbrev baseMove := S.change f.middle.old
private abbrev middleMove := f.middle.value.value
private abbrev armMove (side : Bool) := ((ends side).change f.middle.old).value

private theorem legMove (side : Bool) :
    (leg ends X side).thenMap (armMove ends f side) = (middleMove ends f).thenMap (leg ends Y side) :=
  congrArg (fun arrow => arrow.value.value) (f.signed side).symm

private theorem middle_over : (middleMove ends f).thenMap Y.middle.projection = X.middle.projection.thenMap (baseMove ends f) :=
  Map.equal_of_apply_eq f.middle.value.over

private theorem arm_over (side : Bool) :
    (armMove ends f side).thenMap (armProject ends Y side) = (armProject ends X side).thenMap (baseMove ends f) :=
  Map.equal_of_apply_eq ((ends side).change f.middle.old).over

/-- The strict varying cylinder map is determined by the exact
    original middle and signed endpoint maps. -/
def arrow : SignatureNativeRelativeKanCompletionRows.Arrow (display ends X) (display ends Y) :=
  ⟨cylinderMap (baseMove ends f),
    ⟨SignatureNativeSignedSpanCylinder.map (leg ends X) (leg ends Y)
      (middleMove ends f) (armMove ends f) (legMove ends f),
      fun point => congrArg (fun m => m.apply point) (SignatureNativeSignedSpanCylinder.map_over
        (leg ends X) X.middle.projection (armProject ends X) (fits ends X)
        (leg ends Y) Y.middle.projection (armProject ends Y) (fits ends Y)
        (baseMove ends f) (middleMove ends f) (armMove ends f) (legMove ends f)
        (middle_over ends f) (arm_over ends f))⟩⟩

def endpointArrow (side : Bool) : SignatureNativeRelativeKanCompletionRows.Arrow
    (endpointDisplay ends X side) (endpointDisplay ends Y side) :=
  ⟨baseMove ends f, (ends side).change f.middle.old⟩

/-- Both original signs read strictly through a varying cylinder map. -/
theorem arrow_signed (side : Bool) :
    (signedArrow ends X side).thenDo (arrow ends f) = (endpointArrow ends f side).thenDo (signedArrow ends Y side) :=
  SignatureNativeRelativeKanCompletionRows.Arrow.ext (cylinder_endpoint (baseMove ends f) side)
    (SignatureNativeSignedSpanCylinder.map_signed (leg ends X) (leg ends Y)
      (middleMove ends f) (armMove ends f) (legMove ends f) side)

private theorem arrow_track :
    (SignatureNativeSignedSpanCylinder.track (leg ends X)).thenMap (arrow ends f).total.value =
      (tensor (middleMove ends f) (Map.identityMap Clock.{u})).thenMap
        (SignatureNativeSignedSpanCylinder.track (leg ends Y)) :=
  SignatureNativeSignedSpanCylinder.map_track (leg ends X) (leg ends Y)
    (middleMove ends f) (armMove ends f) (legMove ends f)

private theorem arrow_id (X : Span ends) :
    arrow ends ((spans ends).id X) = SignatureNativeRelativeKanCompletionRows.Arrow.identity (display ends X) := by
  refine SignatureNativeRelativeKanCompletionRows.Arrow.ext
    ((congrArg cylinderMap (S.change_id X.middle.old)).trans (cylinder_id _)) ?_
  apply SignatureNativeSignedSpanCylinder.ext (leg ends X)
  · intro side
    exact (congrArg (fun move => move.total.value) (arrow_signed ends ((spans ends).id X) side)).trans
      (congrArg (·.thenMap (signedArrow ends X side).total.value) ((ends side).map_id X.middle.old))
  · exact (arrow_track ends ((spans ends).id X)).trans (Map.equal_of_apply_eq fun _ => rfl)

private theorem arrow_comp (g : Move ends Y Z) :
    arrow ends ((spans ends).thenDo f g) = (arrow ends f).thenDo (arrow ends g) := by
  refine SignatureNativeRelativeKanCompletionRows.Arrow.ext
    ((congrArg cylinderMap (S.change_comp f.middle.old g.middle.old)).trans (cylinder_comp _ _)) ?_
  apply SignatureNativeSignedSpanCylinder.ext (leg ends X)
  · intro side
    have first := congrArg (fun move => move.total.value) (arrow_signed ends ((spans ends).thenDo f g) side)
    have second := congrArg (·.thenMap (signedArrow ends Z side).total.value)
      ((ends side).map_comp f.middle.old g.middle.old)
    have third := congrArg (armMove ends f side).thenMap (congrArg (fun move => move.total.value) (arrow_signed ends g side)).symm
    have fourth := congrArg (·.thenMap (arrow ends g).total.value)
      (congrArg (fun move => move.total.value) (arrow_signed ends f side)).symm
    exact first.trans (second.trans (third.trans fourth))
  · exact (arrow_track ends ((spans ends).thenDo f g)).trans
      ((congrArg (tensor (middleMove ends f) (Map.identityMap Clock.{u})).thenMap (arrow_track ends g).symm).trans
        (congrArg (·.thenMap (arrow ends g).total.value) (arrow_track ends f).symm))

/-- Raw cylinders of the original varying spans, before any choice
    of relative Kan completion. -/
def spanFunctor : Functor (spans ends) raw where
  obj := display ends
  map f := ⟨arrow ends f⟩
  map_id X := congrArg ULift.up (arrow_id ends X)
  map_comp f g := congrArg ULift.up (arrow_comp ends f g)

/-- The actual jointly fibrant varying span category maps strictly
    to the original category of raw displays. -/
def functor : Functor (SignatureNativeVaryingReedySpans.category ends) raw :=
  (SignatureNativeVaryingReedySpans.forget ends).comp (spanFunctor ends)

def endpointFunctor (side : Bool) : Functor (spans ends) raw where
  obj X := endpointDisplay ends X side
  map f := ⟨endpointArrow ends f side⟩
  map_id X := congrArg ULift.up
    (SignatureNativeRelativeKanCompletionRows.Arrow.ext (S.change_id X.middle.old) ((ends side).map_id X.middle.old))
  map_comp f g := congrArg ULift.up
    (SignatureNativeRelativeKanCompletionRows.Arrow.ext
      (S.change_comp f.middle.old g.middle.old) ((ends side).map_comp f.middle.old g.middle.old))

/-- The two literal signed inclusions are strict natural maps of raw
    displays over the original varying-span category. -/
def signedTransformation (side : Bool) : Transformation (endpointFunctor ends side) (spanFunctor ends) where
  component X := ⟨signedArrow ends X side⟩
  natural f := congrArg ULift.up (arrow_signed ends f side).symm

private theorem weak_comp {X Y Z : Context.{u}} (first : Map X Y) (next : Map Y Z)
    (initial : Weak first) (after : Weak next) : Weak (first.thenMap next) :=
  ⟨nativeRealization.composed (f := elementMap first) (g := elementMap next) (Classical.choice initial) (Classical.choice after)⟩

private theorem weak_iso {X Y : Context.{u}} (f : Map X Y) (g : Map Y X)
    (first : f.thenMap g = Map.identityMap X) (next : g.thenMap f = Map.identityMap Y) : Weak f :=
  ⟨nativeRealization.strictInverse (elementMap f) (elementMap g)
    ((congrArg elementMap first).trans (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id X)))
    ((congrArg elementMap next).trans (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id Y)))⟩

private def eraseLift (K : Context.{u}) : Map (SignatureNativePrefixRelativeMapSpaces.Product K Clock.{u}) (Cylinder K) :=
  ⟨fun point => (point.1, point.2.down), fun _ _ => rfl⟩

private def putLift (K : Context.{u}) : Map (Cylinder K) (SignatureNativePrefixRelativeMapSpaces.Product K Clock.{u}) :=
  ⟨fun point => (point.1, ⟨point.2⟩), fun _ _ => rfl⟩

/-- The actual endpoint map in the base cylinder is weak under the
    original cubical-element realization. -/
theorem endpointBase_weak (K : Context.{u}) (side : Bool) : Weak (endpointMap K side) := by
  have iso := weak_iso (eraseLift K) (putLift K) (Map.equal_of_apply_eq fun _ => rfl) (Map.equal_of_apply_eq fun _ => rfl)
  exact weak_comp (atClock K side) (eraseLift K) (SignatureNativeSignedSpanCylinder.atClock_weak K side) iso

private theorem cylinderMap_weak {K L : Context.{u}} (f : Map K L) (weak : Weak f) : Weak (cylinderMap f) :=
  SignatureCubicalCylinderRealization.weakPushoutLaws.cancelLeft (endpointMap K false) (cylinderMap f)
    (endpointBase_weak K false) ((cylinder_endpoint f false).symm ▸ weak_comp f (endpointMap L false) weak (endpointBase_weak L false))

/-- Each native signed span leg has actual uniform fillers after
    reading at the held earlier model. -/
def legUniform (X : Span ends) (side : Bool) : UniformFillers (over := leg ends X side) Cofibrations.original :=
  Classical.choice ((SignatureNativeVaryingSpanFixedComparison.readSpan ends X).cover side)

private theorem leg_weak (X : Span ends) (side : Bool) : Weak (leg ends X side) :=
  ⟨SignatureCubicalElements.inverse (leg ends X side) (legUniform ends X side).contractedFibres nativeRealization⟩

/-- Original marked legs give both signed weak-equivalences into
    the whole raw cylinder, before relative completion. -/
theorem signed_weak (X : Span ends) (side : Bool) : Weak (signedArrow ends X side).total.value :=
  SignatureNativeSignedSpanCylinder.signed_weak (leg ends X) (leg_weak ends X) side

theorem signedArrow_weak (X : Span ends) (side : Bool) :
    SignatureNativeRelativeKanCompletionRows.WeakArrow (signedArrow ends X side) :=
  ⟨endpointBase_weak (base ends X) side, signed_weak ends X side⟩

/-- A weak middle change forces both exact signed endpoint changes
    to be weak, using the original commuting legs. -/
theorem endpointArrow_weak_of_middle (weak : Weak (middleMove ends f)) (side : Bool) :
    Weak (endpointArrow ends f side).total.value :=
  SignatureCubicalCylinderRealization.weakPushoutLaws.cancelLeft (leg ends X side) (armMove ends f side)
    (leg_weak ends X side) ((legMove ends f side).symm ▸
      weak_comp (middleMove ends f) (leg ends Y side) weak (leg_weak ends Y side))

/-- The raw varying arrow is weak once its actual previous arity
    map and its actual middle total map are weak. The two signed
    changes follow by cancellation, with no additional endpoint law. -/
theorem arrow_weak (baseWeak : Weak (baseMove ends f)) (middleWeak : Weak (middleMove ends f)) :
    SignatureNativeRelativeKanCompletionRows.WeakArrow (arrow ends f) :=
  ⟨cylinderMap_weak (baseMove ends f) baseWeak,
    SignatureNativeSignedSpanCylinder.map_weak (leg ends X) (leg_weak ends X) (leg ends Y) (leg_weak ends Y)
      (middleMove ends f) (armMove ends f) (legMove ends f) false (endpointArrow_weak_of_middle ends f middleWeak false)⟩

/-- A marked original span comparison induces a weak raw arrow
    whenever its actual evaluated earlier arity change has uniform
    fillers. The middle test is exactly the native matching mark. -/
theorem arrow_marked
    (marked : SignatureNativeVaryingSignedSpanCategory.Marked ends f)
    (baseUniform : UniformFillers (over := baseMove ends f) Cofibrations.original) :
    SignatureNativeRelativeKanCompletionRows.WeakArrow (arrow ends f) :=
  arrow_weak ends f
    ⟨SignatureCubicalElements.inverse (baseMove ends f) baseUniform.contractedFibres nativeRealization⟩
    ⟨SignatureCubicalElements.inverse (middleMove ends f)
      (SignatureNativePrefixUniverseMatchingComposition.totalUniform f.middle baseUniform (Classical.choice marked.2)).contractedFibres
      nativeRealization⟩

theorem functor_marked {X Y : JointSpan ends} (f : (SignatureNativeVaryingReedySpans.category ends).Hom X Y)
    (marked : SignatureNativeVaryingSignedSpanCategory.Marked ends f)
    (baseUniform : UniformFillers (over := S.change f.middle.old) Cofibrations.original) :
    SignatureNativeRelativeKanCompletionRows.originalMarks.weak ((functor ends).map f) :=
  arrow_marked ends f marked baseUniform

/-- For a generated arity the remaining original-face uniformity
    is supplied by the checked arity rules and its native core mark. -/
theorem functor_marked_of_generated {X Y : JointSpan ends}
    (f : (SignatureNativeVaryingReedySpans.category ends).Hom X Y)
    (marked : SignatureNativeVaryingSignedSpanCategory.Marked ends f)
    (generated : SignatureNativePrefixExactExpressions.Generated P.paths S)
    (requires : SignatureNativePrefixGeneratedUniformity.Requirements f.middle.old generated) :
    SignatureNativeRelativeKanCompletionRows.originalMarks.weak ((functor ends).map f) :=
  functor_marked ends f marked
    (SignatureNativePrefixGeneratedUniformity.markedArity f.middle.old generated requires (P.coreMarked marked.1))

end
end NatCubical.Glue.Sections.SignatureNativeVaryingSpanCylinder
