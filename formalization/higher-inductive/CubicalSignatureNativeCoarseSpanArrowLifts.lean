import CubicalSignatureNativeCoarseSpanDenominatorLifts
import CubicalSignatureNativeJointSpanMatching
import SyntacticCwFHammockReversalData

namespace NatCubical.Glue.Sections.SignatureNativeCoarseSpanArrowLifts

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeVaryingMarkedTransportRows (spanMarks)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills earlierSpan)
open SignatureNativeJointSpanMatching (JointMarked reindexMarked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open SyntacticCwF.Hammock.Reversals (WeakArrow)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

abbrev spans := SignatureNativeVaryingReedySpans.category ends

abbrev arrows := WeakArrow.category (spanMarks ends)

/-- The diagrams retain the original source and target of every
    arrow and both arrows of each coarse commutative square. -/
def source : Functor (arrows ends) (spans ends) where
  obj f := f.source
  map s := s.source
  map_id _ := rfl
  map_comp _ _ := rfl

def target : Functor (arrows ends) (spans ends) where
  obj f := f.target
  map s := s.target
  map_id _ := rfl
  map_comp _ _ := rfl

def original : Transformation (source ends) (target ends) where
  component f := f.value
  natural s := s.commutes.symm

private abbrev baseSource := (source ends).comp (earlierSpan ends)

private def earlier : Transformation (baseSource ends) ((target ends).comp (earlierSpan ends)) where
  component f := f.value.middle.old
  natural {f g} s :=
    (congrArg (fun a : (spans ends).Hom f.source g.target => a.middle.old) s.commutes).symm

variable (fills : RelativeEndpointFills ends)

private abbrev chosen (f : (arrows ends).Obj) :=
  SignatureNativeMarkedTransportRowLifts.spanLift ends f.target
    f.value.middle.old (fills _ f.weak) f.weak

/-- Mixed endpoint reindexing is functorial on the entire coarse
    arrow category, with both sides allowed to vary. -/
def reindex : Functor (arrows ends) (spans ends) :=
  SignatureMarkedRowCartesianLifts.diagram (earlierSpan ends) (target ends)
    (baseSource ends) (earlier ends) (chosen ends fills)

theorem reindex_earlier {a b : (arrows ends).Obj} (s : (arrows ends).Hom a b) :
    ((reindex ends fills).map s).middle.old = s.source.middle.old :=
  SignatureMarkedRowCartesianLifts.arrow_base (earlierSpan ends) (target ends)
    (baseSource ends) (earlier ends) (chosen ends fills) s

def toTarget : Transformation (reindex ends fills) (target ends) :=
  SignatureMarkedRowCartesianLifts.project (earlierSpan ends) (target ends)
    (baseSource ends) (earlier ends) (chosen ends fills)

theorem toTarget_jointMarked (f : (arrows ends).Obj) :
    JointMarked ((toTarget ends fills).component f) :=
  reindexMarked f.value.middle.old (fills _ f.weak) f.weak

private def identityEarlier : Transformation (baseSource ends) (baseSource ends) where
  component f := P.models.id f.source.span.middle.old
  natural _ := (P.models.then_id _).trans (P.models.id_then _).symm

/-- The actual original span arrows factor vertically through the
    chosen marked target reindexing, naturally along the full
    original commutative squares. -/
def vertical : Transformation (source ends) (reindex ends fills) :=
  SignatureMarkedRowCartesianLifts.factor (earlierSpan ends) (target ends) (baseSource ends)
    (earlier ends) (chosen ends fills) rfl (identityEarlier ends) (original ends)
    (fun f => (P.models.id_then f.value.middle.old).symm)

theorem vertical_earlier (f : (arrows ends).Obj) :
    ((vertical ends fills).component f).middle.old = P.models.id f.source.span.middle.old :=
  SignatureMarkedRowCartesianLifts.factor_base (earlierSpan ends) (target ends) (baseSource ends)
    (earlier ends) (chosen ends fills) rfl (identityEarlier ends) (original ends)
    (fun f => (P.models.id_then f.value.middle.old).symm) f

theorem vertical_projects (f : (arrows ends).Obj) :
    (spans ends).thenDo ((vertical ends fills).component f) ((toTarget ends fills).component f) = f.value :=
  SignatureMarkedRowCartesianLifts.factor_project (earlierSpan ends) (target ends) (baseSource ends)
    (earlier ends) (chosen ends fills) rfl (identityEarlier ends) (original ends)
    (fun f => (P.models.id_then f.value.middle.old).symm) f

end
end NatCubical.Glue.Sections.SignatureNativeCoarseSpanArrowLifts
