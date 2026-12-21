import CubicalSignatureNativePrefixGuardedCellAttachment
import CubicalSignatureNativePrefixCartesianAttachmentBaseChange
import CubicalSignatureNativeSmallAttachmentCandidateBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeGuardedAttachmentCandidates

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixGuardedCellAttachment (includeGuard guardValue seedOver index fits)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixCartesianAttachmentBaseChange (Span SpanMap attachmentCartesian)
open SignatureNativeSmallAttachmentModels (Attachment)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativeSmallAttachmentCandidateBaseChange (localizedInitial_of_cartesian)
open SignatureNativeRelativeKanSmallness (Small pushout_small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion) (X : P.models.Obj)

/-- Use the actual guarded rule and its existing seed and result slice. -/
def span : Span (D.space X) where
  guard := rule.guard.space X
  seed := (entry.family X).family.total
  cell := rule.input.space X
  includeGuard := includeGuard rule X
  boundary := guardValue rule X
  seedOver := seedOver (entry := entry) X
  cellOver := index rule X
  agrees := fits rule X

variable {X} {Y : P.models.Obj} (f : P.models.Hom X Y)

def spanMap : SpanMap (D.change f) (span rule X) (span rule Y) where
  guard := rule.guard.change f
  seed := (entry.change f).value
  cell := rule.input.change f
  includes := rule.includeGuard.natural f
  boundary := rule.boundary.natural f
  seed_over := Map.equal_of_apply_eq (entry.change f).over
  cell_over := (rule.result.natural f).symm

/-- A later small display receives the whole raw guarded attachment,
    retaining both the existing result family and the original new cell. -/
def attachment : Attachment D where
  total X := (span rule X).attached
  project X := (span rule X).project
  map f := ⟨(spanMap rule f).map, fun point => congrArg (fun map => map.apply point) (spanMap rule f).map_over⟩
  map_id X := by
    apply SignatureNativePrefixCellAttachment.ext (includeGuard rule X) (guardValue rule X)
    · exact congrArg (fun map => map.thenMap (SignatureNativePrefixGuardedCellAttachment.oldLeg rule X)) (entry.map_id X)
    · exact congrArg (fun map => map.thenMap (SignatureNativePrefixGuardedCellAttachment.newLeg rule X)) (rule.input.change_id X)
  map_comp {X Y Z} f g := by
    apply SignatureNativePrefixCellAttachment.ext (includeGuard rule X) (guardValue rule X)
    · exact congrArg (fun map => map.thenMap (SignatureNativePrefixGuardedCellAttachment.oldLeg rule Z)) (entry.map_comp f g)
    · exact congrArg (fun map => map.thenMap (SignatureNativePrefixGuardedCellAttachment.newLeg rule Z)) (rule.input.change_comp f g)

theorem small {X : P.models.Obj} (seed : Small.{u} (entry.family X).family.total)
    (cell : Small.{u} (rule.input.space X)) : Small.{u} ((attachment rule).total X) :=
  pushout_small (includeGuard rule X) (guardValue rule X) seed cell

private abbrev guardTarget := ((span rule Y).guardOver).pullback (D.change f)
private abbrev cellTarget := (rule.result.map Y).pullback (D.change f)

private def forgetGuard : Map (guardTarget rule f) (cellTarget rule f) where
  apply point := ⟨(point.val.1, point.val.2.val),
    (congrArg (fun map => map.apply point.val.2) (fits rule Y)).symm.trans point.property⟩
  natural _ _ := Subtype.ext rfl

variable (cells : TotalPullback (D.change f) (rule.result.map Y) (rule.result.map X) (rule.input.change f))

private abbrev sourceCell := (forgetGuard rule f).thenMap cells.unpack

private theorem sourceActive {d : Nat} (point : (guardTarget rule f).At d) :
    (rule.originalArity.face X).Holds ((sourceCell rule f cells).apply point) := by
  have named : (rule.input.change f).apply ((sourceCell rule f cells).apply point) = point.val.2.val :=
    congrArg (fun map => map.apply ((forgetGuard rule f).apply point)) cells.unpack_right
  change ((rule.originalArity.face X).extent ((sourceCell rule f cells).apply point)).holds
    BoundSides.CubeSub.identity
  rw [← rule.originalArity.face_change f ((sourceCell rule f cells).apply point)]
  change ((rule.originalArity.face Y).extent ((rule.input.change f).apply ((sourceCell rule f cells).apply point))).holds _
  rw [named]
  exact point.val.2.property

private def unpackGuard : Map (guardTarget rule f) (rule.guard.space X) where
  apply point := ⟨(sourceCell rule f cells).apply point, sourceActive rule f cells point⟩
  natural point sub := Subtype.ext ((sourceCell rule f cells).natural point sub)

/-- Cartesian input transport reflects the original guard and keeps
    the guard square Cartesian in the full result slice. -/
def guardCartesian : TotalPullback (D.change f) (span rule Y).guardOver (span rule X).guardOver (spanMap rule f).guard where
  square := (spanMap rule f).guard_over.symm
  unpack := unpackGuard rule f cells
  unpack_left := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply ((unpackGuard rule f cells).apply point)) (fits rule X)).trans
      (congrArg (fun map => map.apply ((forgetGuard rule f).apply point)) cells.unpack_left)
  unpack_right := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply ((forgetGuard rule f).apply point)) cells.unpack_right)
  unpack_pair {d} point := by
    let raw := (TotalPullback.pair (span rule X).guardOver (spanMap rule f).guard (spanMap rule f).guard_over.symm).apply point
    let cell := (TotalPullback.pair (rule.result.map X) (rule.input.change f) cells.square).apply point.val
    have coords : (forgetGuard rule f).apply raw = cell :=
      Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) (fits rule X)) rfl)
    exact Subtype.ext ((congrArg cells.unpack.apply coords).trans (cells.unpack_pair point.val))

variable (seeds : TotalPullback (D.change f) (entry.family Y).family.projection
  (entry.family X).family.projection (entry.change f).value)

/-- The named raw seed of a checked guarded rule carries the exact
    Cartesian square inherited from its seed and input charts. -/
def cartesian : TotalPullback (D.change f) ((attachment rule).project Y)
    ((attachment rule).project X) ((attachment rule).map f).value :=
  attachmentCartesian (spanMap rule f) seeds cells (guardCartesian rule f cells)

variable (baseSmall : ∀ X, Small.{u} (D.space X))
  (seedSmall : ∀ X, Small.{u} (entry.family X).family.total)
  (inputSmall : ∀ X, Small.{u} (rule.input.space X))

/-- Install the guarded raw attachment in an actual small display.
    The relative Cartesian tests use the original checked projections
    at each marked earlier arrow. -/
def localizedInitial {start : P.models.Obj}
    (prior : Initial (D := Localization.category (D := P.models) P.Marked) start)
    (relative : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      Kan Cofibrations.original (D.change f))
    (cells : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      TotalPullback (D.change f) (rule.result.map Y) (rule.result.map X) (rule.input.change f))
    (seeds : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      TotalPullback (D.change f) (entry.family Y).family.projection (entry.family X).family.projection (entry.change f).value) :
    Initial (D := Localized (attachment rule))
      (candidate baseSmall (small rule (seedSmall start) (inputSmall start))) :=
  localizedInitial_of_cartesian (attachment rule) baseSmall (fun X => small rule (seedSmall X) (inputSmall X)) prior
    relative (fun f marked => cartesian rule f (cells f marked) (seeds f marked))

end
end NatCubical.Glue.Sections.SignatureNativeGuardedAttachmentCandidates
