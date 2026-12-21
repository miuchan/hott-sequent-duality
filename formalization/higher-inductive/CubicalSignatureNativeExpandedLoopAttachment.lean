import CubicalSignatureNativeGuardedAttachmentCandidates
import CubicalSignatureNativePrefixLoopAttachment

namespace NatCubical.Glue.Sections.SignatureNativeExpandedLoopAttachment

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixGuardedCellAttachment (newLeg)
open SignatureNativePrefixCartesianAttachmentBaseChange (Span SpanMap attachmentCartesian)
open SignatureNativePrefixLoopAttachment (Identify projection vertex mapAlong mapAlong_point)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeSmallAttachmentModels (Attachment)
open SignatureNativeRelativeKanSmallness (Small SmallAt pushout_small)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativeSmallAttachmentCandidateBaseChange (localizedInitial_of_cartesian)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open GuardedDerivedInitiality (Initial)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion)

abbrev first := SignatureNativeGuardedAttachmentCandidates.attachment rule

variable (X : P.models.Obj)

abbrev loopCell := SignatureNativePrefixLoopAttachment.attachment (rule.input.space X)

/-- Attach the full loop at the chosen constructor in the entire
    original guarded attachment. Its vertex lies over the literal result. -/
def span : Span (D.space X) where
  guard := rule.input.space X
  seed := (first rule).total X
  cell := loopCell rule X
  includeGuard := vertex (rule.input.space X)
  boundary := newLeg rule X
  seedOver := (first rule).project X
  cellOver := (projection (rule.input.space X)).thenMap (rule.result.map X)
  agrees := rfl

abbrev earlierLeg := SignatureNativePrefixCellAttachment.seed (span rule X).includeGuard (span rule X).boundary
abbrev loopLeg := SignatureNativePrefixCellAttachment.cell (span rule X).includeGuard (span rule X).boundary

theorem vertex_glue : ((span rule X).includeGuard).thenMap (loopLeg rule X) =
    ((span rule X).boundary).thenMap (earlierLeg rule X) :=
  (SignatureNativePrefixCellAttachment.glue (span rule X).includeGuard (span rule X).boundary).symm

variable {X} {Y : P.models.Obj} (f : P.models.Hom X Y)

def spanMap : SpanMap (D.change f) (span rule X) (span rule Y) where
  guard := rule.input.change f
  seed := ((first rule).map f).value
  cell := (mapAlong (rule.input.change f)).value
  includes := mapAlong_point (rule.input.change f)
  boundary := rfl
  seed_over := Map.equal_of_apply_eq ((first rule).map f).over
  cell_over := congrArg (projection (rule.input.space X)).thenMap (rule.result.natural f).symm

/-- The whole guarded point and its attached loop move together under
    every original model map in the result slice. -/
def attachment : Attachment D where
  total X := (span rule X).attached
  project X := (span rule X).project
  map f := ⟨(spanMap rule f).map, fun point => congrArg (fun map => map.apply point) (spanMap rule f).map_over⟩
  map_id X := by
    apply SignatureNativePrefixCellAttachment.ext (span rule X).includeGuard (span rule X).boundary
    · exact congrArg (fun map => map.thenMap (earlierLeg rule X)) ((first rule).map_id X)
    · exact congrArg (fun map => (mapAlong map).value.thenMap (loopLeg rule X)) (rule.input.change_id X)
  map_comp {X Y Z} f g := by
    apply SignatureNativePrefixCellAttachment.ext (span rule X).includeGuard (span rule X).boundary
    · exact congrArg (fun map => map.thenMap (earlierLeg rule Z)) ((first rule).map_comp f g)
    · exact congrArg (fun map => (mapAlong map).value.thenMap (loopLeg rule Z)) (rule.input.change_comp f g)

theorem move_earlier : (earlierLeg rule X).thenMap ((attachment rule).map f).value =
    ((first rule).map f).value.thenMap (earlierLeg rule Y) := rfl

theorem move_loop : (loopLeg rule X).thenMap ((attachment rule).map f).value =
    (mapAlong (rule.input.change f)).value.thenMap (loopLeg rule Y) := rfl

/-- The quotient identifying the two endpoints has a lower-universe
    presentation in each degree, and products retain smallness. -/
theorem loop_small (input : Small.{u} (rule.input.space X)) : Small.{u} (loopCell rule X) := by
  intro d
  let clock : SmallAt.{u,0} (Quot (@Identify d)) :=
    ⟨⟨ULift.{u,0} (Quot (@Identify d)), ULift.down, fun point => ⟨ULift.up point, rfl⟩⟩⟩
  exact (input d).product clock

theorem small (old : Small.{u} (entry.family X).family.total) (input : Small.{u} (rule.input.space X)) :
    Small.{u} ((attachment rule).total X) :=
  pushout_small (span rule X).includeGuard (span rule X).boundary
    (SignatureNativeGuardedAttachmentCandidates.small rule old input) (loop_small rule input)

private def forgetPhase : Map (((span rule Y).cellOver).pullback (D.change f))
    ((rule.result.map Y).pullback (D.change f)) where
  apply point := ⟨(point.val.1, point.val.2.1), point.property⟩
  natural _ _ := Subtype.ext rfl

variable (cells : TotalPullback (D.change f) (rule.result.map Y) (rule.result.map X) (rule.input.change f))

/-- The clock coordinate is carried unchanged when lifting the original
    input pullback to the whole loop cell. -/
def loopCartesian : TotalPullback (D.change f) (span rule Y).cellOver (span rule X).cellOver (spanMap rule f).cell where
  square := (spanMap rule f).cell_over.symm
  unpack := ⟨fun point => (cells.unpack.apply ((forgetPhase rule f).apply point), point.val.2.2),
    fun point sub => Prod.ext (((cells.unpack).natural ((forgetPhase rule f).apply point) sub).trans
      (congrArg cells.unpack.apply ((forgetPhase rule f).natural point sub).symm)) rfl⟩
  unpack_left := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ((forgetPhase rule f).apply point)) cells.unpack_left
  unpack_right := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply ((forgetPhase rule f).apply point)) cells.unpack_right) rfl
  unpack_pair point := Prod.ext ((congrArg cells.unpack.apply (Subtype.ext rfl)).trans (cells.unpack_pair point.1)) rfl

/-- The second attachment inherits the original Cartesian seed and
    input comparisons. No additional change of the result slice is made. -/
def cartesian
    (seeds : TotalPullback (D.change f) (entry.family Y).family.projection
      (entry.family X).family.projection (entry.change f).value) :
    TotalPullback (D.change f) ((attachment rule).project Y)
      ((attachment rule).project X) ((attachment rule).map f).value :=
  attachmentCartesian (spanMap rule f) (SignatureNativeGuardedAttachmentCandidates.cartesian rule f cells seeds)
    (loopCartesian rule f cells) cells

variable (baseSmall : ∀ X, Small.{u} (D.space X))
  (seedSmall : ∀ X, Small.{u} (entry.family X).family.total)
  (inputSmall : ∀ X, Small.{u} (rule.input.space X))

/-- The original guarded seed and all attached loops admit one small
    free completion in the localization, over the actual prior prefix. -/
def localizedInitial {start : P.models.Obj}
    (prior : Initial (D := Localization.category (D := P.models) P.Marked) start)
    (relative : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      Kan Cofibrations.original (D.change f))
    (cells : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      TotalPullback (D.change f) (rule.result.map Y) (rule.result.map X) (rule.input.change f))
    (seeds : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      TotalPullback (D.change f) (entry.family Y).family.projection
        (entry.family X).family.projection (entry.change f).value) :
    Initial (D := Localized (attachment rule))
      (candidate baseSmall (small rule (seedSmall start) (inputSmall start))) :=
  localizedInitial_of_cartesian (attachment rule) baseSmall (fun X => small rule (seedSmall X) (inputSmall X)) prior
    relative (fun f marked => cartesian rule f (cells f marked) (seeds f marked))

end
end NatCubical.Glue.Sections.SignatureNativeExpandedLoopAttachment
