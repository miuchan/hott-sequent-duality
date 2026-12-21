import CubicalSignatureNativeExpandedLoopAttachment
import CubicalSignatureNativePrefixFiniteCellAttachments
import CubicalSignatureNativeCodeLineGeometry

namespace NatCubical.Glue.Sections.SignatureNativeExpandedIntervalAttachment

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixCartesianAttachmentBaseChange (Span SpanMap attachmentCartesian)
open SignatureNativePrefixFiniteCellAttachments (coproduct route insert)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap cylinder_id cylinder_comp)
open SignatureAlgebraMapCubes (forget)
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

/-- The two boundary maps have actual strict reads in the raw guarded
    attachment at each original model and each generalized argument. -/
structure Endpoints where
  point : ∀ X : P.models.Obj, Bool → Map (rule.input.space X) ((first rule).total X)
  result : ∀ X side, (point X side).thenMap ((first rule).project X) = rule.result.map X
  natural : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y) (side : Bool),
    (point X side).thenMap ((first rule).map f).value = (rule.input.change f).thenMap (point Y side)

variable (ends : Endpoints rule)
variable (X : P.models.Obj)

abbrev signed (A : Context.{u}) := coproduct (fun _ : Bool => A)
abbrev lineCell := Cylinder (rule.input.space X)

private def signedArity (A : Context.{u}) : Map (signed A) A := route fun _ => Map.identityMap _

private def includeEnds (A : Context.{u}) : Map (signed A) (Cylinder A) := route fun side => endpointMap A side

/-- Attach one entire interval, with the lower and upper endpoints
    glued along the independently specified signed maps. -/
def span : Span (D.space X) where
  guard := signed (rule.input.space X)
  seed := (first rule).total X
  cell := lineCell rule X
  includeGuard := includeEnds (rule.input.space X)
  boundary := route (ends.point X)
  seedOver := (first rule).project X
  cellOver := (forget (rule.input.space X) 1).thenMap (rule.result.map X)
  agrees := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) (ends.result X point.1)

abbrev earlierLeg := SignatureNativePrefixCellAttachment.seed (span rule ends X).includeGuard (span rule ends X).boundary
abbrev lineLeg := SignatureNativePrefixCellAttachment.cell (span rule ends X).includeGuard (span rule ends X).boundary

theorem endpoint_glue (side : Bool) :
    (endpointMap (rule.input.space X) side).thenMap (lineLeg rule ends X) =
      (ends.point X side).thenMap (earlierLeg rule ends X) :=
  (congrArg (insert (fun _ : Bool => rule.input.space X) side).thenMap
    (SignatureNativePrefixCellAttachment.glue (span rule ends X).includeGuard (span rule ends X).boundary)).symm

variable {X} {Y : P.models.Obj} (f : P.models.Hom X Y)

private def signedChange : Map (signed (rule.input.space X)) (signed (rule.input.space Y)) where
  apply point := ⟨point.1, (rule.input.change f).apply point.2⟩
  natural point sub := congrArg (Sigma.mk point.1) ((rule.input.change f).natural point.2 sub)

def spanMap : SpanMap (D.change f) (span rule ends X) (span rule ends Y) where
  guard := signedChange rule f
  seed := ((first rule).map f).value
  cell := cylinderMap (rule.input.change f)
  includes := rfl
  boundary := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) (ends.natural f point.1)
  seed_over := Map.equal_of_apply_eq ((first rule).map f).over
  cell_over := congrArg (forget (rule.input.space X) 1).thenMap (rule.result.natural f).symm

/-- Changes of the earlier model act on the whole interval and both
    specified boundary reads in the original computed result slice. -/
def attachment : Attachment D where
  total X := (span rule ends X).attached
  project X := (span rule ends X).project
  map f := ⟨(spanMap rule ends f).map, fun point => congrArg (fun map => map.apply point) (spanMap rule ends f).map_over⟩
  map_id X := by
    apply SignatureNativePrefixCellAttachment.ext (span rule ends X).includeGuard (span rule ends X).boundary
    · exact congrArg (fun map => map.thenMap (earlierLeg rule ends X)) ((first rule).map_id X)
    · exact congrArg (fun map => map.thenMap (lineLeg rule ends X))
        ((congrArg cylinderMap (rule.input.change_id X)).trans (cylinder_id _))
  map_comp {X Y Z} f g := by
    apply SignatureNativePrefixCellAttachment.ext (span rule ends X).includeGuard (span rule ends X).boundary
    · exact congrArg (fun map => map.thenMap (earlierLeg rule ends Z)) ((first rule).map_comp f g)
    · exact congrArg (fun map => map.thenMap (lineLeg rule ends Z))
        ((congrArg cylinderMap (rule.input.change_comp f g)).trans (cylinder_comp _ _))

theorem move_earlier : (earlierLeg rule ends X).thenMap ((attachment rule ends).map f).value =
    ((first rule).map f).value.thenMap (earlierLeg rule ends Y) := rfl

theorem move_line : (lineLeg rule ends X).thenMap ((attachment rule ends).map f).value =
    (cylinderMap (rule.input.change f)).thenMap (lineLeg rule ends Y) := rfl

private theorem line_small (input : Small.{u} (rule.input.space X)) : Small.{u} (lineCell rule X) := by
  intro d
  let clock : SmallAt.{u,0} ((representable 1).At d) :=
    ⟨⟨ULift.{u,0} ((representable 1).At d), ULift.down, fun point => ⟨ULift.up point, rfl⟩⟩⟩
  exact (input d).product clock

theorem small (old : Small.{u} (entry.family X).family.total) (input : Small.{u} (rule.input.space X)) :
    Small.{u} ((attachment rule ends).total X) :=
  pushout_small (span rule ends X).includeGuard (span rule ends X).boundary
    (SignatureNativeGuardedAttachmentCandidates.small rule old input) (line_small rule input)

private theorem signed_over :
    (span rule ends X).guardOver = (signedArity (rule.input.space X)).thenMap (rule.result.map X) :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) (ends.result X point.1)

private def forgetSign : Map (((signedArity (rule.input.space Y)).thenMap (rule.result.map Y)).pullback (D.change f))
    ((rule.result.map Y).pullback (D.change f)) where
  apply point := ⟨(point.val.1, point.val.2.2), point.property⟩
  natural _ _ := Subtype.ext rfl

private def forgetPhase : Map (((span rule ends Y).cellOver).pullback (D.change f))
    ((rule.result.map Y).pullback (D.change f)) where
  apply point := ⟨(point.val.1, point.val.2.1), point.property⟩
  natural _ _ := Subtype.ext rfl

variable (cells : TotalPullback (D.change f) (rule.result.map Y) (rule.result.map X) (rule.input.change f))

private def signedCartesian : TotalPullback (D.change f)
    ((signedArity (rule.input.space Y)).thenMap (rule.result.map Y))
    ((signedArity (rule.input.space X)).thenMap (rule.result.map X)) (signedChange rule f) where
  square := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) cells.square
  unpack := ⟨fun point => ⟨point.val.2.1, cells.unpack.apply ((forgetSign rule f).apply point)⟩,
    fun point sub => congrArg (Sigma.mk point.val.2.1)
      ((cells.unpack.natural ((forgetSign rule f).apply point) sub).trans
        (congrArg cells.unpack.apply ((forgetSign rule f).natural point sub).symm))⟩
  unpack_left := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ((forgetSign rule f).apply point)) cells.unpack_left
  unpack_right := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.val.2.1)
    (congrArg (fun map => map.apply ((forgetSign rule f).apply point)) cells.unpack_right)
  unpack_pair point := congrArg (Sigma.mk point.1)
    ((congrArg cells.unpack.apply (Subtype.ext rfl)).trans (cells.unpack_pair point.2))

private def guardCartesian :
    TotalPullback (D.change f) (span rule ends Y).guardOver (span rule ends X).guardOver (spanMap rule ends f).guard :=
  (signed_over rule ends (X := Y)).symm ▸ (signed_over rule ends (X := X)).symm ▸ signedCartesian rule f cells

/-- Both the signed endpoint labels and the whole clock stay fixed by
    lifting the original input pullback. -/
def lineCartesian : TotalPullback (D.change f) (span rule ends Y).cellOver (span rule ends X).cellOver (spanMap rule ends f).cell where
  square := (spanMap rule ends f).cell_over.symm
  unpack := ⟨fun point => (cells.unpack.apply ((forgetPhase rule ends f).apply point), point.val.2.2),
    fun point sub => Prod.ext ((cells.unpack.natural ((forgetPhase rule ends f).apply point) sub).trans
      (congrArg cells.unpack.apply ((forgetPhase rule ends f).natural point sub).symm)) rfl⟩
  unpack_left := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ((forgetPhase rule ends f).apply point)) cells.unpack_left
  unpack_right := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply ((forgetPhase rule ends f).apply point)) cells.unpack_right) rfl
  unpack_pair point := Prod.ext ((congrArg cells.unpack.apply (Subtype.ext rfl)).trans (cells.unpack_pair point.1)) rfl

/-- The old Cartesian seed and input tests give Cartesian changes for
    the successive attachment with the independent signed endpoints. -/
def cartesian
    (seeds : TotalPullback (D.change f) (entry.family Y).family.projection
      (entry.family X).family.projection (entry.change f).value) :
    TotalPullback (D.change f) ((attachment rule ends).project Y)
      ((attachment rule ends).project X) ((attachment rule ends).map f).value :=
  attachmentCartesian (spanMap rule ends f) (SignatureNativeGuardedAttachmentCandidates.cartesian rule f cells seeds)
    (lineCartesian rule ends f cells) (guardCartesian rule ends f cells)

variable (baseSmall : ∀ X, Small.{u} (D.space X))
  (seedSmall : ∀ X, Small.{u} (entry.family X).family.total)
  (inputSmall : ∀ X, Small.{u} (rule.input.space X))

/-- The whole guarded seed with the relative interval has a small
    free completion in the ordinary marked localization. -/
def localizedInitial {start : P.models.Obj}
    (prior : Initial (D := Localization.category (D := P.models) P.Marked) start)
    (relative : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      Kan Cofibrations.original (D.change f))
    (cells : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      TotalPullback (D.change f) (rule.result.map Y) (rule.result.map X) (rule.input.change f))
    (seeds : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      TotalPullback (D.change f) (entry.family Y).family.projection
        (entry.family X).family.projection (entry.change f).value) :
    Initial (D := Localized (attachment rule ends))
      (candidate baseSmall (small rule ends (seedSmall start) (inputSmall start))) :=
  localizedInitial_of_cartesian (attachment rule ends) baseSmall (fun X => small rule ends (seedSmall X) (inputSmall X)) prior
    relative (fun f marked => cartesian rule ends f (cells f marked) (seeds f marked))

end
end NatCubical.Glue.Sections.SignatureNativeExpandedIntervalAttachment
