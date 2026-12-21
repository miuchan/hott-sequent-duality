import CubicalSignatureNativeExpandedIntervalAttachment
import CubicalSignatureNativeExpandedEndpointPaths
import CubicalSignatureNativeExpandedLoopDisplay

namespace NatCubical.Glue.Sections.SignatureNativeExpandedIntervalModels

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead rule installed)
open SignatureNativeExpandedAttachmentSite (memberSite expandedMeaning expandedMeaning_motion)
open SignatureNativeExpandedEndpointIdentity (next)
open SignatureNativeExpandedEndpointPaths (RawPath fromPath toPath to_from)
open SignatureNativeExpandedLoopDisplay (resultAt family out back back_out read_ext)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember members_at)
open SignatureNativeExpandedIntervalAttachment (Endpoints span lineCell earlierLeg lineLeg endpoint_glue)
open SignatureNativePrefixCellAttachment (Cocone)
open SignatureNativeCodeLinePullbacks (endpointMap)
open SignatureAlgebraMapCubes (forget)
open SignatureNativeSmallAttachmentModels (Model category)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u v
noncomputable section
set_option maxHeartbeats 800000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  {first last : RawTerm}
  (lower : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) first)
  (upper : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) last)

abbrev geometry (boundary : Endpoints (rule head)) :=
  SignatureNativeExpandedIntervalAttachment.attachment (rule head) boundary
abbrev geometric (boundary : Endpoints (rule head)) := category (geometry head boundary)
abbrev native (support : P.Supported head.result) := (next head lower upper support).models

variable (boundary : Endpoints (rule head))

/-- The two original signed reads must factor through the raw guarded
    name, in their actual computed result slice. -/
def Realizes : Prop :=
  ∀ (X : (installed head).models.Obj) (side : Bool),
    ((SignatureNativeExpandedEndpointPaths.ends head lower upper side).map X).thenMap (out head X).value =
      (boundary.point X.old side).thenMap X.name.value

variable (realization : Realizes head lower upper boundary)
variable (X : (installed head).models.Obj)

/-- Read a complete named path in the larger chosen family at its
    actual native result index. -/
def readLine (path : RawPath head lower upper X) : Map (lineCell (rule head) X.old) X.total :=
  path.val.value.thenMap (out head X).value

private theorem line_over (path : RawPath head lower upper X) :
    (readLine head lower upper X path).thenMap X.project = (span (rule head) boundary X.old).cellOver := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((out head X).over (path.val.value.apply point)).trans
    (congrArg (resultAt head X).apply (path.val.over point))

include realization in
private theorem line_side (path : RawPath head lower upper X) (side : Bool) :
    (endpointMap ((rule head).input.space X.old) side).thenMap (readLine head lower upper X path) =
      (boundary.point X.old side).thenMap X.name.value :=
  (congrArg (fun map => map.thenMap (out head X).value) (path.property side)).trans (realization X side)

include realization in
theorem reads_endpoint (path : RawPath head lower upper X) (side : Bool) :
    (endpointMap ((rule head).input.space X.old) side).thenMap (readLine head lower upper X path) =
      (boundary.point X.old side).thenMap X.name.value :=
  line_side head lower upper boundary realization X path side

/-- The checked path extends the original guard cocone with its full
    interval, retaining both original endpoint readings. -/
def readName (path : RawPath head lower upper X) :
    FamilyMap ((geometry head boundary).project X.old) X.project (Map.identityMap _) :=
  Cocone.name (span (rule head) boundary X.old).includeGuard (span (rule head) boundary X.old).boundary
    (span (rule head) boundary X.old).agrees
    { onSeed := X.name.value
      onCell := readLine head lower upper X path
      seedOver := Map.equal_of_apply_eq X.name.over
      cellOver := line_over head lower upper boundary X path
      agrees := Map.equal_of_apply_eq fun point =>
        congrArg (fun map => map.apply point.2) (line_side head lower upper boundary realization X path point.1).symm }

def readAt (path : RawPath head lower upper X) : (geometric head boundary).Obj :=
  ⟨X.display, readName head lower upper boundary realization X path⟩

theorem reads_earlier (path : RawPath head lower upper X) :
    (earlierLeg (rule head) boundary X.old).thenMap (readAt head lower upper boundary realization X path).name.value =
      X.name.value := rfl

theorem reads_line (path : RawPath head lower upper X) :
    (lineLeg (rule head) boundary X.old).thenMap (readAt head lower upper boundary realization X path).name.value =
      readLine head lower upper X path := rfl

variable (support : P.Supported head.result)

def read (Y : (native head lower upper support).Obj) : (geometric head boundary).Obj :=
  readAt head lower upper boundary realization Y.old (toPath head lower upper support Y)

section Write

variable (M : (geometric head boundary).Obj)

def earlier : (installed head).models.Obj where
  display := M.display
  name := ⟨(earlierLeg (rule head) boundary M.old).thenMap M.name.value, fun point =>
    M.name.over ((earlierLeg (rule head) boundary M.old).apply point)⟩

private abbrev rawLine := (lineLeg (rule head) boundary M.old).thenMap M.name.value
private abbrev parameter := forget ((rule head).input.space M.old) 1

private theorem raw_fits :
    (rawLine head boundary M).thenMap M.project =
      (parameter head boundary M).thenMap (resultAt head (earlier head boundary M)) :=
  Map.equal_of_apply_eq fun point => M.name.over ((lineLeg (rule head) boundary M.old).apply point)

private def cutLine : FamilyMap (parameter head boundary M) (family head (earlier head boundary M)).family.projection (Map.identityMap _) :=
  back head (earlier head boundary M) (parameter head boundary M) (rawLine head boundary M) (raw_fits head boundary M)

private theorem cut_writes :
    (cutLine head boundary M).value.thenMap (out head (earlier head boundary M)).value = rawLine head boundary M :=
  back_out head (earlier head boundary M) (parameter head boundary M) (rawLine head boundary M) (raw_fits head boundary M)

private def checkedSide (side : Bool) :
    FamilyMap (Map.identityMap _) (family head (earlier head boundary M)).family.projection (Map.identityMap _) where
  value := (SignatureNativeExpandedEndpointPaths.ends head lower upper side).map (earlier head boundary M)
  over point := congrArg (fun map => (map.map (earlier head boundary M)).apply point)
    (members_at (expandedMeaning head) (expandedMeaning_motion head) lower upper side)

include realization in
private theorem cut_side (side : Bool) :
    (endpointMap ((rule head).input.space M.old) side).thenMap (cutLine head boundary M).value =
        (checkedSide head lower upper boundary M side).value := by
  let X := earlier head boundary M
  let endMap := endpointMap ((rule head).input.space M.old) side
  let registered : FamilyMap (Map.identityMap _) (family head X).family.projection (Map.identityMap _) :=
    ⟨endMap.thenMap (cutLine head boundary M).value, fun point => (cutLine head boundary M).over (endMap.apply point)⟩
  have same : registered.value.thenMap (out head X).value =
      (checkedSide head lower upper boundary M side).value.thenMap (out head X).value :=
    (congrArg endMap.thenMap (cut_writes head boundary M)).trans
      ((congrArg (fun map => map.thenMap M.name.value) (endpoint_glue (rule head) boundary M.old side)).trans
        (realization X side).symm)
  exact congrArg FamilyMap.value (read_ext head X same)

/-- The actual chosen display reads the whole signed interval and
    its two independently checked endpoint sections. -/
def namePath : RawPath head lower upper (earlier head boundary M) :=
  ⟨cutLine head boundary M, cut_side head lower upper boundary realization M⟩

def write : (native head lower upper support).Obj :=
  fromPath head lower upper (earlier head boundary M) support (namePath head lower upper boundary realization M)

theorem write_exact :
    toPath head lower upper support (write head lower upper boundary realization support M) =
      namePath head lower upper boundary realization M :=
  to_from head lower upper support (namePath head lower upper boundary realization M)

private theorem restore_name :
    readAt head lower upper boundary realization (earlier head boundary M) (namePath head lower upper boundary realization M) = M := by
  let named := readName head lower upper boundary realization (earlier head boundary M) (namePath head lower upper boundary realization M)
  have restored : (lineLeg (rule head) boundary M.old).thenMap named.value = rawLine head boundary M :=
    cut_writes head boundary M
  have values : named.value = M.name.value :=
    SignatureNativePrefixCellAttachment.ext (span (rule head) boundary M.old).includeGuard (span (rule head) boundary M.old).boundary rfl restored
  have equal : named = M.name := FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) values
  exact (congrArg (Model.mk M.display) equal).trans (by cases M; rfl)

/-- Reading the actual checked expansion recovers the original
    displayed interval name on every probe. -/
theorem read_write : read head lower upper boundary realization support (write head lower upper boundary realization support M) = M :=
  (congrArg (readAt head lower upper boundary realization (earlier head boundary M))
    (write_exact head lower upper boundary realization support M)).trans (restore_name head lower upper boundary realization M)

end Write
end
end NatCubical.Glue.Sections.SignatureNativeExpandedIntervalModels
