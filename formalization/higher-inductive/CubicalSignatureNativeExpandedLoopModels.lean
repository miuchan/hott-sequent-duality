import CubicalSignatureNativeExpandedLoopAttachment
import CubicalSignatureNativeExpandedLoopDisplay
import CubicalSignatureNativeExpandedAttachmentLoop

namespace NatCubical.Glue.Sections.SignatureNativeExpandedLoopModels

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead rule installed)
open SignatureNativeExpandedAttachmentDownstream (Reflexive selectedMember)
open SignatureNativeExpandedAttachmentIdentity (next)
open SignatureNativeExpandedAttachmentLoop (RawLoop toLoop fromLoop to_from)
open SignatureNativeExpandedLoopAttachment (span loopCell earlierLeg loopLeg vertex_glue)
open SignatureNativeExpandedLoopDisplay (family resultAt out back back_out read_ext selected_point)
open SignatureNativePrefixGuardedCellAttachment (newLeg)
open SignatureNativePrefixLoopAttachment (Loop projection)
open SignatureNativePrefixCellAttachment (Cocone)
open SignatureNativeSmallAttachmentModels (Model category)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u v
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)

abbrev geometry := SignatureNativeExpandedLoopAttachment.attachment (rule head)
abbrev geometric := category (geometry head)
abbrev native (reflexive : Reflexive host) (support : P.Supported head.result) := (next head reflexive support).models

variable (reflexive : Reflexive host) (X : (installed head).models.Obj)

/-- Read the whole named loop in the ambient chosen result display,
    retaining the actual computed result index at each probe. -/
def readLoop (loop : RawLoop head reflexive X) : Map (loopCell (rule head) X.old) X.total :=
  loop.val.name.value.thenMap (out head X).value

private theorem loop_over (loop : RawLoop head reflexive X) :
    (readLoop head reflexive X loop).thenMap X.project = (span (rule head) X.old).cellOver := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((out head X).over (loop.val.name.value.apply point)).trans
    (congrArg (resultAt head X).apply (loop.val.name.over point))

private theorem loop_vertex (loop : RawLoop head reflexive X) :
    (span (rule head) X.old).includeGuard.thenMap (readLoop head reflexive X loop) =
      (newLeg (rule head) X.old).thenMap X.name.value :=
  (congrArg (fun map => map.thenMap (out head X).value) (loop.val.name_point.trans loop.property)).trans
    (selected_point head reflexive X)

/-- The whole checked loop and the original guarded name form the
    literal cocone under this successive attachment. -/
def readName (loop : RawLoop head reflexive X) :
    FamilyMap ((geometry head).project X.old) X.project (Map.identityMap _) :=
  Cocone.name (span (rule head) X.old).includeGuard (span (rule head) X.old).boundary (span (rule head) X.old).agrees
    { onSeed := X.name.value
      onCell := readLoop head reflexive X loop
      seedOver := Map.equal_of_apply_eq X.name.over
      cellOver := loop_over head reflexive X loop
      agrees := (loop_vertex head reflexive X loop).symm }

def readAt (loop : RawLoop head reflexive X) : (geometric head).Obj :=
  ⟨X.display, readName head reflexive X loop⟩

theorem reads_earlier (loop : RawLoop head reflexive X) :
    (earlierLeg (rule head) X.old).thenMap (readAt head reflexive X loop).name.value = X.name.value := rfl

theorem reads_loop (loop : RawLoop head reflexive X) :
    (loopLeg (rule head) X.old).thenMap (readAt head reflexive X loop).name.value = readLoop head reflexive X loop := rfl

variable (support : P.Supported head.result)

def read (Y : (native head reflexive support).Obj) : (geometric head).Obj :=
  readAt head reflexive Y.old (toLoop head reflexive support Y)

section Write

variable (M : (geometric head).Obj)

/-- Restrict the entire name to the original guard attachment. -/
def earlier : (installed head).models.Obj where
  display := M.display
  name := ⟨(earlierLeg (rule head) M.old).thenMap M.name.value, fun point =>
    M.name.over ((earlierLeg (rule head) M.old).apply point)⟩

private abbrev rawLoop := (loopLeg (rule head) M.old).thenMap M.name.value
private abbrev parameter := projection ((rule head).input.space M.old)

private theorem raw_fits :
    (rawLoop head M).thenMap M.project = (parameter head M).thenMap (resultAt head (earlier head M)) :=
  Map.equal_of_apply_eq fun point => M.name.over ((loopLeg (rule head) M.old).apply point)

private def cutLoop : FamilyMap (parameter head M) (family head (earlier head M)).family.projection (Map.identityMap _) :=
  back head (earlier head M) (parameter head M) (rawLoop head M) (raw_fits head M)

private theorem cut_writes :
    (cutLoop head M).value.thenMap (out head (earlier head M)).value = rawLoop head M :=
  back_out head (earlier head M) (parameter head M) (rawLoop head M) (raw_fits head M)

private def checkedPoint : FamilyMap (Map.identityMap _) (family head (earlier head M)).family.projection (Map.identityMap _) where
  value := (selectedMember head reflexive).value.map (earlier head M)
  over point := congrArg (fun map => (map.map (earlier head M)).apply point) (selectedMember head reflexive).sectionAt

private theorem cut_point :
    (Loop.read (cutLoop head M)).point = (checkedPoint head reflexive M).value := by
  let X := earlier head M
  let registered : FamilyMap (Map.identityMap _) (family head X).family.projection (Map.identityMap _) :=
    ⟨(Loop.read (cutLoop head M)).point, fun point => congrArg (fun map => map.apply point) (Loop.read (cutLoop head M)).pointOver⟩
  have same : registered.value.thenMap (out head X).value =
      (checkedPoint head reflexive M).value.thenMap (out head X).value :=
    (congrArg ((span (rule head) M.old).includeGuard).thenMap (cut_writes head M)).trans
      ((congrArg (fun map => map.thenMap M.name.value) (vertex_glue (rule head) M.old)).trans
        (selected_point head reflexive X).symm)
  exact congrArg FamilyMap.value (read_ext head X same)

/-- The whole circle name lifts through the actual expanded display.
    Its vertex is the one selected by the original raw checker. -/
def nameLoop : RawLoop head reflexive (earlier head M) :=
  ⟨Loop.read (cutLoop head M), cut_point head reflexive M⟩

def write : (native head reflexive support).Obj :=
  fromLoop head reflexive (earlier head M) support (nameLoop head reflexive M)

theorem write_exact :
    toLoop head reflexive support (write head reflexive support M) = nameLoop head reflexive M :=
  to_from head reflexive support (nameLoop head reflexive M)

private theorem restores_name : readAt head reflexive (earlier head M) (nameLoop head reflexive M) = M := by
  let named := readName head reflexive (earlier head M) (nameLoop head reflexive M)
  have restored : (loopLeg (rule head) M.old).thenMap named.value = rawLoop head M :=
    (congrArg (fun packet => packet.value.thenMap (out head (earlier head M)).value) (Loop.name_read (cutLoop head M))).trans
      (cut_writes head M)
  have values : named.value = M.name.value :=
    SignatureNativePrefixCellAttachment.ext (span (rule head) M.old).includeGuard (span (rule head) M.old).boundary rfl restored
  have equal : named = M.name := FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) values
  exact (congrArg (Model.mk M.display) equal).trans (by cases M; rfl)

/-- Reading after writing restores the original guarded and loop maps
    on the exact displayed model. -/
theorem read_write : read head reflexive support (write head reflexive support M) = M :=
  (congrArg (readAt head reflexive (earlier head M)) (write_exact head reflexive support M)).trans (restores_name head reflexive M)

end Write
end
end NatCubical.Glue.Sections.SignatureNativeExpandedLoopModels
