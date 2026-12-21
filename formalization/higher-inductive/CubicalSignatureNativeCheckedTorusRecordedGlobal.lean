import CubicalSignatureNativeCheckedTorusRecordedArrows
import CubicalSignatureNativeCheckedTorusShapeModels

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedGlobal

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCheckedTorusFifthCoherentTransport (family_exact nativeBoundary)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth recorded presentation RecordedMarked)
open SignatureNativeCheckedTorusRecordedGuard (present)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeCheckedLoopArrows (read_projects)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u

noncomputable section

private def swap {A D : Context.{u}} : Map (Product A D) (Product D A) := ⟨Prod.swap, fun _ _ => rfl⟩

private theorem relabel_cancel {A D : Context.{u}} {F F' : Fibrant.{u+1,u} A} {G G' : Fibrant.{u+1,u} D}
    (first : F = F') (last : G = G') (move : Map F'.family.total G'.family.total) :
    (((readSame first.symm).thenMap move).thenMap (readSame last)).thenMap (readSame last.symm) =
      (readSame first.symm).thenMap move := by
  cases last
  rfl

private theorem retract_relabel {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (readSame same.symm).thenMap (readSame same) = Map.identityMap F.family.total := by
  cases same
  rfl

private theorem move_name_iff {A B C E F E' F' : Context.{u}}
    (before : Map (Product C A) E) (after : Map (Product C B) F)
    (change : Map A B) (localMove : Map E F) (nativeMove : Map E' F')
    (readOld : Map E E') (readNew : Map F F') (writeNew : Map F' F)
    (label : localMove.thenMap readNew = readOld.thenMap nativeMove)
    (back : readNew.thenMap writeNew = Map.identityMap F) :
    ((swap.thenMap before).thenMap readOld).thenMap nativeMove =
      (tensor change (Map.identityMap C)).thenMap ((swap.thenMap after).thenMap readNew) ↔
      before.thenMap localMove = (tensor (Map.identityMap C) change).thenMap after := by
  constructor
  · intro agrees
    apply Map.equal_of_apply_eq
    intro d point
    have compare := (congrArg (fun map => map.apply (before.apply point)) label).trans
      (congrArg (fun map => map.apply point.swap) agrees)
    exact (congrArg (fun map => map.apply (localMove.apply (before.apply point))) back).symm.trans
      ((congrArg writeNew.apply compare).trans
        (congrArg (fun map => map.apply (after.apply (point.1, change.apply point.2))) back))
  · intro agrees
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => map.apply (before.apply point.swap)) label).symm.trans
      (congrArg (fun map => readNew.apply (map.apply point.swap)) agrees)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

private abbrev checkedAt (X : (installed site host converts).models.Obj) := (diagram site host converts).object X

private theorem aligns (X : (installed site host converts).models.Obj) :
    Russell.decodeFibrant (checkedAt site host converts X).reader.domain.name =
      (display site host converts X).family :=
  family_exact (nativeBoundary site host converts X) (checkedReader site host converts)
    (actualChart site host converts X) (chosen_family site host converts X)

/-- Reorder the parameters and identify the decoded checker family with
    the original native display. Both coordinates of the name are retained. -/
def nameAt (X : (installed site host converts).models.Obj) {Shape : Context.{u}}
    (name : FamilyMap (snd Shape (checkedAt site host converts X).scope.total)
      (checkedAt site host converts X).projection (Map.identityMap _)) : Model (attachment site.input Shape) where
  display := display site host converts X
  name := ⟨(swap.thenMap name.value).thenMap (readSame (aligns site host converts X).symm), fun point =>
    (congrArg (fun map => map.apply (name.value.apply point.swap))
      (read_projects (aligns site host converts X).symm)).trans (name.over point.swap)⟩

/-- Over a fixed native prefix the geometric name chart is injective
    on the entire checked name, including all of its higher cells. -/
theorem nameAt_injective (X : (installed site host converts).models.Obj) {Shape : Context.{u}} :
    Function.Injective (@nameAt B P scope site host (@converts) X Shape) := by
  intro first next same
  have rendered := congrArg FamilyMap.value (eq_of_heq (Model.mk.inj same).2)
  let original := aligns site host converts X
  let inverse := readSame original
  have cancel := retract_relabel original
  apply FamilyMap.equal_of_value_eq
  intro d point
  have read := congrArg (fun map => inverse.apply (map.apply point.swap)) rendered
  exact (congrArg (fun map => map.apply (first.value.apply point)) cancel).symm.trans
    (read.trans (congrArg (fun map => map.apply (next.value.apply point)) cancel))

/-- The recorded globular name in the original native display and
    parameter-first attachment. -/
def object (X : (recorded site host converts).Obj) : Model (attachment site.input Globular.{u}) :=
  nameAt site host converts X.old X.geometry.map

variable {Shape : Context.{u}} (X : (installed site host converts).models.Obj)

private abbrev sourceProjection := snd Shape (checkedAt site host converts X).scope.total
private abbrev writeDisplay := readSame (aligns site host converts X).symm

/-- Read a local moving name in the original parameter-first native family. -/
def motionAt (line : RelativeMapHomotopy (sourceProjection (Shape := Shape) site host converts X) (checkedAt site host converts X).projection) :
    RelativeMapHomotopy ((attachment site.input Shape).project (display site host converts X).old)
      (display site host converts X).projection where
  line point := (writeDisplay site host converts X).apply (line.line point.swap)
  lineAt point := (congrArg (fun map => map.apply (line.line point.swap))
    (read_projects (aligns site host converts X).symm)).trans (line.lineAt point.swap)
  natural point sub := ((writeDisplay site host converts X).natural _ sub.lift).trans
    (congrArg (writeDisplay site host converts X).apply (line.natural point.swap sub))

theorem motionAt_end
    (line : RelativeMapHomotopy (sourceProjection (Shape := Shape) site host converts X) (checkedAt site host converts X).projection)
    (side : Bool) : ((motionAt (Shape := Shape) site host converts X line).atEnd side).value =
      (nameAt (Shape := Shape) site host converts X (line.atEnd side)).name.value :=
  Map.equal_of_apply_eq fun point => (writeDisplay site host converts X).natural (line.line point.swap) (CubeSub.close side)

theorem motionAt_reads
    (line : RelativeMapHomotopy (sourceProjection (Shape := Shape) site host converts X) (checkedAt site host converts X).projection)
    (name : FamilyMap (sourceProjection (Shape := Shape) site host converts X) (checkedAt site host converts X).projection (Map.identityMap _))
    (side : Bool) (reads : (line.atEnd side).value = name.value) :
    ((motionAt (Shape := Shape) site host converts X line).atEnd side).value = (nameAt (Shape := Shape) site host converts X name).name.value :=
  (motionAt_end (Shape := Shape) site host converts X line side).trans
    (congrArg (fun map => (swap.thenMap map).thenMap (writeDisplay site host converts X)) reads)

section MovingLeg

variable {first last : (installed site host converts).models.Obj}
  (f : (installed site host converts).models.Hom first last)

private theorem family_commutes :
    ((diagram site host converts).family (X := first) (Y := last) f).value.thenMap (writeDisplay site host converts last) =
      (writeDisplay site host converts first).thenMap (familyArrow site host converts f).value.value :=
  relabel_cancel (aligns site host converts first) (aligns site host converts last)
    (familyArrow site host converts f).value.value

/-- The whole-name equation is the same in the lexical and native
    displays, including when the source name has arbitrary horns. -/
abbrev nameReads_iff
    (source : FamilyMap (sourceProjection (Shape := Shape) site host converts first)
      (checkedAt site host converts first).projection (Map.identityMap _))
    (target : FamilyMap (sourceProjection (Shape := Shape) site host converts last)
      (checkedAt site host converts last).projection (Map.identityMap _)) :=
  move_name_iff source.value target.value ((diagram site host converts).base (X := first) (Y := last) f)
    ((diagram site host converts).family (X := first) (Y := last) f).value (familyArrow site host converts f).value.value
    (writeDisplay site host converts first) (writeDisplay site host converts last)
    (readSame (aligns site host converts last)) (family_commutes site host converts f)
    (retract_relabel (aligns site host converts last))

/-- A leg with a stationary whole image in the local checker chart
    has a stationary whole image on the same original native display. -/
theorem motionAt_fixed_leg
    (line : RelativeMapHomotopy (sourceProjection (Shape := Shape) site host converts first) (checkedAt site host converts first).projection)
    (name : FamilyMap (sourceProjection (Shape := Shape) site host converts first) (checkedAt site host converts first).projection (Map.identityMap _))
    (held : ∀ {d} (point : (Product Shape (checkedAt site host converts first).scope.total).At d),
      ((diagram site host converts).family (X := first) (Y := last) f).value.apply (line.line point) =
        (checkedAt site host converts last).E.restrict
          (((diagram site host converts).family (X := first) (Y := last) f).value.apply (name.value.apply point)) CubeSub.weaken) :
    ∀ {d} (point : ((attachment site.input Shape).total (display site host converts first).old).At d),
      (familyArrow site host converts f).value.value.apply ((motionAt (Shape := Shape) site host converts first line).line point) =
        (display site host converts last).total.restrict
          ((familyArrow site host converts f).value.value.apply ((nameAt (Shape := Shape) site host converts first name).name.value.apply point))
          CubeSub.weaken := by
  intro d point
  let localLeg := ((diagram site host converts).family (X := first) (Y := last) f).value
  let out := writeDisplay site host converts last
  let old := localLeg.apply (name.value.apply point.swap)
  exact (congrArg (fun map => map.apply (line.line point.swap)) (family_commutes site host converts f)).symm.trans
    ((congrArg out.apply (held point.swap)).trans
      ((out.natural old CubeSub.weaken).symm.trans
        (congrArg (fun value => (display site host converts last).total.restrict value CubeSub.weaken)
          (congrArg (fun map => map.apply (name.value.apply point.swap)) (family_commutes site host converts f)))))

end MovingLeg

variable {X Y : (recorded site host converts).Obj}
  (f : (installed site host converts).models.Hom X.old Y.old)

/-- The strict name equation on the actual native display is exactly
    the original equation on the full checked globular name. -/
abbrev reads_iff :=
  @nameReads_iff B P scope site host converts Globular.{u} X.old Y.old f X.geometry.map Y.geometry.map

/-- The original family arrow acts on the global attachment. Its
    strict name reads are precisely those of the recorded arrow. -/
def arrow (f : (recorded site host converts).Hom X Y) :
    Arrow (object site host converts X) (object site host converts Y) where
  display := familyArrow site host converts f.old
  reads := (reads_iff site host converts f.old).mpr f.agrees

def global : Functor (recorded site host converts) (category (attachment site.input Globular.{u})) where
  obj := object site host converts
  map := arrow site host converts
  map_id _ := Arrow.ext rfl rfl
  map_comp _ _ := Arrow.ext rfl rfl

theorem mark_agrees (f : (recorded site host converts).Hom X Y) :
    Marked (attachment site.input Globular.{u}) ((global site host converts).map f) ↔
      RecordedMarked site host converts f :=
  SignatureNativeCheckedTorusWedge.mark_agrees site host converts f.old

/-- The strict fifth presentation now lands in the actual native global
    category of globular attachments. -/
abbrev fifthGlobal := (presentation site host converts).comp (global site host converts)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

set_option maxHeartbeats 600000 in
theorem fifth_mark_agrees {X Y : (fifth site host converts).Obj} (f : (fifth site host converts).Hom X Y) :
    Marked (attachment site.input Globular.{u}) ((fifthGlobal site host converts).map (a := X) (b := Y) f) ↔
      SignatureNativeCheckedTorusRecordedArrows.Native.Marked site host converts (X := X) (Y := Y) f :=
  Iff.rfl

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedGlobal
