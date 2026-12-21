import CubicalSignatureNativeCheckedTorusRecordedGlobal
import CubicalSignatureNativeCheckedTorusWedgeAgreement
import CubicalSignatureNativeCheckedTorusHornReplacement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedFull

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open SignatureNativeCheckedTorusFifthModels (checkedReader actualChart chosen_family)
open SignatureNativeCheckedTorusFifthCoherentTransport (nativeBoundary family_exact)
open SignatureNativeCheckedTorusRecordedArrows (RecordedArrow)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global reads_iff mark_agrees)
open SignatureNativeCheckedTorusRecordedGuard (horns)
open SignatureNativeCheckedTorusHornReplacement (atQ wedgeIn)
open SignatureNativeCheckedTorusShapeModels (geometricBoundary)
open SignatureNativeCheckedTorusWedge (readFunctor writeFunctor read_then_write write_then_read)
open SignatureNativeCheckedTorusWedgeAgreement.Native (native_seed)
open SignatureNativeTorusHornAttachment (namedWedge)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

private abbrev readAt (X : (recorded site host converts).Obj) :=
  (readFunctor site host converts).obj X.old

private abbrev geometricalAt (X : (recorded site host converts).Obj) :=
  (geometricBoundary site globularWedge).obj ((global site host converts).obj X)

private abbrev label (X : (recorded site host converts).Obj) :=
  family_exact (nativeBoundary site host converts X.old) (checkedReader site host converts)
    (actualChart site host converts X.old) (chosen_family site host converts X.old)

/-- A selected recorded name restricts to the actual checked wedge of
    its original prefix, including the entire display and name. -/
theorem wedge_reads (X : (recorded site host converts).Obj) :
    geometricalAt site host converts X = readAt site host converts X := by
  let earlier := checked site host converts X.old
  let into := readSame (label site host converts X).symm
  refine congrArg (Model.mk (display site host converts X.old)) (FamilyMap.equal_of_value_eq fun probe => ?_)
  have reads : ((atQ earlier wedgeIn).thenMap X.geometry.map.value).thenMap into = (readAt site host converts X).name.value :=
    (congrArg (fun name => ((atQ earlier namedWedge).thenMap name).thenMap into) X.geometry.selected_seed).trans
      (native_seed site host converts X.old)
  exact congrArg (fun name => name.apply probe) reads

open GuardedCarrierReflection

private theorem map_over_cast {A B : SortCategory} (F : Functor A B)
    {X Y X' Y' : A.Obj} (source : X = X') (target : Y = Y') (map : A.Hom X Y) :
    HEq (F.map (MarkedComma.castArrow source target map)) (F.map map) := by
  cases source
  cases target
  rfl

private theorem cast_heq {A : SortCategory} {X Y X' Y' : A.Obj} (source : X = X') (target : Y = Y') (map : A.Hom X Y) :
    HEq (MarkedComma.castArrow source target map) map := by
  cases source
  cases target
  rfl

private theorem functor_map_heq {A B : SortCategory} {F G : Functor A B} (same : F = G)
    {X Y : A.Obj} (map : A.Hom X Y) : HEq (F.map map) (G.map map) := by cases same; rfl

private def inverseRead {A B : SortCategory} (read : Functor A B) (write : Functor B A)
    (retract : read.comp write = RoofNerves.Nerve.identity A)
    {X Y : A.Obj} (map : B.Hom (read.obj X) (read.obj Y)) : A.Hom X Y :=
  MarkedComma.castArrow (congrArg (fun view => view.obj X) retract) (congrArg (fun view => view.obj Y) retract) (write.map map)

private theorem inverseRead_map {A B : SortCategory} (read : Functor A B) (write : Functor B A)
    (retract : read.comp write = RoofNerves.Nerve.identity A) (sectionEq : write.comp read = RoofNerves.Nerve.identity B)
    {X Y : A.Obj} (map : B.Hom (read.obj X) (read.obj Y)) : read.map (inverseRead read write retract map) = map := by
  let source : write.obj (read.obj X) = X := congrArg (fun view => view.obj X) retract
  let target : write.obj (read.obj Y) = Y := congrArg (fun view => view.obj Y) retract
  have lifted : HEq (read.map (inverseRead read write retract map)) (read.map (write.map map)) :=
    map_over_cast read source target (write.map map)
  have returned : HEq (read.map (write.map map)) map := functor_map_heq sectionEq map
  exact eq_of_heq (lifted.trans returned)

private theorem display_heq {B : Context.{u}} {P : Prefix B} {arity : SignatureNativePrefixExpressions.Shape P.paths}
    {attachment : SignatureNativeSmallAttachmentModels.Attachment arity}
    {X Y X' Y' : Model attachment} (source : X = X') (target : Y = Y') {f : Arrow X Y} {g : Arrow X' Y'} (same : HEq f g) :
    HEq f.display g.display := by
  cases source
  cases target
  exact heq_of_eq (congrArg Arrow.display (eq_of_heq same))

variable {X Y : (recorded site host converts).Obj}
  (f : Arrow ((global site host converts).obj X) ((global site host converts).obj Y))

private abbrev geometricArrow := (geometricBoundary site globularWedge).map f

private def wedgeArrow : Arrow (readAt site host converts X) (readAt site host converts Y) :=
  MarkedComma.castArrow (wedge_reads site host converts X) (wedge_reads site host converts Y) (geometricArrow site host converts f)

private def liftedOld : (installed site host converts).models.Hom X.old Y.old :=
  inverseRead (readFunctor site host converts) (writeFunctor site host converts) (read_then_write site host converts)
    (wedgeArrow site host converts f)

private theorem lifted_display : familyArrow site host converts (liftedOld site host converts f) = f.display := by
  have reads : (readFunctor site host converts).map (liftedOld site host converts f) = wedgeArrow site host converts f :=
    inverseRead_map (readFunctor site host converts) (writeFunctor site host converts) (read_then_write site host converts)
      (write_then_read site host converts) (wedgeArrow site host converts f)
  have whole := (heq_of_eq reads).trans (cast_heq (wedge_reads site host converts X) (wedge_reads site host converts Y)
    (geometricArrow site host converts f))
  exact eq_of_heq (display_heq (wedge_reads site host converts X).symm (wedge_reads site host converts Y).symm whole)

/-- At selected endpoints, every genuine ambient arrow lifts to a
    genuine arrow of the recorded checked category on the same display. -/
def lift : RecordedArrow (diagram site host converts) X Y where
  old := liftedOld site host converts f
  agrees := by
    apply (reads_iff site host converts (liftedOld site host converts f)).mp
    have algebra := f.reads
    rw [← lifted_display site host converts f] at algebra
    exact algebra

theorem lift_reads : (global site host converts).map (lift site host converts f) = f :=
  Arrow.ext (congrArg SignatureNativePrefixUniverseModels.Arrow.old (lifted_display site host converts f))
    (congrArg (fun map => map.value.value) (lifted_display site host converts f))

theorem faithful (a b : RecordedArrow (diagram site host converts) X Y)
    (same : (global site host converts).map a = (global site host converts).map b) : a = b := by
  let sameDisplay := congrArg Arrow.display same
  exact RecordedArrow.ext (SignatureNativePrefixGuardedEndpoints.Arrow.ext
    (SignatureNativePrefixGuardedEndpoints.Arrow.ext (SignatureNativePrefixGuardedEndpoints.Arrow.ext sameDisplay)))

theorem lift_marked : RecordedMarked site host converts (lift site host converts f) ↔
    Marked (attachment site.input Globular.{u}) f := by
  simpa only [lift_reads site host converts f] using (mark_agrees site host converts (lift site host converts f)).symm

theorem lift_global (a : RecordedArrow (diagram site host converts) X Y) :
    lift site host converts ((global site host converts).map a) = a :=
  faithful site host converts _ _ (lift_reads site host converts ((global site host converts).map a))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedFull
