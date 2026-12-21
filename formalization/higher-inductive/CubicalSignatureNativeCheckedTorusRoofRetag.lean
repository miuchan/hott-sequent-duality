import CubicalSignatureNativeCheckedTorusShapeKanBridge
import CubicalSignatureNativeCheckedTorusMarkedReplacement
import CubicalSignatureNativeCheckedTorusRecordedFull
import CubicalSignatureNativeCheckedTorusNamedLeg

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofRetag

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusHornReplacement (Original)
open SignatureNativeCheckedTorusWedge (write write_read)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow recovered_family preserves_kan)
open SignatureNativeCheckedTorusShapeModels (geometricBoundary)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativeCheckedTorusMarkedReplacement (recovered recover recover_original)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded)
open SignatureNativeCheckedTorusRecordedGlobal (global nameAt)
open SignatureNativeCheckedTorusRecordedFull (wedge_reads)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeTorusHornPreservation (native_preserves_horns)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev attached := attachment site.input Globular.{u}
private abbrev target (X : (recorded site host converts).Obj) := (@global K P scope site host converts).obj X

abbrev original (Y : Model (attached site)) :
    Original ((diagram site host converts).object (recovered site host converts Y)) :=
  recover site host converts Y

theorem recover_name (Y : Model (attached site)) :
    nameAt (Shape := Globular.{u}) site host converts (recovered site host converts Y)
      (original site host converts Y).map = Y :=
  recover_original site host converts Y

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

/-- Recovery of a selected endpoint gives its actual original four declarations. -/
theorem recover_selected (X : (recorded site host converts).Obj) :
    recovered site host converts (target site host converts X) = X.old :=
  (congrArg (write site host converts) (wedge_reads site host converts X)).trans
    (write_read site host converts X.old)

variable {Y : Model (attached site)} {X : (recorded site host converts).Obj}
  (f : Arrow Y (target site host converts X))

abbrev nativeLeg :=
  cast (congrArg ((installed site host converts).models.Hom (recovered site host converts Y))
    (recover_selected site host converts X)) (checkedArrow site host converts f)

private theorem cast_family {A B B' : (installed site host converts).models.Obj} (same : B = B')
    (f : (installed site host converts).models.Hom A B) :
    HEq (familyArrow site host converts (cast (congrArg ((installed site host converts).models.Hom A) same) f))
      (familyArrow site host converts f) := by
  cases same
  rfl

theorem nativeLeg_family :
    HEq (familyArrow site host converts (nativeLeg site host converts f)) f.display :=
  (cast_family site host converts (recover_selected site host converts X) (checkedArrow site host converts f)).trans
    (recovered_family site host converts f)

private theorem arrow_cast_display {A A' B : Model (attached site)} (same : A = A') (f : Arrow A B) :
    HEq (MarkedComma.castArrow (A := SignatureNativeSmallAttachmentModels.category (attached site)) same rfl f :
      Arrow A' B).display f.display := by
  cases same
  rfl

abbrev atRecovered :=
  MarkedComma.castArrow (A := SignatureNativeSmallAttachmentModels.category (attached site))
    (recover_name site host converts Y).symm rfl f

/-- The native lift acts on the same strict underlying display and name. -/
theorem nativeLeg_display :
    familyArrow site host converts (nativeLeg site host converts f) = (atRecovered site host converts f).display :=
  eq_of_heq ((nativeLeg_family site host converts f).trans
    (arrow_cast_display site (recover_name site host converts Y).symm f).symm)

/-- The exact strict name equation of the recovered leg, read back in
    the original lexical diagram of the four-declaration prefix. -/
theorem nativeLeg_reads :
    (original site host converts Y).map.value.thenMap
        ((diagram site host converts).family (X := recovered site host converts Y) (Y := X.old)
          (nativeLeg site host converts f)).value =
      (tensor (Map.identityMap Globular.{u})
        ((diagram site host converts).base (X := recovered site host converts Y) (Y := X.old)
          (nativeLeg site host converts f))).thenMap X.geometry.map.value := by
  let name := (original site host converts Y).map
  let leg := nativeLeg site host converts f
  let before := (nameAt (Shape := Globular.{u}) site host converts (recovered site host converts Y) name).name.value
  let after := (target site host converts X).name.value
  let actual := familyArrow site host converts leg
  let lifted := (atRecovered site host converts f).display
  have same : actual = lifted := nativeLeg_display site host converts f
  have onLift : before.thenMap lifted.value.value =
      ((attached site).map lifted.old).value.thenMap after := (atRecovered site host converts f).reads
  have onActual : before.thenMap actual.value.value =
      ((attached site).map actual.old).value.thenMap after :=
    (congrArg (fun arrow => before.thenMap arrow.value.value) same).trans
      (onLift.trans (congrArg (fun arrow => ((attached site).map arrow.old).value.thenMap after) same).symm)
  exact (SignatureNativeCheckedTorusNamedLeg.reads site host converts (Shape := Globular.{u})
    (X := recovered site host converts Y) (Y := X.old) leg name X.geometry.map).mp onActual

private theorem cast_marked {A B B' : (installed site host converts).models.Obj} (same : B = B')
    (f : (installed site host converts).models.Hom A B) (marked : (installed site host converts).Marked f) :
    (installed site host converts).Marked (cast (congrArg ((installed site host converts).models.Hom A) same) f) := by
  cases same
  exact marked

theorem nativeLeg_marked (marked : Marked (attached site) f) :
    (installed site host converts).Marked (nativeLeg site host converts f) :=
  cast_marked site host converts (recover_selected site host converts X) (checkedArrow site host converts f)
    ((SignatureNativeCheckedTorusShapeModels.marked_prefix site host converts globularWedge f).mpr marked)

private theorem cast_preserves {A B B' : (installed site host converts).models.Obj} (same : B = B')
    (g : (installed site host converts).models.Hom A B)
    (preserves : (familyArrow site host converts g).value.Preserves
      (display site host converts A).family.kan (display site host converts B).family.kan) :
    (familyArrow site host converts (cast (congrArg ((installed site host converts).models.Hom A) same) g)).value.Preserves
      (display site host converts A).family.kan (display site host converts B').family.kan := by
  cases same
  exact preserves

abbrev nativeLeg_horns (preserves : f.display.value.Preserves Y.family.kan (target site host converts X).family.kan) :=
  native_preserves_horns site host converts (nativeLeg site host converts f)
    (cast_preserves site host converts (recover_selected site host converts X) (checkedArrow site host converts f)
      (preserves_kan site host converts f preserves))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofRetag
