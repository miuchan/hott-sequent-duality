import CubicalSignatureNativeClockTrackHomotopy
import CubicalSignatureNativePrefixSliceTestHomotopies

namespace NatCubical.Glue.Sections.SignatureNativeWholeClockHomotopy

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths Index Total)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCompactPiPathAssembly (drop)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativePiClockComparison (evaluate clocked lowerDrop)
open SignatureNativeClockMatchingFactorization
  (RawClock TargetTracks ClockRequests RawMatching Matching retainTrack retainTrackUniform trackMatching
    ordinary clockIso requestsIso clockIso_commutes)
open SignatureNativeRelativeMappingPathContraction (Path)
open SignatureNativeClockTrackHomotopy (RelativeInverse trackProjection requestProjection matchingArrow matchingInverse)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPathFibration (pullbackKan)
open BrownMappingPaths (applyPaths)
open DependentProduct (matchingArgument)
open RoofLocalization (Functor)
open CubicalMaps (Iso)

universe u x y

noncomputable section

set_option maxHeartbeats 1300000

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} (P : Paths carrier)
  {X Y : C.Obj} (f : C.Hom X Y)

private abbrev apex := carrier.obj (P f).apex
private abbrev apexIndex := Index (apex P f)
private abbrev parameter := Cylinder (apexIndex P f)
private abbrev apexProjection := (apex P f).projection.value
private abbrev targetProjection := (carrier.obj Y).projection.value

abbrev rawProjection : Map (RawClock P f) (parameter P f) := cylinderMap (apexProjection P f)

private abbrev clocks := drop (apexIndex P f)

private def rawChart : Iso ((apexProjection P f).pullback (clocks P f)) (RawClock P f) where
  forward := {
    apply point := (point.val.2, point.val.1.2)
    natural _ _ := rfl }
  backward := {
    apply point := ⟨((apexProjection P f |>.apply point.1, point.2), point.1), rfl⟩
    natural point sub := Subtype.ext (Prod.ext (Prod.ext ((apexProjection P f).natural point.1 sub) rfl) rfl) }
  backward_forward point := Subtype.ext (Prod.ext (Prod.ext point.property rfl) rfl)
  forward_backward _ := rfl

def rawKan : Kan Cofibrations.original (rawProjection P f) :=
  (rawChart P f).moveKan ((apexProjection P f).pullbackProjection (clocks P f))
    (pullbackKan (apexProjection P f) (clocks P f) (apex P f).kan)

/-- Forget the selected lower source member while retaining the exact clock. -/
def capArrow : FamilyMap (rawProjection P f) (trackProjection P f) (Map.identityMap (parameter P f)) :=
  ⟨retainTrack P f, fun _ => rfl⟩

def rawClockArrow : FamilyMap (rawProjection P f) (requestProjection P f) (Map.identityMap (parameter P f)) :=
  (capArrow P f).thenFamily (matchingArrow P f)

theorem rawClockArrow_value : (rawClockArrow P f).value = RawMatching P f := rfl

/-- Only the ordinary matching fillers are inputs. Their strict
    sections select the lower source cap. Target trajectory evaluation
    supplies the full comparison at the original generalized clock. -/
def rawInverse (ordinaryFill : UniformFillers (over := matchingArgument (ordinary (carrier := carrier) f)) Cofibrations.original) :
    RelativeInverse (rawClockArrow P f) := by
  let cap := capArrow P f
  let target := matchingArrow P f
  let contracted := (retainTrackUniform P f ordinaryFill).contractedFibres
  let capSection := Path.centreMap cap contracted
  let targetInverse := matchingInverse P f
  let chosen := targetInverse.inverse.thenFamily capSection
  have rightRead : chosen.value.thenMap (rawClockArrow P f).value =
      targetInverse.inverse.value.thenMap target.value :=
    Map.equal_of_apply_eq fun point =>
      congrArg target.value.apply (contracted.sectionAt (targetInverse.inverse.value.apply point))
  exact ⟨chosen, ((targetInverse.unit.pre cap).post capSection).append (rawKan P f) (Path.contraction cap contracted),
    rightRead.symm ▸ targetInverse.counit⟩

private abbrev displayed := native P
private abbrev displayApex := (displayed P).family (P f).apex
private abbrev displayTarget := (displayed P).family Y
private abbrev displayDomain := (clocked (displayApex P f)).family.total
private abbrev displayRequests := (displayTarget P (Y := Y)).family.projection.pullback (evaluate (P f).indexLine)
private abbrev displayedDomainProjection := (clocked (displayApex P f)).family.projection
private abbrev displayedRequestProjection :=
  (displayTarget P (Y := Y)).family.projection.pullbackProjection (evaluate (P f).indexLine)

private theorem displayedDomain_over {d : Nat} (point : (displayDomain P f).At d) :
    (rawProjection P f).apply ((clockIso P f).forward.apply point) =
      (displayedDomainProjection P f).apply point :=
  Prod.ext (congrArg (fun map => map.apply ((lowerDrop (displayApex P f)).value.apply point))
    ((displayed P).over (P f).apex)) rfl

private theorem displayedRequest_over {d : Nat} (point : (displayRequests P f).At d) :
    (point.val.1 : (parameter P f).At d) = ((requestsIso P f).forward.apply point).val.1 :=
  rfl

private def chartOver {K D E : Context.{u}} {source : Map D K} {target : Map E K}
    (chart : Iso D E) (over : ∀ {d} (p : D.At d), target.apply (chart.forward.apply p) = source.apply p) :
    FamilyMap source target (Map.identityMap K) :=
  ⟨chart.forward, over⟩

private def chartBack {K D E : Context.{u}} {source : Map D K} {target : Map E K}
    (chart : Iso D E) (over : ∀ {d} (p : D.At d), target.apply (chart.forward.apply p) = source.apply p) :
    FamilyMap target source (Map.identityMap K) :=
  ⟨chart.backward, fun point => (over (chart.backward.apply point)).symm.trans
    (congrArg target.apply (chart.forward_backward point))⟩

private def domainChart := chartOver (clockIso P f) (displayedDomain_over P f)
private def domainBack := chartBack (clockIso P f) (displayedDomain_over P f)

private def requestChart : FamilyMap (displayedRequestProjection P f) (requestProjection P f) (Map.identityMap (parameter P f)) :=
  chartOver (requestsIso P f) fun point => (displayedRequest_over P f point).symm

private def requestBack : FamilyMap (requestProjection P f) (displayedRequestProjection P f) (Map.identityMap (parameter P f)) :=
  chartBack (requestsIso P f) fun point => (displayedRequest_over P f point).symm


private def chartInverse {K D E : Context.{u}} {source : Map D K} {target : Map E K}
    (chart : Iso D E) (over : ∀ {d} (p : D.At d), target.apply (chart.forward.apply p) = source.apply p) :
    RelativeInverse (chartOver chart over) := by
  let sectioned := chartBack chart over
  have back : chart.forward.thenMap chart.backward = Map.identityMap D := Map.equal_of_apply_eq chart.backward_forward
  have forth : chart.backward.thenMap chart.forward = Map.identityMap E := Map.equal_of_apply_eq chart.forward_backward
  exact ⟨sectioned, back.symm ▸ Path.constant (FamilyMap.identityFamily source),
    forth.symm ▸ Path.constant (FamilyMap.identityFamily target)⟩

private def inverseIso {D E : Context.{u}} (chart : Iso D E) : Iso E D :=
  ⟨chart.backward, chart.forward, chart.forward_backward, chart.backward_forward⟩

private def displayedRequestKan : Kan Cofibrations.original (displayedRequestProjection P f) :=
  pullbackKan (displayTarget P (Y := Y)).family.projection (evaluate (P f).indexLine) (displayTarget P (Y := Y)).kan

/-- Literal displayed matching, over the unchanged original parameter and clock. -/
def displayedArrow : FamilyMap (displayedDomainProjection P f) (displayedRequestProjection P f)
    (Map.identityMap (parameter P f)) :=
  ⟨Matching P f, fun _ => rfl⟩

theorem displayedArrow_value : (displayedArrow P f).value = Matching P f := rfl

/-- The full native displayed clock comparison has a cubically
    natural relative inverse whenever ordinary matching is uniform.
    Its homotopies retain the original parameter and clock. -/
def displayedInverse (ordinaryFill : UniformFillers (over := matchingArgument (ordinary (carrier := carrier) f)) Cofibrations.original) :
    RelativeInverse (displayedArrow P f) := by
  let domain := chartInverse (clockIso P f) (displayedDomain_over P f)
  let stage := domain.thenMap (rawInverse P f ordinaryFill) (clocked (displayApex P f)).kan
    (pullbackKan (targetProjection (carrier := carrier) (Y := Y)) (evaluate (P f).indexLine) (carrier.obj Y).kan)
  let target : RelativeInverse (requestBack P f) := chartInverse (inverseIso (requestsIso P f)) (fun point =>
    congrArg (fun value : (ClockRequests P f).At _ => value.val.1) ((requestsIso P f).forward_backward point))
  have comparison : ((domainChart P f).thenFamily (rawClockArrow P f)).thenFamily (requestBack P f) =
      displayedArrow P f := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    exact (congrArg (requestsIso P f).backward.apply (clockIso_commutes P f point)).trans
      ((requestsIso P f).backward_forward ((Matching P f).apply point))
  exact comparison ▸ stage.thenMap target (clocked (displayApex P f)).kan (displayedRequestKan P f)


section Test

open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws Inverse inverse_weak)

private def toTestInverse {K D E : Context.{u}} {source : Map D K} {target : Map E K}
    {change : FamilyMap source target (Map.identityMap K)} (witness : RelativeInverse change) :
    Inverse source target ⟨change.value, Map.equal_of_apply_eq change.over⟩ :=
  ⟨⟨witness.inverse.value, Map.equal_of_apply_eq witness.inverse.over⟩, witness.unit.whole, witness.counit.whole,
    witness.unit.starts, witness.unit.ends, witness.counit.starts, witness.counit.ends⟩

variable {test : Tests.{u}} (laws : Laws test)
include laws


/-- Target-only clock evaluation is weak under the same ambient
    cylinder laws used elsewhere in the native comparison. -/
theorem trackWeak : test.weak (trackMatching P f) :=
  inverse_weak laws (toTestInverse (matchingInverse P f))

/-- The original displayed comparison is weak under the ambient
    cylinder laws and ordinary relative matching, without using a
    uniform-lifting hypothesis for evaluation of the target trajectory. -/
theorem displayedWeak (ordinaryFill : UniformFillers (over := matchingArgument (ordinary (carrier := carrier) f))
    Cofibrations.original) : test.weak (Matching P f) :=
  inverse_weak laws (toTestInverse (displayedInverse P f ordinaryFill))

end Test

end
end NatCubical.Glue.Sections.SignatureNativeWholeClockHomotopy
