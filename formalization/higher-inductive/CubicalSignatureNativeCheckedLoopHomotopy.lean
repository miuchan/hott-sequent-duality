import CubicalSignatureNativeCheckedLoopDisplays
import CubicalSignatureNativeLinePathSpans
import CubicalSignatureKaposiKovacsDisplayedUniverse

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopHomotopy

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedUniverse (universePrefix)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed)
open SignatureNativeCheckedLoopDisplays (Models underlying Attached readAttachment fromDisplay read_from Commutes fromArrow fromArrow_old arrows_ext)
open SignatureNativePrefixUniverseModels (Arrow matchingMap matchingTarget)
open SignatureNativePrefixLoopAttachment (attachment mapAlong)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeLinePathSpans (model trajectory atEnd nameMap nameMap_trajectory atEnd_value uniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant)
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)

universe u

noncomputable section

section Display

variable {K : Context.{u}} (family : Fibrant.{u+1,u} K)

def stationary : NaturalTypeLine K K where
  line point := K.restrict point CubeSub.weaken
  natural point sub := restrict_weaken_lift K point sub

private theorem endMap_id (side : Bool) :
    (stationary (K := K)).endMap side = Map.identityMap K :=
  Map.equal_of_apply_eq fun point => restrict_weaken_close K point side

private abbrev old := (family : SignatureNativeUniverseRoofs.Model K)
private abbrev span := model stationary (old family)

/-- Name the constant whole path in the chosen small path display. -/
def constantFamily : FamilyMap family.family.projection (span family).family.projection (Map.identityMap K) :=
  let named := SignatureNativeLinePathSpans.nameMap stationary (old family) family.family.projection (constant family.family.total)
    (fun point => (family.family.projection.natural point CubeSub.weaken).symm)
  ⟨named.value, named.over⟩

theorem constantFamily_trajectory :
    (constantFamily family).value.thenMap (trajectory stationary (old family)) = constant family.family.total :=
  Map.equal_of_apply_eq fun point =>
    nameMap_trajectory stationary (old family) family.family.projection (constant family.family.total)
      (fun value => (family.family.projection.natural value CubeSub.weaken).symm) point

/-- Reading either signed endpoint lands in the original chosen display. -/
def evaluateFamily (side : Bool) :
    FamilyMap (span family).family.projection family.family.projection (Map.identityMap K) :=
  ⟨(atEnd stationary (old family) side).value.thenMap ((stationary (K := K)).endInclude family side).value,
    fun point =>
      (((stationary (K := K)).endInclude family side).over ((atEnd stationary (old family) side).value.apply point)).trans
        (congrArg (fun map => map.apply point.1) (endMap_id side))⟩

theorem evaluateFamily_trajectory (side : Bool) :
    (evaluateFamily family side).value = (trajectory stationary (old family)).thenMap (endpoint family.family.total side) :=
  Map.equal_of_apply_eq (atEnd_value stationary (old family) side)

theorem constant_evaluate (side : Bool) :
    (constantFamily family).value.thenMap (evaluateFamily family side).value = Map.identityMap _ :=
  (congrArg (constantFamily family).value.thenMap (evaluateFamily_trajectory family side)).trans
    ((congrArg (fun read => read.thenMap (endpoint family.family.total side)) (constantFamily_trajectory family)).trans
      (BrownMappingPaths.constant_endpoint family.family.total side))

private abbrev endLift (side : Bool) := (stationary (K := K)).endLift family side
private abbrev endInclude (side : Bool) := ((stationary (K := K)).endInclude family side).value

private theorem endFits (side : Bool) {d : Nat} (point : family.family.total.At d) :
    family.family.projection.apply point =
      ((stationary (K := K)).endMap side).apply (family.family.projection.apply point) :=
  (congrArg (fun map => map.apply (family.family.projection.apply point)) (endMap_id side)).symm

private def nameEnd (side : Bool) :
    Map family.family.total ((stationary (K := K)).endType family side).family.total :=
  liftMap (endLift family side) family.family.projection (Map.identityMap _) (endFits family side)

private theorem nameEnd_reads (side : Bool) {d : Nat} (point : family.family.total.At d) :
    (endInclude family side).apply ((nameEnd family side).apply point) = point :=
  (endLift family side).lift_value _ _ (endFits family side point)

private theorem nameEnd_back (side : Bool) {d : Nat} (point : ((stationary (K := K)).endType family side).family.total.At d) :
    (nameEnd family side).apply ((endInclude family side).apply point) = point := by
  apply (endLift family side).ext
  · have retained := ((stationary (K := K)).endInclude family side).over point
    exact ((endLift family side).lift_parameter _ _ (endFits family side ((endInclude family side).apply point))).trans
      (retained.trans (congrArg (fun map => map.apply point.1) (endMap_id side)))
  · exact nameEnd_reads family side ((endInclude family side).apply point)

/-- Each endpoint evaluation has genuine uniform lifts against the
    original cubical faces. -/
def evaluationUniform (side : Bool) : UniformFillers (over := (evaluateFamily family side).value) Cofibrations.original :=
  UniformFillers.retract (larger := (atEnd stationary (old family) side).value) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := nameEnd family side
    backBase := endInclude family side
    intoSquare cube := (nameEnd_back family side ((atEnd stationary (old family) side).value.apply cube)).symm
    backSquare _ := rfl
    domainCancel _ := rfl
    baseCancel := nameEnd_reads family side }
    (uniform stationary (old family) side)

end Display

section Model

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (accepted : AdmitsPoint site host)
  (target : Models site host accepted)

private abbrev original := underlying site host accepted target

private def pathUnderlying : SignatureNativeCheckedPointedDisplays.Underlying site where
  old := (original site host accepted target).old
  family := span (original site host accepted target).family

private def constantAttachment : Attached site (pathUnderlying site host accepted target) :=
  (readAttachment site host accepted target).thenFamily (constantFamily (original site host accepted target).family)

/-- The path display is itself a strict model of the original checked
    three-field signature, with the original attachment named constantly. -/
def pathModel : Models site host accepted :=
  fromDisplay site host accepted (pathUnderlying site host accepted target) (constantAttachment site host accepted target)

theorem pathModel_reads :
    readAttachment site host accepted (pathModel site host accepted target) = constantAttachment site host accepted target :=
  read_from site host accepted (pathUnderlying site host accepted target) (constantAttachment site host accepted target)

private theorem fromIdentity {F G : Fibrant.{u+1,u} (site.input.space (original site host accepted target).old)}
    (arrow : FamilyMap F.family.projection G.family.projection (Map.identityMap _))
    {d : Nat} (point : F.family.total.At d) :
    G.family.projection.apply (arrow.value.apply point) =
      (site.input.change (P.models.id (original site host accepted target).old)).apply (F.family.projection.apply point) :=
  (arrow.over point).trans (congrArg (fun map => map.apply (F.family.projection.apply point)) (site.input.change_id _).symm)

private def evaluation (side : Bool) : Arrow (underlying site host accepted (pathModel site host accepted target)) (original site host accepted target) :=
  ⟨P.models.id _, ⟨(evaluateFamily (original site host accepted target).family side).value,
    fromIdentity site host accepted target (evaluateFamily (original site host accepted target).family side)⟩⟩

private theorem identityAttachment :
    (mapAlong (site.input.change (P.models.id (original site host accepted target).old))).value =
      Map.identityMap (attachment (site.input.space (original site host accepted target).old)) :=
  Map.equal_of_apply_eq fun point => Prod.ext (congrArg (fun map => map.apply point.1) (site.input.change_id _)) rfl

def endpointArrow (side : Bool) : (installed site host accepted).models.Hom (pathModel site host accepted target) target :=
  fromArrow site host accepted (evaluation site host accepted target side) (by
    unfold Commutes
    rw [pathModel_reads]
    have read := congrArg (readAttachment site host accepted target).value.thenMap
      (constant_evaluate (original site host accepted target).family side)
    exact read.trans (congrArg (fun move => move.thenMap (readAttachment site host accepted target).value)
      (identityAttachment site host accepted target)).symm)

private def stationaryUnderlying : Arrow (original site host accepted target) (underlying site host accepted (pathModel site host accepted target)) :=
  ⟨P.models.id _, ⟨(constantFamily (original site host accepted target).family).value,
    fromIdentity site host accepted target (constantFamily (original site host accepted target).family)⟩⟩

def constantArrow : (installed site host accepted).models.Hom target (pathModel site host accepted target) :=
  fromArrow site host accepted (stationaryUnderlying site host accepted target) (by
    unfold Commutes
    rw [pathModel_reads]
    exact (congrArg (fun move => move.thenMap (constantAttachment site host accepted target).value)
      (identityAttachment site host accepted target)).symm)

theorem constant_endpoint (side : Bool) :
    (installed site host accepted).models.thenDo (constantArrow site host accepted target) (endpointArrow site host accepted target side) =
      (installed site host accepted).models.id target :=
  arrows_ext site host accepted (Arrow.ext (P.models.id_then _) (constant_evaluate (original site host accepted target).family side))

private def nameMatching (side : Bool) :
    Map (original site host accepted target).total (matchingTarget (evaluation site host accepted target side)) where
  apply point := ⟨(point, (original site host accepted target).projection.apply point),
    (congrArg (fun map => map.apply ((original site host accepted target).projection.apply point)) (site.input.change_id _))⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((original site host accepted target).projection.natural point sub))

theorem endpointMarked (side : Bool) :
    (installed site host accepted).Marked (endpointArrow site host accepted target side) := by
  let move := evaluation site host accepted target side
  let uniform := evaluationUniform (original site host accepted target).family side
  have matching : UniformFillers (over := matchingMap move) Cofibrations.original :=
    UniformFillers.retract (larger := move.value.value) {
      intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := Map.pullbackProjection (site.input.change move.old) (original site host accepted target).projection
      backBase := nameMatching site host accepted target side
      intoSquare _ := rfl
      backSquare cube := Subtype.ext (Prod.ext rfl
        ((move.value.over cube).trans (congrArg (fun map => map.apply ((span (original site host accepted target).family).family.projection.apply cube))
          (site.input.change_id _))).symm)
      domainCancel _ := rfl
      baseCancel point := by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        exact point.property.symm.trans (congrArg (fun map => map.apply point.val.2) (site.input.change_id _)) } uniform
  exact ⟨P.identityMarked _, ⟨matching⟩⟩

section Relative

variable {source : Models site host accepted}
  (f : P.models.Hom (underlying site host accepted source).old (original site host accepted target).old)

private abbrev oldChange := site.input.change f
private abbrev startBase := (underlying site host accepted source).projection.thenMap (oldChange site host accepted target f)
private abbrev sourceRaw := readAttachment site host accepted source
private abbrev targetRaw :=
  (mapAlong (oldChange site host accepted target f)).value.thenMap (readAttachment site host accepted target).value

variable (line : RelativeMapHomotopy (startBase site host accepted target f) (original site host accepted target).projection)

/-- A relative path keeps the entire checked raw attachment, evaluated
    over the specified earlier arrow, stationary at every probe. -/
def FixesAttachment : Prop :=
  ∀ {d} (probe : (attachment (site.input.space (underlying site host accepted source).old)).At d),
    line.line ((sourceRaw site host accepted (source := source)).value.apply probe) =
      (original site host accepted target).total.restrict ((targetRaw site host accepted target f).apply probe) CubeSub.weaken

private abbrev spanName :=
  SignatureNativeLinePathSpans.nameMap stationary (old (original site host accepted target).family)
    (startBase site host accepted target f) (⟨line.line, line.natural⟩ :
      Map (underlying site host accepted source).total (paths (original site host accepted target).total)) line.lineAt

private def pathArrow : Arrow (underlying site host accepted source) (underlying site host accepted (pathModel site host accepted target)) :=
  ⟨f, ⟨(spanName site host accepted target f line).value, (spanName site host accepted target f line).over⟩⟩

variable (fixed : FixesAttachment site host accepted target f line)

include fixed in
private theorem witness_preserves : Commutes site host accepted (pathArrow site host accepted target f line) := by
  unfold Commutes
  rw [pathModel_reads]
  apply Map.equal_of_apply_eq
  intro d probe
  apply SignatureNativeLinePathSpans.ext stationary (old (original site host accepted target).family)
  · have sourceAlong := (sourceRaw site host accepted (source := source)).over probe
    have targetAlong := (readAttachment site host accepted target).over ((mapAlong (oldChange site host accepted target f)).value.apply probe)
    exact (congrArg (oldChange site host accepted target f).apply sourceAlong).trans targetAlong.symm
  · let here := (sourceRaw site host accepted (source := source)).value.apply probe
    let there := (targetRaw site host accepted target f).apply probe
    have whole := nameMap_trajectory stationary (old (original site host accepted target).family) (startBase site host accepted target f)
      (⟨line.line, line.natural⟩ : Map (underlying site host accepted source).total (paths (original site host accepted target).total))
      line.lineAt here
    have constant := congrArg (fun map => map.apply there) (constantFamily_trajectory (original site host accepted target).family)
    exact whole.trans ((fixed probe).trans constant.symm)

/-- The relative path is represented by one strict checked model
    arrow to the small path display. -/
def witness : (installed site host accepted).models.Hom source (pathModel site host accepted target) :=
  fromArrow site host accepted (pathArrow site host accepted target f line)
    (witness_preserves site host accepted target f line fixed)

theorem witness_evaluate (side : Bool) :
    (pathArrow site host accepted target f line).value.value.thenMap (evaluation site host accepted target side).value.value =
      (line.atEnd side).value := by
  have compare := congrArg (pathArrow site host accepted target f line).value.value.thenMap
    (evaluateFamily_trajectory (original site host accepted target).family side)
  exact compare.trans (Map.equal_of_apply_eq fun point =>
    congrArg (endpoint (original site host accepted target).total side).apply
      (nameMap_trajectory stationary (old (original site host accepted target).family) (startBase site host accepted target f)
        (⟨line.line, line.natural⟩ : Map (underlying site host accepted source).total (paths (original site host accepted target).total))
        line.lineAt point))

/-- Evaluation of the strict witness is the actual checked arrow when
    its original display map is the chosen endpoint of the line. -/
theorem witness_endpoint (side : Bool) (arrow : (installed site host accepted).models.Hom source target)
    (old : arrow.old.old.old = f) (reads : arrow.old.old.value.value = (line.atEnd side).value) :
    (installed site host accepted).models.thenDo (witness site host accepted target f line fixed)
      (endpointArrow site host accepted target side) = arrow :=
  arrows_ext site host accepted (Arrow.ext ((P.models.then_id f).trans old.symm)
    ((witness_evaluate site host accepted target f line side).trans reads.symm))

end Relative

open GuardedCarrierReflection

abbrev Localized := Localization.category (D := (installed site host accepted).models)
  (fun {_ _} move => (installed site host accepted).Marked move)

abbrev includeMaps := Localization.includeMaps (D := (installed site host accepted).models)
  (fun {_ _} move => (installed site host accepted).Marked move)

/-- Both marked evaluations become the same inverse to their common
    strict section. The witness is entirely in the original model category. -/
theorem endpoints_localized :
    (includeMaps site host accepted).map (endpointArrow site host accepted target false) =
      (includeMaps site host accepted).map (endpointArrow site host accepted target true) := by
  let category := Localized site host accepted
  let maps := includeMaps site host accepted
  let first := maps.map (endpointArrow site host accepted target false)
  let next := maps.map (endpointArrow site host accepted target true)
  let cap := maps.map (constantArrow site host accepted target)
  have firstSection : category.thenDo cap first = category.id target :=
    (maps.map_comp _ _).symm.trans ((congrArg maps.map (constant_endpoint site host accepted target false)).trans (maps.map_id target))
  have nextSection : category.thenDo cap next = category.id target :=
    (maps.map_comp _ _).symm.trans ((congrArg maps.map (constant_endpoint site host accepted target true)).trans (maps.map_id target))
  let inverse : Inverse (E := category) first :=
    Localization.inverts (D := (installed site host accepted).models)
      (fun {_ _} move => (installed site host accepted).Marked move) (endpointArrow site host accepted target false)
      (endpointMarked site host accepted target false)
  have second : category.thenDo first cap = category.id (pathModel site host accepted target) := by
    apply Inverse.cancel_right inverse
    exact (category.assoc first cap first).trans
      ((congrArg (category.thenDo first) firstSection).trans ((category.then_id first).trans (category.id_then first).symm))
  exact Inverse.cancel_left ⟨first, firstSection, second⟩ (firstSection.trans nextSection.symm)

/-- A relative path of display maps fixing the original raw attachment
    identifies its two actual arrows in the ordinary marked localization. -/
theorem equal_of_relative {source : Models site host accepted}
    (f : P.models.Hom (underlying site host accepted source).old (original site host accepted target).old)
    (line : RelativeMapHomotopy (startBase site host accepted target f) (original site host accepted target).projection)
    (fixed : FixesAttachment site host accepted target f line)
    (first next : (installed site host accepted).models.Hom source target)
    (firstOld : first.old.old.old = f) (nextOld : next.old.old.old = f)
    (lower : (line.atEnd false).value = first.old.old.value.value)
    (upper : (line.atEnd true).value = next.old.old.value.value) :
    (includeMaps site host accepted).map first = (includeMaps site host accepted).map next := by
  let maps := includeMaps site host accepted
  let category := Localized site host accepted
  let middle := witness site host accepted target f line fixed
  have atFirst := witness_endpoint site host accepted target f line fixed false first firstOld lower.symm
  have atNext := witness_endpoint site host accepted target f line fixed true next nextOld upper.symm
  exact (congrArg maps.map atFirst.symm).trans
    ((maps.map_comp _ _).trans
      ((congrArg (category.thenDo (maps.map middle)) (endpoints_localized site host accepted target)).trans
        ((maps.map_comp _ _).symm.trans (congrArg maps.map atNext))))

end Model

end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopHomotopy
