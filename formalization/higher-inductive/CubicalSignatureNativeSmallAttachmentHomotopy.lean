import CubicalSignatureNativeSmallAttachmentModels
import CubicalSignatureNativeCheckedLoopHomotopy
import CubicalSignatureNativeRelativeRestrictionHomotopy

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentHomotopy

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeCheckedLoopHomotopy
  (stationary constantFamily constantFamily_trajectory evaluateFamily evaluateFamily_trajectory
    constant_evaluate evaluationUniform)
open SignatureNativeLinePathSpans (model nameMap nameMap_trajectory)
open SignatureNativePrefixRelativeMapSpaces (SliceMap restrict)
open SignatureNativeRelativeRestrictionHomotopy
  (toMember toMember_upper toMember_same_lower toMember_stationary)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant)
open BrownDenominators (UniformFillers ContractedFibres)
open RoofLocalization (Inverse)
open GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}
  (attached : Attachment arity) (target : Model attached)

private abbrev span := model stationary (target.family : SignatureNativeUniverseRoofs.Model _)

/-- The small path display uses the constant name of the entire attachment. -/
def pathModel : Model attached where
  display := ⟨target.old, span attached target⟩
  name := target.name.thenFamily (constantFamily target.family)

private def overIdentity {source targetFamily : Fibrant.{u+1,u} (arity.space target.old)}
    (map : FamilyMap source.family.projection targetFamily.family.projection (Map.identityMap _)) :
    FamilyMap source.family.projection targetFamily.family.projection (arity.change (P.models.id target.old)) :=
  ⟨map.value, fun point => (map.over point).trans
    (congrArg (fun base => base.apply (source.family.projection.apply point)) (arity.change_id target.old).symm)⟩

def endpointArrow (side : Bool) : Arrow (pathModel attached target) target where
  display := ⟨P.models.id _, overIdentity attached target (evaluateFamily target.family side)⟩
  reads := (congrArg target.name.value.thenMap (constant_evaluate target.family side)).trans
    (congrArg (fun map => map.thenMap target.name.value) (attached.map_id target.old).symm)

def constantArrow : Arrow target (pathModel attached target) where
  display := ⟨P.models.id _, overIdentity attached target (constantFamily target.family)⟩
  reads := (congrArg (fun map => map.thenMap (pathModel attached target).name.value)
    (attached.map_id target.old)).symm

theorem endpoint_old (side : Bool) : (endpointArrow attached target side).old = P.models.id target.old := rfl

theorem constant_old : (constantArrow attached target).old = P.models.id target.old := rfl

theorem constant_endpoint (side : Bool) :
    (category attached).thenDo (constantArrow attached target) (endpointArrow attached target side) =
      (category attached).id target :=
  Arrow.ext (P.models.id_then _) (constant_evaluate target.family side)

private def nameMatching (side : Bool) : Map target.total (matchingTarget (endpointArrow attached target side).display) where
  apply point := ⟨(point, target.project.apply point),
    congrArg (fun map => map.apply (target.project.apply point)) (arity.change_id target.old)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (target.project.natural point sub))

theorem endpointMarked (side : Bool) : Marked attached (endpointArrow attached target side) := by
  let move := (endpointArrow attached target side).display
  have uniform : UniformFillers (over := move.value.value) Cofibrations.original :=
    evaluationUniform target.family side
  refine ⟨P.identityMarked _, ⟨UniformFillers.retract (larger := move.value.value) ?_ uniform⟩⟩
  exact {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := Map.pullbackProjection (arity.change move.old) target.project
    backBase := nameMatching attached target side
    intoSquare _ := rfl
    backSquare cube := Subtype.ext (Prod.ext rfl
      ((move.value.over cube).trans (congrArg (fun map => map.apply ((pathModel attached target).project.apply cube))
        (arity.change_id target.old))).symm)
    domainCancel _ := rfl
    baseCancel point := Subtype.ext (Prod.ext rfl (point.property.symm.trans
      (congrArg (fun map => map.apply point.val.2) (arity.change_id target.old)))) }

section Relative

variable {source : Model attached} (f : P.models.Hom source.old target.old)
  (line : RelativeMapHomotopy (source.project.thenMap (arity.change f)) target.project)

/-- Every generalized attachment point is held fixed on the whole line. -/
def FixesAttachment : Prop := ∀ {d} (probe : (attached.total source.old).At d),
    line.line (source.name.value.apply probe) =
      target.total.restrict (((attached.map f).value.thenMap target.name.value).apply probe) CubeSub.weaken

private abbrev spanName := SignatureNativeLinePathSpans.nameMap stationary
  (target.family : SignatureNativeUniverseRoofs.Model _) (source.project.thenMap (arity.change f))
  (⟨line.line, line.natural⟩ : Map source.total (paths target.total)) line.lineAt

variable (fixed : FixesAttachment attached target f line)

include fixed in
private theorem witness_reads : source.name.value.thenMap (spanName attached target f line).value =
    (attached.map f).value.thenMap (pathModel attached target).name.value := by
  apply Map.equal_of_apply_eq
  intro d probe
  apply SignatureNativeLinePathSpans.ext stationary (target.family : SignatureNativeUniverseRoofs.Model _)
  · exact (congrArg (arity.change f).apply (source.name.over probe)).trans
      (((attached.map f).over probe).symm.trans
        (target.name.over ((attached.map f).value.apply probe)).symm)
  · have named := nameMap_trajectory stationary (target.family : SignatureNativeUniverseRoofs.Model _)
      (source.project.thenMap (arity.change f)) (⟨line.line, line.natural⟩ : Map source.total (paths target.total))
      line.lineAt (source.name.value.apply probe)
    have stationary := congrArg (fun map => map.apply (((attached.map f).value.thenMap target.name.value).apply probe))
      (constantFamily_trajectory target.family)
    exact named.trans ((fixed probe).trans stationary.symm)

def witness : Arrow source (pathModel attached target) :=
  ⟨⟨f, ⟨(spanName attached target f line).value, (spanName attached target f line).over⟩⟩,
    witness_reads attached target f line fixed⟩

theorem witness_old : (witness attached target f line fixed).old = f := rfl

theorem witness_evaluate (side : Bool) :
    ((witness attached target f line fixed).value).thenMap (endpointArrow attached target side).value =
      (line.atEnd side).value :=
  (congrArg (spanName attached target f line).value.thenMap (evaluateFamily_trajectory target.family side)).trans
    (Map.equal_of_apply_eq fun point => congrArg (endpoint target.total side).apply
      (nameMap_trajectory stationary (target.family : SignatureNativeUniverseRoofs.Model _)
        (source.project.thenMap (arity.change f)) (⟨line.line, line.natural⟩ : Map source.total (paths target.total))
        line.lineAt point))

theorem witness_endpoint (side : Bool) (arrow : Arrow source target)
    (old : arrow.old = f) (reads : arrow.value = (line.atEnd side).value) :
    (category attached).thenDo (witness attached target f line fixed) (endpointArrow attached target side) = arrow :=
  Arrow.ext ((P.models.then_id f).trans old.symm)
    ((witness_evaluate attached target f line fixed side).trans reads.symm)

end Relative

abbrev Localized := Localization.category (D := category attached) (Marked attached)

abbrev includeMaps := Localization.includeMaps (D := category attached) (Marked attached)

theorem endpoints_localized :
    (includeMaps attached).map (endpointArrow attached target false) =
      (includeMaps attached).map (endpointArrow attached target true) := by
  let localized := Localized attached
  let maps := includeMaps attached
  let first := maps.map (endpointArrow attached target false)
  let next := maps.map (endpointArrow attached target true)
  let cap := maps.map (constantArrow attached target)
  have firstSection : localized.thenDo cap first = localized.id target :=
    (maps.map_comp _ _).symm.trans ((congrArg maps.map (constant_endpoint attached target false)).trans (maps.map_id target))
  have nextSection : localized.thenDo cap next = localized.id target :=
    (maps.map_comp _ _).symm.trans ((congrArg maps.map (constant_endpoint attached target true)).trans (maps.map_id target))
  let inverse : Inverse (E := localized) first := Localization.inverts (D := category attached)
    (Marked attached) (endpointArrow attached target false) (endpointMarked attached target false)
  have second : localized.thenDo first cap = localized.id (pathModel attached target) := by
    apply Inverse.cancel_right inverse
    exact (localized.assoc first cap first).trans ((congrArg (localized.thenDo first) firstSection).trans
      ((localized.then_id first).trans (localized.id_then first).symm))
  exact Inverse.cancel_left ⟨first, firstSection, second⟩ (firstSection.trans nextSection.symm)

/-- A relative homotopy fixing the evaluated attachment identifies the
    original arrows in the ordinary marked localization. -/
theorem equal_of_relative {source : Model attached} (f : P.models.Hom source.old target.old)
    (line : RelativeMapHomotopy (source.project.thenMap (arity.change f)) target.project)
    (fixed : FixesAttachment attached target f line) (first next : Arrow source target)
    (firstOld : first.old = f) (nextOld : next.old = f)
    (lower : (line.atEnd false).value = first.value) (upper : (line.atEnd true).value = next.value) :
    (includeMaps attached).map first = (includeMaps attached).map next := by
  let maps := includeMaps attached
  let middle := witness attached target f line fixed
  have atFirst := witness_endpoint attached target f line fixed false first firstOld lower.symm
  have atNext := witness_endpoint attached target f line fixed true next nextOld upper.symm
  exact (congrArg maps.map atFirst.symm).trans ((maps.map_comp _ _).trans
    ((congrArg ((Localized attached).thenDo (maps.map middle)) (endpoints_localized attached target)).trans
      ((maps.map_comp _ _).symm.trans (congrArg maps.map atNext))))

section Restriction

variable {source : Model attached} {S : Context.{u}}
  {overS : Map S (arity.space target.old)} {overR : Map source.total (arity.space target.old)}
  (f : P.models.Hom source.old target.old) (sameBase : source.project.thenMap (arity.change f) = overR)
  (inclusion : Map S source.total) (over : inclusion.thenMap overR = overS)
  (contract : ContractedFibres (restrict overS target.project overR inclusion over))
  (through : Map (attached.total source.old) S) (factored : through.thenMap inclusion = source.name.value)

private def packet (arrow : Arrow source target) (fits : arrow.old = f) : SliceMap overR target.project :=
  ⟨arrow.value, (Map.equal_of_apply_eq arrow.display.value.over).trans
    ((congrArg (fun old => source.project.thenMap (arity.change old)) fits).trans sameBase)⟩

private def restrictedLine (arrow : Arrow source target) (fits : arrow.old = f) :
    RelativeMapHomotopy (source.project.thenMap (arity.change f)) target.project where
  line := (toMember inclusion over contract (packet attached target f sameBase arrow fits)).line
  lineAt point := ((toMember inclusion over contract (packet attached target f sameBase arrow fits)).lineAt point).trans
    (congrArg (fun map => (arity.space target.old).restrict (map.apply point) CubeSub.weaken) sameBase.symm)
  natural := (toMember inclusion over contract (packet attached target f sameBase arrow fits)).natural

include factored in
private theorem restrictedLine_fixes (arrow : Arrow source target) (fits : arrow.old = f) :
    FixesAttachment attached target f (restrictedLine attached target f sameBase inclusion over contract arrow fits) := by
  intro d point
  let raw := through.apply point
  let selected := packet attached target f sameBase arrow fits
  let hom := restrictedLine attached target f sameBase inclusion over contract arrow fits
  have here : inclusion.apply raw = source.name.value.apply point :=
    congrArg (fun map => map.apply point) factored
  have reads : selected.val.apply (source.name.value.apply point) =
      ((attached.map f).value.thenMap target.name.value).apply point :=
    (congrArg (fun map => map.apply point) arrow.reads).trans
      (congrArg (fun old => ((attached.map old).value.thenMap target.name.value).apply point) fits)
  exact (congrArg hom.line here.symm).trans ((toMember_stationary inclusion over contract selected raw).trans
    (congrArg (fun value => target.total.restrict value CubeSub.weaken)
      ((congrArg selected.val.apply here).trans reads)))

variable {target}

/-- A pair of strict paths with a common lower endpoint, before
    localization. The earlier arrows are kept as part of the witness. -/
structure JoinedPaths (first next : Arrow source target) where
  firstPath : Arrow source (pathModel attached target)
  nextPath : Arrow source (pathModel attached target)
  firstOld : firstPath.old = first.old
  nextOld : nextPath.old = next.old
  firstUpper : firstPath.thenDo (endpointArrow attached target true) = first
  nextUpper : nextPath.thenDo (endpointArrow attached target true) = next
  sameLower : firstPath.thenDo (endpointArrow attached target false) = nextPath.thenDo (endpointArrow attached target false)

include sameBase over contract factored in
/-- When the attachment factors through the restriction domain, the
    common fibre centre compares two arrows with the same restriction. -/
def join_of_restriction (first next : Arrow source target) (firstOld : first.old = f) (nextOld : next.old = f)
    (same : inclusion.thenMap first.value = inclusion.thenMap next.value) :
    JoinedPaths attached first next := by
  let firstLine := restrictedLine attached target f sameBase inclusion over contract first firstOld
  let nextLine := restrictedLine attached target f sameBase inclusion over contract next nextOld
  have firstFixes : FixesAttachment attached target f firstLine :=
    fun point => restrictedLine_fixes attached target f sameBase inclusion over contract through factored first firstOld point
  have nextFixes : FixesAttachment attached target f nextLine :=
    fun point => restrictedLine_fixes attached target f sameBase inclusion over contract through factored next nextOld point
  let firstPath := witness attached target f firstLine firstFixes
  let nextPath := witness attached target f nextLine nextFixes
  have nextAt : (firstLine.atEnd false).value = (nextLine.atEnd false).value :=
    toMember_same_lower inclusion over contract (first := packet attached target f sameBase first firstOld)
      (next := packet attached target f sameBase next nextOld) same
  have firstUpper : (firstLine.atEnd true).value = first.value :=
    toMember_upper inclusion over contract (packet attached target f sameBase first firstOld)
  have nextUpper : (nextLine.atEnd true).value = next.value :=
    toMember_upper inclusion over contract (packet attached target f sameBase next nextOld)
  exact ⟨firstPath, nextPath, firstOld.symm, nextOld.symm,
    witness_endpoint attached target f firstLine firstFixes true first firstOld firstUpper.symm,
    witness_endpoint attached target f nextLine nextFixes true next nextOld nextUpper.symm,
    Arrow.ext rfl ((witness_evaluate attached target f firstLine firstFixes false).trans
      (nextAt.trans (witness_evaluate attached target f nextLine nextFixes false).symm))⟩

theorem JoinedPaths.localized {first next : Arrow source target} (paths : JoinedPaths attached first next) :
    (includeMaps attached).map first = (includeMaps attached).map next := by
  let maps := includeMaps attached
  have evaluate (value : Arrow source (pathModel attached target)) :
      maps.map (value.thenDo (endpointArrow attached target true)) = maps.map (value.thenDo (endpointArrow attached target false)) :=
    (maps.map_comp _ _).trans ((congrArg ((Localized attached).thenDo (maps.map value))
      (endpoints_localized attached target).symm).trans (maps.map_comp _ _).symm)
  exact (congrArg maps.map paths.firstUpper.symm).trans
    ((evaluate paths.firstPath).trans ((congrArg maps.map paths.sameLower).trans
      ((evaluate paths.nextPath).symm.trans (congrArg maps.map paths.nextUpper))))

include sameBase over contract factored in
theorem equal_of_restriction (first next : Arrow source target) (firstOld : first.old = f) (nextOld : next.old = f)
    (same : inclusion.thenMap first.value = inclusion.thenMap next.value) :
    (includeMaps attached).map first = (includeMaps attached).map next :=
  (join_of_restriction attached f sameBase inclusion over contract through factored first next firstOld nextOld same).localized

end Restriction

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentHomotopy
