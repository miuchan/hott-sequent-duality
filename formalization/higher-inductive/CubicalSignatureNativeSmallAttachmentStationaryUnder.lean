import CubicalSignatureMarkedCommaHomotopy
import CubicalSignatureNativeSmallAttachmentProducts
import CubicalSignatureNativeSmallAttachmentSplitEquivalence
import CubicalSignatureNativeLeftLiftHomotopy

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentStationaryUnder

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment restrict restrictModel)
open SignatureNativeSmallAttachmentSplitEquivalence (DisplayAt)
open SignatureNativeSmallAttachmentHomotopy
  (pathModel endpointArrow constantArrow constant_endpoint endpointMarked FixesAttachment witness witness_endpoint)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeLeftLiftHomotopy (FixedHomotopy connect)
open SignatureNativeCheckedLoopHomotopy (stationary constantFamily_trajectory)
open SignatureNativeLinePathSpans (nameMap nameMap_trajectory trajectory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)
open GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths) {A D : Context.{u}} (along : Map A D)
  {old : P.models.Obj} {earlier : Model (attachment arity A)}
  (source target : DisplayAt (attachment arity D) old)

def under (display : DisplayAt (attachment arity D) old)
    (route : Arrow earlier (restrictModel arity along display.model)) :
    MarkedComma.Object (restrict arity along) earlier :=
  ⟨display.model, route⟩

variable (incoming : Arrow earlier (restrictModel arity along source.model))
  (into : Arrow earlier (restrictModel arity along target.model))
  (first next : MarkedComma.Arrow (under arity along source incoming) (under arity along target into))
  (firstOld : first.val.old = P.models.id old) (nextOld : next.val.old = P.models.id old)

private def atIdentity (arrow : Arrow source.model target.model) (oldEq : arrow.old = P.models.id old) :
    FamilyMap source.model.project target.model.project (Map.identityMap (arity.space old)) :=
  ⟨arrow.value, fun point => (arrow.display.value.over point).trans
    (congrArg (fun map => map.apply (source.model.project.apply point))
      ((congrArg arity.change oldEq).trans (arity.change_id old)))⟩

variable {S : Context.{u}} (inclusion : Map S source.model.total)
  (same : inclusion.thenMap first.val.value = inclusion.thenMap next.val.value) (lift : Lifts inclusion)

private def stationaryLine : FixedHomotopy inclusion
    (atIdentity arity source target first.val firstOld) (atIdentity arity source target next.val nextOld) :=
  connect inclusion _ _ same lift target.family.kan

private def comparisonLine :
    RelativeMapHomotopy (source.model.project.thenMap (arity.change (P.models.id old))) target.model.project where
  line := (stationaryLine arity along source target incoming into first next firstOld nextOld inclusion same lift).whole.line
  lineAt point :=
    ((stationaryLine arity along source target incoming into first next firstOld nextOld inclusion same lift).whole.lineAt point).trans
      (congrArg (fun (base : Map (arity.space old) (arity.space old)) => (arity.space old).restrict (base.apply (source.model.project.apply point)) CubeSub.weaken)
        (arity.change_id old).symm)
  natural := (stationaryLine arity along source target incoming into first next firstOld nextOld inclusion same lift).whole.natural

variable (attachmentProbe : Map ((attachment arity D).total old) S)
  (attachment_reads : attachmentProbe.thenMap inclusion = source.model.name.value)
  (seedProbe : Map earlier.total S) (seed_reads : seedProbe.thenMap inclusion = incoming.value)

include attachment_reads in
private theorem fixedName : FixesAttachment (attachment arity D) target.model (source := source.model) (P.models.id old)
    (comparisonLine arity along source target incoming into first next firstOld nextOld inclusion same lift) := by
  intro degree point
  let path := stationaryLine arity along source target incoming into first next firstOld nextOld inclusion same lift
  have named := congrArg (fun map => map.apply point) attachment_reads
  have endpoint : first.val.value.apply (source.model.name.value.apply point) =
      (((attachment arity D).map (P.models.id old)).value.thenMap target.model.name.value).apply point :=
    (congrArg (fun map => map.apply point) first.val.reads).trans
      (congrArg (fun arrow => (((attachment arity D).map arrow).value.thenMap target.model.name.value).apply point) firstOld)
  exact (congrArg path.whole.line named.symm).trans ((path.stationary (attachmentProbe.apply point)).trans
    (congrArg (fun value => target.model.total.restrict value CubeSub.weaken)
      ((congrArg first.val.value.apply named).trans endpoint)))

private def actualWitness : Arrow source.model (pathModel (attachment arity D) target.model) :=
  witness (attachment arity D) target.model (P.models.id old)
    (comparisonLine arity along source target incoming into first next firstOld nextOld inclusion same lift)
    (fixedName arity along source target incoming into first next firstOld nextOld inclusion same lift attachmentProbe attachment_reads)

private theorem witness_trajectory {degree : Nat} (point : source.model.total.At degree) :
    (trajectory stationary (target.family : SignatureNativeUniverseRoofs.Model _)).apply
      ((actualWitness arity along source target incoming into first next firstOld nextOld inclusion same lift
        attachmentProbe attachment_reads).value.apply point) =
      (comparisonLine arity along source target incoming into first next firstOld nextOld inclusion same lift).line point :=
  let line := comparisonLine arity along source target incoming into first next firstOld nextOld inclusion same lift
  nameMap_trajectory stationary (target.family : SignatureNativeUniverseRoofs.Model _)
    (source.model.project.thenMap (arity.change (P.models.id old)))
    ⟨line.line, line.natural⟩ line.lineAt point


local notation "selectedLine" => comparisonLine arity along source target incoming into first next firstOld nextOld inclusion same lift
local notation "selectedWitness" => actualWitness arity along source target incoming into first next firstOld nextOld
  inclusion same lift attachmentProbe attachment_reads
local notation "selectedFixed" => fixedName arity along source target incoming into first next firstOld nextOld
  inclusion same lift attachmentProbe attachment_reads
local notation "selectedCap" => constantArrow (attachment arity D) target.model

include seed_reads in
private theorem witness_route :
    incoming.thenDo ((restrict arity along).map selectedWitness) =
      into.thenDo ((restrict arity along).map selectedCap) := by
  have rawRoute : incoming.thenDo ((restrict arity along).map first.val) = into := first.property
  apply Arrow.ext
  · change P.models.thenDo incoming.old (P.models.id old) = P.models.thenDo into.old (P.models.id old)
    have reads := congrArg (fun arrow : Arrow earlier (restrictModel arity along target.model) => arrow.old) rawRoute
    exact (congrArg (P.models.thenDo incoming.old) firstOld.symm).trans
      (reads.trans (P.models.then_id into.old).symm)
  · apply Map.equal_of_apply_eq
    intro degree point
    let start := incoming.value.apply point
    let finish := into.value.apply point
    have ends : first.val.value.apply start = finish :=
      congrArg (fun arrow : Arrow earlier (restrictModel arity along target.model) => arrow.value.apply point) rawRoute
    change (selectedWitness).value.apply start = (selectedCap).value.apply finish
    apply SignatureNativeLinePathSpans.ext stationary (target.family : SignatureNativeUniverseRoofs.Model _)
    · have atBase : source.model.project.apply start = target.model.project.apply finish :=
        ((atIdentity arity source target first.val firstOld).over start).symm.trans
          (congrArg target.model.project.apply ends)
      exact ((selectedWitness).display.value.over start).trans
        ((congrArg (arity.change (P.models.id old)).apply atBase).trans ((selectedCap).display.value.over finish).symm)
    · have lifted : inclusion.apply (seedProbe.apply point) = start :=
        congrArg (fun (map : Map earlier.total source.model.total) => map.apply point) seed_reads
      have stays : (selectedLine).line start = target.model.total.restrict finish CubeSub.weaken :=
        (congrArg (selectedLine).line lifted.symm).trans
          (((stationaryLine arity along source target incoming into first next firstOld nextOld inclusion same lift).stationary
            (seedProbe.apply point)).trans
              (congrArg (fun value => target.model.total.restrict value CubeSub.weaken)
                ((congrArg first.val.value.apply lifted).trans ends)))
      have capReads := congrArg (fun map => map.apply finish) (constantFamily_trajectory target.family)
      exact (witness_trajectory arity along source target incoming into first next firstOld nextOld inclusion same lift
        attachmentProbe attachment_reads start).trans (stays.trans capReads.symm)

/-- The native path holds both the whole declared attachment and the
    actual incoming arrow from the smaller seed. -/
def stationarySection :
    MarkedComma.StationarySection (Marked (attachment arity D)) first next where
  apex := pathModel (attachment arity D) target.model
  witness := selectedWitness
  cap := selectedCap
  lower := endpointArrow (attachment arity D) target.model false
  upper := endpointArrow (attachment arity D) target.model true
  lower_marked := endpointMarked (attachment arity D) target.model false
  upper_marked := endpointMarked (attachment arity D) target.model true
  cap_lower := constant_endpoint (attachment arity D) target.model false
  cap_upper := constant_endpoint (attachment arity D) target.model true
  witness_lower := witness_endpoint (attachment arity D) target.model (source := source.model) (P.models.id old) selectedLine selectedFixed false first.val firstOld
    (show first.val.value = ((selectedLine).atEnd false).value from
      (stationaryLine arity along source target incoming into first next firstOld nextOld inclusion same lift).lower.symm)
  witness_upper := witness_endpoint (attachment arity D) target.model (source := source.model) (P.models.id old) selectedLine selectedFixed true next.val nextOld
    (show next.val.value = ((selectedLine).atEnd true).value from
      (stationaryLine arity along source target incoming into first next firstOld nextOld inclusion same lift).upper.symm)
  route := witness_route arity along source target incoming into first next firstOld nextOld inclusion same lift
    attachmentProbe attachment_reads seedProbe seed_reads

include firstOld nextOld same lift attachment_reads seed_reads in
theorem localized :
    (MarkedComma.includeMaps (restrict arity along) earlier (Marked (attachment arity D))).map first =
      (MarkedComma.includeMaps (restrict arity along) earlier (Marked (attachment arity D))).map next :=
  (stationarySection arity along source target incoming into first next firstOld nextOld inclusion same lift
    attachmentProbe attachment_reads seedProbe seed_reads).localized


section Observation

open PrincipalMatching (SortCategory)
open RoofLocalization (Functor)

universe v w

variable {C : SortCategory.{v,w}} (observe : Functor (category (attachment arity A)) C)

def observedObject (object : MarkedComma.Object (restrict arity along) earlier) :
    MarkedComma.Object ((restrict arity along).comp observe) (observe.obj earlier) :=
  ⟨object.model, observe.map object.route⟩

variable {X Y : MarkedComma.Object (restrict arity along) earlier}

def observedArrow (map : MarkedComma.Arrow X Y) :
    MarkedComma.Arrow (observedObject arity along observe X) (observedObject arity along observe Y) :=
  ⟨map.val, (observe.map_comp X.route ((restrict arity along).map map.val)).symm.trans
    (congrArg observe.map map.property)⟩

/-- Further observation of the actual smaller attachment sends the
    fixed route to its exact image in the new strict comma. -/
def observedSection {first next : MarkedComma.Arrow X Y}
    (sectionPath : MarkedComma.StationarySection (Marked (attachment arity D)) first next) :
    MarkedComma.StationarySection (Marked (attachment arity D))
      (observedArrow arity along observe first) (observedArrow arity along observe next) where
  apex := sectionPath.apex
  witness := sectionPath.witness
  cap := sectionPath.cap
  lower := sectionPath.lower
  upper := sectionPath.upper
  lower_marked := sectionPath.lower_marked
  upper_marked := sectionPath.upper_marked
  cap_lower := sectionPath.cap_lower
  cap_upper := sectionPath.cap_upper
  witness_lower := sectionPath.witness_lower
  witness_upper := sectionPath.witness_upper
  route := (observe.map_comp X.route ((restrict arity along).map sectionPath.witness)).symm.trans
    ((congrArg observe.map sectionPath.route).trans (observe.map_comp Y.route ((restrict arity along).map sectionPath.cap)))

end Observation

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentStationaryUnder
