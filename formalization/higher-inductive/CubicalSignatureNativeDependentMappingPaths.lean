import CubicalSignatureNativeDependentSortDisplays
import CubicalSignatureNativePointedMappingPaths
import CubicalSignatureNativeGuardedCellRoofRectification
import CubicalSignatureKaposiKovacsDisplayedUniverse
import CubicalNaturalLineEquivalence
import CubicalSignatureNativeMovingLowerPaths

namespace NatCubical.Glue.Sections.SignatureNativeDependentMappingPaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeDependentSorts (Model Arrow matchingMap)
open SignatureNativeDependentSortDisplays (fibrant pack unpack unpack_pack pack_unpack ofDisplay)
open SignatureNativeGuardedCellRoofRectification (jointMap jointTarget JointPoint)
open SignatureNativeUniverseMappingPaths
  (nativeFirst nativeLast nativeFirstUniform readTriples trajectory trajectory_first trajectory_last)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint constant applyPaths)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (pullbackKan)

universe u

noncomputable section

variable {B : Context.{u}} {X Y : Model B} (f : Arrow X Y)

/-- The original small native path factorization of the arrow on indices. -/
abbrev index := (SignatureNativeUniverseMappingPaths.model f.index).family

abbrev leftIndex : SignatureNativeUniverseRoofs.Arrow (index f) X.index := nativeFirst f.index
abbrev rightIndex : SignatureNativeUniverseRoofs.Arrow (index f) Y.index := nativeLast f.index

/-- A site consists of the actual index path and an original source value
    over its left index. -/
abbrev sourceFamily := (fibrant X).reindex (leftIndex f).value

abbrev Site := (sourceFamily f).family.total

abbrev siteIndex : Map (Site f) (index f).family.total := (sourceFamily f).family.projection

private abbrev sourceInclusion := (fibrant X).family.reindexFamilyMap (leftIndex f).value
private abbrev sourceLift := (fibrant X).family.reindexLift (leftIndex f).value

def siteValue : Map (Site f) X.total.family.total :=
  (sourceInclusion f).value.thenMap (unpack X)

theorem siteValue_over {d : Nat} (point : (Site f).At d) :
    X.projection.value.apply ((siteValue f).apply point) = (leftIndex f).value.apply ((siteIndex f).apply point) :=
  ((sourceInclusion f).value.apply point).2.property

abbrev siteMatching := (leftIndex f).value.pullback X.projection.value

private def unpackSite : Map (siteMatching f) (Site f) :=
  liftMap (sourceLift f)
    ((leftIndex f).value.pullbackForget X.projection.value)
    (((leftIndex f).value.pullbackProjection X.projection.value).thenMap (pack X))
    (fun point => point.property.symm)

private theorem unpackSite_index {d : Nat} (point : (siteMatching f).At d) :
    (siteIndex f).apply ((unpackSite f).apply point) = point.val.2 :=
  (sourceLift f).lift_parameter point.val.2 ((pack X).apply point.val.1) point.property.symm

private theorem unpackSite_value {d : Nat} (point : (siteMatching f).At d) :
    (siteValue f).apply ((unpackSite f).apply point) = point.val.1 :=
  (congrArg (unpack X).apply ((sourceLift f).lift_value point.val.2 ((pack X).apply point.val.1)
    point.property.symm)).trans (unpack_pack X point.val.1)

/-- The reindexed small source family presents the literal matching target. -/
def sourceMatchingIso : Iso (Site f) (siteMatching f) where
  forward := ⟨fun point => ⟨((siteValue f).apply point, (siteIndex f).apply point), (siteValue_over f point).symm⟩,
    fun point sub => Subtype.ext (Prod.ext ((siteValue f).natural point sub) ((siteIndex f).natural point sub))⟩
  backward := unpackSite f
  backward_forward point :=
    (sourceLift f).ext (unpackSite_index f _) (((sourceLift f).lift_value ((siteIndex f).apply point)
      ((pack X).apply ((siteValue f).apply point)) (siteValue_over f point)).trans
      (pack_unpack X ((sourceInclusion f).value.apply point)))
  forward_backward point :=
    Subtype.ext (Prod.ext (unpackSite_value f point) (unpackSite_index f point))

/-- The whole decoded path in the original target index. -/
def indexLine : NaturalTypeLine (index f).family.total Y.index.family.total where
  line point := (trajectory f.index).line ((readTriples f.index).value.apply point)
  natural point sub := ((trajectory f.index).natural ((readTriples f.index).value.apply point) sub).trans
    (congrArg (trajectory f.index).line ((readTriples f.index).value.natural point sub))

theorem indexLine_lower : (indexLine f).endMap false = (leftIndex f).value.thenMap f.index.value :=
  Map.equal_of_apply_eq fun point => congrArg (fun arrow => arrow.value.apply ((readTriples f.index).value.apply point))
    (trajectory_first f.index)

theorem indexLine_upper : (indexLine f).endMap true = (rightIndex f).value :=
  Map.equal_of_apply_eq fun point => congrArg (fun arrow => arrow.value.apply ((readTriples f.index).value.apply point))
    (trajectory_last f.index)

def indexTrajectory : Map (index f).family.total (paths Y.index.family.total) :=
  ⟨(indexLine f).line, (indexLine f).natural⟩

theorem indexTrajectory_lower :
    (indexTrajectory f).thenMap (endpoint Y.index.family.total false) = (leftIndex f).value.thenMap f.index.value :=
  indexLine_lower f

theorem indexTrajectory_upper : (indexTrajectory f).thenMap (endpoint Y.index.family.total true) = (rightIndex f).value :=
  indexLine_upper f

/-- Retain the entire target index line at a site of the source display. -/
def line : NaturalTypeLine (Site f) Y.index.family.total where
  line point := (indexLine f).line ((siteIndex f).apply point)
  natural point sub := ((indexLine f).natural ((siteIndex f).apply point) sub).trans
    (congrArg (indexLine f).line ((siteIndex f).natural point sub))

theorem line_lower : (line f).endMap false = (siteIndex f).thenMap ((leftIndex f).value.thenMap f.index.value) :=
  congrArg (siteIndex f).thenMap (indexLine_lower f)

theorem line_upper : (line f).endMap true = (siteIndex f).thenMap (rightIndex f).value :=
  congrArg (siteIndex f).thenMap (indexLine_upper f)

abbrev targetFamily := fibrant Y

def capValue : Map (Site f) (targetFamily (Y := Y)).family.total :=
  (siteValue f).thenMap (f.total.value.thenMap (pack Y))

private theorem capValue_over {d : Nat} (point : (Site f).At d) :
    (targetFamily (Y := Y)).family.projection.apply ((capValue f).apply point) = ((line f).endMap false).apply point :=
  (f.commutes_at ((siteValue f).apply point)).symm.trans
    ((congrArg f.index.value.apply (siteValue_over f point)).trans
      (congrArg (fun map => map.apply point) (line_lower f)).symm)

/-- The actual image of the source value is the lower cap over the decoded index path. -/
def cap : Map (Site f) ((line f).endType (targetFamily (Y := Y)) false).family.total :=
  liftMap ((line f).endLift (targetFamily (Y := Y)) false) (Map.identityMap _) (capValue f) (capValue_over f)

theorem cap_at : (cap f).thenMap ((line f).endType (targetFamily (Y := Y)) false).family.projection = Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => ((line f).endLift (targetFamily (Y := Y)) false).lift_parameter point
    ((capValue f).apply point) (capValue_over f point)

theorem cap_read {d : Nat} (point : (Site f).At d) :
    ((line f).endInclude (targetFamily (Y := Y)) false).value.apply ((cap f).apply point) = (capValue f).apply point :=
  ((line f).endLift (targetFamily (Y := Y)) false).lift_value point ((capValue f).apply point) (capValue_over f point)

section Graph

private def indexConstant : RelativeMapHomotopy X.index.family.projection Y.index.family.projection where
  line point := Y.index.family.total.restrict (f.index.value.apply point) CubeSub.weaken
  lineAt point := (Y.index.family.projection.natural (f.index.value.apply point) CubeSub.weaken).symm.trans
    (congrArg (fun value => B.restrict value CubeSub.weaken) (f.index.over point))
  natural point sub := (restrict_weaken_lift Y.index.family.total (f.index.value.apply point) sub).trans
    (congrArg (fun value => Y.index.family.total.restrict value CubeSub.weaken) (f.index.value.natural point sub))

private theorem indexConstant_end (side : Bool) : ((indexConstant f).atEnd side).value = f.index.value :=
  Map.equal_of_apply_eq fun point => restrict_weaken_close Y.index.family.total (f.index.value.apply point) side

private abbrev indexGraphValue : Map X.index.family.total (index f).family.total :=
  SignatureNativePointedMappingPaths.factor f.index X.index.family.projection
    (Map.identityMap _) rfl (indexConstant f) (indexConstant_end f false)

/-- Name the graph with the actual constant whole target index trajectory. -/
def indexGraph : SignatureNativeUniverseRoofs.Arrow X.index (index f) :=
  ⟨indexGraphValue f, fun point => congrArg (fun map => map.apply point)
    (SignatureNativePointedMappingPaths.factor_over f.index X.index.family.projection
      (Map.identityMap _) rfl (indexConstant f) (indexConstant_end f false))⟩

theorem indexGraph_left :
    (indexGraph f).thenFamily (leftIndex f) = FamilyMap.identityFamily X.index.family.projection :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point)
    (SignatureNativePointedMappingPaths.factor_first f.index X.index.family.projection
      (Map.identityMap _) rfl (indexConstant f) (indexConstant_end f false))

theorem indexGraph_right : (indexGraph f).thenFamily (rightIndex f) = f.index :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point)
    ((SignatureNativePointedMappingPaths.factor_last f.index X.index.family.projection
      (Map.identityMap _) rfl (indexConstant f) (indexConstant_end f false)).trans (indexConstant_end f true))

theorem indexGraph_trajectory {d : Nat} (point : X.index.family.total.At d) :
    (indexLine f).line ((indexGraph f).value.apply point) =
      Y.index.family.total.restrict (f.index.value.apply point) CubeSub.weaken :=
  SignatureNativePointedMappingPaths.factor_trajectory f.index X.index.family.projection
    (Map.identityMap _) rfl (indexConstant f) (indexConstant_end f false) point

private def graphMatching : Map X.total.family.total (siteMatching f) where
  apply point := ⟨(point, (indexGraph f).value.apply (X.projection.value.apply point)),
    congrArg (fun arrow => arrow.value.apply (X.projection.value.apply point)) (indexGraph_left f)⟩
  natural point sub := Subtype.ext (Prod.ext rfl
    (((indexGraph f).value.natural (X.projection.value.apply point) sub).trans
      (congrArg (indexGraph f).value.apply (X.projection.value.natural point sub))))

def graphSite : Map X.total.family.total (Site f) :=
  (graphMatching f).thenMap (sourceMatchingIso f).backward

theorem graphSite_index {d : Nat} (point : X.total.family.total.At d) :
    (siteIndex f).apply ((graphSite f).apply point) =
      (indexGraph f).value.apply (X.projection.value.apply point) :=
  unpackSite_index f ((graphMatching f).apply point)

theorem graphSite_value {d : Nat} (point : X.total.family.total.At d) :
    (siteValue f).apply ((graphSite f).apply point) = point :=
  unpackSite_value f ((graphMatching f).apply point)

def graphLine : Map X.total.family.total (paths (targetFamily (Y := Y)).family.total) :=
  f.total.value.thenMap ((pack Y).thenMap (constant _))

theorem graphLine_over {d : Nat} (point : X.total.family.total.At d) :
    ((graphLine f).apply point).1 = (line f).line ((graphSite f).apply point) :=
  (congrArg (fun value => Y.index.family.total.restrict value CubeSub.weaken) (f.commutes_at point).symm).trans
    ((indexGraph_trajectory f (X.projection.value.apply point)).symm.trans
      (congrArg (indexLine f).line (graphSite_index f point)).symm)

theorem graphLine_lower {d : Nat} (point : X.total.family.total.At d) :
    (endpoint (targetFamily (Y := Y)).family.total false).apply ((graphLine f).apply point) =
      ((line f).endInclude (targetFamily (Y := Y)) false).value.apply ((cap f).apply ((graphSite f).apply point)) :=
  (restrict_weaken_close (targetFamily (Y := Y)).family.total ((pack Y).apply (f.total.value.apply point)) false).trans
    ((congrArg (f.total.value.thenMap (pack Y)).apply (graphSite_value f point)).symm.trans
      (cap_read f ((graphSite f).apply point)).symm)

end Graph

section WholeModel

abbrev pathFamily := SignatureNativeMovingLowerPaths.model (line f) (targetFamily (Y := Y)) (cap f) (cap_at f)

abbrev pathLast := SignatureNativeMovingLowerPaths.last (line f) (targetFamily (Y := Y)) (cap f) (cap_at f)

abbrev PathTotal := (pathFamily f).family.total

/-- The small total sort stores the original source payload and one whole
    target lift over the computed index path, with its lower cap fixed. -/
def model : Model B := ofDisplay (index f) ((sourceFamily f).sigma (pathFamily f))

/-- The two dependent sums only reassociate the compact path payload. -/
def apexIso : Iso (model f).total.family.total (PathTotal f) where
  forward := ⟨fun point => ⟨⟨⟨point.1, point.2.1⟩, point.2.2.1⟩, point.2.2.2⟩, fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨point.1.1.1, ⟨point.1.1.2, ⟨point.1.2, point.2⟩⟩⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

abbrev selectedSite : Map (model f).total.family.total (Site f) :=
  (apexIso f).forward.thenMap (pathFamily f).family.projection

def readUpper : Map (PathTotal f) Y.total.family.total :=
  (pathLast f).value.thenMap (((line f).endInclude (targetFamily (Y := Y)) true).value.thenMap (unpack Y))

theorem readUpper_over {d : Nat} (point : (PathTotal f).At d) :
    Y.projection.value.apply ((readUpper f).apply point) = (rightIndex f).value.apply point.1.1 := by
  let includeEnd := (line f).endInclude (targetFamily (Y := Y)) true
  let upper := (pathLast f).value.apply point
  exact (includeEnd.value.apply upper).2.property.trans
    ((includeEnd.over upper).trans ((congrArg ((line f).endMap true).apply ((pathLast f).over point)).trans
      (congrArg (fun map => map.apply point.1) (line_upper f))))

def left : Arrow (model f) X where
  index := leftIndex f
  total := ⟨(selectedSite f).thenMap (siteValue f), fun point =>
    (X.projection.over ((siteValue f).apply ((selectedSite f).apply point))).symm.trans
      ((congrArg Sigma.fst (siteValue_over f ((selectedSite f).apply point))).trans
        ((leftIndex f).over ((model f).projection.value.apply point)))⟩
  commutes := FamilyMap.equal_of_value_eq fun point => (siteValue_over f ((selectedSite f).apply point)).symm

def right : Arrow (model f) Y where
  index := rightIndex f
  total := ⟨(apexIso f).forward.thenMap (readUpper f), fun point =>
    (Y.projection.over ((readUpper f).apply ((apexIso f).forward.apply point))).symm.trans
      ((congrArg Sigma.fst (readUpper_over f ((apexIso f).forward.apply point))).trans
        ((rightIndex f).over ((model f).projection.value.apply point)))⟩
  commutes := FamilyMap.equal_of_value_eq fun point => (readUpper_over f ((apexIso f).forward.apply point)).symm

/-- Projecting through the left matching arrow drops exactly the lifted
    path in the original reindexed source family. -/
def leftUniform : UniformFillers (over := matchingMap (left f)) Cofibrations.original :=
  UniformFillers.retract (larger := (pathFamily f).family.projection) {
    intoDomain := (apexIso f).forward
    backDomain := (apexIso f).backward
    intoBase := (sourceMatchingIso f).backward
    backBase := (sourceMatchingIso f).forward
    intoSquare point := ((sourceMatchingIso f).backward_forward ((selectedSite f).apply point)).symm
    backSquare _ := rfl
    domainCancel := (apexIso f).backward_forward
    baseCancel := (sourceMatchingIso f).forward_backward }
    (SignatureNativeMovingLowerPaths.firstUniform (line f) (targetFamily (Y := Y)) (cap f) (cap_at f))

theorem left_marked : SignatureNativeDependentSorts.Marked (left f) :=
  ⟨⟨nativeFirstUniform f.index⟩, ⟨leftUniform f⟩⟩

private abbrev graphNamed : Map X.total.family.total (PathTotal f) :=
  (SignatureNativeMovingLowerPaths.nameMap (line f) (targetFamily (Y := Y)) (cap f) (cap_at f)
    (graphSite f) (graphLine f) (graphLine_over f) (graphLine_lower f)).value

private theorem graphNamed_trajectory {d : Nat} (point : X.total.family.total.At d) :
    (SignatureNativeMovingLowerPaths.trajectory (line f) (targetFamily (Y := Y)) (cap f)).apply ((graphNamed f).apply point) =
      (graphLine f).apply point :=
  SignatureNativeMovingLowerPaths.nameMap_trajectory (line f) (targetFamily (Y := Y)) (cap f) (cap_at f)
    (graphSite f) (graphLine f) (graphLine_over f) (graphLine_lower f) point

def graph : Arrow X (model f) where
  index := indexGraph f
  total := ⟨(graphNamed f).thenMap (apexIso f).backward, fun point =>
    (congrArg Sigma.fst (graphSite_index f point)).trans
      (((indexGraph f).over (X.projection.value.apply point)).trans (X.projection.over point))⟩
  commutes := FamilyMap.equal_of_value_eq fun point => (graphSite_index f point).symm

theorem graph_left : (graph f).thenMap (left f) = Arrow.id X :=
  Arrow.ext (indexGraph_left f) (FamilyMap.equal_of_value_eq (graphSite_value f))

theorem graph_right : (graph f).thenMap (right f) = f := by
  refine Arrow.ext (indexGraph_right f) (FamilyMap.equal_of_value_eq ?_)
  intro d point
  exact (congrArg (unpack Y).apply
    ((SignatureNativeMovingLowerPaths.last_reads (line f) (targetFamily (Y := Y)) (cap f) (cap_at f) ((graphNamed f).apply point)).trans
      ((congrArg (endpoint (targetFamily (Y := Y)).family.total true).apply (graphNamed_trajectory f point)).trans
        (restrict_weaken_close (targetFamily (Y := Y)).family.total ((pack Y).apply (f.total.value.apply point)) true)))).trans
    (unpack_pack Y (f.total.value.apply point))

/-- Read the complete target trajectory in the original total sort. -/
def totalTrajectory : Map (model f).total.family.total (paths Y.total.family.total) :=
  (apexIso f).forward.thenMap ((SignatureNativeMovingLowerPaths.trajectory (line f) (targetFamily (Y := Y)) (cap f)).thenMap
    (applyPaths (unpack Y)))

theorem trajectory_lower :
    (totalTrajectory f).thenMap (endpoint Y.total.family.total false) = (left f).total.value.thenMap f.total.value := by
  apply Map.equal_of_apply_eq
  intro d point
  let whole := (SignatureNativeMovingLowerPaths.trajectory (line f) (targetFamily (Y := Y)) (cap f)).apply
    ((apexIso f).forward.apply point)
  exact ((unpack Y).natural whole (CubeSub.close false)).trans
    ((congrArg (unpack Y).apply
      ((SignatureNativeMovingLowerPaths.lower_reads (line f) (targetFamily (Y := Y)) (cap f)
        ((apexIso f).forward.apply point)).trans (cap_read f ((selectedSite f).apply point)))).trans
      (unpack_pack Y (f.total.value.apply ((siteValue f).apply ((selectedSite f).apply point)))))

theorem trajectory_upper : (totalTrajectory f).thenMap (endpoint Y.total.family.total true) = (right f).total.value := by
  apply Map.equal_of_apply_eq
  intro d point
  let whole := (SignatureNativeMovingLowerPaths.trajectory (line f) (targetFamily (Y := Y)) (cap f)).apply
    ((apexIso f).forward.apply point)
  exact ((unpack Y).natural whole (CubeSub.close true)).trans
    (congrArg (unpack Y).apply (SignatureNativeMovingLowerPaths.last_reads (line f) (targetFamily (Y := Y))
      (cap f) (cap_at f) ((apexIso f).forward.apply point)).symm)

theorem trajectory_index {d : Nat} (point : (model f).total.family.total.At d) :
    Y.projection.value.apply ((totalTrajectory f).apply point) = (indexLine f).line ((model f).projection.value.apply point) :=
  ((SignatureNativeMovingLowerPaths.trajectory (line f) (targetFamily (Y := Y)) (cap f)).apply
    ((apexIso f).forward.apply point)).2.property

theorem trajectory_projects :
    (totalTrajectory f).thenMap (applyPaths Y.projection.value) =
      (model f).projection.value.thenMap (indexTrajectory f) :=
  Map.equal_of_apply_eq (trajectory_index f)

theorem trajectory_graph {d : Nat} (point : X.total.family.total.At d) :
    (totalTrajectory f).apply ((graph f).total.value.apply point) =
      Y.total.family.total.restrict (f.total.value.apply point) CubeSub.weaken :=
  (congrArg (applyPaths (unpack Y)).apply (graphNamed_trajectory f point)).trans
    (((unpack Y).natural ((pack Y).apply (f.total.value.apply point)) CubeSub.weaken).symm.trans
      (congrArg (fun member => Y.total.family.total.restrict member CubeSub.weaken) (unpack_pack Y (f.total.value.apply point))))

end WholeModel

section Joint

abbrev Joint := jointTarget (left f) (right f)

abbrev Upper := ((line f).endType (targetFamily (Y := Y)) true).family.total

private def jointSiteRequest : Map (Joint f) (siteMatching f) where
  apply point := ⟨(point.left, point.index), point.leftAt⟩
  natural _ _ := rfl

private def jointSite : Map (Joint f) (Site f) :=
  (jointSiteRequest f).thenMap (sourceMatchingIso f).backward

private theorem jointSite_index {d : Nat} (point : (Joint f).At d) :
    (siteIndex f).apply ((jointSite f).apply point) = point.index :=
  unpackSite_index f ((jointSiteRequest f).apply point)

private theorem jointSite_value {d : Nat} (point : (Joint f).At d) :
    (siteValue f).apply ((jointSite f).apply point) = point.left :=
  unpackSite_value f ((jointSiteRequest f).apply point)

private def jointValue : Map (Joint f) (targetFamily (Y := Y)).family.total :=
  ⟨fun point => (pack Y).apply point.right, fun point sub => (pack Y).natural point.right sub⟩

private theorem jointValue_over {d : Nat} (point : (Joint f).At d) :
    (targetFamily (Y := Y)).family.projection.apply ((jointValue f).apply point) =
      ((line f).endMap true).apply ((jointSite f).apply point) :=
  point.rightAt.symm.trans ((congrArg (rightIndex f).value.apply (jointSite_index f point)).symm.trans
    (congrArg (fun map => map.apply ((jointSite f).apply point)) (line_upper f)).symm)

/-- The joint index/left/right request is one actual upper endpoint over a
    site consisting of the prescribed index path and original left value. -/
def jointToUpper : Map (Joint f) (Upper f) :=
  liftMap ((line f).endLift (targetFamily (Y := Y)) true) (jointSite f) (jointValue f) (jointValue_over f)

private theorem jointToUpper_site {d : Nat} (point : (Joint f).At d) :
    ((jointToUpper f).apply point).1 = (jointSite f).apply point :=
  ((line f).endLift (targetFamily (Y := Y)) true).lift_parameter ((jointSite f).apply point)
    ((jointValue f).apply point) (jointValue_over f point)

private theorem jointToUpper_value {d : Nat} (point : (Joint f).At d) :
    ((line f).endInclude (targetFamily (Y := Y)) true).value.apply ((jointToUpper f).apply point) =
      (jointValue f).apply point :=
  ((line f).endLift (targetFamily (Y := Y)) true).lift_value ((jointSite f).apply point)
    ((jointValue f).apply point) (jointValue_over f point)

private abbrev readUpperPoint := ((line f).endInclude (targetFamily (Y := Y)) true).value.thenMap (unpack Y)

private def upperToJoint : Map (Upper f) (Joint f) where
  apply point :=
    let includeEnd := (line f).endInclude (targetFamily (Y := Y)) true
    ⟨point.1.1, (siteValue f).apply point.1, (readUpperPoint f).apply point,
      (siteValue_over f point.1).symm,
      ((congrArg (fun map => map.apply point.1) (line_upper f)).symm.trans
        ((includeEnd.over point).symm.trans (includeEnd.value.apply point).2.property.symm))⟩
  natural point sub := JointPoint.ext (w := left f) (f := right f) rfl
    ((siteValue f).natural point.1 sub) ((readUpperPoint f).natural point sub)

def jointUpperIso : Iso (Joint f) (Upper f) where
  forward := jointToUpper f
  backward := upperToJoint f
  backward_forward point := JointPoint.ext (w := left f) (f := right f)
    ((congrArg (siteIndex f).apply (jointToUpper_site f point)).trans (jointSite_index f point))
    ((congrArg (siteValue f).apply (jointToUpper_site f point)).trans (jointSite_value f point))
    ((congrArg (unpack Y).apply (jointToUpper_value f point)).trans (unpack_pack Y point.right))
  forward_backward point := ((line f).endLift (targetFamily (Y := Y)) true).ext
    ((jointToUpper_site f ((upperToJoint f).apply point)).trans ((sourceMatchingIso f).backward_forward point.1))
    ((jointToUpper_value f ((upperToJoint f).apply point)).trans
      (pack_unpack Y (((line f).endInclude (targetFamily (Y := Y)) true).value.apply point)))

theorem joint_reads {d : Nat} (point : (model f).total.family.total.At d) :
    (jointToUpper f).apply ((jointMap (left f) (right f)).apply point) =
      (pathLast f).value.apply ((apexIso f).forward.apply point) := by
  let request := (jointMap (left f) (right f)).apply point
  let upper := (pathLast f).value.apply ((apexIso f).forward.apply point)
  apply ((line f).endLift (targetFamily (Y := Y)) true).ext
  · exact (jointToUpper_site f request).trans
      (((sourceMatchingIso f).backward_forward ((selectedSite f).apply point)).trans
        ((pathLast f).over ((apexIso f).forward.apply point)).symm)
  · exact (jointToUpper_value f request).trans
      (pack_unpack Y (((line f).endInclude (targetFamily (Y := Y)) true).value.apply upper))

private abbrev literalJoint := (pathLast f).value.pullback (jointToUpper f)

private def jointPullbackIso : Iso (model f).total.family.total (literalJoint f) where
  forward := ⟨fun point => ⟨((jointMap (left f) (right f)).apply point, (apexIso f).forward.apply point), (joint_reads f point).symm⟩,
    fun point sub => Subtype.ext (Prod.ext ((jointMap (left f) (right f)).natural point sub) ((apexIso f).forward.natural point sub))⟩
  backward := ((pathLast f).value.pullbackForget (jointToUpper f)).thenMap (apexIso f).backward
  backward_forward := (apexIso f).backward_forward
  forward_backward point := by
    apply Subtype.ext
    apply Prod.ext
    · let restored := (apexIso f).backward.apply point.val.2
      let joint := (jointMap (left f) (right f)).apply restored
      have equal := (joint_reads f restored).trans
        ((congrArg (pathLast f).value.apply ((apexIso f).forward_backward point.val.2)).trans point.property)
      exact ((jointUpperIso f).backward_forward joint).symm.trans
        ((congrArg (jointUpperIso f).backward.apply equal).trans ((jointUpperIso f).backward_forward point.val.1))
    · exact (apexIso f).forward_backward point.val.2

private theorem jointPullback_projection :
    (jointPullbackIso f).over (jointMap (left f) (right f)) =
      (pathLast f).value.pullbackProjection (jointToUpper f) :=
  Map.equal_of_apply_eq fun point => congrArg (fun arg => arg.val.1) ((jointPullbackIso f).forward_backward point)

/-- The joint map has a relative Kan operation retaining the same index
    path and source cap. No right-leg uniform-lift assumption is needed. -/
def jointKan : Kan Cofibrations.original (jointMap (left f) (right f)) :=
  (jointPullbackIso f).readKan (jointMap (left f) (right f))
    (cast (congrArg (Kan Cofibrations.original) (jointPullback_projection f).symm)
      (pullbackKan (pathLast f).value (jointToUpper f)
        (SignatureNativeMovingLowerPaths.lastKan (line f) (targetFamily (Y := Y)) (cap f) (cap_at f))))

end Joint

end
end NatCubical.Glue.Sections.SignatureNativeDependentMappingPaths
