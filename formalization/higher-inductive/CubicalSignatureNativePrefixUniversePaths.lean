import CubicalSignatureNativePrefixUniverseModels
import CubicalSignatureNativeMovingLowerPaths
import CubicalSignatureKaposiKovacsDisplayedUniverse
import CubicalPresheafSigmaBaseChange

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniversePaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Diagram Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow category forget)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths endpoint constant)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P}

abbrev extendedCarrier := (forget S).comp carrier

variable {X Y : Model S} (f : Arrow X Y)

private abbrev old := P f.old
private abbrev source := X.family.reindex (S.change (old f).left)
private abbrev Stage := (source f).family.total
private abbrev fromStage := (source f).family.projection
private abbrev sourceRead := (X.family.family.reindexFamilyMap (S.change (old f).left)).value

/-- In the new sort the base of a moving member is the actual old arity motion. -/
def line : NaturalTypeLine (Stage f) (S.space Y.old) :=
  ⟨fun point => (S.motion f.old).apply ((fromStage f).apply point), fun point sub =>
    ((S.motion f.old).natural ((fromStage f).apply point) sub).trans
      (congrArg (S.motion f.old).apply ((fromStage f).natural point sub))⟩

private theorem line_lower :
    (line f).endMap false = ((fromStage f).thenMap (S.change (old f).left)).thenMap (S.change f.old) :=
  congrArg (fromStage f).thenMap (S.motion_lower f.old)

private theorem line_upper :
    (line f).endMap true = (fromStage f).thenMap (S.change (old f).right) :=
  congrArg (fromStage f).thenMap (S.motion_upper f.old)

private abbrev capValue := (sourceRead f).thenMap f.value.value

private theorem capValue_over {d : Nat} (point : (Stage f).At d) :
    Y.projection.apply ((capValue f).apply point) = ((line f).endMap false).apply point :=
  (f.value.over ((sourceRead f).apply point)).trans
    (congrArg (S.change f.old).apply ((X.family.family.reindexFamilyMap (S.change (old f).left)).over point) |>.trans
      (congrArg (fun map => map.apply point) (line_lower f)).symm)

private def cap : Map (Stage f) ((line f).endType Y.family false).family.total :=
  liftMap ((line f).endLift Y.family false) (Map.identityMap _) (capValue f) (capValue_over f)

private theorem cap_over : (cap f).thenMap ((line f).endType Y.family false).family.projection = Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => ((line f).endLift Y.family false).lift_parameter point _ (capValue_over f point)

private theorem cap_reads {d : Nat} (point : (Stage f).At d) :
    ((line f).endInclude Y.family false).value.apply ((cap f).apply point) = (capValue f).apply point :=
  ((line f).endLift Y.family false).lift_value point _ (capValue_over f point)

abbrev lifted := SignatureNativeMovingLowerPaths.model (line f) Y.family (cap f) (cap_over f)

def apex : Model S := ⟨(old f).apex, (source f).sigma (lifted f)⟩

/-- The actual source family pulled to the old mapping-path arity. -/
abbrev sourceFamily := source f

abbrev readSource := sourceRead f

abbrev lowerCap := cap f

theorem lowerCap_over :
    (lowerCap f).thenMap ((line f).endType Y.family false).family.projection = Map.identityMap _ :=
  cap_over f

theorem lowerCap_reads {d : Nat} (point : (sourceFamily f).family.total.At d) :
    ((line f).endInclude Y.family false).value.apply ((lowerCap f).apply point) =
      ((readSource f).thenMap f.value.value).apply point :=
  cap_reads f point

theorem apex_family :
    (apex f).family = (sourceFamily f).sigma
      (SignatureNativeMovingLowerPaths.model (line f) Y.family (lowerCap f) (lowerCap_over f)) := rfl

private abbrev nested := ((source f).family.sigmaNested (lifted f).family).value

/-- The new apex retains the actual upper lift, in all degrees. -/
def trajectory : Map (apex f).total (paths Y.total) :=
  (nested f).thenMap (SignatureNativeMovingLowerPaths.trajectory (line f) Y.family (cap f))

def left : Arrow (apex f) X where
  old := (old f).left
  value := ⟨(nested f).thenMap ((lifted f).family.projection.thenMap (sourceRead f)),
    fun point => (X.family.family.reindexFamilyMap (S.change (old f).left)).over ((nested f).apply point).1⟩

def right : Arrow (apex f) Y where
  old := (old f).right
  value := ⟨(nested f).thenMap
    ((SignatureNativeMovingLowerPaths.last (line f) Y.family (cap f) (cap_over f)).value.thenMap
      ((line f).endInclude Y.family true).value), fun point =>
        let last := SignatureNativeMovingLowerPaths.last (line f) Y.family (cap f) (cap_over f)
        (((line f).endInclude Y.family true).over (last.value.apply ((nested f).apply point))).trans
          ((congrArg ((line f).endMap true).apply (last.over ((nested f).apply point))).trans
            (congrArg (fun map => map.apply ((nested f).apply point).1) (line_upper f)))⟩

theorem trajectory_projects :
    (trajectory f).thenMap (applyPaths Y.projection) = (apex f).projection.thenMap (S.motion f.old) :=
  Map.equal_of_apply_eq fun _ => rfl

theorem trajectory_lower :
    (trajectory f).thenMap (endpoint Y.total false) = (left f).value.value.thenMap f.value.value :=
  Map.equal_of_apply_eq fun point =>
    (SignatureNativeMovingLowerPaths.lower_reads (line f) Y.family (cap f) ((nested f).apply point)).trans
      (cap_reads f ((nested f).apply point).1)

theorem trajectory_upper :
    (trajectory f).thenMap (endpoint Y.total true) = (right f).value.value :=
  Map.equal_of_apply_eq fun point =>
    (SignatureNativeMovingLowerPaths.last_reads (line f) Y.family (cap f) (cap_over f) ((nested f).apply point)).symm

private theorem graph_source :
    (S.change (old f).graph).thenMap (S.change (old f).left) = Map.identityMap (S.space X.old) :=
  (S.change_comp (old f).graph (old f).left).symm.trans
    ((congrArg (fun arrow : C.Hom X.old X.old => S.change arrow) (old f).graph_left).trans (S.change_id X.old))

private theorem graph_fits {d : Nat} (point : X.total.At d) :
    X.projection.apply point = (S.change (old f).left).apply ((S.change (old f).graph).apply (X.projection.apply point)) :=
  (congrArg (fun map => map.apply (X.projection.apply point)) (graph_source f)).symm

private def graphStage : Map X.total (Stage f) :=
  liftMap (X.family.family.reindexLift (S.change (old f).left))
    (X.projection.thenMap (S.change (old f).graph)) (Map.identityMap _)
    (graph_fits f)

private theorem graph_stage_over {d : Nat} (point : X.total.At d) :
    (fromStage f).apply ((graphStage f).apply point) =
      (S.change (old f).graph).apply (X.projection.apply point) :=
  (X.family.family.reindexLift (S.change (old f).left)).lift_parameter _ _ (graph_fits f point)

private theorem graph_stage_reads {d : Nat} (point : X.total.At d) :
    (sourceRead f).apply ((graphStage f).apply point) = point :=
  (X.family.family.reindexLift (S.change (old f).left)).lift_value _ _ (graph_fits f point)

private abbrev constantAt := f.value.value.thenMap (constant Y.total)

private theorem constant_projects {d : Nat} (point : X.total.At d) :
    ((constantAt f).apply point).1 = (line f).line ((graphStage f).apply point) :=
  (congrArg (fun base => (S.space Y.old).restrict base CubeSub.weaken) (f.value.over point)).trans
    ((congrArg (fun map => map.apply (X.projection.apply point)) (S.motion_graph f.old)).symm.trans
      (congrArg (S.motion f.old).apply (graph_stage_over f point)).symm)

private theorem constant_lower {d : Nat} (point : X.total.At d) :
    (endpoint Y.total false).apply ((constantAt f).apply point) =
      ((line f).endInclude Y.family false).value.apply ((cap f).apply ((graphStage f).apply point)) :=
  (restrict_weaken_close Y.total (f.value.value.apply point) false).trans
    ((congrArg f.value.value.apply (graph_stage_reads f point)).symm.trans
      (cap_reads f ((graphStage f).apply point)).symm)

private abbrev nameGraph :=
  (SignatureNativeMovingLowerPaths.nameMap (line f) Y.family (cap f) (cap_over f) (graphStage f)
    (constantAt f) (constant_projects f) (constant_lower f)).value

def graph : Arrow X (apex f) where
  old := (old f).graph
  value := ⟨⟨fun point =>
      let name := (nameGraph f).apply point
      ⟨name.1.1, ⟨name.1.2, name.2⟩⟩, fun point sub => by
        let names := (nameGraph f).natural point sub
        exact congrArg (fun p : (lifted f).family.total.At _ => (⟨p.1.1, ⟨p.1.2, p.2⟩⟩ : (apex f).total.At _)) names⟩,
    graph_stage_over f⟩

theorem trajectory_graph :
    (graph f).value.value.thenMap (trajectory f) = constantAt f :=
  Map.equal_of_apply_eq fun point =>
    SignatureNativeMovingLowerPaths.nameMap_trajectory (line f) Y.family (cap f) (cap_over f)
      (graphStage f) (constantAt f) (constant_projects f) (constant_lower f) point

theorem graph_left : (graph f).thenMap (left f) = Arrow.id X :=
  Arrow.ext (old f).graph_left (Map.equal_of_apply_eq fun point => graph_stage_reads f point)

theorem graph_right : (graph f).thenMap (right f) = f := by
  apply Arrow.ext (old f).graph_right
  apply Map.equal_of_apply_eq
  intro d point
  have constantRead : (trajectory f).apply ((graph f).value.value.apply point) = (constantAt f).apply point :=
    congrArg (fun (map : Map X.total (paths Y.total)) => map.apply point) (trajectory_graph f)
  exact (congrArg (fun map => map.apply ((graph f).value.value.apply point)) (trajectory_upper f)).symm.trans
    ((congrArg (endpoint Y.total true).apply constantRead).trans
      (restrict_weaken_close Y.total (f.value.value.apply point) true))

/-- The enlarged prefix retains the original carrier paths literally. -/
def pathsOver : Paths (extendedCarrier (S := S)) := fun f => {
  apex := apex f
  left := left f
  right := right f
  graph := graph f
  graph_left := graph_left f
  graph_right := graph_right f
  marked := (old f).marked
  jointKan := (old f).jointKan
  indexLine := (old f).indexLine
  totalLine := (old f).totalLine
  index_lower := (old f).index_lower
  index_upper := (old f).index_upper
  index_graph := (old f).index_graph
  total_lower := (old f).total_lower
  total_upper := (old f).total_upper
  total_graph := (old f).total_graph
  projects := (old f).projects
  read := (old f).read
  read_index := (old f).read_index
  read_left := (old f).read_left
  read_line := (old f).read_line
  ext := (old f).ext
}

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniversePaths
