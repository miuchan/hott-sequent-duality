import CubicalSignatureNativeDependentPathNames
import CubicalSignatureNativeGuardedCellModelsPullbacks
import CubicalSignatureNativeGuardedCellRoofRectification

namespace NatCubical.Glue.Sections.SignatureNativePrefixPaths

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier)
open SignatureNativeGuardedCellRoofRectification (jointMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint constant applyPaths)

universe u x y

noncomputable section

abbrev Index {B : Context.{u}} (X : Model B) := X.index.family.total
abbrev Total {B : Context.{u}} (X : Model B) := X.total.family.total

/-- Data naming one actual point of a lifted mapping path, naturally in its probe. -/
structure Name {B : Context.{u}} {A X Y : Model B} (f : Arrow X Y) (lower : Arrow A X)
    (indexLine : Map (Index A) (paths (Index Y))) (S : Context.{u}) where
  index : Map S (Index A)
  value : Map S (Total X)
  line : Map S (paths (Total Y))
  over : value.thenMap X.projection.value = index.thenMap lower.index.value
  starts : line.thenMap (endpoint (Total Y) false) = value.thenMap f.total.value
  projects : line.thenMap (applyPaths Y.projection.value) = index.thenMap indexLine

variable {B : Context.{u}} {C : SortCategory.{x,y}}

/-- A strict prefix graph and both legs with the native dependent mapping path
    underneath, detected and named by its literal readings. -/
structure Diagram (carrier : Functor C (SignatureNativeDependentSorts.category B))
    {X Y : C.Obj} (f : C.Hom X Y) where
  apex : C.Obj
  left : C.Hom apex X
  right : C.Hom apex Y
  graph : C.Hom X apex
  graph_left : C.thenDo graph left = C.id X
  graph_right : C.thenDo graph right = f
  marked : SignatureNativeDependentSorts.Marked (carrier.map left)
  jointKan : Kan Cofibrations.original (jointMap (carrier.map left) (carrier.map right))
  indexLine : Map (Index (carrier.obj apex)) (paths (Index (carrier.obj Y)))
  totalLine : Map (Total (carrier.obj apex)) (paths (Total (carrier.obj Y)))
  index_lower : indexLine.thenMap (endpoint (Index (carrier.obj Y)) false) =
    (carrier.map left).index.value.thenMap (carrier.map f).index.value
  index_upper : indexLine.thenMap (endpoint (Index (carrier.obj Y)) true) = (carrier.map right).index.value
  index_graph : (carrier.map graph).index.value.thenMap indexLine =
    (carrier.map f).index.value.thenMap (constant (Index (carrier.obj Y)))
  total_lower : totalLine.thenMap (endpoint (Total (carrier.obj Y)) false) =
    (carrier.map left).total.value.thenMap (carrier.map f).total.value
  total_upper : totalLine.thenMap (endpoint (Total (carrier.obj Y)) true) = (carrier.map right).total.value
  total_graph : (carrier.map graph).total.value.thenMap totalLine =
    (carrier.map f).total.value.thenMap (constant (Total (carrier.obj Y)))
  projects : totalLine.thenMap (applyPaths (carrier.obj Y).projection.value) =
    (carrier.obj apex).projection.value.thenMap indexLine
  read : ∀ {S : Context.{u}}, Name (carrier.map f) (carrier.map left) indexLine S → Map S (Total (carrier.obj apex))
  read_index : ∀ {S : Context.{u}} (name : Name (carrier.map f) (carrier.map left) indexLine S),
    (read name).thenMap (carrier.obj apex).projection.value = name.index
  read_left : ∀ {S : Context.{u}} (name : Name (carrier.map f) (carrier.map left) indexLine S),
    (read name).thenMap (carrier.map left).total.value = name.value
  read_line : ∀ {S : Context.{u}} (name : Name (carrier.map f) (carrier.map left) indexLine S),
    (read name).thenMap totalLine = name.line
  ext : ∀ {S : Context.{u}} {a b : Map S (Total (carrier.obj apex))},
    a.thenMap (carrier.obj apex).projection.value = b.thenMap (carrier.obj apex).projection.value →
    a.thenMap (carrier.map left).total.value = b.thenMap (carrier.map left).total.value →
    a.thenMap totalLine = b.thenMap totalLine → a = b

namespace Diagram

variable {carrier : Functor C (SignatureNativeDependentSorts.category B)} {X Y : C.Obj} {f : C.Hom X Y}

theorem read_right (path : Diagram carrier f) {S : Context.{u}}
    (name : Name (carrier.map f) (carrier.map path.left) path.indexLine S) :
    (path.read name).thenMap (carrier.map path.right).total.value =
      name.line.thenMap (endpoint _ true) :=
  (congrArg (path.read name).thenMap path.total_upper).symm.trans
    (congrArg (fun move => move.thenMap (endpoint _ true)) (path.read_line name))

end Diagram

/-- These data are available uniformly in every strict arrow of a prefix. -/
def Paths (carrier : Functor C (SignatureNativeDependentSorts.category B)) :=
  ∀ {X Y : C.Obj} (f : C.Hom X Y), Diagram carrier f

open SignatureNativeDependentMappingPaths

/-- The base prefix uses the previously constructed small native path and its
    unique actual names. -/
def native (B : Context.{u}) : Paths (nativeCarrier B) := fun f => {
  apex := model f
  left := left f
  right := right f
  graph := graph f
  graph_left := graph_left f
  graph_right := graph_right f
  marked := left_marked f
  jointKan := SignatureNativeDependentMappingPaths.jointKan f
  indexLine := indexTrajectory f
  totalLine := totalTrajectory f
  index_lower := indexTrajectory_lower f
  index_upper := indexTrajectory_upper f
  index_graph := Map.equal_of_apply_eq (indexGraph_trajectory f)
  total_lower := trajectory_lower f
  total_upper := trajectory_upper f
  total_graph := Map.equal_of_apply_eq (trajectory_graph f)
  projects := trajectory_projects f
  read := fun name => SignatureNativeDependentPathNames.name f name.index name.value name.line name.over name.starts name.projects
  read_index := fun _ => SignatureNativeDependentPathNames.name_index f _ _ _ _ _ _
  read_left := fun _ => SignatureNativeDependentPathNames.name_left f _ _ _ _ _ _
  read_line := fun _ => SignatureNativeDependentPathNames.name_trajectory f _ _ _ _ _ _
  ext := SignatureNativeDependentPathNames.ext f
}

end
end NatCubical.Glue.Sections.SignatureNativePrefixPaths
