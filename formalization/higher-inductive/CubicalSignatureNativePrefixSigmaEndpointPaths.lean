import CubicalSignatureNativePrefixSigmaEndpoints
import CubicalSignatureNativePrefixCodeLinePathLegs

namespace NatCubical.Glue.Sections.SignatureNativePrefixSigmaEndpoints

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniversePaths
  (sourceFamily readSource lowerCap lowerCap_over lowerCap_reads line lifted
   apex apex_ext left right graph trajectory trajectory_projects trajectory_lower trajectory_upper trajectory_graph graph_left)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths endpoint constant)
open BoundSides (CubeSub)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {prior : Paths carrier}
  {S : Shape prior}

/-- A strict comparison at every model that commutes with the endpoint
    arrows. Its base arity is the same on both sides. -/
structure Vertical (upper lower : Endpoint S) where
  fibre : ∀ X, FamilyMap (upper.family X).family.projection (lower.family X).family.projection
    (Map.identityMap (S.space X))
  natural : ∀ {X Y} (f : C.Hom X Y),
    (upper.change f).value.thenMap (fibre Y).value = (fibre X).value.thenMap (lower.change f).value

namespace Vertical

variable {upper lower : Endpoint S} (read : Vertical upper lower) {X Y : C.Obj} (f : C.Hom X Y)

private abbrev restriction := (lower.family X).family.reindexLift (S.change (prior f).left)
private abbrev initialMember := (left (interpretedArrow upper f)).value.value.thenMap (read.fibre X).value

private theorem initialFits {d : Nat} (point : (apex (interpretedArrow upper f)).total.At d) :
    (lower.family X).family.projection.apply ((initialMember read f).apply point) =
      (S.change (prior f).left).apply ((apex (interpretedArrow upper f)).projection.apply point) :=
  ((read.fibre X).over _).trans ((left (interpretedArrow upper f)).value.over point)

private def initial : Map (apex (interpretedArrow upper f)).total (sourceFamily (interpretedArrow lower f)).family.total :=
  liftMap (restriction (lower := lower) f) (apex (interpretedArrow upper f)).projection (initialMember read f) (initialFits read f)

private theorem initial_over {d : Nat} (point : (apex (interpretedArrow upper f)).total.At d) :
    (sourceFamily (interpretedArrow lower f)).family.projection.apply ((initial read f).apply point) =
      (apex (interpretedArrow upper f)).projection.apply point :=
  (restriction (lower := lower) f).lift_parameter _ _ (initialFits read f point)

private theorem initial_reads {d : Nat} (point : (apex (interpretedArrow upper f)).total.At d) :
    (readSource (interpretedArrow lower f)).apply ((initial read f).apply point) = (initialMember read f).apply point :=
  (restriction (lower := lower) f).lift_value _ _ (initialFits read f point)

private abbrev whole := (trajectory (interpretedArrow upper f)).thenMap (applyPaths (read.fibre Y).value)

private theorem whole_over {d : Nat} (point : (apex (interpretedArrow upper f)).total.At d) :
    ((whole read f).apply point).1 = (line (interpretedArrow lower f)).line ((initial read f).apply point) :=
  ((read.fibre Y).over ((trajectory (interpretedArrow upper f)).apply point)).trans
    ((congrArg (fun map => map.apply point) (trajectory_projects (interpretedArrow upper f))).trans
      (congrArg (S.motion f).apply (initial_over read f point)).symm)

private theorem mapped_end {A D : Context.{u}} (move : Map A D) (side : Bool) :
    (applyPaths move).thenMap (endpoint D side) = (endpoint A side).thenMap move :=
  Map.equal_of_apply_eq fun point => move.natural point (CubeSub.close side)

private theorem mapped_constant {A D : Context.{u}} (move : Map A D) :
    (constant A).thenMap (applyPaths move) = move.thenMap (constant D) :=
  Map.equal_of_apply_eq fun point => (move.natural point CubeSub.weaken).symm

private theorem whole_cap {d : Nat} (point : (apex (interpretedArrow upper f)).total.At d) :
    (endpoint (lower.family Y).family.total false).apply ((whole read f).apply point) =
      ((line (interpretedArrow lower f)).endInclude (lower.family Y) false).value.apply
        ((lowerCap (interpretedArrow lower f)).apply ((initial read f).apply point)) := by
  have signed := congrArg (fun map => map.apply ((trajectory (interpretedArrow upper f)).apply point))
    (mapped_end (read.fibre Y).value false)
  have base := congrArg (fun map => map.apply point) (trajectory_lower (interpretedArrow upper f))
  have moves := congrArg (fun map => map.apply ((left (interpretedArrow upper f)).value.value.apply point)) (read.natural f)
  exact signed.trans ((congrArg (read.fibre Y).value.apply base).trans
    (moves.trans ((congrArg (lower.change f).value.apply (initial_reads read f point)).symm.trans
      (lowerCap_reads (interpretedArrow lower f) ((initial read f).apply point)).symm)))

private abbrev name :=
  SignatureNativeMovingLowerPaths.nameMap (line (interpretedArrow lower f)) (lower.family Y) (lowerCap (interpretedArrow lower f))
    (lowerCap_over (interpretedArrow lower f)) (initial read f) (whole read f) (whole_over read f) (whole_cap read f)

/-- Map the actual old source member and the whole target trajectory
    before naming the lower mapping-path member. -/
def apexMap : FamilyMap (apex (interpretedArrow upper f)).projection (apex (interpretedArrow lower f)).projection (Map.identityMap _) :=
  ⟨(name read f).value.thenMap (pack (sourceFamily (interpretedArrow lower f)) (lifted (interpretedArrow lower f))), initial_over read f⟩

theorem apex_left :
    (apexMap read f).value.thenMap (left (interpretedArrow lower f)).value.value =
      (left (interpretedArrow upper f)).value.value.thenMap (read.fibre X).value :=
  Map.equal_of_apply_eq (initial_reads read f)

theorem apex_trajectory :
    (apexMap read f).value.thenMap (trajectory (interpretedArrow lower f)) =
      (trajectory (interpretedArrow upper f)).thenMap (applyPaths (read.fibre Y).value) :=
  Map.equal_of_apply_eq fun point =>
    SignatureNativeMovingLowerPaths.nameMap_trajectory (line (interpretedArrow lower f)) (lower.family Y)
      (lowerCap (interpretedArrow lower f)) (lowerCap_over (interpretedArrow lower f)) (initial read f) (whole read f)
      (whole_over read f) (whole_cap read f) point

theorem apex_right :
    (apexMap read f).value.thenMap (right (interpretedArrow lower f)).value.value =
      (right (interpretedArrow upper f)).value.value.thenMap (read.fibre Y).value :=
  (congrArg (apexMap read f).value.thenMap (trajectory_upper (interpretedArrow lower f)).symm).trans
    ((congrArg (fun map => map.thenMap (endpoint _ true)) (apex_trajectory read f)).trans
      ((congrArg (trajectory (interpretedArrow upper f)).thenMap (mapped_end (read.fibre Y).value true)).trans
        (congrArg (fun map => map.thenMap (read.fibre Y).value) (trajectory_upper (interpretedArrow upper f)))))

theorem apex_graph :
    (graph (interpretedArrow upper f)).value.value.thenMap (apexMap read f).value =
      (read.fibre X).value.thenMap (graph (interpretedArrow lower f)).value.value := by
  apply Map.equal_of_apply_eq
  intro d point
  apply apex_ext (interpretedArrow lower f)
  · exact ((apexMap read f).over ((graph (interpretedArrow upper f)).value.value.apply point)).trans
      (((graph (interpretedArrow upper f)).value.over point).trans
        ((congrArg (S.change (prior f).graph).apply ((read.fibre X).over point)).symm.trans
          (((graph (interpretedArrow lower f)).value.over ((read.fibre X).value.apply point)).symm)))
  · exact (congrArg (fun map => map.apply ((graph (interpretedArrow upper f)).value.value.apply point)) (apex_left read f)).trans
      ((congrArg (fun arrow => (read.fibre X).value.apply (arrow.value.value.apply point)) (graph_left (interpretedArrow upper f))).trans
        (congrArg (fun arrow => arrow.value.value.apply ((read.fibre X).value.apply point)) (graph_left (interpretedArrow lower f))).symm)
  · have firstRead := congrArg (graph (interpretedArrow upper f)).value.value.thenMap (apex_trajectory read f)
    have initial := congrArg (fun map => map.thenMap (applyPaths (read.fibre Y).value)) (trajectory_graph (interpretedArrow upper f))
    have target := congrArg (read.fibre X).value.thenMap (trajectory_graph (interpretedArrow lower f)).symm
    have same := firstRead.trans (initial.trans
      ((congrArg (upper.change f).value.thenMap (mapped_constant (read.fibre Y).value)).trans
        ((congrArg (fun map => map.thenMap (constant _)) (read.natural f)).trans target)))
    exact congrArg (fun map => map.apply point) same

end Vertical

variable (first : Endpoint S) (second : Over first)

/-- The first projection from a dependent sum retains both the entire
    lower-family path and its strict signed and graph reads via `Vertical`. -/
def firstProjection : Vertical (sigma first second) first where
  fibre X := ⟨(unpack (first.family X) (second.family X)).thenMap (second.family X).family.projection, fun _ => rfl⟩
  natural f := sigma_first first second f

end
end NatCubical.Glue.Sections.SignatureNativePrefixSigmaEndpoints
