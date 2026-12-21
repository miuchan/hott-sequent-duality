import CubicalSignatureNativeVerticalEndpointRigidity
import CubicalSignatureNativeCodeLineTransportComponent

namespace NatCubical.Glue.Sections.SignatureNativeRigidTransportProfiles

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeCodeLineTransportComponent (graphSpan GraphCompatible)
open SignatureNativeFixedCodeLineTransport (EndpointSpan)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair endpointProjection joint joint_coordinate endpointPair_ext)
open SignatureNativeVerticalEndpointRigidity (VerticalEndpointsEqual readsCentre upperOfLifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A}

/-- Both original endpoint displays have strict equality at the
ends of vertical paths. Restrictions along nonconstant base paths
can still transport values nontrivially. -/
abbrev Rigid (ends : Bool → Model A) :=
  ∀ side, VerticalEndpointsEqual (ends side).family.projection

abbrev Profile (ends : Bool → Model A) :=
  { map : Arrow (ends false) (ends true) // Nonempty (Inverse (E := SignatureNativeUniverseRoofs.category A) map) }

def backward (move : Profile ends) : Inverse (E := SignatureNativeUniverseRoofs.category A) move.val :=
  Classical.choice move.property

variable (S : EndpointSpan ends)

private abbrev contracted (side : Bool) := (Classical.choice (S.cover side)).contractedFibres

/-- Read the opposite endpoint of the original whole chosen lift. -/
def read (side : Bool) : Arrow (ends side) (ends (!side)) where
  value := (contracted S side).centre.thenMap (S.leg (!side)).value
  over p := ((S.leg (!side)).over _).trans
    (((S.leg side).over _).symm.trans (congrArg Sigma.fst ((contracted S side).sectionAt p)))

private theorem compare_base (side : Bool) :
    (S.leg (!side)).value.thenMap (ends (!side)).family.projection =
      (S.leg side).value.thenMap (ends side).family.projection :=
  Map.equal_of_apply_eq fun point => ((S.leg (!side)).over point).trans ((S.leg side).over point).symm

theorem read_legs (side : Bool) (rigid : VerticalEndpointsEqual (ends (!side)).family.projection) :
    (S.leg side).thenFamily (read S side) = S.leg (!side) :=
  FamilyMap.equal_of_value_eq fun p =>
    (readsCentre (contracted S side) (S.leg (!side)).value (ends side).family.projection
      (compare_base S side) rigid p).symm

def readInverse (rigid : Rigid ends) : Inverse (E := SignatureNativeUniverseRoofs.category A) (read S false) where
  inv := read S true
  forward_inv := FamilyMap.equal_of_value_eq (fun p =>
    (congrArg (fun m => m.value.apply ((contracted S false).centre.apply p)) (read_legs S true (rigid false))).trans
      ((contracted S false).sectionAt p))
  inv_forward := FamilyMap.equal_of_value_eq (fun p =>
    (congrArg (fun m => m.value.apply ((contracted S true).centre.apply p)) (read_legs S false (rigid true))).trans
      ((contracted S true).sectionAt p))

/-- Whole transport becomes a strict isomorphism when the two
original endpoint displays are vertically rigid. -/
def profile (rigid : Rigid ends) : Profile ends :=
  ⟨read S false, ⟨readInverse S rigid⟩⟩

theorem profile_is (rigid : Rigid ends) (move : Profile ends) (agrees : GraphCompatible move.val S) :
    profile S rigid = move := by
  apply Subtype.ext
  apply FamilyMap.equal_of_value_eq
  intro d p
  let centre := (contracted S false).centre.apply p
  have reads := congrArg (fun m => m.value.apply centre) agrees
  exact reads.symm.trans (congrArg move.val.value.apply ((contracted S false).sectionAt p))

section Graph

variable (move : Profile ends)

private abbrev chart := graphSpan move.val (backward move)
private abbrev pair := endpointPair ends
private abbrev project := (endpointProjection (ends := ends) false).value
private abbrev upper := (endpointProjection (ends := ends) true).value
private abbrev draw := (joint (chart move)).value

private theorem graph_injective {d : Nat} : Function.Injective (@(draw move).apply d) :=
  fun _ _ same => congrArg (project (ends := ends)).apply same

private theorem graph_reads {d : Nat} (p : (ends false).family.total.At d) :
    (upper (ends := ends)).apply ((draw move).apply p) = move.val.value.apply p :=
  congrArg (fun m => m.value.apply p) (joint_coordinate (chart move) true)

variable (rigid : VerticalEndpointsEqual (ends true).family.projection)

include rigid in
private theorem graph_above {d : Nat} (box : Box (draw move) d) :
    (draw move).apply ((project (ends := ends)).apply box.upper) = box.upper := by
  let lo := (project (ends := ends)).apply box.parameter
  let hi := (upper (ends := ends)).apply box.parameter
  let moved := move.val.value.apply lo
  have loAt (side : Bool) : (ends false).family.total.restrict lo (CubeSub.close side) =
      (project (ends := ends)).apply ((pair (ends := ends)).family.total.restrict box.parameter (CubeSub.close side)) :=
    (project (ends := ends)).natural box.parameter (CubeSub.close side)
  have hiAt (side : Bool) : (ends true).family.total.restrict hi (CubeSub.close side) =
      (upper (ends := ends)).apply ((pair (ends := ends)).family.total.restrict box.parameter (CubeSub.close side)) :=
    (upper (ends := ends)).natural box.parameter (CubeSub.close side)
  have cap : box.cap = (ends false).family.total.restrict lo (CubeSub.close false) :=
    (congrArg (project (ends := ends)).apply box.capAt).trans (loAt false).symm
  have movedCap : move.val.value.apply box.cap = (ends true).family.total.restrict hi (CubeSub.close false) :=
    (graph_reads move box.cap).symm.trans ((congrArg (upper (ends := ends)).apply box.capAt).trans (hiAt false).symm)
  have atBase : (ends true).family.projection.apply moved = (ends true).family.projection.apply hi :=
    move.val.over lo
  have atLower : (ends true).family.total.restrict moved (CubeSub.close false) =
      (ends true).family.total.restrict hi (CubeSub.close false) :=
    (move.val.value.natural lo (CubeSub.close false)).trans
      ((congrArg move.val.value.apply cap.symm).trans movedCap)
  have agrees := upperOfLifts (ends true).family.projection (ends true).kan rigid moved hi atBase atLower
  apply endpointPair_ext (ends := ends)
  · rfl
  · exact (graph_reads move _).trans ((congrArg move.val.value.apply (loAt true).symm).trans
      ((move.val.value.natural lo (CubeSub.close true)).symm.trans (agrees.trans (hiAt true))))

/-- The strict graph of a transport isomorphism is jointly Kan when
its upper display is vertically rigid. Its two endpoint types
need no common trivialization. -/
def graphKan : Kan Cofibrations.original (draw move) where
  compose box _ := (project (ends := ends)).apply box.upper
  atUpper box _ := graph_above move rigid box
  natural box _ sub := ((project (ends := ends)).natural box.upper sub).trans
    (congrArg (project (ends := ends)).apply (Box.end_restrict box.parameter sub true))
  full box _ active := by
    apply graph_injective move
    have visible := box.sideAt CubeSub.identity active
    rw [cube_lift_identity, (pair (ends := ends)).family.total.identity] at visible
    exact (graph_above move rigid box).trans
      (((draw move).natural (box.side.value CubeSub.identity active) (CubeSub.close true)).symm.trans
        (congrArg (fun p => (pair (ends := ends)).family.total.restrict p (CubeSub.close true)) visible)).symm

def graph : ReedySpan ends := ⟨chart move, graphKan move rigid⟩

theorem graph_profile (rigidEnds : Rigid ends) : profile (graph move rigid).span rigidEnds = move :=
  profile_is _ rigidEnds move ((SignatureNativeUniverseRoofs.category A).id_then move.val)

end Graph

section Moving

variable {B : Context.{u}} {next : Bool → Model B} (base : Map A B)
  (change : ∀ side, FamilyMap (ends side).family.projection (next side).family.projection base)
  (X : EndpointSpan ends) (Y : EndpointSpan next)
  (middle : FamilyMap X.apex.family.projection Y.apex.family.projection base)
  (reads : ∀ side, (X.leg side).thenFamily (change side) = middle.thenFamily (Y.leg side))
  (rigid : Rigid ends) (nextRigid : Rigid next)

include reads in
/-- Profiles commute with both given moving endpoint maps. No
horizontal map has to preserve chosen fillers or be invertible. -/
theorem profileSquare : (profile X rigid).val.thenFamily (change true) =
    (change false).thenFamily (profile Y nextRigid).val := by
  apply FamilyMap.equal_of_value_eq
  intro d p
  let lift := contracted X false
  let x := lift.centre.apply p
  let y := middle.value.apply x
  have low : (Y.leg false).value.apply y = (change false).value.apply p :=
    (congrArg (fun m => m.value.apply x) (reads false)).symm.trans (congrArg (change false).value.apply (lift.sectionAt p))
  have start := (congrArg (profile X rigid).val.value.apply (lift.sectionAt p)).symm.trans
    (congrArg (fun m => m.value.apply x) (read_legs X false (rigid true)))
  have close := (congrArg (fun m => m.value.apply y) (read_legs Y false (nextRigid true))).symm.trans
    (congrArg (profile Y nextRigid).val.value.apply low)
  exact (congrArg (change true).value.apply start).trans ((congrArg (fun m => m.value.apply x) (reads true)).trans close)

end Moving

end
end NatCubical.Glue.Sections.SignatureNativeRigidTransportProfiles
