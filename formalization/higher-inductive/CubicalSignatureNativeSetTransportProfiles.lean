import CubicalSignatureNativeCodeLineTransportComponent

namespace NatCubical.Glue.Sections.SignatureNativeSetTransportProfiles

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Arrow)
open SignatureNativeCodeLineTransportComponent (graphSpan GraphCompatible)
open SignatureNativeFixedCodeLineTransport (EndpointSpan)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair endpointProjection joint joint_coordinate endpointPair_ext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)

universe u

noncomputable section

/-- An arbitrary small set as an actual discrete chosen fibrant
display. Its label is unchanged by every generalized substitution. -/
def discrete (A : Context.{u}) (D : Type u) : Fibrant.{u+1,u} A where
  family := {
    fibre _ := D
    restrict value _ := value
    identity _ := HEq.rfl
    compose _ _ _ := HEq.rfl
    congruent _ _ _ _ := HEq.rfl }
  kan := {
    compose box _ := ⟨box.upper, box.cap.2⟩
    atUpper _ _ := rfl
    natural box _ sub := Sigma.ext (Box.end_restrict box.parameter sub true) HEq.rfl
    full box _ active := by
      refine Sigma.ext ?_ ?_
      · have wall := box.sideAt CubeSub.identity active
        rw [cube_lift_identity, A.identity] at wall
        exact congrArg (fun p => A.restrict p (CubeSub.close true)) wall.symm
      · exact heq_of_eq (congrArg (fun p : Sigma (fun _ : A.At _ => D) => p.2)
          (box.lower CubeSub.identity active)).symm }

abbrev ends (A : Context.{u}) (D : Bool → Type u) : Bool → SignatureNativeUniverseRoofs.Model A :=
  fun side => discrete A (D side)

variable {A : Context.{u}} {D : Bool → Type u}

private abbrev native := SignatureNativeUniverseRoofs.category A

/-- A profile names a strict isomorphism between the actual discrete
endpoint displays. The two small sets need not be equal or inhabited. -/
abbrev Profile (A : Context.{u}) (D : Bool → Type u) :=
  { f : Arrow (discrete A (D false)) (discrete A (D true)) //
    Nonempty (Inverse (E := SignatureNativeUniverseRoofs.category A) f) }

def backward (move : Profile A D) : Inverse (E := native (A := A)) move.val :=
  Classical.choice move.property

private abbrev contracted (S : EndpointSpan (ends A D)) (side : Bool) :=
  (Classical.choice (S.cover side)).contractedFibres

private theorem same_label (S : EndpointSpan (ends A D)) (side : Bool) {d : Nat}
    (p : S.apex.family.total.At d) :
    ((S.leg (!side)).value.apply ((contracted S side).centre.apply ((S.leg side).value.apply p))).2 =
      ((S.leg (!side)).value.apply p).2 := by
  let leg := (S.leg (!side)).value
  let path := (contracted S side).line p
  have boundary (s : Bool) : (leg.apply (S.apex.family.total.restrict path (CubeSub.close s))).2 = (leg.apply path).2 :=
    (congrArg (fun q : (discrete A (D (!side))).family.total.At d => q.2) (leg.natural path (CubeSub.close s))).symm
  exact ((congrArg (fun q => (leg.apply q).2) ((contracted S side).lower p)).symm.trans (boundary false)).trans
    ((boundary true).symm.trans (congrArg (fun q => (leg.apply q).2) ((contracted S side).upper p)))

/-- Read the entire opposite endpoint of a whole chosen lift. -/
def read (S : EndpointSpan (ends A D)) (side : Bool) : Arrow ((ends A D) side) ((ends A D) (!side)) where
  value := (contracted S side).centre.thenMap (S.leg (!side)).value
  over p := ((S.leg (!side)).over _).trans
    (((S.leg side).over _).symm.trans (congrArg Sigma.fst ((contracted S side).sectionAt p)))

theorem read_legs (S : EndpointSpan (ends A D)) (side : Bool) :
    (S.leg side).thenFamily (read S side) = S.leg (!side) := by
  apply FamilyMap.equal_of_value_eq
  intro d p
  exact Sigma.ext (((S.leg side).thenFamily (read S side)).over p |>.trans ((S.leg (!side)).over p).symm)
    (heq_of_eq (same_label S side p))

def readInverse (S : EndpointSpan (ends A D)) : Inverse (E := native (A := A)) (read S false) where
  inv := read S true
  forward_inv := FamilyMap.equal_of_value_eq (fun point =>
    (congrArg (fun arrow => arrow.value.apply ((contracted S false).centre.apply point)) (read_legs S true)).trans
      ((contracted S false).sectionAt point))
  inv_forward := FamilyMap.equal_of_value_eq (fun point =>
    (congrArg (fun arrow => arrow.value.apply ((contracted S true).centre.apply point)) (read_legs S false)).trans
      ((contracted S true).sectionAt point))

def profile (S : EndpointSpan (ends A D)) : Profile A D :=
  ⟨read S false, ⟨readInverse S⟩⟩

theorem profile_is (S : EndpointSpan (ends A D)) (move : Profile A D) (agrees : GraphCompatible move.val S) :
    profile S = move := by
  apply Subtype.ext
  apply FamilyMap.equal_of_value_eq
  intro d p
  let chosen := (contracted S false).centre.apply p
  have readout := congrArg (fun a => a.value.apply chosen) agrees
  exact readout.symm.trans (congrArg move.val.value.apply ((contracted S false).sectionAt p))

section Graph

variable (move : Profile A D)

private abbrev chart := graphSpan (ends := ends A D) move.val (backward move)
private abbrev pair := endpointPair (ends A D)
private abbrev project := (endpointProjection (ends := ends A D) false).value
private abbrev draw := (joint (chart move)).value

private theorem draw_injective {d : Nat} : Function.Injective (@(draw move).apply d) :=
  fun _ _ same => congrArg (project (A := A) (D := D)).apply same

private theorem reads_graph {d : Nat} (p : (discrete A (D false)).family.total.At d) :
    ((endpointProjection (ends := ends A D) true).value.apply ((draw move).apply p)) = move.val.value.apply p :=
  congrArg (fun a => a.value.apply p) (joint_coordinate (chart move) true)

private theorem graph_above {d : Nat} (box : Box (draw move) d) :
    (draw move).apply ((project (A := A) (D := D)).apply box.upper) = box.upper := by
  let whole := (project (A := A) (D := D)).apply box.parameter
  have endRead (side : Bool) :
      (discrete A (D false)).family.total.restrict whole (CubeSub.close side) =
        (project (A := A) (D := D)).apply ((pair (A := A) (D := D)).family.total.restrict box.parameter (CubeSub.close side)) :=
    (project (A := A) (D := D)).natural box.parameter (CubeSub.close side)
  have low := (congrArg (project (A := A) (D := D)).apply box.capAt).trans (endRead false).symm
  have high : (move.val.value.apply box.cap).2 =
      ((pair (A := A) (D := D)).family.total.restrict box.parameter (CubeSub.close false)).2.2 :=
    (congrArg (fun p : (discrete A (D true)).family.total.At d => p.2) (reads_graph move box.cap)).symm.trans
      (congrArg (fun p : (pair (A := A) (D := D)).family.total.At d => p.2.2) box.capAt)
  have sameLabel (side : Bool) :
      (move.val.value.apply ((discrete A (D false)).family.total.restrict whole (CubeSub.close side))).2 =
        (move.val.value.apply whole).2 :=
    (congrArg (fun p : (discrete A (D true)).family.total.At d => p.2)
      (move.val.value.natural whole (CubeSub.close side))).symm
  apply endpointPair_ext (ends := ends A D)
  · rfl
  · refine (reads_graph move _).trans ?_
    exact Sigma.ext (move.val.over _) (heq_of_eq
      ((congrArg (fun p => (move.val.value.apply p).2) (endRead true)).symm.trans
        ((sameLabel true).trans ((sameLabel false).symm.trans
          ((congrArg (fun p => (move.val.value.apply p).2) low).symm.trans high)))))

/-- The strict graph is genuinely Kan, regardless of the
cardinalities of the two discrete endpoint sets. -/
def graphKan : Kan Cofibrations.original (draw move) where
  compose box _ := (project (A := A) (D := D)).apply box.upper
  atUpper box _ := graph_above move box
  natural box _ sub := ((project (A := A) (D := D)).natural box.upper sub).trans
    (congrArg (project (A := A) (D := D)).apply (Box.end_restrict box.parameter sub true))
  full box _ active := by
    apply draw_injective move
    have visible := box.sideAt CubeSub.identity active
    rw [cube_lift_identity, (pair (A := A) (D := D)).family.total.identity] at visible
    exact (graph_above move box).trans
      (((draw move).natural (box.side.value CubeSub.identity active) (CubeSub.close true)).symm.trans
        (congrArg (fun p => (pair (A := A) (D := D)).family.total.restrict p (CubeSub.close true)) visible)).symm

def graph : ReedySpan (ends A D) := ⟨chart move, graphKan move⟩

theorem graph_profile : profile (graph move).span = move :=
  profile_is _ move ((native (A := A)).id_then move.val)

end Graph

section Varying

variable {B : Context.{u}} {E : Bool → Type u} (f : Map A B)
  (change : ∀ side, FamilyMap (discrete A (D side)).family.projection (discrete B (E side)).family.projection f)
  (X : EndpointSpan (ends A D)) (Y : EndpointSpan (ends B E))
  (middle : FamilyMap X.apex.family.projection Y.apex.family.projection f)
  (reads : ∀ side, (X.leg side).thenFamily (change side) = middle.thenFamily (Y.leg side))

include reads in
/-- The exact strict profiles commute with arbitrary varying maps
on the two discrete endpoints. -/
theorem profileSquare : (profile X).val.thenFamily (change true) = (change false).thenFamily (profile Y).val := by
  apply FamilyMap.equal_of_value_eq
  intro d p
  let lift := contracted X false
  let x := lift.centre.apply p
  let y := middle.value.apply x
  have low : (Y.leg false).value.apply y = (change false).value.apply p :=
    (congrArg (fun m => m.value.apply x) (reads false)).symm.trans (congrArg (change false).value.apply (lift.sectionAt p))
  have start := ((congrArg (profile X).val.value.apply (lift.sectionAt p)).symm).trans
    (congrArg (fun m => m.value.apply x) (read_legs X false))
  have close := (congrArg (fun m => m.value.apply y) (read_legs Y false)).symm.trans
    (congrArg (profile Y).val.value.apply low)
  exact (congrArg (change true).value.apply start).trans ((congrArg (fun m => m.value.apply x) (reads true)).trans close)

end Varying

end
end NatCubical.Glue.Sections.SignatureNativeSetTransportProfiles
