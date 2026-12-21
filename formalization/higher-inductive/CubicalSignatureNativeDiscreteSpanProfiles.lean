import CubicalSignatureNativeDiscreteTransportComponent
import CubicalSignatureNativeFixedSpanHammockEntrance
import SyntacticCwFHammockRelativeRoundTrip

namespace NatCubical.Glue.Sections.SignatureNativeDiscreteSpanProfiles

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Arrow Marked)
open SignatureNativeCheckedTwoPointsFree (labels)
open SignatureNativeDiscreteTransportComponent (ends)
open SignatureNativeCodeLineTransportComponent (graphSpan GraphCompatible collapse collapse_marked collapse_unique)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair endpointProjection joint joint_coordinate endpointPair_ext)
open SignatureNativeFixedSpanHammockEntrance (originalMarks)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse Functor Transformation)
open RoofNerves
open SyntacticCwF.Hammock (Marking mapMappingSpace mapMappingSpace_comp)
open SignatureSimplicialFibrantReduction (nativeRealization)
open GuardedCarrierReflection

universe u

noncomputable section

variable {A : Context.{u}}

private abbrev native := SignatureNativeUniverseRoofs.category A
private abbrev spans := category (ends A)

/-- A profile is the actual strict transport permutation over the
original base. Its inverse condition is propositional. -/
abbrev Profile (A : Context.{u}) :=
  { f : Arrow (labels A) (labels A) // Nonempty (Inverse (E := SignatureNativeUniverseRoofs.category A) f) }

private abbrev contracted (S : EndpointSpan (ends A)) (side : Bool) :=
  (Classical.choice (S.cover side)).contractedFibres

private theorem same_label (S : EndpointSpan (ends A)) (side : Bool) {d : Nat}
    (p : S.apex.family.total.At d) :
    ((S.leg (!side)).value.apply ((contracted S side).centre.apply ((S.leg side).value.apply p))).2 =
      ((S.leg (!side)).value.apply p).2 := by
  let lower := (contracted S side).lower p
  let upper := (contracted S side).upper p
  let read := (S.leg (!side)).value
  let trajectory := (contracted S side).line p
  let compare := fun (cube : (labels A).family.total.At d) => cube.2
  have boundary (s : Bool) :
      (read.apply (S.apex.family.total.restrict trajectory (CubeSub.close s))).2 =
        (read.apply trajectory).2 :=
    (congrArg compare (read.natural trajectory (CubeSub.close s))).symm
  exact ((congrArg (fun point => (read.apply point).2) lower).symm.trans (boundary false)).trans
    ((boundary true).symm.trans (congrArg (fun point => (read.apply point).2) upper))

/-- Choose a whole lift of the supplied endpoint value and read its
opposite original endpoint. This works in every cube degree. -/
def read (S : EndpointSpan (ends A)) (side : Bool) : Arrow (labels A) (labels A) where
  value := (contracted S side).centre.thenMap (S.leg (!side)).value
  over point :=
    ((S.leg (!side)).over _).trans
      (((S.leg side).over _).symm.trans (congrArg Sigma.fst ((contracted S side).sectionAt point)))

theorem read_legs (S : EndpointSpan (ends A)) (side : Bool) :
    (S.leg side).thenFamily (read S side) = S.leg (!side) := by
  apply FamilyMap.equal_of_value_eq
  intro d p
  exact Sigma.ext (((S.leg side).thenFamily (read S side)).over p |>.trans ((S.leg (!side)).over p).symm)
    (heq_of_eq (same_label S side p))

private theorem invert_read (S : EndpointSpan (ends A)) (side : Bool) :
    (read S side).thenFamily (read S (!side)) = (native (A := A)).id (labels A) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let p := (contracted S side).centre.apply point
  have first := congrArg (fun arrow => arrow.value.apply p) (read_legs S (!side))
  rw [Bool.not_not] at first
  exact first.trans ((contracted S side).sectionAt point)

def readInverse (S : EndpointSpan (ends A)) : Inverse (E := native (A := A)) (read S false) :=
  ⟨read S true, invert_read S false, invert_read S true⟩

def profile (S : EndpointSpan (ends A)) : Profile A :=
  ⟨read S false, ⟨readInverse S⟩⟩

/-- The full strict transport permutation is invariant under every
original span arrow. The witness is obtained from a lift of an
arbitrary labelled cube, with no restriction to vertices. -/
theorem read_natural {S T : EndpointSpan (ends A)} (f : SpanMove (ends A) S T) (side : Bool) :
    read S side = read T side := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let p := (contracted S side).centre.apply point
  let q := f.value.value.apply p
  have lower : (T.leg side).value.apply q = point :=
    (congrArg (fun arrow => arrow.value.apply p) (f.commutes side)).trans ((contracted S side).sectionAt point)
  have upper : (T.leg (!side)).value.apply q = (read S side).value.apply point :=
    congrArg (fun arrow => arrow.value.apply p) (f.commutes (!side))
  have finish := congrArg (fun arrow => arrow.value.apply q) (read_legs T side)
  change (read T side).value.apply ((T.leg side).value.apply q) = (T.leg (!side)).value.apply q at finish
  rw [lower] at finish
  exact upper.symm.trans finish.symm

theorem profile_natural {S T : EndpointSpan (ends A)} (f : SpanMove (ends A) S T) :
    profile S = profile T :=
  Subtype.ext (read_natural f false)

theorem profile_is (S : EndpointSpan (ends A)) (move : Profile A) (agrees : GraphCompatible move.val S) :
    profile S = move := by
  apply Subtype.ext
  apply FamilyMap.equal_of_value_eq
  intro d point
  let p := (contracted S false).centre.apply point
  have fit := congrArg (fun arrow => arrow.value.apply p) agrees
  change move.val.value.apply ((S.leg false).value.apply p) = (read S false).value.apply point at fit
  rw [(contracted S false).sectionAt point] at fit
  exact fit.symm

section Graph

variable (move : Profile A)

private abbrev inverse := Classical.choice move.property
private abbrev chart := graphSpan (ends := ends A) move.val (inverse move)
private abbrev pair := endpointPair (ends A)
private abbrev project := (endpointProjection (ends := ends A) false).value
private abbrev draw := (joint (chart move)).value

private theorem drawn_injective {d : Nat} : Function.Injective (@(draw move).apply d) :=
  fun _ _ same => congrArg (project (A := A)).apply same

private theorem graph_reads {d : Nat} (p : (labels A).family.total.At d) :
    ((endpointProjection (ends := ends A) true).value.apply ((draw move).apply p)) = move.val.value.apply p :=
  congrArg (fun arrow => arrow.value.apply p) (joint_coordinate (chart move) true)

private theorem graph_above {d : Nat} (box : Box (draw move) d) :
    (draw move).apply ((project (A := A)).apply box.upper) = box.upper := by
  let whole := (project (A := A)).apply box.parameter
  have endRead (side : Bool) :
      (labels A).family.total.restrict whole (CubeSub.close side) =
        (project (A := A)).apply ((pair (A := A)).family.total.restrict box.parameter (CubeSub.close side)) :=
    (project (A := A)).natural box.parameter (CubeSub.close side)
  have low : box.cap = (labels A).family.total.restrict whole (CubeSub.close false) :=
    (congrArg (project (A := A)).apply box.capAt).trans (endRead false).symm
  have high : (move.val.value.apply box.cap).2 =
      ((pair (A := A)).family.total.restrict box.parameter (CubeSub.close false)).2.2 :=
    (congrArg (fun cube : (labels A).family.total.At d => cube.2) (graph_reads move box.cap)).symm.trans
      (congrArg (fun cube : (pair (A := A)).family.total.At d => cube.2.2) box.capAt)
  have sameLabel (side : Bool) :
      (move.val.value.apply ((labels A).family.total.restrict whole (CubeSub.close side))).2 =
        (move.val.value.apply whole).2 :=
    (congrArg (fun cube : (labels A).family.total.At d => cube.2)
      (move.val.value.natural whole (CubeSub.close side))).symm
  apply endpointPair_ext (ends := ends A)
  · rfl
  · refine (graph_reads move _).trans ?_
    exact Sigma.ext (move.val.over _) (heq_of_eq
      ((congrArg (fun cube : (labels A).family.total.At d => (move.val.value.apply cube).2) (endRead true)).symm.trans
        ((sameLabel true).trans ((sameLabel false).symm.trans
          ((congrArg (fun cube : (labels A).family.total.At d => (move.val.value.apply cube).2) low).symm.trans high)))))

/-- Naturality of the strict transport carries the lower cap equation
to the entire upper profile, even when the permutation varies with
the connected component of the base. -/
def graphKan : Kan Cofibrations.original (draw move) where
  compose box _ := (project (A := A)).apply box.upper
  atUpper box _ := graph_above move box
  natural box _ sub := ((project (A := A)).natural box.upper sub).trans
    (congrArg (project (A := A)).apply (Box.end_restrict box.parameter sub true))
  full box _ active := by
    apply drawn_injective move
    have visible := box.sideAt CubeSub.identity active
    rw [cube_lift_identity, (pair (A := A)).family.total.identity] at visible
    exact (graph_above move box).trans
      (((draw move).natural (box.side.value CubeSub.identity active) (CubeSub.close true)).symm.trans
        (congrArg (fun line => (pair (A := A)).family.total.restrict line (CubeSub.close true)) visible)).symm

def graph : ReedySpan (ends A) := ⟨chart move, graphKan move⟩

theorem graph_profile : profile (graph move).span = move :=
  profile_is _ move ((native (A := A)).id_then move.val)

end Graph

/-- Strict transport profiles form a discrete category. Hom sets
are lifted to the universe of the native hammock construction. -/
abbrev profiles (A : Context.{u}) : SortCategory.{u+1,u+1} where
  Obj := Profile A
  Hom X Y := ULift (PLift (X = Y))
  id _ := ⟨⟨rfl⟩⟩
  thenDo f g := ⟨⟨f.down.down.trans g.down.down⟩⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

def profileMarks (A : Context.{u}) : Marking (profiles A) :=
  ⟨fun _ => True, fun _ => trivial, fun _ _ => trivial⟩

/-- Read the strict transport of each whole original span. -/
def toProfile : Functor (spans (A := A)) (profiles A) where
  obj S := profile S.span
  map f := ⟨⟨profile_natural f⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Install the actual chosen Kan graph of each transport. -/
def fromProfile : Functor (profiles A) (spans (A := A)) where
  obj := graph
  map {X Y} f := f.down.down ▸ (spans (A := A)).id (graph X)
  map_id _ := rfl
  map_comp {_ _ _} f g := by
    obtain ⟨⟨rfl⟩⟩ := f
    obtain ⟨⟨rfl⟩⟩ := g
    exact ((spans (A := A)).id_then _).symm

theorem profile_keeps {X Y : ReedySpan (ends A)} (f : (spans (A := A)).Hom X Y)
    (_ : (originalMarks (ends A)).weak f) :
    (profileMarks A).weak (toProfile.map f) :=
  trivial

theorem graph_keeps {X Y : Profile A} (f : (profiles A).Hom X Y) (_ : (profileMarks A).weak f) :
    (originalMarks (ends A)).weak (fromProfile.map f) := by
  obtain ⟨⟨rfl⟩⟩ := f
  exact (originalMarks (ends A)).identity (graph X)

private def toGraph (X : ReedySpan (ends A)) : (spans (A := A)).Hom X (graph (profile X.span)) :=
  collapse (ends := ends A) (S := X) (read X.span false) (inverse (profile X.span))
    (graphKan (profile X.span)) (read_legs X.span false)

/-- The natural unit from each original span to its strict transport
graph consists of its actual marked lower projection. -/
def spanUnit : Transformation (Nerve.identity (spans (A := A))) (toProfile.comp fromProfile) where
  component := toGraph
  natural {X Y} _ := collapse_unique (ends := ends A) (S := X)
    (read Y.span false) (inverse (profile Y.span)) (graphKan (profile Y.span)) _ _

theorem spanUnit_marked (X : ReedySpan (ends A)) : (originalMarks (ends A)).weak (spanUnit.component X) :=
  X.span.cover false

def profileUnit : Transformation (Nerve.identity (profiles A)) (fromProfile.comp toProfile) where
  component X := ⟨⟨(graph_profile X).symm⟩⟩
  natural _ := Subsingleton.elim _ _

private def profileHammockInverseOfMarks (M : Marking (spans (A := A)))
    (includeMark : ∀ {X Y : ReedySpan (ends A)} (f : (spans (A := A)).Hom X Y), (originalMarks (ends A)).weak f → M.weak f)
    (X Y : ReedySpan (ends A)) :
    Inverse (nativeRealization.functor.map (mapMappingSpace (M := M) (profileMarks A) toProfile (fun _ _ => trivial) X Y)) :=
  SyntacticCwF.Hammock.RelativeRoundTrip.inverseOfUnits nativeRealization
    M (profileMarks A) toProfile fromProfile (fun _ _ => trivial) (fun f mark => includeMark _ (graph_keeps f mark))
    spanUnit (fun X => includeMark _ (spanUnit_marked X)) profileUnit (fun _ => trivial) X Y

/-- The full reduced hammock built from the original span marks
is equivalent to the reduced hammock of strict discrete transport
profiles. This uses a pair of actual pointwise marked units. -/
def profileHammockInverse (X Y : ReedySpan (ends A)) :
    Inverse (nativeRealization.functor.map (mapMappingSpace (profileMarks A) toProfile profile_keeps X Y)) :=
  profileHammockInverseOfMarks (originalMarks (ends A)) (fun _ mark => mark) X Y

open SyntacticCwF.Hammock.SaturatedRoofs (marking includesOriginal)

private abbrev saturated := marking (originalMarks (ends A))
private abbrev eval := nativeRealization.functor

abbrev intoSaturation (X Y : ReedySpan (ends A)) :=
  mapMappingSpace (saturated (A := A)) (Nerve.identity (spans (A := A)))
    (includesOriginal (originalMarks (ends A))) X Y

/-- At Boolean endpoints the actual unsaturated-to-saturated map of
fixed span hammocks is inverted by native realization. -/
def saturationInverse (X Y : ReedySpan (ends A)) : Inverse (eval.map (intoSaturation X Y)) := by
  let after := mapMappingSpace (M := saturated (A := A)) (profileMarks A) toProfile (fun _ _ => trivial) X Y
  let both := mapMappingSpace (profileMarks A) toProfile profile_keeps X Y
  have equality : (intoSaturation X Y).thenMap after = both :=
    mapMappingSpace_comp (saturated (A := A)) (Nerve.identity (spans (A := A)))
      (includesOriginal (originalMarks (ends A))) (profileMarks A) toProfile (fun _ _ => trivial) X Y
  let K := SignatureSimplicialKanHomotopyCategory.category
  have square := (eval.map_comp (intoSaturation X Y) after).symm.trans (congrArg eval.map equality)
  exact InvertibleSquare.top (square.trans (K.id_then (eval.map both)).symm) ⟨_, K.id_then _, K.id_then _⟩
    (profileHammockInverseOfMarks (saturated (A := A)) (includesOriginal (originalMarks (ends A))) X Y)
    (profileHammockInverse X Y)

end
end NatCubical.Glue.Sections.SignatureNativeDiscreteSpanProfiles
