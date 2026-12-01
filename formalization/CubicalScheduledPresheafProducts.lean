import CubicalPresheafSigmaKan
import CubicalPresheafLineEquivalence
import CubicalPresheafPiKan
import CubicalScheduledKanBox

namespace NatCubical.Glue.Sections.ScheduledPresheafProducts

open BoundSides (CubeSub Dimension)

variable {context firstFamily secondFamily : Presheaf.{0}}
variable {first : Map firstFamily context} {second : Map secondFamily firstFamily}
variable {d : Nat}

abbrev SumBox (first : Map firstFamily context) (second : Map secondFamily firstFamily) (d : Nat) :=
  Box (second.thenMap first) d

abbrev UpperMember (box : SumBox first second d) := ScheduledKanBox.UpperMember box

abbrev BoxFields (box : SumBox first second d) := ScheduledKanBox.Fields box

def composeGraph {box : SumBox first second d} (fields : BoxFields box)
    (firstKan : Kan Cofibrations.original first) (secondKan : Kan Cofibrations.original second)
    (allowed : Cofibrations.original.allows box.extent) : ReadyCuts.Rooted (UpperMember box) :=
  ScheduledKanBox.compile fields (DependentSum.composedKan firstKan secondKan) allowed

theorem composeGraph_first {box : SumBox first second d} (fields : BoxFields box)
    (firstKan : Kan Cofibrations.original first) (secondKan : Kan Cofibrations.original second)
    (allowed : Cofibrations.original.allows box.extent) :
    second.apply (composeGraph fields firstKan secondKan allowed).canonical.val =
      firstKan.compose (DependentSum.firstBox box) allowed := by
  unfold composeGraph
  rw [ScheduledKanBox.compile_canonical]
  exact DependentSum.projectsFirst_preserves firstKan secondKan box allowed

namespace Example

private abbrev interval := representable 1

private abbrev discreteOver (base : Presheaf.{0}) (α : Type) : Presheaf.{0} where
  At n := base.At n × α
  restrict value sub := (base.restrict value.1 sub, value.2)
  identity value := Prod.ext (base.identity value.1) rfl
  compose value first next := Prod.ext (base.compose value.1 first next) rfl
  congruent := by
    intro _ _ value _ _ equal
    exact Prod.ext (base.congruent value.1 equal) rfl

private def Fibre : Bool → Type
  | false => Bool
  | true => Nat

private abbrev Payload := Sigma Fibre
private abbrev grades := discreteOver interval Bool
private abbrev terms := discreteOver interval Payload

private def firstProjection : Map grades interval := ⟨Prod.fst, fun _ _ => rfl⟩

private def secondProjection : Map terms grades :=
  ⟨fun value => (value.1, value.2.1), fun _ _ => rfl⟩

private def firstKan : Kan Cofibrations.original firstProjection where
  compose box _ := (box.upper, box.cap.2)
  atUpper _ _ := rfl
  natural box _ sub := Prod.ext (Box.end_restrict box.parameter sub true) rfl
  full box _ active := by
    have sides := box.sideAt CubeSub.identity active
    rw [cube_lift_identity, interval.identity] at sides
    exact Prod.ext (congrArg (fun name => interval.restrict name (CubeSub.close true)) sides).symm
      (congrArg Prod.snd (box.lower CubeSub.identity active)).symm

private def secondKan : Kan Cofibrations.original secondProjection where
  compose box _ := (box.upper.1, box.cap.2)
  atUpper box _ := by
    have grade := congrArg (fun value : grades.At _ => value.2) box.capAt
    exact Prod.ext rfl grade
  natural box _ sub := by
    have name := congrArg (fun value : grades.At _ => value.1) (Box.end_restrict box.parameter sub true)
    exact Prod.ext name rfl
  full box _ active := by
    have names := congrArg Prod.fst (box.sideAt CubeSub.identity active)
    rw [cube_lift_identity, grades.identity] at names
    exact Prod.ext (congrArg (fun name => interval.restrict name (CubeSub.close true)) names).symm
      (congrArg Prod.snd (box.lower CubeSub.identity active)).symm

private def tubeName : interval.At 2 := Quot.mk _ (fun _ => .literal 0 true)

private def tube (payload : Payload) : terms.At 2 := (tubeName, payload)

private def tubeBox (payload : Payload) : SumBox firstProjection secondProjection 1 where
  parameter := tubeName
  extent := Extent.newest 0 false
  cap := terms.restrict (tube payload) (CubeSub.close false)
  side :=
    { value := fun sub _ => terms.restrict (tube payload) sub.lift
      natural := fun sub next _ _ => by rw [terms.compose, CubeSub.lift_compose]
      congruent := fun equal _ _ => terms.congruent _ equal.lift }
  capAt := rfl
  sideAt _ _ := rfl
  lower sub _ := (Box.end_restrict (tube payload) sub false).symm

private theorem allowed (payload : Payload) : Cofibrations.original.allows (tubeBox payload).extent :=
  Extent.newest_allowed 0 false

theorem properWall (payload : Payload) : ¬ (tubeBox payload).extent.holds CubeSub.identity := by
  intro impossible
  have rejects := (Extent.newest_holds false (CubeSub.identity : CubeSub 1 1)).mp impossible
  change false = true at rejects
  cases rejects

theorem actualWall (payload : Payload) : (tubeBox payload).extent.holds (CubeSub.close (d := 0) false) :=
  Extent.newest_close_active 0 false

private def readPayload (payload : Payload) : ReadyCuts.Rooted (UpperMember (tubeBox payload) → Payload) :=
  .atom fun selected => selected.val.2

private def selected (payload : Payload) : ReadyCuts.Rooted Payload :=
  ScheduledKanBox.cut (.ofBox (tubeBox payload)) (DependentSum.composedKan firstKan secondKan) (allowed payload) (readPayload payload)

theorem retains_payload (payload : Payload) : (selected payload).canonical = payload := by
  rw [selected, ScheduledKanBox.cut_canonical, readPayload, ReadyCuts.Rooted.canonical_atom]
  rfl

#guard match (selected ⟨false, true⟩).canonical with
  | ⟨false, payload⟩ => payload
  | ⟨true, _⟩ => false

#guard match (selected ⟨true, (37 : Nat)⟩).canonical with
  | ⟨true, payload⟩ => Nat.beq payload 37
  | ⟨false, _⟩ => false

def selectedFirst (payload : Payload) : ReadyCuts.Rooted (grades.At 1) :=
  ScheduledKanBox.cut (.ofBox (tubeBox payload)) (DependentSum.composedKan firstKan secondKan) (allowed payload)
    (.atom fun value => secondProjection.apply value.val)

theorem first_coordinate (payload : Payload) :
    (selectedFirst payload).canonical = ((tubeBox payload).upper, payload.1) := by
  rw [selectedFirst, ScheduledKanBox.cut_canonical, ReadyCuts.Rooted.canonical_atom]
  exact DependentSum.projectsFirst_preserves firstKan secondKan (tubeBox payload) (allowed payload)

theorem first_moves (payload : Payload) : (selectedFirst payload).canonical.1 ≠ (tubeBox payload).cap.1 := by
  rw [first_coordinate]
  intro same
  let test := representableFaceTest (.literal (0 : Fin 1) true)
  have differentiated := congrArg test.exposed same
  change true = false at differentiated
  cases differentiated

private def choosePayload : (grade : Bool) → Fibre grade
  | false => true
  | true => (37 : Nat)

private def productBody : Map grades terms :=
  ⟨fun arg => (arg.1, ⟨arg.2, choosePayload arg.2⟩), fun _ _ => rfl⟩

private abbrev productFamily := (DependentProduct.displayed firstProjection secondProjection).total

private def productLine : productFamily.At 2 :=
  (DependentProduct.abstract (a := firstProjection) (b := secondProjection)
    productBody (fun _ => rfl)).apply tubeName

private def productBox : DependentProduct.ProductBox firstProjection secondProjection 1 where
  parameter := tubeName
  extent := Extent.newest 0 false
  cap := productFamily.restrict productLine (CubeSub.close false)
  side :=
    { value := fun sub _ => productFamily.restrict productLine sub.lift
      natural := fun sub next _ _ => by rw [productFamily.compose, CubeSub.lift_compose]
      congruent := fun equal _ _ => productFamily.congruent _ equal.lift }
  capAt := rfl
  sideAt _ _ := rfl
  lower sub _ := (Box.end_restrict productLine sub false).symm

private def sampleArgument (grade : Bool) : grades.At 1 := (productBox.upper, grade)

private theorem sampleNamed (grade : Bool) :
    firstProjection.apply (sampleArgument grade) = interval.restrict productBox.upper CubeSub.identity :=
  (interval.identity productBox.upper).symm

private theorem productAllowed : Cofibrations.original.allows productBox.extent :=
  Extent.newest_allowed 0 false

private def productSelected (grade : Bool) : ReadyCuts.Rooted Payload :=
  ScheduledKanBox.cut (.ofBox productBox) (DependentProduct.kan firstKan secondKan)
    productAllowed (.atom fun chosen =>
      let named := (sampleNamed grade).trans
        (congrArg (fun value => interval.restrict value CubeSub.identity) chosen.property.symm)
      (chosen.val.2.apply CubeSub.identity (sampleArgument grade) named).2)

theorem product_computation (grade : Bool) :
    (productSelected grade).canonical = ⟨grade, choosePayload grade⟩ := by
  rw [productSelected, ScheduledKanBox.cut_canonical, ReadyCuts.Rooted.canonical_atom]
  rfl

#guard match (productSelected false).canonical with
  | ⟨false, payload⟩ => payload
  | ⟨true, _⟩ => false

#guard match (productSelected true).canonical with
  | ⟨true, payload⟩ => Nat.beq payload 37
  | ⟨false, _⟩ => false

end Example

end NatCubical.Glue.Sections.ScheduledPresheafProducts
