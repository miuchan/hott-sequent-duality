import CubicalSignatureSimplicialHorn
import CubicalSignatureSimplicialCellAttachment
import CubicalSignatureSimplicialSequence

namespace NatCubical.Glue.Sections.SignatureSimplicialHornCompletion

open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHorn (Shape simplex domain inclusion omitVertex omit_avoids omit_hits faceGenerator generated_by_faces)
open SignatureSimplicialFiltrationLifting (Square Filler Lifts)
open SignatureSimplicialCellAttachment (Family)
open SignatureSimplicialSequence (Chain)

universe u

noncomputable section

structure Over (B : Simplicial.{u}) where
  carrier : Simplicial.{u}
  projection : Simplicial.Map carrier B

variable {A B : Simplicial.{u}}

namespace Over

variable (X : Over B)

abbrev HornSquare := Σ horn : ULift.{u} Shape, Square (inclusion horn.down) X.projection

def hornCells : Family X.carrier X.HornSquare where
  cell ticket := simplex ticket.1.down
  boundary ticket := SignatureSimplicialHorn.subobject ticket.1.down
  attach ticket := ticket.2.top

private def bottoms : Simplicial.Map X.hornCells.cells B where
  apply x := x.1.2.bottom.apply x.2
  natural a x := x.1.2.bottom.natural a x.2

private theorem agrees : X.hornCells.attachingMap.thenMap X.projection = X.hornCells.boundaryInclusion.thenMap X.bottoms :=
  Simplicial.Map.ext fun {n} x => congrArg
    (fun map : Simplicial.Map (domain x.1.1.down) B => map.apply (n := n) x.2) x.1.2.commutes

def next : Over B where
  carrier := X.hornCells.attachment
  projection := X.hornCells.glue X.projection X.bottoms X.agrees

def step : Simplicial.Map X.carrier X.next.carrier := X.hornCells.oldInclusion

theorem step_reads : X.step.thenMap X.next.projection = X.projection := rfl

theorem step_injective (n : Nat) : Function.Injective (X.step.apply (n := n)) := X.hornCells.old_injective

def step_lifts {U V : Simplicial.{u}} (test : Simplicial.Map U V) (fibrant : SignatureSimplicialHorn.Kan test) : Lifts X.step test :=
  X.hornCells.liftOld test (fun ticket => fibrant ticket.1.down)

def fillerAtNext (horn : Shape) (square : Square (inclusion horn) X.projection) :
    Filler (⟨square.top.thenMap X.step, square.bottom,
      (congrArg square.top.thenMap X.step_reads).trans square.commutes⟩ : Square (inclusion horn) X.next.projection) where
  map := ⟨X.hornCells.put ⟨⟨horn⟩, square⟩,
    fun a point => (X.hornCells.put_restrict a ⟨⟨horn⟩, square⟩ point).symm⟩
  readsTop := Simplicial.Map.ext fun point => X.hornCells.put_inside ⟨⟨horn⟩, square⟩ point.val point.property
  readsBottom := Simplicial.Map.ext fun point => X.hornCells.read_put X.projection X.bottoms X.agrees ⟨⟨horn⟩, square⟩ point

end Over

section FiniteSupport

variable (C : Chain.{u}) (monic : ∀ a n, Function.Injective ((C.step a).apply (n := n)))

include monic in
/-- A map from an actual horn to the union of a monic sequence names
    its entire boundary in one finite stage. Only the finitely many
    face generators need to be sampled. -/
theorem hornMap_stage (horn : Shape) (incoming : Simplicial.Map (domain horn) C.colimit) :
    ∃ k, ∃ original : Simplicial.Map (domain horn) (C.stage k), (original.thenMap (C.inclusion k)) = incoming := by
  let face (slot : Fin (horn.size+1)) := (omitVertex horn.missing).value slot
  let generator (slot : Fin (horn.size+1)) := faceGenerator horn (face slot) (omit_avoids horn.missing slot)
  obtain ⟨k, values, reads⟩ := C.representedFinite (fun _ : Fin (horn.size+1) => horn.size)
    (fun slot => incoming.apply (generator slot))
  have represented {n : Nat} (x : (domain horn).grade n) :
      ∃ value : (C.stage k).grade n, (C.inclusion k).apply value = incoming.apply x := by
    obtain ⟨label, allowed, restriction, names⟩ := generated_by_faces horn x
    obtain ⟨slot, labelReads⟩ := omit_hits allowed
    have faceReads : generator slot = faceGenerator horn label allowed := by
      dsimp only [generator, face]
      cases labelReads
      rfl
    refine ⟨(C.stage k).restrict restriction (values slot), ?_⟩
    exact ((C.inclusion k).natural restriction (values slot)).trans
      ((congrArg (C.colimit.restrict restriction) (reads slot)).trans
        ((incoming.natural restriction (generator slot)).symm.trans
          (congrArg (fun value => incoming.apply ((domain horn).restrict restriction value)) faceReads |>.trans
            (congrArg incoming.apply names))))
  let chosen : Simplicial.Map (domain horn) (C.stage k) :=
    ⟨fun point => Classical.choose (represented point), fun {m n} shape point => by
      apply C.inclusion_injective monic k m
      exact (Classical.choose_spec (represented ((domain horn).restrict shape point))).trans
        ((incoming.natural shape point).trans
          ((congrArg (C.colimit.restrict shape) (Classical.choose_spec (represented point))).symm.trans
            ((C.inclusion k).natural shape (Classical.choose (represented point))).symm))⟩
  exact ⟨k, chosen, Simplicial.Map.ext fun point => Classical.choose_spec (represented point)⟩

end FiniteSupport

variable (f : Simplicial.Map A B)

def stages : Nat → Over B
  | 0 => ⟨A, f⟩
  | n+1 => (stages n).next

def chain : Chain.{u} where
  stage k := (stages f k).carrier
  step k := (stages f k).step

def projectionCone : (chain f).Cocone B where
  stage k := (stages f k).projection
  step k := (stages f k).step_reads

abbrev replaced : Simplicial.{u} := (chain f).colimit
abbrev left : Simplicial.Map A (replaced f) := (chain f).inclusion 0
abbrev right : Simplicial.Map (replaced f) B := (projectionCone f).glue

theorem factorizes : (left f).thenMap (right f) = f := (projectionCone f).glue_reads 0

theorem left_injective (n : Nat) : Function.Injective ((left f).apply (n := n)) :=
  (chain f).inclusion_injective (fun k n => (stages f k).step_injective n) 0 n

/-- The left factor lifts against all maps with specified horn lifts. -/
def left_lifts {U V : Simplicial.{u}} (test : Simplicial.Map U V) (fibrant : SignatureSimplicialHorn.Kan test) : Lifts (left f) test :=
  fun square => (chain f).lift test square (fun k => (stages f k).step_lifts test fibrant)

/-- The limit projection fills every original horn. Each finite horn
    is supplied at the successor of a stage where its entire top map
    is already present. -/
def right_kan : SignatureSimplicialHorn.Kan (right f) := fun horn square => by
  let C := chain f
  let someStage := hornMap_stage C (fun k n => (stages f k).step_injective n) horn square.top
  let k := Classical.choose someStage
  let top := Classical.choose (Classical.choose_spec someStage)
  have reads := Classical.choose_spec (Classical.choose_spec someStage)
  let atStage := stages f k
  have commutes : top.thenMap atStage.projection = (inclusion horn).thenMap square.bottom :=
    (congrArg top.thenMap ((projectionCone f).glue_reads k).symm).trans
      ((congrArg (fun map => map.thenMap (right f)) reads).trans square.commutes)
  let filled := atStage.fillerAtNext horn ⟨top, square.bottom, commutes⟩
  have leftReads : (inclusion horn).thenMap (filled.map.thenMap (C.inclusion (k+1))) = square.top :=
    (congrArg (fun map => map.thenMap (C.inclusion (k+1))) filled.readsTop).trans
      ((congrArg top.thenMap (C.inclusion_step k)).trans reads)
  have rightReads : (filled.map.thenMap (C.inclusion (k+1))).thenMap (right f) = square.bottom :=
    (congrArg filled.map.thenMap ((projectionCone f).glue_reads (k+1))).trans filled.readsBottom
  exact ⟨filled.map.thenMap (C.inclusion (k+1)), leftReads, rightReads⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialHornCompletion
