import CubicalSignatureSimplicialWeightLifting
import CubicalSignatureSimplicialVertexFibreRecognition

namespace NatCubical.Glue.Sections.SignatureSimplicialWeightSkeletalExtensions

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram tensor transformation_ext)
open RoofNerves
open SignatureBisimplicialSkeletalAttachment (boundary)
open SignatureSimplicialRepresentableWeight (Weight diagram)
open SignatureSimplicialWeightSkeleta (stage intoWeight stageInclusion lastSource cell cellValue boundary_below)
open SignatureSimplicialWeightLifting (State Retains CellFillers Tower extendStage extendStage_retains extendStage_cell
  cellSquare_boundary readCellFiller towerFromZero towerFromZero_reads)
open SignatureSimplicialBoundaryProduct (takeBoundary)
open SignatureSimplicialMonoProduct (emptyPoint ordinaryBoundarySquare fillEmptyWall readOrdinaryFiller)
open SignatureSimplicialVertexFibreRecognition
  (simplexMotion trackBoundary transportedSquare restoreFiller transportFiller vertexFibre vertexFibreKan)
open SignatureSimplicialFiltrationLifting (Filler)
open SignatureSimplicialNondegenerate (Nondegenerate)
open SignatureSimplicialTrivialExtension (Trivial)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (W : Weight C) {F G : Diagram.{u,u} C}
  (move : Transformation F G) (bottom : Transformation (diagram W) G)

/-- An exact lift of the original bottom diagram on one weight skeleton. -/
structure StageLift (n : Nat) where
  lift : Transformation (stage W n) F
  over : compose lift move = compose (intoWeight W n) bottom

private def forget (H : Diagram.{u,u} C) : Transformation (tensor H Simplicial.Point) H :=
  ⟨fun _ => ⟨Prod.fst, fun _ _ => rfl⟩, fun _ => rfl⟩

private def includePoint (H : Diagram.{u,u} C) : Transformation H (tensor H Simplicial.Point) :=
  ⟨fun _ => ⟨fun x => (x, PUnit.unit), fun _ _ => rfl⟩, fun _ => rfl⟩

private def emptyTop : Transformation (tensor (diagram W) emptyPoint.domain) F :=
  ⟨fun _ => ⟨fun x => x.2.property.elim, fun _ x => x.2.property.elim⟩, fun _ =>
    Simplicial.Map.ext fun x => x.2.property.elim⟩

private abbrev high := compose (forget (diagram W)) bottom

private theorem emptyAgreement :
    SignatureSimplicialWeightLifting.Agrees W move emptyPoint (emptyTop W) (high W bottom) :=
  transformation_ext fun _ => Simplicial.Map.ext fun x => x.2.property.elim

private abbrev PointState (n : Nat) := State W move emptyPoint (emptyTop W) (high W bottom) n

private def asState {n : Nat} (old : StageLift W move bottom n) : PointState W move bottom n where
  lift := compose (forget (stage W n)) old.lift
  readsTop _ {_} _ a := a.property.elim
  readsBottom Y {m} x _ := congrArg (fun t => (t.component Y).apply (n := m) x) old.over

private def fromState {n : Nat} (ready : PointState W move bottom n) : StageLift W move bottom n where
  lift := compose (includePoint (stage W n)) ready.lift
  over := transformation_ext fun Y => Simplicial.Map.ext fun x => ready.readsBottom Y x PUnit.unit

variable {n : Nat} (old : StageLift W move bottom n)

private abbrev boxed (q : W.shapes.grade n) :=
  SignatureSimplicialWeightLifting.cellSquare W move emptyPoint (emptyTop W) (high W bottom)
    (emptyAgreement W move bottom) (asState W move bottom old) q

/-- The genuine boundary test at a represented source of a cell. Its
    bottom is the named simplex of the original diagram. -/
def boundaryTest (q : W.shapes.grade n) := ordinaryBoundarySquare n (boxed W move bottom old q)

/-- The input wall reads the exact lower-skeleton lift at the
    identity arrow of the represented source. -/
theorem boundaryTest_top (q : W.shapes.grade n) {m : Nat} (a : (boundary n).grade m) :
    (boundaryTest W move bottom old q).top.apply a =
      (old.lift.component (lastSource W q)).apply
        ⟨cellValue W q (C.id _) a.val.down, boundary_below W a.val.down q a.property⟩ :=
  cellSquare_boundary W move emptyPoint (emptyTop W) (high W bottom) (emptyAgreement W move bottom)
    (asState W move bottom old) q a PUnit.unit

theorem boundaryTest_bottom (q : W.shapes.grade n) {m : Nat} (a : Nerve.OrdinalMap m n) :
    (boundaryTest W move bottom old q).bottom.apply (ULift.up a) =
      (bottom.component (lastSource W q)).apply (cellValue W q (C.id _) a) := rfl

private def chosenCells
    (fills : ∀ (q : W.shapes.grade n), Nondegenerate W.shapes q → Filler (boundaryTest W move bottom old q)) :
    CellFillers W move emptyPoint (emptyTop W) (high W bottom) (emptyAgreement W move bottom)
      (asState W move bottom old) :=
  fun q active => fillEmptyWall n (fills q active)

/-- Extend by the exact fillers chosen for the genuine cell boundaries. -/
def nextOfFillers
    (fills : ∀ (q : W.shapes.grade n), Nondegenerate W.shapes q → Filler (boundaryTest W move bottom old q)) :
    StageLift W move bottom (n+1) :=
  fromState W move bottom (extendStage W move emptyPoint (emptyTop W) (high W bottom) (emptyAgreement W move bottom)
    (asState W move bottom old) (chosenCells W move bottom old fills))

theorem nextOfFillers_retains
    (fills : ∀ (q : W.shapes.grade n), Nondegenerate W.shapes q → Filler (boundaryTest W move bottom old q)) :
    compose (stageInclusion W (Nat.le_succ n)) (nextOfFillers W move bottom old fills).lift = old.lift :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    extendStage_retains W move emptyPoint (emptyTop W) (high W bottom) (emptyAgreement W move bottom)
      (asState W move bottom old) (chosenCells W move bottom old fills) Y x PUnit.unit

theorem nextOfFillers_cell
    (fills : ∀ (q : W.shapes.grade n), Nondegenerate W.shapes q → Filler (boundaryTest W move bottom old q))
    (q : W.shapes.grade n) (active : Nondegenerate W.shapes q) (Y : C.Obj)
    (f : C.Hom (lastSource W q) Y) {m : Nat} (a : Nerve.OrdinalMap m n) :
    ((nextOfFillers W move bottom old fills).lift.component Y).apply
        (((cell W q).component Y).apply (f, ULift.up a)) =
      (F.map f).apply ((fills q active).map.apply (ULift.up a)) :=
  extendStage_cell W move emptyPoint (emptyTop W) (high W bottom) (emptyAgreement W move bottom)
    (asState W move bottom old) (chosenCells W move bottom old fills) q active Y f a PUnit.unit

/-- Read a genuine cell filler from a compatible strict next lift. -/
def boundaryFillerOfNext (next : StageLift W move bottom (n+1))
    (retains : compose (stageInclusion W (Nat.le_succ n)) next.lift = old.lift) (q : W.shapes.grade n) :
    Filler (boundaryTest W move bottom old q) := by
  have kept : Retains W move emptyPoint (emptyTop W) (high W bottom) (Nat.le_succ n)
      (asState W move bottom old) (asState W move bottom next) :=
    fun Y {m} x _ => congrArg (fun t => (t.component Y).apply (n := m) x) retains
  exact readOrdinaryFiller n (readCellFiller W move emptyPoint (emptyTop W) (high W bottom)
    (emptyAgreement W move bottom) (asState W move bottom old) (asState W move bottom next) kept q)

/-- Lift the base along the first-vertex contraction of the actual
    bottom simplex and read the prescribed boundary in that strict fibre. -/
def fibreTest (kan : ∀ Y, SignatureSimplicialHorn.Kan (move.component Y)) (q : W.shapes.grade n) :=
  let motion := simplexMotion (move.component (lastSource W q)) (boundaryTest W move bottom old q)
  let track := trackBoundary _ motion (kan _)
  transportedSquare _ motion track

abbrev fibreTarget (q : W.shapes.grade n) :=
  let motion := simplexMotion (move.component (lastSource W q)) (boundaryTest W move bottom old q)
  (vertexFibre (move.component (lastSource W q)) motion.vertex).domain

/-- Each exact obstruction is a boundary in a Kan strict fibre. -/
def fibreTestKan (kan : ∀ Y, SignatureSimplicialHorn.Kan (move.component Y)) (q : W.shapes.grade n) :
    SignatureSimplicialHorn.Kan (Simplicial.point (fibreTarget W move bottom old q)) :=
  vertexFibreKan _ (kan _) (simplexMotion _ (boundaryTest W move bottom old q)).vertex

def boundaryFillerOfFibre {q : W.shapes.grade n}
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (move.component Y))
    (filled : Filler (fibreTest W move bottom old kan q)) : Filler (boundaryTest W move bottom old q) :=
  restoreFiller _ _ _ (kan _) filled

private def intoFibre {q : W.shapes.grade n}
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (move.component Y))
    (filled : Filler (boxed W move bottom old q)) : Filler (fibreTest W move bottom old kan q) :=
  transportFiller _ _ _ (kan _) (readOrdinaryFiller n filled)

def fibreFillerOfTrivial (kan : ∀ Y, SignatureSimplicialHorn.Kan (move.component Y))
    (fib : ∀ Y, Trivial (move.component Y)) (q : W.shapes.grade n) :
    Filler (fibreTest W move bottom old kan q) :=
  intoFibre W move bottom old kan
    (fib _ _ (fun _ _ _ same => Subtype.ext same) (boxed W move bottom old q))

/-- For a chosen lower lift, exactly the transported boundaries of
    the nondegenerate cells must fill. No other boundaries in the
    same strict fibres are required. -/
theorem next_iff_fibres (kan : ∀ Y, SignatureSimplicialHorn.Kan (move.component Y)) :
    Nonempty { next : StageLift W move bottom (n+1) // compose (stageInclusion W (Nat.le_succ n)) next.lift = old.lift } ↔
      ∀ (q : W.shapes.grade n), Nondegenerate W.shapes q → Nonempty (Filler (fibreTest W move bottom old kan q)) := by
  refine ⟨fun ⟨next⟩ q _ => ?_, fun fills => ?_⟩
  · exact ⟨transportFiller _ _ _ (kan _) (boundaryFillerOfNext W move bottom old next.val next.property q)⟩
  · let boundaryFillers (q : W.shapes.grade n) (active : Nondegenerate W.shapes q) :=
      boundaryFillerOfFibre W move bottom old kan (Classical.choice (fills q active))
    exact ⟨⟨nextOfFillers W move bottom old boundaryFillers, nextOfFillers_retains W move bottom old boundaryFillers⟩⟩

omit old in
/-- Assemble an actual tower starting from the given zero skeleton.
    Each higher lift needs only the transported boundaries of its own
    next cells, with the already chosen lower lift in the test. -/
def assembleFromFibres (zero : StageLift W move bottom 1)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (move.component Y))
    (solutions : ∀ n (lower : StageLift W move bottom (n+1)) (q : W.shapes.grade (n+1)),
      Nondegenerate W.shapes q → Filler (fibreTest W move bottom lower kan q)) :
    { lift : Transformation (diagram W) F //
      compose (intoWeight W 1) lift = zero.lift ∧ compose lift move = bottom } := by
  let initial := asState W move bottom zero
  let tower := towerFromZero W move emptyPoint (emptyTop W) (high W bottom)
    (emptyAgreement W move bottom) initial (fun n lower q active => fillEmptyWall (n+1)
      (boundaryFillerOfFibre W move bottom (fromState W move bottom lower) kan
        (solutions n (fromState W move bottom lower) q active)))
  let lifted := compose (includePoint (diagram W)) (Tower.assemble W move emptyPoint (emptyTop W) (high W bottom) tower)
  refine ⟨lifted, ?_, congrArg (compose (includePoint (diagram W))) (Tower.assemble_bottom W move emptyPoint (emptyTop W)
    (high W bottom) tower)⟩
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro m x
  exact (Tower.assemble_reads W move emptyPoint (emptyTop W) (high W bottom) tower 1 Y x PUnit.unit).trans
    (congrArg (fun state : PointState W move bottom 1 => (state.lift.component Y).apply (x, PUnit.unit))
      (towerFromZero_reads W move emptyPoint (emptyTop W) (high W bottom) (emptyAgreement W move bottom) initial _))

end
end NatCubical.Glue.Sections.SignatureSimplicialWeightSkeletalExtensions
