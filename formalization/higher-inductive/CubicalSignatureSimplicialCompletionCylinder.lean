import CubicalSignatureSimplicialKanHomotopyCategory
import CubicalSignatureSimplicialHornProductReduction

namespace NatCubical.Glue.Sections.SignatureSimplicialCompletionCylinder

open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialRealization.Simplicial (Homotopy)
open SignatureSimplicialKanHomotopyCategory (KanComplex complete unit ExtensionHomotopies)
open SignatureSimplicialHornCompletion (left_lifts left_injective)
open SignatureSimplicialHornProductReduction (KanTests BasicProducts boundaryProduct)
open SignatureSimplicialReedyComparison (Against TestClass)
open SignatureSimplicialBoundaryProduct
  (Subobject box boundaryPart innerPart boxPushout intersectionToBoundary intersectionToInner takeBoundary takeInner)
open SignatureBisimplicialSkeletalAttachment (boundary)
open SignatureSimplicialFiltrationLifting (Lifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)

universe u

noncomputable section

variable {X Y : Simplicial.{u}} {K : KanComplex.{u}} (inclusion : Simplicial.Map X Y)

private def range : Subobject Y where
  holds point := ∃ source, inclusion.apply source = point
  restrict a _ := fun ⟨source, reads⟩ =>
    ⟨X.restrict a source, (inclusion.natural a source).trans (congrArg (Y.restrict a) reads)⟩

variable (mono : ∀ n, Function.Injective (inclusion.apply (n := n)))

private def fromSource : Simplicial.Map X (range inclusion).domain where
  apply source := ⟨inclusion.apply source, ⟨source, rfl⟩⟩
  natural a source := Subtype.ext (inclusion.natural a source)

private theorem readRange {d : Nat} (point : (range inclusion).domain.grade d) :
    inclusion.apply (Classical.choose point.property) = point.val :=
  Classical.choose_spec point.property

private def toSource : Simplicial.Map (range inclusion).domain X where
  apply point := Classical.choose point.property
  natural a point := mono _ ((readRange inclusion ((range inclusion).domain.restrict a point)).trans
    ((congrArg (Y.restrict a) (readRange inclusion point)).symm.trans
      (inclusion.natural a (Classical.choose point.property)).symm))

private theorem toSource_reads : (toSource inclusion mono).thenMap inclusion = (range inclusion).include_ :=
  Simplicial.Map.ext (readRange inclusion)

private def rangeLifts {tests : TestClass.{u}} (lifts : Against tests inclusion) :
    Against tests (range inclusion).include_ := by
  intro E T test mark
  rw [← toSource_reads inclusion mono]
  apply Lifts.compose (test := test) (upper := lifts test mark)
  exact Lifts.alongInverse (toSource inclusion mono) (fromSource inclusion)
    (Simplicial.Map.ext fun point => Subtype.ext (readRange inclusion point))
    (Simplicial.Map.ext fun source => mono _ (readRange inclusion ((fromSource inclusion).apply source)))

private theorem twoSides (point : Fin 2) : point = 0 ∨ point = 1 := by
  have bounded := point.isLt
  by_cases atZero : point.val = 0
  · exact .inl (Fin.ext atZero)
  · exact .inr (Fin.ext (show point.val = 1 by omega))

private theorem classifyTime {n : Nat} (time : OrdinalMap n 1) (absent : ¬ Function.Surjective time.value) :
    ∃ side : Bool, time = constantTime n side := by
  obtain ⟨missing, avoids⟩ := Classical.not_forall.mp absent
  rcases twoSides missing with first | last
  · refine ⟨true, SignatureSimplicialOrdinals.ext fun i => ?_⟩
    rcases twoSides (time.value i) with lower | upper
    · exact (avoids ⟨i, lower.trans first.symm⟩).elim
    · exact upper
  · refine ⟨false, SignatureSimplicialOrdinals.ext fun i => ?_⟩
    rcases twoSides (time.value i) with lower | upper
    · exact lower
    · exact (avoids ⟨i, upper.trans last.symm⟩).elim

private def sideOf {n : Nat} (time : (boundary 1 : Simplicial.{u}).grade n) : Bool :=
  Classical.choose (classifyTime time.val.down time.property)

private theorem sideOf_reads {n : Nat} (time : (boundary 1 : Simplicial.{u}).grade n) :
    time.val.down = constantTime n (sideOf time) :=
  Classical.choose_spec (classifyTime time.val.down time.property)

private theorem time_injective {n : Nat} : Function.Injective (constantTime n) := by
  intro first next equal
  have atZero := congrArg (fun (time : OrdinalMap n 1) => time.value 0) equal
  cases first <;> cases next
  all_goals first | rfl | exact False.elim (by have impossible := congrArg Fin.val atZero; contradiction)

private theorem sideOf_restrict {m n : Nat} (a : OrdinalMap m n) (time : (boundary 1 : Simplicial.{u}).grade n) :
    sideOf ((boundary 1).restrict a time) = sideOf time := by
  apply time_injective (n := m)
  change (constantTime m (sideOf ((boundary 1).restrict a time))) = _
  rw [← sideOf_reads ((boundary 1).restrict a time)]
  change a.comp time.val.down = _
  rw [sideOf_reads time]
  rfl

private def endpointTime {n : Nat} (side : Bool) : (boundary 1 : Simplicial.{u}).grade n :=
  ⟨⟨constantTime n side⟩, by
    intro onto
    obtain ⟨i, impossible⟩ := onto (if side then 0 else 1)
    have value := congrArg Fin.val impossible
    cases side <;> contradiction⟩

private theorem endpointSide {n : Nat} (side : Bool) :
    sideOf (endpointTime (n := n) side) = side :=
  time_injective (sideOf_reads (endpointTime side)).symm

variable (first next : Simplicial.Map Y K.val)

private def cap (side : Bool) : Simplicial.Map Y K.val :=
  if side then next else first

private def caps : Simplicial.Map (boundaryPart (X := Y) 1) K.val where
  apply point := (cap first next (sideOf point.1)).apply point.2
  natural a point := by
    change (cap first next (sideOf ((boundary 1).restrict a point.1))).apply (Y.restrict a point.2) = _
    rw [sideOf_restrict]
    exact (cap first next (sideOf point.1)).natural a point.2

variable (h : Homotopy (inclusion.thenMap first) (inclusion.thenMap next))

private def inside : Simplicial.Map (innerPart 1 (range inclusion)) K.val where
  apply point := h.value ((toSource inclusion mono).apply point.2) point.1.down
  natural a point :=
    (congrArg (fun source => h.value source (a.comp point.1.down)) ((toSource inclusion mono).natural a point.2)).trans
      (h.natural a ((toSource inclusion mono).apply point.2) point.1.down)

private theorem agrees :
    (intersectionToBoundary 1 (range inclusion)).thenMap (caps first next) =
      (intersectionToInner 1 (range inclusion)).thenMap (inside inclusion mono first next h) := by
  apply Simplicial.Map.ext
  intro n point
  change (cap first next (sideOf point.1)).apply point.2.val =
    h.value ((toSource inclusion mono).apply point.2) point.1.val.down
  rw [sideOf_reads point.1, ← readRange inclusion point.2]
  cases named : sideOf point.1 with
  | false => exact (h.zero ((toSource inclusion mono).apply point.2)).symm
  | true => exact (h.one ((toSource inclusion mono).apply point.2)).symm

/-- The whole restricted homotopy is the prescribed one in every
    simplicial degree, including at both endpoints. -/
structure Extended where
  homotopy : Homotopy first next
  reads : ∀ {n} (point : X.grade n) (time : OrdinalMap n 1),
    homotopy.value (inclusion.apply point) time = h.value point time

/-- Lift the actual cylinder with both endpoint maps and its original
    restriction specified. The lift is the dimension-one boundary product
    of the monomorphic map passed as the original restriction. -/
def extendRelativeWithTests {tests : TestClass.{u}} (pointTest : tests (Simplicial.point K.val))
    (product : ∀ {Z : Simplicial.{u}} (C : Subobject Z), Against tests C.include_ →
      Against tests (box 1 C).include_) (lifts : Against tests inclusion) : Extended inclusion first next h := by
  let union := boxPushout 1 (range inclusion)
  let prescribed := union.glue (caps first next) (inside inclusion mono first next h) (agrees inclusion mono first next h)
  let lifted := product (range inclusion) (rangeLifts inclusion mono lifts) (Simplicial.point K.val) pointTest
    ⟨prescribed, Simplicial.point _, rfl⟩
  have capsRead := (congrArg (takeBoundary 1 (range inclusion)).thenMap lifted.readsTop).trans
    (union.readsLeft (caps first next) (inside inclusion mono first next h) (agrees inclusion mono first next h))
  have atSide {n : Nat} (point : Y.grade n) (side : Bool) :
      lifted.map.apply (⟨constantTime n side⟩, point) = (cap first next side).apply point := by
    have face := congrArg (fun (f : Simplicial.Map (boundaryPart (X := Y) 1) K.val) =>
      f.apply (endpointTime side, point)) capsRead
    exact face.trans (congrArg (fun b => (cap first next b).apply point) (endpointSide side))
  let homotopy : Homotopy first next := {
    value := fun point time => lifted.map.apply (⟨time⟩, point)
    zero := fun point => atSide point false
    one := fun point => atSide point true
    natural := fun a point time => lifted.map.natural a (⟨time⟩, point) }
  have innerRead := (congrArg (takeInner 1 (range inclusion)).thenMap lifted.readsTop).trans
    (union.readsRight (caps first next) (inside inclusion mono first next h) (agrees inclusion mono first next h))
  refine ⟨homotopy, ?_⟩
  intro n point time
  let shown := (fromSource inclusion).apply point
  have copied : (toSource inclusion mono).apply shown = point := mono n (readRange inclusion shown)
  have equality := congrArg (fun (f : Simplicial.Map (innerPart 1 (range inclusion)) K.val) => f.apply (⟨time⟩, shown)) innerRead
  exact equality.trans (congrArg (fun original => h.value original time) copied)

def extendRelative
    (product : ∀ {Z : Simplicial.{u}} (C : Subobject Z), Against KanTests C.include_ →
      Against KanTests (box 1 C).include_) (lifts : Against KanTests inclusion) : Extended inclusion first next h :=
  extendRelativeWithTests inclusion mono first next h K.property product lifts

def fromBoundaryProduct
    (product : ∀ {Z : Simplicial.{u}} (C : Subobject Z), Against KanTests C.include_ →
      Against KanTests (box 1 C).include_) : ExtensionHomotopies.{u} := by
  intro X K first next homotopy
  exact (extendRelative (K := K) (unit X) (left_injective (Simplicial.point X)) first next homotopy product
    (fun test marked => left_lifts (Simplicial.point X) test (Classical.choice marked))).homotopy

/-- Standard boundary-by-horn lifting already supplies this cylinder law. -/
def fromBasicProducts (basic : BasicProducts.{u}) : ExtensionHomotopies.{u} :=
  fromBoundaryProduct (fun C lifts => boundaryProduct basic 1 C lifts)

end
end NatCubical.Glue.Sections.SignatureSimplicialCompletionCylinder
