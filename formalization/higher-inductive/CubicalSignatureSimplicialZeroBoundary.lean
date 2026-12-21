import CubicalSignatureSimplicialKanRealization
import CubicalSignatureSimplicialKanFibrationInversion

namespace NatCubical.Glue.Sections.SignatureSimplicialZeroBoundary

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Lifts Square)
open SignatureSimplicialKanHomotopyCategory (KanComplex category complete unit extend extend_reads completeMap_reads)
open SignatureSimplicialKanRealization (evaluation)
open SignatureSimplicialHomotopyCategory (Zigzag homClass homClass_eq_iff)
open SignatureSimplicialMonoProduct (endpointHorn endpoint_exact)
open SignatureSimplicialMappingObject (sample)

universe u

noncomputable section

/-- The constant ordinal map at a given vertex. -/
def constantOrdinal {m n : Nat} (i : Fin (n + 1)) : OrdinalMap m n :=
  ⟨fun _ => i, fun _ => Nat.le_refl _⟩

private theorem degreeZeroOrdinal {n : Nat} (a : OrdinalMap n 0) : Function.Surjective a.value := by
  intro i
  exact ⟨0, Fin.ext (by omega)⟩

private theorem hornConstant {T : Type u} (horn : SignatureSimplicialHorn.Shape)
    (f : Simplicial.Map (SignatureSimplicialHorn.domain horn) (Simplicial.constant T)) :
    ∃ label : T, ∀ {n} (point : (SignatureSimplicialHorn.domain horn).grade n), f.apply point = label := by
  let skipped : Fin (horn.size+2) := if horn.missing = 0 then 1 else 0
  have available : skipped ≠ horn.missing := by
    by_cases zero : horn.missing = 0
    · simp [skipped, zero]
    · simpa [skipped, zero] using Ne.symm zero
  let centre : (SignatureSimplicialHorn.domain horn).grade 0 :=
    ⟨⟨constantOrdinal horn.missing⟩, ⟨skipped, available, fun _ => Ne.symm available⟩⟩
  refine ⟨f.apply centre, fun point => ?_⟩
  obtain ⟨face, other, reads, rfl⟩ := SignatureSimplicialHorn.generated_by_faces horn point
  let generator := SignatureSimplicialHorn.faceGenerator horn face other
  obtain ⟨axis, atCentre⟩ := SignatureSimplicialHorn.omit_hits (n := horn.size) (Ne.symm other)
  have fromCentre : (SignatureSimplicialHorn.domain horn).restrict (constantOrdinal axis) generator = centre := by
    apply Subtype.ext
    apply congrArg ULift.up
    apply SignatureSimplicialOrdinals.ext
    intro _
    exact atCentre
  exact (f.natural reads generator).trans ((f.natural (constantOrdinal axis) generator).symm.trans (congrArg f.apply fromCentre))

/-- A constant simplicial set is Kan in the same horn calculus as the completion. -/
def discreteKan (T : Type u) : SignatureSimplicialHorn.Kan (Simplicial.point (Simplicial.constant T)) := fun horn square => by
  let state := hornConstant horn square.top
  let label := Classical.choose state
  exact ⟨⟨fun _ => label, fun _ _ => rfl⟩,
    Simplicial.Map.ext fun point => (Classical.choose_spec state point).symm,
    Simplicial.Map.ext fun _ => (show (_ : PUnit) = _ from Subsingleton.elim _ _)⟩

private theorem homotopyIntoDiscrete {X : Simplicial.{u}} {T : Type u}
    {first next : Simplicial.Map X (Simplicial.constant T)} (h : Simplicial.Homotopy first next) :
    first = next := by
  apply Simplicial.Map.ext
  intro n x
  let time := OrdinalMap.identity 1
  let point := X.restrict (constantOrdinal (m := 1) 0) x
  have collapse (side : Bool) : (constantTime 0 side).comp time = constantTime 0 side := rfl
  have vertex (side : Bool) : X.restrict (constantTime 0 side) point = X.restrict (constantOrdinal 0) x :=
    X.comp _ _ _
  have connection (side : Bool) : h.value (X.restrict (constantOrdinal 0) x) (constantTime 0 side) = h.value point time := by
    rw [← vertex side, ← collapse side]
    exact h.natural _ _ _
  let corner := constantOrdinal (m := 0) (n := n) 0
  have firstCorner : first.apply (X.restrict corner x) = first.apply x := first.natural corner x
  have nextCorner : next.apply (X.restrict corner x) = next.apply x := next.natural corner x
  exact (firstCorner.symm.trans (h.zero (X.restrict corner x)).symm).trans
    ((connection false).trans ((connection true).symm.trans ((h.one (X.restrict corner x)).trans nextCorner)))

private theorem zigzagIntoDiscrete {X : Simplicial.{u}} {T : Type u}
    {first next : Simplicial.Map X (Simplicial.constant T)} (z : Zigzag first next) : first = next := by
  induction z with
  | refl _ => rfl
  | forward h => exact homotopyIntoDiscrete h
  | backward h => exact (homotopyIntoDiscrete h).symm
  | trans _ _ left right => exact left.trans right

/-- An inverse of the actual completion is conservative on strict labels,
    including when the original source and target are not Kan. -/
theorem cancelDiscrete {X Y : Simplicial.{u}} {T : Type u} (p : Simplicial.Map X Y)
    (inverted : Inverse (evaluation.map p)) {first next : Simplicial.Map Y (Simplicial.constant T)}
    (agree : p.thenMap first = p.thenMap next) : first = next := by
  let K : KanComplex := ⟨Simplicial.constant T, ⟨discreteKan T⟩⟩
  let back := extend (K := K) (Simplicial.Map.identity (Simplicial.constant T))
  have checkedComp : category.thenDo (evaluation.map p) (evaluation.map first) =
      category.thenDo (evaluation.map p) (evaluation.map next) :=
    (evaluation.map_comp p first).symm.trans ((congrArg evaluation.map agree).trans (evaluation.map_comp p next))
  have full := homClass_eq_iff.mp (inverted.cancel_left checkedComp)
  have read (label : Simplicial.Map Y (Simplicial.constant T)) :
      ((unit Y).thenMap (SignatureSimplicialKanHomotopyCategory.completeMap label)).thenMap back = label := by
    rw [completeMap_reads]
    exact congrArg label.thenMap (extend_reads (K := K) (Simplicial.Map.identity _))
  exact zigzagIntoDiscrete ((read first) ▸ (read next) ▸ ((full.precompose (unit Y)).postcompose back))

/-- Labels on the source of a realized equivalence extend along the
    original map, with strict agreement before completion. -/
def extendDiscrete {X Y : Simplicial.{u}} {T : Type u} (p : Simplicial.Map X Y)
    (inverted : Inverse (evaluation.map p)) (label : Simplicial.Map X (Simplicial.constant T)) :
    {extension : Simplicial.Map Y (Simplicial.constant T) // p.thenMap extension = label} := by
  let K : KanComplex := ⟨Simplicial.constant T, ⟨discreteKan T⟩⟩
  let back : Simplicial.Map (complete Y).val (complete X).val := Classical.choose (Quotient.exists_rep inverted.inv)
  have named : homClass back = inverted.inv := Classical.choose_spec (Quotient.exists_rep inverted.inv)
  let entry := SignatureSimplicialKanHomotopyCategory.completeMap p
  let reading := extend (K := K) label
  have roundtrip : homClass (entry.thenMap back) = homClass (Simplicial.Map.identity (complete X).val) :=
    (congrArg (category.thenDo (evaluation.map p)) named).trans inverted.forward_inv
  have restored : (entry.thenMap back).thenMap reading = reading :=
    zigzagIntoDiscrete ((homClass_eq_iff.mp roundtrip).postcompose reading)
  refine ⟨(unit Y).thenMap (back.thenMap reading), ?_⟩
  exact (congrArg (fun m => m.thenMap (back.thenMap reading)) (completeMap_reads p).symm).trans
    ((congrArg (unit X).thenMap restored).trans (extend_reads (K := K) label))

variable {X Y : Simplicial.{u}} (p : Simplicial.Map X Y)

private def occupied (vertex : Y.grade 0) : Prop := ∃ source : X.grade 0, p.apply source = vertex

private theorem occupiedAlong (kan : SignatureSimplicialHorn.Kan p) (edge : Y.grade 1) (side : Bool)
    (old : occupied p (Y.restrict (constantTime 0 side) edge)) :
    occupied p (Y.restrict (constantTime 0 (!side)) edge) := by
  obtain ⟨source, covers⟩ := old
  let horn := endpointHorn side
  let top : Simplicial.Map (SignatureSimplicialHorn.domain horn) X :=
    ⟨fun _ => X.restrict (constantOrdinal 0) source, fun a _ => (X.comp a (constantOrdinal 0) source).symm⟩
  let bottom := sample edge
  have agrees : top.thenMap p = (SignatureSimplicialHorn.inclusion horn).thenMap bottom := by
    apply Simplicial.Map.ext
    intro n point
    have time := (endpoint_exact side point.val.down).mp point.property
    have comp : (constantOrdinal 0 : OrdinalMap n 0).comp (constantTime 0 side) = constantTime n side := rfl
    change p.apply (X.restrict (constantOrdinal 0) source) = Y.restrict point.val.down edge
    rw [p.natural, covers, Y.comp, comp]
    exact congrArg (fun a => Y.restrict a edge) time.symm
  let filled := kan horn ⟨top, bottom, agrees⟩
  exact ⟨filled.map.apply ⟨constantTime 0 (!side)⟩,
    congrArg (fun map => map.apply ⟨constantTime 0 (!side)⟩) filled.readsBottom⟩

private def firstEdge {n : Nat} (i : Fin (n+1)) : OrdinalMap 1 n where
  value k := if k = 0 then 0 else i
  mono := by
    intro j k order
    by_cases hk : k = 0
    · have hj : j = 0 := Fin.le_zero_iff.mp (hk ▸ order)
      simp [hj, hk]
    · by_cases hj : j = 0 <;> simp [hj, hk]

private theorem occupiedWithFirst (kan : SignatureSimplicialHorn.Kan p) {n : Nat} (x : Y.grade n) (i : Fin (n+1)) :
    occupied p (Y.restrict (constantOrdinal i) x) ↔ occupied p (Y.restrict (constantOrdinal 0) x) := by
  let edge := Y.restrict (firstEdge i) x
  have zero : Y.restrict (constantTime 0 false) edge = Y.restrict (constantOrdinal 0) x := by
    rw [Y.comp]
    rfl
  have one : Y.restrict (constantTime 0 true) edge = Y.restrict (constantOrdinal i) x := by
    rw [Y.comp]
    rfl
  exact ⟨fun later => zero ▸ occupiedAlong p kan edge true (one.symm ▸ later),
    fun earlier => one ▸ occupiedAlong p kan edge false (zero.symm ▸ earlier)⟩

private def occupiedLabel (kan : SignatureSimplicialHorn.Kan p) : Simplicial.Map Y (Simplicial.constant (ULift.{u} Prop)) where
  apply x := ⟨occupied p (Y.restrict (constantOrdinal 0) x)⟩
  natural a x := by
    apply congrArg ULift.up
    apply propext
    rw [Y.comp]
    exact occupiedWithFirst p kan x (a.value 0)

/-- An inverted Kan fibration over an arbitrary simplicial base is onto
    on vertices. Membership in its image is a strict discrete label
    because lifts across both endpoint horns transport a vertex lift. -/
theorem vertices_surjective (kan : SignatureSimplicialHorn.Kan p) (inverted : Inverse (evaluation.map p)) :
    Function.Surjective (p.apply (n := 0)) := by
  let full : Simplicial.Map Y (Simplicial.constant (ULift.{u} Prop)) := ⟨fun _ => ⟨True⟩, fun _ _ => rfl⟩
  have agree : p.thenMap (occupiedLabel p kan) = p.thenMap full := by
    apply Simplicial.Map.ext
    intro n point
    apply congrArg ULift.up
    apply propext
    exact ⟨fun _ => trivial, fun _ => ⟨X.restrict (constantOrdinal 0) point, p.natural _ _⟩⟩
  have all := cancelDiscrete p inverted agree
  intro y
  have holds : occupied p (Y.restrict (constantOrdinal 0) y) := by
    have equal : occupied p (Y.restrict (constantOrdinal 0) y) = True :=
      congrArg (fun f => (f.apply y).down) all
    exact equal ▸ True.intro
  have corner : (constantOrdinal 0 : OrdinalMap 0 0) = OrdinalMap.identity 0 := by
    apply SignatureSimplicialOrdinals.ext
    intro i
    exact Fin.ext (by omega)
  rw [corner, Y.ident] at holds
  exact holds

/-- The degree-zero ordinary boundary recognition test is unconditional,
    even when the base of the fibration is not fibrant. -/
def boundaryZero (kan : SignatureSimplicialHorn.Kan p) (inverted : Inverse (evaluation.map p)) :
    Lifts (SignatureBisimplicialSkeletalAttachment.boundaryInclusion 0) p := fun square => by
  let point := square.bottom.apply ⟨OrdinalMap.identity 0⟩
  let existsSource := vertices_surjective p kan inverted point
  let source := Classical.choose existsSource
  refine ⟨sample source, Simplicial.Map.ext fun b => (b.property (degreeZeroOrdinal b.val.down)).elim,
    Simplicial.Map.ext fun a => ?_⟩
  change p.apply (X.restrict a.down source) = square.bottom.apply a
  rw [p.natural, Classical.choose_spec existsSource]
  exact (square.bottom.natural a.down ⟨OrdinalMap.identity 0⟩).symm


private abbrev simplex := SignatureBisimplicialSkeletalAttachment.representable.{u}

private def firstVertex (n : Nat) : SignatureSimplicialBoundaryProduct.Subobject (simplex n) where
  holds point := point.down = constantOrdinal 0
  restrict a point initial := by
    change a.comp point.down = constantOrdinal 0
    rw [initial]
    rfl

private def firstContraction {d n : Nat} (point : OrdinalMap d n) (time : OrdinalMap d 1) : OrdinalMap d n where
  value i := if time.value i = 0 then 0 else point.value i
  mono := by
    intro i j order
    by_cases after : time.value j = 0
    · have before : time.value i = 0 := Fin.le_zero_iff.mp (after ▸ time.mono order)
      simp [before, after]
    · by_cases before : time.value i = 0
      · simp [before, after]
      · simpa [before, after] using point.mono order

/-- Contract a representable simplex from its first vertex to the identity. -/
def simplexHomotopy (n : Nat) : Simplicial.Homotopy
    (sample (X := simplex n) ⟨constantOrdinal 0⟩) (Simplicial.Map.identity (simplex n)) where
  value point time := ⟨firstContraction point.down time⟩
  zero _ := rfl
  one _ := rfl
  natural _ _ _ := rfl

private theorem firstContraction_fixes {d n : Nat} (point : (simplex n).grade d)
    (initial : (firstVertex n).holds point) (time : OrdinalMap d 1) :
    firstContraction point.down time = (constantOrdinal 0 : OrdinalMap d n) := by
  change point.down = constantOrdinal 0 at initial
  rw [initial]
  apply SignatureSimplicialOrdinals.ext
  intro _
  simp [firstContraction, constantOrdinal]

open SignatureSimplicialKanFibrationInversion (EndpointBoundary homotopyMap)
open SignatureSimplicialHomotopyCategory.Homotopy (postcompose)

/-- Extend a specified lift of the initial vertex to the entire simplex.
    The exact first vertex is protected during the ordinary endpoint-box lift. -/
theorem simplexFromFirst (kan : SignatureSimplicialHorn.Kan p) {n : Nat} (simplexY : Y.grade n)
    (x : X.grade 0) (covers : p.apply x = Y.restrict (constantOrdinal 0) simplexY) :
    ∃ x' : X.grade n, p.apply x' = simplexY ∧ X.restrict (constantOrdinal 0) x' = x := by
  let Ymap := sample simplexY
  let cap : Simplicial.Map (simplex n) X :=
    ⟨fun _ => X.restrict (constantOrdinal 0) x, fun a _ => (X.comp a (constantOrdinal 0) x).symm⟩
  let request : EndpointBoundary p (firstVertex n) false :=
    { base := homotopyMap (postcompose (simplexHomotopy n) Ymap)
      cap := cap
      wall := ⟨fun _ => X.restrict (constantOrdinal 0) x, fun a _ => (X.comp a (constantOrdinal 0) x).symm⟩
      agrees := fun _ => rfl
      capProject := fun point => by
        change p.apply (X.restrict (constantOrdinal 0) x) = Y.restrict (firstContraction point.down (constantTime _ false)) simplexY
        rw [p.natural, covers, Y.comp]
        rfl
      wallProject := fun point time => by
        change p.apply (X.restrict (constantOrdinal 0) x) = Y.restrict (firstContraction point.val.down time) simplexY
        rw [p.natural, covers, Y.comp, firstContraction_fixes point.val point.property]
        rfl }
  let lift := request.lift kan
  let upper : Simplicial.Map (simplex n) X :=
    ⟨fun point => lift.line.apply (point, ⟨constantTime _ true⟩),
      fun a point => lift.line.natural a (point, ⟨constantTime _ true⟩)⟩
  let generator : (simplex n).grade n := ⟨OrdinalMap.identity n⟩
  let vertex : (firstVertex n).domain.grade 0 := ⟨⟨constantOrdinal 0⟩, rfl⟩
  have over : p.apply (upper.apply generator) = simplexY :=
    (congrArg (fun map => map.apply (generator, ⟨constantTime n true⟩)) lift.project).trans (Y.ident simplexY)
  have name : X.restrict (constantOrdinal 0) (upper.apply generator) = x := by
    refine ((upper.natural (constantOrdinal 0) generator).symm.trans (lift.readsWall vertex (constantTime 0 true))).trans ?_
    have initial : (constantOrdinal 0 : OrdinalMap 0 0) = OrdinalMap.identity 0 := by
      apply SignatureSimplicialOrdinals.ext
      intro i
      exact Fin.ext (by omega)
    change X.restrict (constantOrdinal 0) x = x
    rw [initial, X.ident]
  exact ⟨upper.apply generator, over, name⟩

/-- Inversion under the actual Kan completion forces degreewise surjectivity
    of the original Kan fibration over any simplicial base. -/
theorem simplices_surjective (kan : SignatureSimplicialHorn.Kan p) (inverted : Inverse (evaluation.map p))
    (n : Nat) : Function.Surjective (p.apply (n := n)) := by
  intro y
  obtain ⟨x, covers⟩ := vertices_surjective p kan inverted (Y.restrict (constantOrdinal 0) y)
  obtain ⟨x', over, _⟩ := simplexFromFirst p kan y x covers
  exact ⟨x', over⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialZeroBoundary
