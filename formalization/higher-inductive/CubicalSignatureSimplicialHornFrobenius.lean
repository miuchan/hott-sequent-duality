import CubicalSignatureSimplicialKanFibrationInversion

namespace NatCubical.Glue.Sections.SignatureSimplicialHornFrobenius

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialFiltrationLifting (Square Lifts)
open SignatureSimplicialKanFibrationInversion (EndpointBoundary homotopyMap)
open SignatureSimplicialHomotopyCategory.Homotopy (precompose postcompose)
open SignatureSimplicialMappingObject (product)
open SignatureSimplicialHorn (Shape)

universe u

noncomputable section

private abbrev simplex := SignatureBisimplicialSkeletalAttachment.representable.{u}

variable {D E B T : Simplicial.{u}}

/-- The exact inverse image of a simplicial subobject. -/
def inverseImage (q : Simplicial.Map E D) (A : Subobject D) : Subobject E where
  holds x := A.holds (q.apply x)
  restrict a x within := (q.natural a x).symm ▸ A.restrict a (q.apply x) within

/-- Two directed simplicial homotopies with common upper endpoint, both
    preserving the subobject. The lower endpoint of the first lands in it. -/
structure RelativeCollapse (A : Subobject D) where
  landing : Simplicial.Map D D
  pivot : Simplicial.Map D D
  landsInside : ∀ {d} (point : D.grade d), A.holds (landing.apply point)
  inward : Simplicial.Homotopy (Simplicial.Map.identity D) pivot
  outward : Simplicial.Homotopy landing pivot
  inwardKeeps : ∀ {d} (point : A.domain.grade d) (time : OrdinalMap d 1), A.holds (inward.value point.val time)
  outwardKeeps : ∀ {d} (point : A.domain.grade d) (time : OrdinalMap d 1), A.holds (outward.value point.val time)

private def atSide (line : Simplicial.Map (product D (simplex 1)) E) (side : Bool) : Simplicial.Map D E :=
  ⟨fun point => line.apply (point, ⟨constantTime _ side⟩), fun a point => line.natural a (point, ⟨constantTime _ side⟩)⟩

private def empty (D : Simplicial.{u}) : Subobject D := ⟨fun _ => False, fun _ _ no => no⟩

private def capOnly {q : Simplicial.Map E B} {side : Bool}
    (base : Simplicial.Map (product D (simplex 1)) B) (cap : Simplicial.Map D E)
    (reads : ∀ {d} (point : D.grade d), q.apply (cap.apply point) = base.apply (point, ⟨constantTime d side⟩)) :
    EndpointBoundary q (empty D) side where
  base := base
  cap := cap
  wall := ⟨fun point => point.1.property.elim, fun _ point => point.1.property.elim⟩
  agrees point := point.property.elim
  capProject := reads
  wallProject point _ := point.property.elim

namespace RelativeCollapse

variable {A : Subobject D} (collapse : RelativeCollapse A)

/-- Lift both paths through the common intermediate map along the original
    Kan map. The exact inverse image is invariant by the projected paths. -/
def baseChange (q : Simplicial.Map E D) (kan : SignatureSimplicialHorn.Kan q) : RelativeCollapse (inverseImage q A) := by
  let firstRequest : EndpointBoundary q (empty E) false :=
    capOnly (homotopyMap (precompose collapse.inward q)) (Simplicial.Map.identity E)
      (fun point => (collapse.inward.zero (q.apply point)).symm)
  let first := firstRequest.lift kan
  let middle := atSide first.line true
  have firstRead {d : Nat} (point : E.grade d) (time : OrdinalMap d 1) :
      q.apply (first.line.apply (point, ⟨time⟩)) = collapse.inward.value (q.apply point) time :=
    congrArg (fun map : Simplicial.Map (product E (simplex 1)) D => map.apply (point, ⟨time⟩)) first.project
  let nextRequest : EndpointBoundary q (empty E) true := capOnly (homotopyMap (precompose collapse.outward q)) middle
    (fun point => (firstRead point (constantTime _ true)).trans
      ((collapse.inward.one (q.apply point)).trans (collapse.outward.one (q.apply point)).symm))
  let next := nextRequest.lift kan
  have nextRead {d : Nat} (point : E.grade d) (time : OrdinalMap d 1) :
      q.apply (next.line.apply (point, ⟨time⟩)) = collapse.outward.value (q.apply point) time :=
    congrArg (fun map : Simplicial.Map (product E (simplex 1)) D => map.apply (point, ⟨time⟩)) next.project
  refine
    { landing := atSide next.line false
      pivot := middle
      landsInside := fun point => ?_
      inward := ⟨fun point time => first.line.apply (point, ⟨time⟩), first.readsCap, fun _ => rfl,
        fun a point time => first.line.natural a (point, ⟨time⟩)⟩
      outward := ⟨fun point time => next.line.apply (point, ⟨time⟩), fun _ => rfl, next.readsCap,
        fun a point time => next.line.natural a (point, ⟨time⟩)⟩
      inwardKeeps := fun point time => ?_
      outwardKeeps := fun point time => ?_ }
  · change A.holds (q.apply (next.line.apply (point, ⟨constantTime _ false⟩)))
    rw [nextRead, collapse.outward.zero]
    exact collapse.landsInside (q.apply point)
  · change A.holds (q.apply (first.line.apply (point.val, ⟨time⟩)))
    rw [firstRead]
    exact collapse.inwardKeeps ⟨q.apply point.val, point.property⟩ time
  · change A.holds (q.apply (next.line.apply (point.val, ⟨time⟩)))
    rw [nextRead]
    exact collapse.outwardKeeps ⟨q.apply point.val, point.property⟩ time

private def wallMap (top : Simplicial.Map A.domain E) {a b : Simplicial.Map D D}
    (motion : Simplicial.Homotopy a b)
    (keeps : ∀ {d} (point : A.domain.grade d) (time : OrdinalMap d 1), A.holds (motion.value point.val time)) :
    Simplicial.Map (product A.domain (simplex 1)) E :=
  ⟨fun point => top.apply ⟨motion.value point.1.val point.2.down, keeps point.1 point.2.down⟩,
    fun a point => (congrArg top.apply (Subtype.ext (motion.natural a point.1.val point.2.down))).trans (top.natural a _)⟩

/-- Extend a square by following the two actual motions and protecting the
    original wall. This yields lifts against all Kan maps, with arbitrary base. -/
def lifts (p : Simplicial.Map E T) (kan : SignatureSimplicialHorn.Kan p) : Lifts A.include_ p := fun square => by
  let sectionAtStart : Simplicial.Map D A.domain :=
    ⟨fun point => ⟨collapse.landing.apply point, collapse.landsInside point⟩,
      fun a point => Subtype.ext (collapse.landing.natural a point)⟩
  let outward := wallMap square.top collapse.outward collapse.outwardKeeps
  let inward := wallMap square.top collapse.inward collapse.inwardKeeps
  let startRequest : EndpointBoundary p A false :=
    { base := homotopyMap (postcompose collapse.outward square.bottom)
      cap := sectionAtStart.thenMap square.top
      wall := outward
      agrees := fun point => congrArg square.top.apply (Subtype.ext (collapse.outward.zero point.val))
      capProject := fun point =>
        (congrArg (fun map => map.apply (sectionAtStart.apply point)) square.commutes).trans
          (congrArg square.bottom.apply (collapse.outward.zero point)).symm
      wallProject := fun point time => congrArg (fun map => map.apply
        ⟨collapse.outward.value point.val time, collapse.outwardKeeps point time⟩) square.commutes }
  let start := startRequest.lift kan
  let finalRequest : EndpointBoundary p A true :=
    { base := homotopyMap (postcompose collapse.inward square.bottom)
      cap := atSide start.line true
      wall := inward
      agrees := fun point => by
        have equal : collapse.inward.value point.val (constantTime _ true) = collapse.outward.value point.val (constantTime _ true) :=
          (collapse.inward.one point.val).trans (collapse.outward.one point.val).symm
        exact (congrArg square.top.apply (Subtype.ext equal)).trans (start.readsWall point (constantTime _ true)).symm
      capProject := fun point =>
        (congrArg (fun map => map.apply (point, ⟨constantTime _ true⟩)) start.project).trans
          (congrArg square.bottom.apply ((collapse.outward.one point).trans (collapse.inward.one point).symm))
      wallProject := fun point time => congrArg (fun map => map.apply
        ⟨collapse.inward.value point.val time, collapse.inwardKeeps point time⟩) square.commutes }
  let final := finalRequest.lift kan
  exact ⟨atSide final.line false,
    Simplicial.Map.ext fun point => (final.readsWall point (constantTime _ false)).trans
      (congrArg square.top.apply (Subtype.ext (collapse.inward.zero point.val))),
    Simplicial.Map.ext fun point => (congrArg (fun map => map.apply (point, ⟨constantTime _ false⟩)) final.project).trans
      (congrArg square.bottom.apply (collapse.inward.zero point))⟩

end RelativeCollapse

private def clipped {m n : Nat} (centre : Fin (n+1)) (point : OrdinalMap m n) : OrdinalMap m n where
  value j := ⟨max centre.val (point.value j).val, Nat.max_lt.mpr ⟨centre.isLt, (point.value j).isLt⟩⟩
  mono le := Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (point.mono le) (Nat.le_max_right _ _)⟩

private def move {m n : Nat} (atCentre : Bool) (centre : Fin (n+1)) (point : OrdinalMap m n)
    (time : OrdinalMap m 1) : OrdinalMap m n where
  value j := if time.value j = 0 then (if atCentre then centre else point.value j) else (clipped centre point).value j
  mono := by
    intro i j ordered
    by_cases later : time.value j = 0
    · have earlier := Fin.le_zero_iff.mp (later ▸ time.mono ordered)
      cases atCentre <;> simp [later, earlier, point.mono ordered]
    · by_cases earlier : time.value i = 0
      · cases atCentre with
        | false =>
          have reaches : point.value i ≤ (clipped centre point).value j :=
            Nat.le_trans (point.mono ordered) (Nat.le_max_right centre.val (point.value j).val)
          simpa [later, earlier] using reaches
        | true =>
          have reaches : centre ≤ (clipped centre point).value j := Nat.le_max_left centre.val (point.value j).val
          simpa [later, earlier] using reaches
      · simpa [later, earlier] using (clipped centre point).mono ordered

private theorem move_inside (horn : Shape) {m : Nat} (point : OrdinalMap m horn.dim) (time : OrdinalMap m 1)
    (atCentre : Bool) (inside : SignatureSimplicialHorn.inHorn horn point) :
    SignatureSimplicialHorn.inHorn horn (move atCentre horn.missing point time) := by
  obtain ⟨face, present, avoids⟩ := inside
  refine ⟨face, present, fun j => ?_⟩
  have centre : horn.missing ≠ face := present.symm
  by_cases zero : time.value j = 0
  · cases atCentre <;> simp [move, zero, avoids j, centre]
  · change (if time.value j = 0 then _ else (clipped horn.missing point).value j) ≠ face
    rw [ite_eq_right zero]
    rcases Nat.le_total (point.value j).val horn.missing.val with before | after
    · intro same
      exact centre ((Fin.ext (Nat.max_eq_left before)).symm.trans same)
    · intro same
      exact avoids j ((Fin.ext (Nat.max_eq_right after)).symm.trans same)

private def constantAt {d n : Nat} (i : Fin (n+1)) : OrdinalMap d n := ⟨fun _ => i, fun _ => Nat.le_refl _⟩

private theorem centre_inside (horn : Shape) (d : Nat) :
    SignatureSimplicialHorn.inHorn horn (constantAt (d := d) horn.missing) := by
  let other : Fin (horn.size+2) := if horn.missing = 0 then 1 else 0
  have distinct : other ≠ horn.missing := by
    by_cases zero : horn.missing = 0
    · simp [other, zero]
    · simpa [other, zero] using Ne.symm zero
  exact ⟨other, distinct, fun _ => distinct.symm⟩

/-- Clipping coordinates toward the missing vertex gives the two directed
    paths for every horn. Both paths preserve the actual omitted face. -/
def hornCollapse (horn : Shape) : RelativeCollapse (SignatureSimplicialHorn.subobject.{u} horn) where
  landing := ⟨fun _ => ⟨constantAt horn.missing⟩, fun _ _ => rfl⟩
  pivot := ⟨fun point => ⟨clipped horn.missing point.down⟩, fun _ _ => rfl⟩
  landsInside _ := centre_inside horn _
  inward := ⟨fun point time => ⟨move false horn.missing point.down time⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  outward := ⟨fun point time => ⟨move true horn.missing point.down time⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  inwardKeeps point time := move_inside horn point.val.down time false point.property
  outwardKeeps point time := move_inside horn point.val.down time true point.property

/-- Pulling a generating horn inclusion back along an arbitrary Kan map
    gives a map with the original left lifting property against all Kan maps. -/
def pullbackHornLifts (horn : Shape) (q : Simplicial.Map E (SignatureSimplicialHorn.simplex horn))
    (qKan : SignatureSimplicialHorn.Kan q) (test : Simplicial.Map B T) (testKan : SignatureSimplicialHorn.Kan test) :
    Lifts (inverseImage q (SignatureSimplicialHorn.subobject horn)).include_ test :=
  ((hornCollapse horn).baseChange q qKan).lifts test testKan

end
end NatCubical.Glue.Sections.SignatureSimplicialHornFrobenius
