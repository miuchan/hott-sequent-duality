import CubicalSignatureSimplicialFibreLiftIndependence

namespace NatCubical.Glue.Sections.SignatureSimplicialMovingFibreCap

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialMappingObject (product)
open SignatureSimplicialDependentSections (pullback)
open SignatureSimplicialFibreLiftIndependence (Lift endpoint)
open SignatureSimplicialKanFibrationInversion (EndpointBoundary)

universe u
noncomputable section

local notation "Δ¹" => SignatureBisimplicialSkeletalAttachment.representable 1

variable {D E B : Simplicial.{u}} {p : Simplicial.Map E B}
  {base : Simplicial.Map (product D Δ¹) B} {left right : Simplicial.Map D E}
  (point : Simplicial.Map Simplicial.Point B)
  (upper : ∀ {n} (x : D.grade n), base.apply (x, ⟨constantTime n true⟩) = point.apply PUnit.unit)
  (first : Lift (p := p) base left) (next : Lift (p := p) base right)
  (cap : Simplicial.Homotopy left right)
  (cap_over : ∀ {n} (x : D.grade n) (time : OrdinalMap n 1),
    p.apply (cap.value x time) = base.apply (x, ⟨constantTime n false⟩))

private def wall : Subobject (product D Δ¹) where
  holds x := ∃ side, x.2.down = constantTime _ side
  restrict a _ := fun ⟨side, reads⟩ => ⟨side, congrArg a.comp reads⟩

private def side {n : Nat} (x : (wall (D := D)).domain.grade n) : Bool := Classical.choose x.property

private theorem side_exact {n : Nat} (x : (wall (D := D)).domain.grade n) :
    x.val.2.down = constantTime n (side x) :=
  Classical.choose_spec x.property

private theorem side_unique {n : Nat} (x : (wall (D := D)).domain.grade n) {b : Bool}
    (eq : x.val.2.down = constantTime n b) : side x = b := by
  have same := congrArg (fun a : OrdinalMap n 1 => a.value 0) ((side_exact x).symm.trans eq)
  cases current : side x <;> cases b <;> simp [current, constantTime] at same ⊢

private def walls : Simplicial.Map (product (wall (D := D)).domain Δ¹) E where
  apply x := if side x.1 then next.line.apply (x.1.val.1, x.2) else first.line.apply (x.1.val.1, x.2)
  natural a x := by
    have reads := side_unique ((wall (D := D)).domain.restrict a x.1) (congrArg a.comp (side_exact x.1))
    change (if side ((wall (D := D)).domain.restrict a x.1) then
        next.line.apply (D.restrict a x.1.val.1, Δ¹.restrict a x.2)
      else first.line.apply (D.restrict a x.1.val.1, Δ¹.restrict a x.2)) = _
    rw [reads]
    cases sign : side x.1
    · exact first.line.natural a (x.1.val.1, x.2)
    · exact next.line.natural a (x.1.val.1, x.2)

private def square : EndpointBoundary p (wall (D := D)) false where
  base := ⟨fun x => base.apply (x.1.1, x.2), fun a x => base.natural a (x.1.1, x.2)⟩
  cap := ⟨fun x => cap.value x.1 x.2.down, fun a x => cap.natural a x.1 x.2.down⟩
  wall := walls first next
  agrees x := by
    change (if side x then next.line.apply (x.val.1, ⟨constantTime _ false⟩)
      else first.line.apply (x.val.1, ⟨constantTime _ false⟩)) = cap.value x.val.1 x.val.2.down
    rw [side_exact x]
    cases side x
    · exact (first.lower x.val.1).trans (cap.zero x.val.1).symm
    · exact (next.lower x.val.1).trans (cap.one x.val.1).symm
  capProject x := cap_over x.1 x.2.down
  wallProject x time := by
    change p.apply (if side x then next.line.apply (x.val.1, ⟨time⟩)
      else first.line.apply (x.val.1, ⟨time⟩)) = base.apply (x.val.1, ⟨time⟩)
    cases side x
    · exact congrArg (fun map => map.apply (x.val.1, ⟨time⟩)) first.project
    · exact congrArg (fun map => map.apply (x.val.1, ⟨time⟩)) next.project

/-- Two lifts of the same whole base motion may start at different
    caps. If those caps are joined over the unchanged lower base,
    their upper endpoints are joined inside the exact named fibre. -/
def endpointHomotopy (kan : SignatureSimplicialHorn.Kan p) :
    Simplicial.Homotopy (endpoint point upper first) (endpoint point upper next) := by
  let filled := (square first next cap cap_over).lift kan
  refine
    { value := fun x time => ⟨(filled.line.apply ((x, ⟨time⟩), ⟨constantTime _ true⟩), PUnit.unit),
        (congrArg (fun map => map.apply ((x, ⟨time⟩), ⟨constantTime _ true⟩)) filled.project).trans (upper x)⟩
      zero := ?_
      one := ?_
      natural := fun a x time => Subtype.ext (Prod.ext (filled.line.natural a ((x, ⟨time⟩), ⟨constantTime _ true⟩)) rfl) }
  · intro n x
    let lower : (wall (D := D)).domain.grade n := ⟨(x, ⟨constantTime n false⟩), ⟨false, rfl⟩⟩
    have read := filled.readsWall lower (constantTime n true)
    change filled.line.apply (lower.val, ⟨constantTime n true⟩) =
      (if side lower then next.line.apply (x, ⟨constantTime n true⟩) else first.line.apply (x, ⟨constantTime n true⟩)) at read
    rw [side_unique lower (b := false) rfl] at read
    exact Subtype.ext (Prod.ext read rfl)
  · intro n x
    let higher : (wall (D := D)).domain.grade n := ⟨(x, ⟨constantTime n true⟩), ⟨true, rfl⟩⟩
    have read := filled.readsWall higher (constantTime n true)
    change filled.line.apply (higher.val, ⟨constantTime n true⟩) =
      (if side higher then next.line.apply (x, ⟨constantTime n true⟩) else first.line.apply (x, ⟨constantTime n true⟩)) at read
    rw [side_unique higher (b := true) rfl] at read
    exact Subtype.ext (Prod.ext read rfl)

end
end NatCubical.Glue.Sections.SignatureSimplicialMovingFibreCap
