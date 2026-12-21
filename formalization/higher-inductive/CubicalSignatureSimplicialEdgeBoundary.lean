import CubicalSignatureSimplicialLiteralPaths
import SyntacticCwFHammockComponentActions

namespace NatCubical.Glue.Sections.SignatureSimplicialEdgeBoundary

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureBisimplicialSkeletalAttachment (boundary boundaryInclusion)
open SignatureBisimplicialSkeletalAttachment renaming representable → delta
open SignatureSimplicialFiltrationLifting (Square Filler)
open SignatureSimplicialMappingObject (sample)
open SignatureSimplicialLiteralPaths
  (boundaryOneEndpoint boundaryOne_constant boundaryOneSide boundaryOne_time boundaryOneSide_restrict boundaryOneSide_name)
open SignatureSimplicialZeroBoundary (constantOrdinal)
open SignatureSimplicialTrivialExtension (Trivial)
open SyntacticCwF.Hammock.Components (classOf edgeOfEqualInKan)

universe u
noncomputable section

variable {S : Simplicial.{u}} (wall : Simplicial.Map (boundary.{u} 1) S)

def square : Square (boundaryInclusion 1) (Simplicial.point S) :=
  ⟨wall, Simplicial.point _, rfl⟩

abbrev vertex (side : Bool) : S.grade 0 := wall.apply (boundaryOneEndpoint (n := 0) side)

private theorem boundaryFromVertex {n : Nat} (q : (boundary.{u} 1).grade n) (side : Bool)
    (atSide : q.val.down = constantTime n side) :
    (boundary 1).restrict (constantOrdinal 0) (boundaryOneEndpoint (n := 0) side) = q :=
  Subtype.ext (congrArg ULift.up atSide.symm)

/-- A boundary in a Kan complex fills if and only if its two
    prescribed vertices belong to the same original component. -/
theorem fillable_iff_components (kan : SignatureSimplicialHorn.Kan (Simplicial.point S)) :
    Nonempty (Filler (square wall)) ↔ classOf (vertex wall false) = classOf (vertex wall true) := by
  constructor
  · rintro ⟨lift⟩
    let index : (delta 1).grade 1 := ⟨OrdinalMap.identity 1⟩
    have reads (side : Bool) :
        S.restrict (constantTime 0 side) (lift.map.apply index) = vertex wall side :=
      (lift.map.natural (constantTime 0 side) index).symm.trans
        (congrArg (fun m => m.apply (boundaryOneEndpoint (n := 0) side)) lift.readsTop)
    exact Quot.sound ⟨lift.map.apply index, reads false, reads true⟩
  · intro same
    obtain ⟨edge, lower, upper⟩ := edgeOfEqualInKan kan same
    have reads (side : Bool) : S.restrict (constantTime 0 side) edge = vertex wall side := by
      cases side
      · exact lower
      · exact upper
    refine ⟨⟨sample edge, ?_, rfl⟩⟩
    apply Simplicial.Map.ext
    intro n q
    obtain ⟨side, exactTime⟩ := boundaryOne_constant q
    have name := boundaryFromVertex q side exactTime
    change S.restrict q.val.down edge = wall.apply q
    exact (congrArg (fun t => S.restrict t edge) exactTime).trans
      (((S.comp (constantOrdinal 0) (constantTime 0 side) edge).symm.trans
        (congrArg (S.restrict (constantOrdinal 0)) (reads side))).trans
        (((wall.natural (constantOrdinal 0) (boundaryOneEndpoint side)).symm).trans (congrArg wall.apply name)))

private def chooseEndpoint {S : Simplicial.{u}} (a b : Simplicial.Map Simplicial.Point S) (side : Bool) :
    Simplicial.Map Simplicial.Point S := if side then b else a

private def endpointWall {S : Simplicial.{u}} (a b : Simplicial.Map Simplicial.Point S) :
    Simplicial.Map (boundary.{u} 1) S where
  apply q := (chooseEndpoint a b (boundaryOneSide q)).apply PUnit.unit
  natural s q :=
    (congrArg (fun i => (chooseEndpoint a b i).apply PUnit.unit) (boundaryOneSide_restrict s q)).trans
      ((chooseEndpoint a b (boundaryOneSide q)).natural s PUnit.unit)

private def motionSimplex {T : Simplicial.{u}} {a b : Simplicial.Map Simplicial.Point T}
    (h : Simplicial.Homotopy a b) : Simplicial.Map (delta 1) T :=
  ⟨fun q => h.value PUnit.unit q.down, fun shape q => h.natural shape PUnit.unit q.down⟩

/-- Lift a named point homotopy under a trivial fibration while
    prescribing both endpoint lifts. The entire clock is read back. -/
def liftPointMotion {S T : Simplicial.{u}} (p : Simplicial.Map S T) (trivial : Trivial p)
    {a b : Simplicial.Map Simplicial.Point S} {c e : Simplicial.Map Simplicial.Point T}
    (h : Simplicial.Homotopy c e) (lower : a.thenMap p = c) (upper : b.thenMap p = e) :
    { lift : Simplicial.Homotopy a b // ∀ {n} (time : OrdinalMap n 1),
        p.apply (lift.value PUnit.unit time) = h.value PUnit.unit time } := by
  let request : Square (boundaryInclusion 1) p :=
    ⟨endpointWall a b, motionSimplex h, by
      apply Simplicial.Map.ext
      intro n q
      have exactTime := boundaryOne_time q
      change p.apply ((chooseEndpoint a b (boundaryOneSide q)).apply PUnit.unit) = h.value PUnit.unit q.val.down
      rw [exactTime]
      cases boundaryOneSide q with
      | false => exact (congrArg (fun m => m.apply PUnit.unit (n := n)) lower).trans (h.zero PUnit.unit).symm
      | true => exact (congrArg (fun m => m.apply PUnit.unit (n := n)) upper).trans (h.one PUnit.unit).symm⟩
  let filled := trivial (boundaryInclusion 1) (fun _ _ _ same => Subtype.ext same) request
  have reads {n : Nat} (side : Bool) : filled.map.apply (⟨constantTime n side⟩ : (delta 1).grade n) =
      (chooseEndpoint a b side).apply PUnit.unit :=
    (congrArg (fun m => m.apply (boundaryOneEndpoint (n := n) side)) filled.readsTop).trans
      (congrArg (fun i => (chooseEndpoint a b i).apply PUnit.unit) (boundaryOneSide_name side))
  exact ⟨⟨fun _ time => filled.map.apply ⟨time⟩, fun _ => reads false, fun _ => reads true,
    fun shape _ time => filled.map.natural shape ⟨time⟩⟩,
    fun time => congrArg (fun m => m.apply ⟨time⟩) filled.readsBottom⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialEdgeBoundary
