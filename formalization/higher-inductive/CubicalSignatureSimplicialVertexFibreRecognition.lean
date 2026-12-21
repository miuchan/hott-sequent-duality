import CubicalSignatureSimplicialZeroBoundary
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureSimplicialVertexFibreRecognition

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Lifts Square Filler)
open SignatureSimplicialMappingObject (product productMap)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureBisimplicialSkeletalAttachment (boundary boundaryInclusion)
open SignatureSimplicialKanFibrationInversion (EndpointBoundary homotopyMap liftsOfInverse)
open SignatureSimplicialHomotopyCategory.Homotopy (postcompose)
open SignatureSimplicialKanHomotopyCategory (KanComplex)
open SignatureSimplicialKanRealization (evaluation BoundaryReflection)
open SignatureSimplicialZeroBoundary (constantOrdinal discreteKan simplexHomotopy)

universe u

noncomputable section

private abbrev simplex := SignatureBisimplicialSkeletalAttachment.representable.{u}

variable {X Y : Simplicial.{u}} (p : Simplicial.Map X Y)

/-- The literal simplicial fibre over a vertex and its degeneracies. -/
def vertexFibre (y : Y.grade 0) : Subobject X where
  holds x := p.apply x = Y.restrict (constantOrdinal 0) y
  restrict a x hx := by
    rw [p.natural, hx, Y.comp]
    rfl

/-- Pulling a Kan fibration back to a vertex retains Kan fillings. -/
def vertexFibreKan (kan : SignatureSimplicialHorn.Kan p) (y : Y.grade 0) :
    SignatureSimplicialHorn.Kan (Simplicial.point (vertexFibre p y).domain) := fun horn square => by
  let fibre := vertexFibre p y
  let constantBase : Simplicial.Map (SignatureSimplicialHorn.simplex horn) Y :=
    ⟨fun _ => Y.restrict (constantOrdinal 0) y, fun a _ => (Y.comp a (constantOrdinal 0) y).symm⟩
  let top := square.top.thenMap fibre.include_
  let filled := kan horn (⟨top, constantBase, Simplicial.Map.ext fun point => (square.top.apply point).property⟩ :
    Square (SignatureSimplicialHorn.inclusion horn) p)
  have inFibre {d : Nat} (point : (SignatureSimplicialHorn.simplex horn).grade d) :
      fibre.holds (filled.map.apply point) :=
    congrArg (fun read : Simplicial.Map (SignatureSimplicialHorn.simplex horn) Y => read.apply point) filled.readsBottom
  let map : Simplicial.Map (SignatureSimplicialHorn.simplex horn) fibre.domain :=
    ⟨fun point => ⟨filled.map.apply point, inFibre point⟩,
      fun a point => Subtype.ext (filled.map.natural a point)⟩
  exact ⟨map, Simplicial.Map.ext fun point => Subtype.ext (congrArg (fun read => read.apply point) filled.readsTop),
    Simplicial.Map.ext fun _ => (show (_ : PUnit) = _ from Subsingleton.elim _ _)⟩

private def empty (D : Simplicial.{u}) : Subobject D := ⟨fun _ => False, fun _ _ no => no⟩

private def readEndpoint {D E : Simplicial.{u}} (line : Simplicial.Map (product D (simplex 1)) E) (side : Bool) :
    Simplicial.Map D E :=
  ⟨fun point => line.apply (point, ⟨constantTime _ side⟩),
    fun a point => line.natural a (point, ⟨constantTime _ side⟩)⟩

private def boundaryWalls (n : Nat) : Subobject (simplex n) where
  holds point := ¬ Function.Surjective point.down.value
  restrict a point old := ((boundary n).restrict a ⟨point, old⟩).property

/-- A chosen contraction of the base of the square to a literal vertex.
    The time parameter runs from the vertex to the original base map. -/
structure VertexMotion {D : Simplicial.{u}} (walls : Subobject D) (square : Square walls.include_ p) where
  vertex : Y.grade 0
  base : Simplicial.Map (product D (simplex 1)) Y
  atStart : ∀ {d} (point : D.grade d),
    base.apply (point, ⟨constantTime d false⟩) = Y.restrict (constantOrdinal 0) vertex
  atEnd : ∀ {d} (point : D.grade d),
    base.apply (point, ⟨constantTime d true⟩) = square.bottom.apply point

section Transport

variable {D : Simplicial.{u}} {walls : Subobject D} {square : Square walls.include_ p}
  (motion : VertexMotion p walls square)

private abbrev boundaryBase :=
  (productMap walls.include_ (Simplicial.Map.identity _)).thenMap motion.base

/-- A lift on the boundary cylinder, retaining the initially prescribed
    boundary at the nonconstant end. -/
structure BoundaryTrack where
  line : Simplicial.Map (product walls.domain (simplex 1)) X
  project : line.thenMap p = boundaryBase p motion
  readsTop : ∀ {d} (x : walls.domain.grade d), line.apply (x, ⟨constantTime d true⟩) = square.top.apply x

/-- Lift the base contraction on the actual boundary. The filling problem
    over the first vertex refers to this entire chosen lift. -/
def trackBoundary (kan : SignatureSimplicialHorn.Kan p) : BoundaryTrack p motion := by
  let request : EndpointBoundary p (empty walls.domain) true :=
    { base := boundaryBase p motion
      cap := square.top
      wall := ⟨fun point => point.1.property.elim, fun _ point => point.1.property.elim⟩
      agrees := fun point => point.property.elim
      capProject := fun point =>
        (congrArg (fun map => map.apply point) square.commutes).trans (motion.atEnd point.val).symm
      wallProject := fun point _ => point.property.elim }
  let down := request.lift kan
  exact ⟨down.line, down.project, down.readsCap⟩

variable (track : BoundaryTrack p motion)

private abbrev atVertex := vertexFibre p motion.vertex

private theorem lowerHolds {d : Nat} (point : walls.domain.grade d) :
    (atVertex p motion).holds ((readEndpoint track.line false).apply point) :=
  (congrArg (fun map : Simplicial.Map (product walls.domain (simplex 1)) Y =>
    map.apply (point, ⟨constantTime _ false⟩)) track.project).trans (motion.atStart point.val)

/-- Read the lower end as a literal map into the fibre. -/
def transportedBoundary : Simplicial.Map walls.domain (atVertex p motion).domain :=
  ⟨fun point => ⟨(readEndpoint track.line false).apply point, lowerHolds p motion track point⟩,
    fun a point => Subtype.ext ((readEndpoint track.line false).natural a point)⟩

def transportedSquare : Square walls.include_ (Simplicial.point (atVertex p motion).domain) :=
  ⟨transportedBoundary p motion track, Simplicial.point D, rfl⟩

/-- Extend a filler at the stationary end across the original motion
    while keeping the entire lifted wall fixed. -/
def restoreFiller (kan : SignatureSimplicialHorn.Kan p) (filled : Filler (transportedSquare p motion track)) :
    Filler square := by
  let request : EndpointBoundary p walls false :=
    { base := motion.base
      cap := filled.map.thenMap (atVertex p motion).include_
      wall := track.line
      agrees := fun point => (congrArg (fun map => (map.apply point).val) filled.readsTop).symm
      capProject := fun point => (filled.map.apply point).property.trans (motion.atStart point).symm
      wallProject := fun point time => congrArg (fun map => map.apply (point, ⟨time⟩)) track.project }
  let lift := request.lift kan
  refine ⟨readEndpoint lift.line true, Simplicial.Map.ext fun point => ?_, Simplicial.Map.ext fun point => ?_⟩
  · exact (lift.readsWall point (constantTime _ true)).trans (track.readsTop point)
  · exact (congrArg (fun map => map.apply (point, ⟨constantTime _ true⟩)) lift.project).trans (motion.atEnd point)

/-- Conversely, an original filler extends back along the same fixed
    boundary track and produces a filler in the literal vertex fibre. -/
def transportFiller (kan : SignatureSimplicialHorn.Kan p) (filled : Filler square) :
    Filler (transportedSquare p motion track) := by
  let request : EndpointBoundary p walls true :=
    { base := motion.base
      cap := filled.map
      wall := track.line
      agrees := fun point => (track.readsTop point).trans
        (congrArg (fun map => map.apply point) filled.readsTop).symm
      capProject := fun point => (congrArg (fun map => map.apply point) filled.readsBottom).trans
        (motion.atEnd point).symm
      wallProject := fun point time => congrArg (fun map => map.apply (point, ⟨time⟩)) track.project }
  let lift := request.lift kan
  let low := readEndpoint lift.line false
  have liesOver {d : Nat} (point : D.grade d) : (atVertex p motion).holds (low.apply point) :=
    (congrArg (fun map : Simplicial.Map (product D (simplex 1)) Y =>
      map.apply (point, ⟨constantTime d false⟩)) lift.project).trans (motion.atStart point)
  refine ⟨⟨fun x => ⟨low.apply x, liesOver x⟩, fun a x => Subtype.ext (low.natural a x)⟩, ?_, rfl⟩
  exact Simplicial.Map.ext fun point => Subtype.ext (lift.readsWall point (constantTime _ false))

/-- Fillability is detected on this one transported boundary. The test
    works for any chosen track of the prescribed boundary. -/
theorem fillable_iff_transported (kan : SignatureSimplicialHorn.Kan p) :
    Nonempty (Filler square) ↔ Nonempty (Filler (transportedSquare p motion track)) :=
  ⟨fun ⟨fill⟩ => ⟨transportFiller p motion track kan fill⟩,
    fun ⟨fill⟩ => ⟨restoreFiller p motion track kan fill⟩⟩

end Transport

/-- The first-vertex contraction of an original represented simplex,
    with its exact base values on both ends. -/
def simplexMotion {n : Nat} (square : Square (boundaryInclusion n) p) :
    VertexMotion p (boundaryWalls n) square :=
  ⟨square.bottom.apply (n := 0) ⟨constantOrdinal 0⟩,
    homotopyMap (postcompose (simplexHomotopy n) square.bottom),
    fun _ => square.bottom.natural (constantOrdinal 0) ⟨constantOrdinal 0⟩, fun _ => rfl⟩

/-- Lift a square by lifting its stationary restriction in the fibre. -/
def liftOverVertexMotion (kan : SignatureSimplicialHorn.Kan p) {D : Simplicial.{u}} (walls : Subobject D)
    (square : Square walls.include_ p) (y : Y.grade 0)
    (base : Simplicial.Map (product D (simplex 1)) Y)
    (atStart : ∀ {d} (point : D.grade d),
      base.apply (point, ⟨constantTime d false⟩) = Y.restrict (constantOrdinal 0) y)
    (atEnd : ∀ {d} (point : D.grade d), base.apply (point, ⟨constantTime d true⟩) = square.bottom.apply point)
    (fills : Lifts walls.include_ (Simplicial.point (vertexFibre p y).domain)) : Filler square :=
  let motion : VertexMotion p walls square := ⟨y, base, atStart, atEnd⟩
  let track := trackBoundary p motion kan
  restoreFiller p motion track kan (fills (transportedSquare p motion track))

/-- A boundary over an arbitrary simplex can be filled by filling it in the
    fibre over the first vertex. -/
def boundaryOfVertexTests (kan : SignatureSimplicialHorn.Kan p)
    (fills : ∀ y : Y.grade 0, ∀ n, Lifts (boundaryInclusion n) (Simplicial.point (vertexFibre p y).domain))
    (n : Nat) : Lifts (boundaryInclusion n) p := fun square =>
  let motion := simplexMotion p square
  let track := trackBoundary p motion kan
  restoreFiller p motion track kan (fills motion.vertex n (transportedSquare p motion track))

/-- To lift all original boundaries it suffices that the actual completion
    inverts the map from each literal vertex fibre to the point. -/
def boundaryOfVertexInversion (kan : SignatureSimplicialHorn.Kan p)
    (fibreInv : ∀ y : Y.grade 0, Inverse (evaluation.map (Simplicial.point (vertexFibre p y).domain)))
    (n : Nat) : Lifts (boundaryInclusion n) p := by
  refine boundaryOfVertexTests p kan (fun y d => ?_) n
  let form := vertexFibreKan p kan y
  let A : KanComplex := ⟨(vertexFibre p y).domain, ⟨form⟩⟩
  let B : KanComplex := ⟨Simplicial.Point, ⟨discreteKan PUnit⟩⟩
  let q := Simplicial.point (vertexFibre p y).domain
  let invert := SignatureSimplicialFibrantReduction.quotientInverse (A := A) (B := B) q (fibreInv y)
  exact liftsOfInverse (K := A) (L := B) q form invert (boundaryInclusion d) (fun _ _ _ equal => Subtype.ext equal)

/-- The arbitrary-base recognition problem reduces to the statement that
    an inverted Kan fibration has inverted fibres at literal vertices. -/
def boundaryReflectionOfVertexInversion
    (preserves : ∀ {A B : Simplicial.{u}} (q : Simplicial.Map A B), SignatureSimplicialHorn.Kan q →
      Inverse (evaluation.map q) → ∀ y : B.grade 0,
        Inverse (evaluation.map (Simplicial.point (vertexFibre q y).domain))) : BoundaryReflection.{u} :=
  fun q kan inv => boundaryOfVertexInversion q kan (preserves q kan inv)

end
end NatCubical.Glue.Sections.SignatureSimplicialVertexFibreRecognition
