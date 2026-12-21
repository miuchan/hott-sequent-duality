import CubicalSignatureSimplicialVertexFibreRecognition

namespace NatCubical.Glue.Sections.SignatureSimplicialContractedBaseRecognition

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
  (composeInverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Lifts Square)
open SignatureSimplicialMappingObject (product sample)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialKanFibrationInversion (EndpointBoundary homotopyMap)
open SignatureSimplicialHomotopyCategory.Homotopy (precompose)
open SignatureSimplicialKanHomotopyCategory (KanComplex completion_homotopy)
open SignatureSimplicialKanRealization (evaluation)
open SignatureSimplicialCompletionCylinder (fromBasicProducts)
open SignatureSimplicialHornGridAttachment (basicProducts)
open SignatureSimplicialZeroBoundary (constantOrdinal discreteKan simplexHomotopy)
open SignatureSimplicialVertexFibreRecognition (vertexFibre vertexFibreKan liftOverVertexMotion)

universe u

noncomputable section

variable {X Y : Simplicial.{u}}

/-- The named vertex and all its degenerate simplices. -/
def vertexName (y : Y.grade 0) : Simplicial.Map Simplicial.Point Y :=
  ⟨fun _ => Y.restrict (constantOrdinal 0) y, fun a _ => (Y.comp a (constantOrdinal 0) y).symm⟩

/-- The contraction has a literal stationary centre at every simplicial rank. -/
structure BasedContraction (Y : Simplicial.{u}) where
  centre : Y.grade 0
  motion : Simplicial.Homotopy ((Simplicial.point Y).thenMap (vertexName centre)) (Simplicial.Map.identity Y)
  fixes : ∀ {d} (time : OrdinalMap d 1),
    motion.value (Y.restrict (constantOrdinal 0) centre) time = Y.restrict (constantOrdinal 0) centre

private def invertedOfRetraction {A B : Simplicial.{u}}
    (incl : Simplicial.Map A B) (back : Simplicial.Map B A)
    (retracts : incl.thenMap back = Simplicial.Map.identity A)
    (contracts : Simplicial.Homotopy (back.thenMap incl) (Simplicial.Map.identity B)) :
    Inverse (evaluation.map incl) :=
  ⟨evaluation.map back,
    (evaluation.map_comp incl back).symm.trans ((congrArg evaluation.map retracts).trans (evaluation.map_id A)),
    (evaluation.map_comp back incl).symm.trans
      ((completion_homotopy (fromBasicProducts basicProducts) contracts).trans (evaluation.map_id B))⟩

variable (p : Simplicial.Map X Y) (base : BasedContraction Y)

structure FibreRetraction where
  back : Simplicial.Map X (vertexFibre p base.centre).domain
  retracts : (vertexFibre p base.centre).include_.thenMap back = Simplicial.Map.identity _
  contracts : Simplicial.Homotopy (back.thenMap (vertexFibre p base.centre).include_) (Simplicial.Map.identity X)

/-- Lift the fixed-centre contraction backwards, protecting the full vertex
    fibre as the wall. This strictly retracts the total space to that fibre. -/
def fibreRetraction (kan : SignatureSimplicialHorn.Kan p) : FibreRetraction p base := by
  let fibre := vertexFibre p base.centre
  let request : EndpointBoundary p fibre true :=
    { base := homotopyMap (precompose base.motion p)
      cap := Simplicial.Map.identity X
      wall := ⟨fun point => point.1.val, fun _ _ => rfl⟩
      agrees := fun _ => rfl
      capProject := fun point => (base.motion.one (p.apply point)).symm
      wallProject := fun point time => by
        change p.apply point.val = base.motion.value (p.apply point.val) time
        have over : p.apply point.val = Y.restrict (constantOrdinal 0) base.centre := point.property
        rw [over, base.fixes] }
  let line := request.lift kan
  let value {d} (point : X.grade d) := line.line.apply (point, ⟨constantTime d false⟩)
  have image {d} (point : X.grade d) : fibre.holds (value point) :=
    (congrArg (fun map : Simplicial.Map (product X (SignatureBisimplicialSkeletalAttachment.representable 1)) Y =>
      map.apply (point, ⟨constantTime d false⟩)) line.project).trans (base.motion.zero (p.apply point))
  let back : Simplicial.Map X fibre.domain :=
    ⟨fun point => ⟨value point, image point⟩,
      fun a point => Subtype.ext (line.line.natural a (point, ⟨constantTime _ false⟩))⟩
  exact ⟨back, Simplicial.Map.ext fun point => Subtype.ext (line.readsWall point (constantTime _ false)),
    ⟨fun point time => line.line.apply (point, ⟨time⟩), fun _ => rfl, line.readsCap,
      fun a point time => line.line.natural a (point, ⟨time⟩)⟩⟩

/-- Over a based simplicially contractible base, inversion of the fibration
    in the actual completion forces inversion of the map from its centre fibre. -/
def fibreInverse (kan : SignatureSimplicialHorn.Kan p) (inverted : Inverse (evaluation.map p)) :
    Inverse (evaluation.map (Simplicial.point (vertexFibre p base.centre).domain)) := by
  let r := fibreRetraction p base kan
  let incl := (vertexFibre p base.centre).include_
  let intoPoint := Simplicial.point Y
  let inclusionInverse := invertedOfRetraction incl r.back r.retracts r.contracts
  let ep := invertedOfRetraction (vertexName base.centre) intoPoint
    (Simplicial.Map.ext fun _ => (show (_ : PUnit) = _ from Subsingleton.elim _ _)) base.motion
  let pointInverse : Inverse (evaluation.map intoPoint) := ⟨evaluation.map _, ep.inv_forward, ep.forward_inv⟩
  have factor : Inverse (evaluation.map (incl.thenMap p)) :=
    (evaluation.map_comp incl p).symm ▸ composeInverse inclusionInverse inverted
  have reads : (incl.thenMap p).thenMap intoPoint = Simplicial.point (vertexFibre p base.centre).domain := rfl
  exact (congrArg evaluation.map reads).trans (evaluation.map_comp (incl.thenMap p) intoPoint) |>.symm ▸
    composeInverse factor pointInverse

/-- Every ordinary subobject lifts against an inverted Kan fibration whose
    base has a fixed-centre contraction. The base itself need not be Kan. -/
def liftsOfContractedBase (kan : SignatureSimplicialHorn.Kan p) (inverted : Inverse (evaluation.map p))
    {D : Simplicial.{u}} (walls : Subobject D) : Lifts walls.include_ p := fun square => by
  let form := vertexFibreKan p kan base.centre
  let F : KanComplex := ⟨(vertexFibre p base.centre).domain, ⟨form⟩⟩
  let P : KanComplex := ⟨Simplicial.Point, ⟨discreteKan PUnit⟩⟩
  let q := Simplicial.point (vertexFibre p base.centre).domain
  let inverse := SignatureSimplicialFibrantReduction.quotientInverse (A := F) (B := P) q (fibreInverse p base kan inverted)
  let canFill := SignatureSimplicialKanFibrationInversion.liftsOfInverse (K := F) (L := P) q form inverse walls.include_
    (fun _ _ _ equal => Subtype.ext equal)
  exact liftOverVertexMotion p kan walls square base.centre (homotopyMap (precompose base.motion square.bottom))
    (fun point => base.motion.zero (square.bottom.apply point)) (fun point => base.motion.one (square.bottom.apply point)) canFill

private abbrev simplex := SignatureBisimplicialSkeletalAttachment.representable.{u}

/-- Every representable simplex has the required contraction despite the
    lack of any assumed Kan filling operation on it. -/
def simplexContraction (n : Nat) : BasedContraction (simplex n) where
  centre := ⟨constantOrdinal 0⟩
  motion := simplexHomotopy n
  fixes time := by
    apply congrArg ULift.up
    apply SignatureSimplicialOrdinals.ext
    intro i
    change (if time.value i = 0 then (0 : Fin (n+1)) else 0) = 0
    split <;> rfl

/-- In particular, all ordinary boundaries lift when the original base is
    any representable simplex. -/
def boundaryOfSimplexBase {n : Nat} (p : Simplicial.Map X (simplex n))
    (kan : SignatureSimplicialHorn.Kan p) (inverted : Inverse (evaluation.map p)) (d : Nat) :
    Lifts (SignatureBisimplicialSkeletalAttachment.boundaryInclusion d) p :=
  let walls : Subobject (simplex d) :=
    ⟨fun point => ¬ Function.Surjective point.down.value,
      fun a point inside => ((SignatureBisimplicialSkeletalAttachment.boundary d).restrict a ⟨point, inside⟩).property⟩
  liftsOfContractedBase p (simplexContraction n) kan inverted walls

end
end NatCubical.Glue.Sections.SignatureSimplicialContractedBaseRecognition
