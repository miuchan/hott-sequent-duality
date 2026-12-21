import CubicalSignatureSimplicialMonoProduct
import CubicalSignatureSimplicialTrivialExtension

namespace NatCubical.Glue.Sections.SignatureSimplicialHornExponent

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject
  (product productMap exponent curry uncurry precompose curry_uncurry uncurry_curry uncurry_source uncurry_domain)
open SignatureSimplicialBoundaryProduct
  (box boxPushout intersectionToBoundary intersectionToInner takeBoundary takeInner)
open SignatureBisimplicialSkeletalAttachment (boundary boundaryInclusion)
open SignatureBisimplicialSkeletalAttachment renaming representable → delta
open SignatureSimplicialFiltrationLifting (Lifts Square)
open SignatureSimplicialTrivialExtension (Trivial)

universe u
noncomputable section

/-- Switch the two simplicial parameters. -/
def swap (A B : Simplicial.{u}) : Simplicial.Map (product A B) (product B A) :=
  ⟨fun x => (x.2, x.1), fun _ _ => rfl⟩

private def boundaryLift (Y : Simplicial.{u}) (kan : SignatureSimplicialHorn.Kan (Simplicial.point Y))
    (horn : SignatureSimplicialHorn.Shape) (n : Nat) :
    Lifts (boundaryInclusion.{u} n) (precompose (Y := Y) (SignatureSimplicialHorn.inclusion horn)) := fun s => by
  let A := SignatureSimplicialHorn.subobject.{u} horn
  let B := SignatureSimplicialHorn.simplex.{u} horn
  let wall := (swap (boundary n) B).thenMap (uncurry s.top)
  let cell := (swap (delta n) A.domain).thenMap (uncurry s.bottom)
  have agrees : (intersectionToBoundary n A).thenMap wall = (intersectionToInner n A).thenMap cell :=
    Simplicial.Map.ext fun {m} x =>
      congrArg (fun f => (f.apply x.1).apply (x.2, ⟨OrdinalMap.identity m⟩)) s.commutes
  let top := (boxPushout n A).glue wall cell agrees
  let lift := SignatureSimplicialHornGridAttachment.basicProducts n horn (Simplicial.point Y) kan
    ⟨top, Simplicial.point _, rfl⟩
  let reversed := (swap B (delta n)).thenMap lift.map
  let filler := curry reversed
  have readWall : (productMap (Simplicial.Map.identity B) (boundaryInclusion n)).thenMap reversed = uncurry s.top := by
    apply Simplicial.Map.ext
    intro m x
    let onWall := (x.2, x.1)
    have reads := ((congrArg (takeBoundary n A).thenMap lift.readsTop).trans
      ((boxPushout n A).readsLeft wall cell agrees))
    exact congrArg (fun f => f.apply onWall) reads
  have readCell : (productMap (SignatureSimplicialHorn.inclusion horn) (Simplicial.Map.identity (delta n))).thenMap
      reversed = uncurry s.bottom := by
    apply Simplicial.Map.ext
    intro m x
    let inside := (x.2, x.1)
    have reads := ((congrArg (takeInner n A).thenMap lift.readsTop).trans
      ((boxPushout n A).readsRight wall cell agrees))
    exact congrArg (fun f => f.apply inside) reads
  have left : uncurry ((boundaryInclusion n).thenMap filler) = uncurry s.top :=
    (uncurry_source _ _).trans ((congrArg (productMap (Simplicial.Map.identity B) (boundaryInclusion n)).thenMap
      (uncurry_curry reversed)).trans readWall)
  have right : uncurry (filler.thenMap (precompose (SignatureSimplicialHorn.inclusion horn))) = uncurry s.bottom :=
    (uncurry_domain _ _).trans ((congrArg (productMap (SignatureSimplicialHorn.inclusion horn)
      (Simplicial.Map.identity (delta n))).thenMap (uncurry_curry reversed)).trans readCell)
  exact ⟨filler, (curry_uncurry _).symm.trans ((congrArg curry left).trans (curry_uncurry _)),
    (curry_uncurry _).symm.trans ((congrArg curry right).trans (curry_uncurry _))⟩

/-- Restriction of an actual simplicial power of a Kan complex from
    a simplex to a horn is an actual trivial fibration. -/
def restrictionTrivial (Y : Simplicial.{u}) (kan : SignatureSimplicialHorn.Kan (Simplicial.point Y))
    (horn : SignatureSimplicialHorn.Shape) :
    Trivial (precompose (Y := Y) (SignatureSimplicialHorn.inclusion horn)) :=
  SignatureSimplicialMonoProduct.monoLiftsFromBoundaries (boundaryLift Y kan horn)

end
end NatCubical.Glue.Sections.SignatureSimplicialHornExponent
