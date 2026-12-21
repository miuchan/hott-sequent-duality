import SyntacticCwFHoTTJudgmentalRoofEndpointTransport
import SyntacticCwFQuillenBSimplexPullback

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.RoofEndpointTransport

open SyntacticCwF.Hammock.RoofEndpointComma
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open NatCubical.Glue.Sections.SignatureMarkedRoofTargetChange (post)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

variable {B : TelescopeContext} {X A D : Object B} (d : Arrow A D)

private abbrev targetPost := post (C := category B) Weak X d

/-- Read the existing roof over-comma as the Quillen-B fibre category.
    Its route and refinement are exactly the original roof maps. -/
def toQuillenFibre (boundary : WeakRoof X D) :
    Functor (Hammock.RoofEndpointComma.category (C := category B) Weak d boundary)
      (QuillenB.fibre (targetPost (X := X) d) boundary) where
  obj point := ⟨point.roof, point.route⟩
  map move :=
    ⟨move.roof, (move_iff (C := category B) Weak d boundary move.roof).mp move.route⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def fromQuillenFibre (boundary : WeakRoof X D) :
    Functor (QuillenB.fibre (targetPost (X := X) d) boundary)
      (Hammock.RoofEndpointComma.category (C := category B) Weak d boundary) where
  obj point := ⟨point.source, point.route⟩
  map f := ⟨f.source, congrArg Cocycle.Refinement.value f.square⟩
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def realizedQuillenFibre (boundary : WeakRoof X D) :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (toQuillenFibre d boundary))) :=
  nativeRealization.strictInverse _ (Simplicial.nerveMap (fromQuillenFibre d boundary)) rfl rfl

theorem transportQuillenFibre {first next : WeakRoof X D} (move : (weakRoofs X D).Hom first next) :
    (toQuillenFibre d first).comp (QuillenB.transport (targetPost (X := X) d) move) =
      (changeBoundary (C := category B) Weak d move).comp (toQuillenFibre d next) := rfl

variable {d} (display : Display d)

/-- The actual slice roof comparison supplies the transition inversion
    required by the generic finite-simplex calculation. -/
noncomputable def realizedQuillenTransition {first next : WeakRoof X D} (move : (weakRoofs X D).Hom first next) :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (QuillenB.transport (targetPost (X := X) d) move))) := by
  let r := nativeRealization.nerveFunctor
  let left := toQuillenFibre d first
  let bottom := QuillenB.transport (targetPost (X := X) d) move
  let top := changeBoundary (C := category B) Weak d move
  let right := toQuillenFibre d next
  have square :=
    (r.map_comp top right).symm.trans ((congrArg r.map (transportQuillenFibre d move).symm).trans (r.map_comp left bottom))
  exact InvertibleSquare.bottom square (realizedQuillenFibre d first) (realizedQuillenFibre d next)
    (realizedChangeInverse display move)

/-- The comparison from the original roof over-comma at any vertex
    of any given finite roof ladder to the genuine simplicial
    pullback of the comma resolution along that ladder. -/
noncomputable def vertexOverCommaIntoSimplex {n : Nat} (σ : Nerve.Simplex (weakRoofs X D) n) (i : Fin (n+1)) :
    Simplicial.Map (Simplicial.nerve (Hammock.RoofEndpointComma.category (C := category B) Weak d (σ.obj i)))
      (QuillenB.simplexPullback (targetPost (X := X) d) σ) :=
  (Simplicial.nerveMap (toQuillenFibre d (σ.obj i))).thenMap
    (QuillenB.vertexIntoSimplex (targetPost (X := X) d) σ i)

/-- The local homotopy-fibre condition holds on every actual finite
    simplex of the weak roof nerve, with each of its original chosen
    vertices. This compares the entire nerve of the original
    over-comma, through both exact strict charts. -/
noncomputable def realizedVertexOverCommaIntoSimplex
    {n : Nat} (σ : Nerve.Simplex (weakRoofs X D) n) (i : Fin (n+1)) :
    Inverse (nativeRealization.functor.map (vertexOverCommaIntoSimplex (d := d) σ i)) :=
  nativeRealization.composed (realizedQuillenFibre d (σ.obj i))
    (QuillenB.realizedVertexIntoSimplex (targetPost (X := X) d) σ nativeRealization i
      (realizedQuillenTransition display (σ.map (QuillenB.lastArrow n i))))

/-- Every actual simplex operator on the target roof nerve induces
    an invertible realized map of strict inverse images in the global
    comma resolution. This is the full simplex-local fibrillation
    premise used in the simplicial form of Quillen's theorem B. -/
noncomputable def realizedRoofSimplexChange
    {m n : Nat} (σ : Nerve.Simplex (weakRoofs X D) n) (shape : Nerve.OrdinalMap m n) :
    Inverse (nativeRealization.functor.map (QuillenB.simplexChange (targetPost (X := X) d) σ shape)) := by
  let original := targetPost (X := X) d
  let changed := Nerve.restrict σ shape
  let i : Fin (m+1) := 0
  exact QuillenB.realizedSimplexChange original σ nativeRealization shape i
    (QuillenB.realizedVertexIntoSimplex original changed nativeRealization i
      (realizedQuillenTransition display (changed.map (QuillenB.lastArrow m i))))
    (QuillenB.realizedVertexIntoSimplex original σ nativeRealization (shape.value i)
      (realizedQuillenTransition display (σ.map (QuillenB.lastArrow n (shape.value i)))))

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.RoofEndpointTransport
