import SyntacticCwFHoTTJudgmentalRoofQuillenBGlobal
import SyntacticCwFHoTTJudgmentalIdentityHammockFibre
import CubicalSignatureSimplicialFibreComparison

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open FibrantSlice (Object weakRoofHammockInverse)
open FibrantSlice.RoofEndpointTransport (ResolvedFibre)
open HammockRoofWords (sliceMarking sliceWeakToHammock sliceWeakRefinement_marked graphSection_reads)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureMarkedRoofTargetChange (post)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialHomotopyCategory.Homotopy (postcompose)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

variable {Γ : TelescopeContext}

private abbrev base (Γ : TelescopeContext) := FibrantSlice.terminal Γ
private abbrev weak {X Y : Object Γ} (f : FibrantSlice.Arrow X Y) := FibrantSlice.Weak f

noncomputable abbrev endpointPostFunctor (A : TypeAt Γ) :=
  post (C := FibrantSlice.category Γ) weak (base Γ) (writtenEnds A)

/-- The upper map on the resolution reads the original whole weak
    roof and sends its two original columns into the full hammock. -/
noncomputable def resolvedSource (A : TypeAt Γ) :=
  (Simplicial.nerveMap (QuillenB.source (endpointPostFunctor A) (Nerve.identity _))).thenMap
    (sliceWeakToHammock (base Γ) (wholePathObject A))

/-- The base map is the actual endpoint weak-roof entrance. -/
noncomputable def resolvedTarget (A : TypeAt Γ) :=
  sliceWeakToHammock (base Γ) (endpointObject A)

/-- The original comma routes supply the homotopy-commuting square
    over the full endpoint hammock. The source is the whole-path
    entrance followed by the actual forward endpoint projection. -/
noncomputable def resolvedMotion (A : TypeAt Γ) :
    Simplicial.Homotopy ((resolvedSource A).thenMap (endpointHammock A))
      ((QuillenB.baseNerve (endpointPostFunctor A)).thenMap (resolvedTarget A)) := by
  let resolution := endpointPostFunctor A
  let source := Simplicial.nerveMap (QuillenB.source resolution (Nerve.identity _))
  let h := Simplicial.nerveHomotopy (Nerve.transformationHomotopy (QuillenB.route resolution (Nerve.identity _)))
  have fusion :=
    SyntacticCwF.Hammock.RoofWords.toHammock_post (sliceMarking Γ) weak (X := base Γ)
      sliceWeakRefinement_marked sliceWeakRefinement_marked (fun _ proof => proof) (writtenEnds A)
  have reads : (Simplicial.nerveMap
      ((QuillenB.source resolution (Nerve.identity _)).comp resolution)).thenMap (resolvedTarget A) =
      (resolvedSource A).thenMap (endpointHammock A) :=
    congrArg (fun next => source.thenMap next) fusion
  exact reads ▸ postcompose h (resolvedTarget A)

/-- Reading the original weak boundary graph gives exactly the
    intended forward endpoint hammock, not a newly chosen vertex. -/
theorem resolvedGraphReads (A : Family Γ) (a b : Member A) :
    (Simplicial.vertex (D := FibrantSlice.weakRoofs (base Γ) (endpointObject (familyRepresentative A))) (resolvedBoundary A a b)).thenMap (resolvedTarget (familyRepresentative A)) =
      boundaryHammock A a b := by
  have read := FibrantSlice.FunctionalReplacement.acyclicToHammock_include
    (base Γ) (endpointObject (familyRepresentative A))
  have folds :
      (Simplicial.vertex (D := FibrantSlice.weakRoofs (base Γ) (endpointObject (familyRepresentative A))) (resolvedBoundary A a b)).thenMap (resolvedTarget (familyRepresentative A)) =
        (Simplicial.vertex (HammockRoofWords.graphSection (writtenBoundary A a b))).thenMap
          (HammockRoofWords.sectionToHammock (endpointObject (familyRepresentative A))) :=
    congrArg (fun f => (Simplicial.vertex (HammockRoofWords.graphSection (writtenBoundary A a b))).thenMap f) read
  exact folds.trans (graphSection_reads (writtenBoundary A a b))

open NatCubical.Glue.Sections.SignatureSimplicialFibreComparison (map realizedMapInverse)
open NatCubical.Glue.Sections.SignatureSimplicialNamedHomotopyFibre (fibre)

variable (A : Family Γ) (a b : Member A)

private noncomputable abbrev type := familyRepresentative A
private noncomputable abbrev projection := QuillenB.baseNerve (endpointPostFunctor (type A))
private noncomputable abbrev graph := Simplicial.vertex (D := FibrantSlice.weakRoofs (base Γ) (endpointObject (familyRepresentative A))) (resolvedBoundary A a b)

private def alongVertex {X Y S : Simplicial} {f : Simplicial.Map X Y}
    {first next : Simplicial.Map Simplicial.Point Y} (same : first = next)
    (map : Simplicial.Map S (fibre f first)) : Simplicial.Map S (fibre f next) := same ▸ map

private def alongVertexInverse {X Y S : Simplicial} {f : Simplicial.Map X Y}
    {first next : Simplicial.Map Simplicial.Point Y} (same : first = next)
    (map : Simplicial.Map S (fibre f first)) (inverted : Inverse (nativeRealization.functor.map map)) :
    Inverse (nativeRealization.functor.map (alongVertex same map)) := by
  cases same
  exact inverted

/-- Map the globally resolved weak-roof homotopy fibre into the actual
    Kan homotopy fibre of the endpoint hammock map at its named graph. -/
noncomputable def resolvedToHammockFibre :
    Simplicial.Map (ResolvedFibre (writtenEnds (type A)) (resolvedBoundary A a b)) (EndpointFibre A a b) :=
  alongVertex (resolvedGraphReads A a b)
    (map (projection A) (endpointHammock (type A))
      (resolvedSource (type A)) (resolvedTarget (type A)) (resolvedMotion (type A)) (graph A a b))

/-- The comparison to the actual endpoint hammock homotopy fibre is
    inverted by native realization: both original roof entrances
    and the global resolution source are inverted. -/
noncomputable def realizedResolvedToHammockFibre :
    Inverse (nativeRealization.functor.map (resolvedToHammockFibre A a b)) := by
  let first :=
    nativeRealization.composed (QuillenB.realizedResolution (endpointPostFunctor (type A)) nativeRealization)
      (weakRoofHammockInverse (base Γ) (wholePathObject (type A)))
  let second := weakRoofHammockInverse (base Γ) (endpointObject (type A))
  let inverse := realizedMapInverse (projection A) (endpointHammock (type A))
    (resolvedSource (type A)) (resolvedTarget (type A)) (resolvedMotion (type A)) (graph A a b) first second
  exact alongVertexInverse (resolvedGraphReads A a b) _ inverse

/-- The original strict identity roofs present the full actual
    hammock homotopy fibre. This map is the canonical composition
    through the literal global weak-roof comma resolution. -/
noncomputable def identityResolvedHammockFibre :=
  (identityToResolvedFibre A a b).thenMap (resolvedToHammockFibre A a b)

noncomputable def realizedIdentityResolvedHammockFibre :
    Inverse (nativeRealization.functor.map (identityResolvedHammockFibre A a b)) :=
  nativeRealization.composed (realizedIdentityResolvedFibre A a b) (realizedResolvedToHammockFibre A a b)

end SyntacticCwF.HoTTComprehension.Judgmental.Identities
