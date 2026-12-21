import SyntacticCwFHoTTJudgmentalDiagonalPathFibreBaseChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (productMap)
open SignatureSimplicialProductRealization (diagonal)
open SignatureSimplicialNamedHomotopyFibre (fibre)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialStrictFibreRectification (StrictSquare realizedRectangle)
open SignatureSimplicialStrictFibreNaturality (stationary)

noncomputable section

variable {Γ Δ : TelescopeContext} (u : Arrow Δ Γ) (A : Family Γ) (a b : Member A)

private abbrev new := pullFamily A u
private abbrev oldPoint := boundaryHammock A a b
private abbrev newPoint := boundaryHammock (new u A) (pullMember u a) (pullMember u b)
private abbrev evaluate (A : Family Γ) := endpointHammock (familyRepresentative A)
private abbrev pairHammock (A : Family Γ) := endpointPairHammock (familyRepresentative A)
private abbrev reflMap (A : Family Γ) := reflexivityHammock (familyRepresentative A)
private abbrev intermediate (A : Family Γ) := (reflMap A).thenMap (evaluate A)
private abbrev diagonalMap (A : Family Γ) := diagonal (sectionHammock (familyRepresentative A))
private abbrev both := productMap (reindexSectionHammock A u) (reindexSectionHammock A u)
private abbrev oldPair := sectionPairPoint A a b
private abbrev newPair := sectionPairPoint (new u A) (pullMember u a) (pullMember u b)

private def endpointLeg {Γ : TelescopeContext} (B : Family Γ) : StrictSquare (intermediate B) (evaluate B) :=
  ⟨reflMap B, Simplicial.Map.identity _, rfl⟩

private def diagonalLeg {Γ : TelescopeContext} (B : Family Γ) : StrictSquare (intermediate B) (diagonalMap B) :=
  ⟨Simplicial.Map.identity _, pairHammock B, (reflexivityEndpoint_diagonal (familyRepresentative B)).symm⟩

private def endpointMove : StrictSquare (evaluate A) (evaluate (new u A)) :=
  ⟨reindexWholePathHammock u A, reindexEndpointHammock u A, reindexWholePathHammock_ends u A⟩

private def diagonalMove : StrictSquare (diagonalMap A) (diagonalMap (new u A)) :=
  ⟨reindexSectionHammock A u, both u A, (reindexSectionHammock_diagonal A u).symm⟩

private theorem intermediateCommutes :
    (reindexSectionHammock A u).thenMap (intermediate (new u A)) =
      (intermediate A).thenMap (reindexEndpointHammock u A) :=
  (congrArg (fun m => m.thenMap (evaluate (new u A))) (reindexWholePathHammock_reflexivity u A)).trans
    (congrArg (reflMap A).thenMap (reindexWholePathHammock_ends u A))

private def intermediateMove : StrictSquare (intermediate A) (intermediate (new u A)) :=
  ⟨reindexSectionHammock A u, reindexEndpointHammock u A, intermediateCommutes u A⟩

private theorem namesMove :
    (oldPair A a b).thenMap (both u A) = newPair u A a b :=
  Simplicial.Map.ext fun x => Prod.ext
    (congrArg (fun m => m.apply x) (reindexSectionHammock_point A u a))
    (congrArg (fun m => m.apply x) (reindexSectionHammock_point A u b))

private def retagId {X Y : Simplicial} (f : Simplicial.Map X Y)
    {p q : Simplicial.Map Simplicial.Point Y} (same : p = q) :
    Simplicial.Map (fibre f p) (fibre f q) := by
  cases same
  exact Simplicial.Map.identity _

private theorem retag_post {D X Y : Simplicial} (f : Simplicial.Map X Y)
    {p q : Simplicial.Map Simplicial.Point Y} (same : p = q) (m : Simplicial.Map D (fibre f p)) :
    m.thenMap (retagId f same) = (show Simplicial.Map D (fibre f q) from same ▸ m) := by
  cases same
  rfl

private def constantHomotopy {X Y : Simplicial} (f : Simplicial.Map X Y) : Simplicial.Homotopy f f :=
  ⟨fun x _ => f.apply x, fun _ => rfl, fun _ => rfl, fun a x _ => f.natural a x⟩

private theorem read_constant {D E : Simplicial} {l r : Simplicial.Map D E} (eq : l = r)
    {n : Nat} (x : D.grade n) (time : OrdinalMap n 1) :
    (show Simplicial.Homotopy l r from eq ▸ constantHomotopy l).value x time = l.apply x := by
  cases eq
  rfl

private theorem homotopy_ext {X Y : Simplicial} {f g : Simplicial.Map X Y} {first second : Simplicial.Homotopy f g}
    (reads : ∀ {n : Nat} (x : X.grade n) (time : OrdinalMap n 1), first.value x time = second.value x time) :
    first = second := by
  cases first
  cases second
  congr
  funext n x time
  exact reads x time

private theorem constant_to_stationary {X Y X' Y' : Simplicial}
    (f : Simplicial.Map X Y) (g : Simplicial.Map X' Y') (s : Simplicial.Map X X') (t : Simplicial.Map Y Y')
    (same : s.thenMap g = f.thenMap t) :
    (show Simplicial.Homotopy (s.thenMap g) (f.thenMap t) from same ▸ constantHomotopy (s.thenMap g)) =
      stationary f g s t same :=
  homotopy_ext (read_constant same)

private theorem endpointLegReads :
    (endpointLeg A).original (oldPoint A a b) (oldPoint A a b) rfl = compareEndpointFibre A a b := rfl

private theorem diagonalLegReads {Γ : TelescopeContext} (B : Family Γ) (x y : Member B) :
    compareDiagonalFibre B x y =
      (diagonalLeg B).original (boundaryHammock B x y) (sectionPairPoint B x y) (endpointPairHammock_boundary B x y) := by
  let mid := intermediate B
  let diag := diagonalMap B
  let pair := pairHammock B
  let here := (diagonalLeg B).commutes
  let fixed := stationary mid diag (Simplicial.Map.identity _) pair here
  let read := endpointPairHammock_boundary B x y
  have motion := constant_to_stationary mid diag (Simplicial.Map.identity _) pair here
  let old := SignatureSimplicialFibreComparison.map mid diag (Simplicial.Map.identity _) pair
    (show Simplicial.Homotopy ((Simplicial.Map.identity _).thenMap diag) (mid.thenMap pair) from here ▸ constantHomotopy diag)
    (boundaryHammock B x y)
  let step := SignatureSimplicialFibreComparison.map mid diag (Simplicial.Map.identity _) pair fixed (boundaryHammock B x y)
  have readStep : old = step :=
    congrArg (fun h => SignatureSimplicialFibreComparison.map mid diag (Simplicial.Map.identity _) pair h
      (boundaryHammock B x y)) motion
  exact (congrArg (fun m => m.thenMap (retagId diag read)) readStep).trans (retag_post diag read step)

private theorem endpointMoveReads :
    reindexEndpointHammockFibre u A a b =
      (endpointMove u A).original (oldPoint A a b) (newPoint u A a b) (reindexEndpointHammock_point u A a b) :=
  retag_post _ (reindexEndpointHammock_point u A a b) _

private theorem diagonalMoveReads :
    reindexSectionDiagonalFibre A u a b = (diagonalMove u A).original (oldPair A a b) (newPair u A a b) (namesMove u A a b) :=
  rfl

/-- Reindex the common source of the actual endpoint/diagonal comparison
    with its original two written names. -/
def reindexEndpointDiagonalCommon :=
  (intermediateMove u A).original (oldPoint A a b) (newPoint u A a b) (reindexEndpointHammock_point u A a b)

/-- The endpoint leg of the span identifying the endpoint and diagonal
    fibres commutes with arbitrary substitution after realization. -/
theorem compareEndpointFibre_reindex :
    nativeRealization.functor.map ((compareEndpointFibre A a b).thenMap (reindexEndpointHammockFibre u A a b)) =
      nativeRealization.functor.map ((reindexEndpointDiagonalCommon u A a b).thenMap
        (compareEndpointFibre (new u A) (pullMember u a) (pullMember u b))) := by
  rw [endpointMoveReads, ← endpointLegReads]
  exact realizedRectangle (endpointLeg A) (endpointMove u A) (intermediateMove u A) (endpointLeg (new u A))
    (reindexWholePathHammock_reflexivity u A).symm rfl
    (oldPoint A a b) (oldPoint A a b) (newPoint u A a b) (newPoint u A a b)
    rfl (reindexEndpointHammock_point u A a b) (reindexEndpointHammock_point u A a b) rfl

/-- The diagonal leg commutes with substitution using the original
    paired sections of a single section hammock. -/
theorem compareDiagonalFibre_reindex :
    nativeRealization.functor.map ((compareDiagonalFibre A a b).thenMap (reindexSectionDiagonalFibre A u a b)) =
      nativeRealization.functor.map ((reindexEndpointDiagonalCommon u A a b).thenMap
        (compareDiagonalFibre (new u A) (pullMember u a) (pullMember u b))) := by
  rw [diagonalMoveReads, diagonalLegReads, diagonalLegReads]
  exact realizedRectangle (diagonalLeg A) (diagonalMove u A) (intermediateMove u A) (diagonalLeg (new u A))
    rfl (reindexEndpointHammock_pair u A).symm
    (oldPoint A a b) (oldPair A a b) (newPoint u A a b) (newPair u A a b)
    (endpointPairHammock_boundary A a b) (namesMove u A a b) (reindexEndpointHammock_point u A a b)
    (endpointPairHammock_boundary (new u A) (pullMember u a) (pullMember u b))

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
