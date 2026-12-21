import SyntacticCwFHoTTJudgmentalCompletedPathFibreBaseChange
import CubicalSignatureSimplicialStrictFibrePasting

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (productMap postcompose)
open SignatureSimplicialProductRealization (diagonal)
open SignatureSimplicialKanHomotopyCategory (completeMap completeMap_reads unit)
open SignatureSimplicialLiteralPaths (constantPath constantPath_ends paths)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialStrictFibreRectification (StrictSquare realizedRectangle)
open SignatureSimplicialStrictFibreNaturality (fibreNamed)

noncomputable section

variable {Γ Δ : TelescopeContext} (A : Family Γ) (u : Arrow Δ Γ)

private abbrev next := pullFamily A u
private abbrev old := sectionHammock (familyRepresentative A)
private abbrev new := sectionHammock (familyRepresentative (next A u))
private abbrev moved := reindexSectionHammock A u
private abbrev Kmove := completeMap (moved A u)
private abbrev U (A : Family Γ) := unit (old A)
private abbrev Kpath (X Y : Simplicial) (f : Simplicial.Map X Y) :=
  postcompose (K := SignatureBisimplicialSkeletalAttachment.representable 1) f

private theorem constant_natural {X Y : Simplicial} (f : Simplicial.Map X Y) :
    (constantPath X).thenMap (Kpath X Y f) = f.thenMap (constantPath Y) := by
  apply Simplicial.Map.ext
  intro n x
  apply Simplicial.Map.ext
  intro d probe
  exact f.natural probe.2.down x

/-- The original map to constant paths commutes strictly with the
    chosen map of completed section hammocks. -/
theorem diagonalConstantPath_reindex :
    ((U A).thenMap (constantPath (completedSections A))).thenMap
      (Kpath (completedSections A) (completedSections (next A u)) (Kmove A u)) =
    ((moved A u).thenMap (U (next A u))).thenMap (constantPath (completedSections (next A u))) :=
  (congrArg (U A).thenMap (constant_natural (Kmove A u))).trans
    (congrArg (· |> fun map => map.thenMap (constantPath (completedSections (next A u)))) (completeMap_reads (moved A u)))

/-- Completion of both endpoints gives the exact same map on the
    product along either route through the square. -/
theorem diagonalCompletedPair_reindex :
    (productMap (U A) (U A)).thenMap (productMap (Kmove A u) (Kmove A u)) =
      (productMap (moved A u) (moved A u)).thenMap (productMap (U (next A u)) (U (next A u))) := by
  apply Simplicial.Map.ext
  intro n x
  exact Prod.ext
    (congrArg (fun map => map.apply x.1) (completeMap_reads (moved A u)))
    (congrArg (fun map => map.apply x.2) (completeMap_reads (moved A u)))

variable (a b : Member A)

private abbrev named := sectionPairPoint A a b
private abbrev namedMoved := sectionPairPoint (next A u) (pullMember u a) (pullMember u b)

private theorem pairReads :
    (named A a b).thenMap (productMap (moved A u) (moved A u)) = namedMoved A u a b :=
  Simplicial.Map.ext fun x => Prod.ext
    (congrArg (fun map => map.apply x) (reindexSectionHammock_point A u a))
    (congrArg (fun map => map.apply x) (reindexSectionHammock_point A u b))

/-- The comparison of the actual diagonals of the two section
    hammocks gives a map of chosen Kan fibres at the exact moved
    written section pair. -/
def reindexSectionDiagonalFibre :
    Simplicial.Map (SectionDiagonalFibre A a b)
      (SectionDiagonalFibre (next A u) (pullMember u a) (pullMember u b)) :=
  fibreNamed (diagonal (old A)) (diagonal (new A u)) (moved A u)
    (productMap (moved A u) (moved A u)) (reindexSectionHammock_diagonal A u).symm
    (named A a b) (namedMoved A u a b) (pairReads A u a b)

private abbrev ends (B : Family Γ) := SignatureSimplicialLiteralPaths.endpointPair (completedSections B)

private abbrev enter (B : Family Γ) := (U B).thenMap (constantPath (completedSections B))

private theorem section_constant_ends (B : Family Γ) :
    (enter B).thenMap (ends B) = (diagonal (old B)).thenMap (productMap (U B) (U B)) :=
  congrArg (U B).thenMap (constantPath_ends (completedSections B))

private def constantSquare (B : Family Γ) : StrictSquare (diagonal (old B)) (ends B) :=
  ⟨enter B, productMap (U B) (U B), section_constant_ends B⟩

private def diagonalSquare : StrictSquare (diagonal (old A)) (diagonal (new A u)) :=
  ⟨moved A u, productMap (moved A u) (moved A u), (reindexSectionHammock_diagonal A u).symm⟩

private def completedSquare : StrictSquare (ends A) (ends (next A u)) :=
  ⟨Kpath (completedSections A) (completedSections (next A u)) (Kmove A u),
    productMap (Kmove A u) (Kmove A u), rfl⟩

private theorem completedName :
    (completedSectionPair A a b).thenMap (completedSquare A u).target =
      completedSectionPair (next A u) (pullMember u a) (pullMember u b) :=
  Simplicial.Map.ext fun x => Prod.ext
    (congrArg (fun f => f.apply x) (reindexCompletedSections_point A u a))
    (congrArg (fun f => f.apply x) (reindexCompletedSections_point A u b))

/-- After native realization, the actual diagonal-fibre to completed
    path-fibre comparison commutes with arbitrary forward section
    substitution at the exact two pulled written endpoints. The
    separate chosen horn fillers are compared by relative homotopies. -/
theorem diagonalToCompletedPathFibre_reindex :
    nativeRealization.functor.map ((diagonalToCompletedPathFibre A a b).thenMap (reindexCompletedPathFibre A u a b)) =
      nativeRealization.functor.map ((reindexSectionDiagonalFibre A u a b).thenMap
        (diagonalToCompletedPathFibre (next A u) (pullMember u a) (pullMember u b))) :=
  realizedRectangle (constantSquare A) (completedSquare A u) (diagonalSquare A u) (constantSquare (next A u))
    (diagonalConstantPath_reindex A u) (diagonalCompletedPair_reindex A u)
    (sectionPairPoint A a b) (completedSectionPair A a b) (namedMoved A u a b)
    (completedSectionPair (next A u) (pullMember u a) (pullMember u b))
    rfl (completedName A u a b) (pairReads A u a b) rfl

private abbrev realised := SignatureSimplicialKanHomotopyCategory.category
local infixr:70 " ≫ᵣ " => realised.thenDo

/-- The actual realized comparison from the diagonal fibre to the
    space of literal fixed-endpoint simplicial paths. -/
def diagonalToLiteralSectionPaths (B : Family Γ) (r s : Member B) :=
  nativeRealization.functor.map (diagonalToCompletedPathFibre B r s) ≫ᵣ
    (literalToCompletedPathFibreInverse B r s).inv

/-- The diagonal-to-literal-path comparison commutes with forward
    substitution after native realization, at the exact pulled
    written pair. -/
theorem diagonalToLiteralSectionPaths_reindex :
    diagonalToLiteralSectionPaths A a b ≫ᵣ nativeRealization.functor.map (reindexLiteralSectionPaths A u a b) =
      nativeRealization.functor.map (reindexSectionDiagonalFibre A u a b) ≫ᵣ
        diagonalToLiteralSectionPaths (next A u) (pullMember u a) (pullMember u b) := by
  let F := nativeRealization.functor
  let newA := next A u
  let newa := pullMember u a
  let newb := pullMember u b
  let enter := F.map (diagonalToCompletedPathFibre A a b)
  let enter' := F.map (diagonalToCompletedPathFibre newA newa newb)
  let moved := F.map (reindexSectionDiagonalFibre A u a b)
  let paths := F.map (reindexLiteralSectionPaths A u a b)
  let fibre := F.map (reindexCompletedPathFibre A u a b)
  let oldIn := F.map (literalToCompletedPathFibre A a b)
  let newIn := F.map (literalToCompletedPathFibre newA newa newb)
  let oldBack := literalToCompletedPathFibreInverse A a b
  let newBack := literalToCompletedPathFibreInverse newA newa newb
  have diagonal : enter ≫ᵣ fibre = moved ≫ᵣ enter' :=
    (F.map_comp _ _).symm.trans ((diagonalToCompletedPathFibre_reindex A u a b).trans (F.map_comp _ _))
  have squares : paths ≫ᵣ newIn = oldIn ≫ᵣ fibre :=
    (F.map_comp _ _).symm.trans ((nativeRealization.homotopy (reindexLiteralToCompleted A u a b)).trans (F.map_comp _ _))
  apply Inverse.cancel_right newBack
  change ((enter ≫ᵣ oldBack.inv) ≫ᵣ paths) ≫ᵣ newIn = (moved ≫ᵣ enter' ≫ᵣ newBack.inv) ≫ᵣ newIn
  have left : ((enter ≫ᵣ oldBack.inv) ≫ᵣ paths) ≫ᵣ newIn = enter ≫ᵣ fibre :=
    (realised.assoc _ _ _).trans
      ((congrArg (realised.thenDo (enter ≫ᵣ oldBack.inv)) squares).trans
        ((realised.assoc _ _ _).trans
          ((congrArg (realised.thenDo enter) (realised.assoc _ _ _).symm).trans
            ((congrArg (fun x => enter ≫ᵣ x ≫ᵣ fibre) oldBack.inv_forward).trans
              (congrArg (realised.thenDo enter) (realised.id_then fibre))))))
  have right : (moved ≫ᵣ enter' ≫ᵣ newBack.inv) ≫ᵣ newIn = moved ≫ᵣ enter' :=
    (realised.assoc _ _ _).trans
      ((congrArg (realised.thenDo moved) (realised.assoc _ _ _)).trans
        ((congrArg (fun x => moved ≫ᵣ enter' ≫ᵣ x) newBack.inv_forward).trans
          (congrArg (realised.thenDo moved) (realised.then_id enter'))))
  exact left.trans (diagonal.trans right.symm)

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
