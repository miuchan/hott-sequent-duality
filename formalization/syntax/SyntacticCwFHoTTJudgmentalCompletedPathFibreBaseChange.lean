import SyntacticCwFHoTTJudgmentalPathHammockBaseChange

namespace NatCubical.Glue.Sections.SignatureSimplicialStrictFibreNaturality

open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialNamedHomotopyFibre (fibre)
open SignatureSimplicialFibreFromBaseVertex (strictFibre strictToHomotopy)

universe u
noncomputable section

variable {X Y X' Y' : Simplicial.{u}} (f : Simplicial.Map X Y) (g : Simplicial.Map X' Y')
  (s : Simplicial.Map X X') (t : Simplicial.Map Y Y') (commutes : s.thenMap g = f.thenMap t)
  (p : Simplicial.Map Simplicial.Point Y) (q : Simplicial.Map Simplicial.Point Y')
  (named : p.thenMap t = q)

/-- An actual strict-fibre map with its independently written name
    for the target vertex. -/
def strictNamed : Simplicial.Map (strictFibre f p) (strictFibre g q) :=
  named ▸ strictMap f g s t commutes p

theorem strictNamed_reads {n : Nat} (x : (strictFibre f p).grade n) :
    ((strictNamed f g s t commutes p q named).apply x).val.1 = s.apply x.val.1 := by
  cases named
  rfl

/-- The corresponding map between the chosen Kan fibres at the two
    named vertices. -/
def fibreNamed : Simplicial.Map (fibre f p) (fibre g q) :=
  named ▸ SignatureSimplicialFibreComparison.map f g s t (stationary f g s t commutes) p

/-- The canonical inclusions of strict fibres are compared while the
    target endpoint name is retained. -/
def comparisonNamed : Simplicial.Homotopy
    ((strictNamed f g s t commutes p q named).thenMap (strictToHomotopy g q))
    ((strictToHomotopy f p).thenMap (fibreNamed f g s t commutes p q named)) := by
  cases named
  exact comparison f g s t commutes p

end
end NatCubical.Glue.Sections.SignatureSimplicialStrictFibreNaturality

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (postcompose productMap)
open SignatureSimplicialKanHomotopyCategory (completeMap)
open SignatureSimplicialLiteralPaths (endpointPair)
open SignatureSimplicialStrictFibreNaturality (strictNamed strictNamed_reads fibreNamed comparisonNamed)
open SignatureSimplicialNamedHomotopyFibre (fibre)

noncomputable section

variable {Γ Δ : TelescopeContext} (A : Family Γ) (u : Arrow Δ Γ) (a b : Member A)

private abbrev B := pullFamily A u
private abbrev movedSection := completeMap (reindexSectionHammock A u)
private abbrev move := postcompose (K := SignatureBisimplicialSkeletalAttachment.representable 1) (movedSection A u)
private abbrev both := productMap (movedSection A u) (movedSection A u)
private abbrev source := SignatureSimplicialLiteralPaths.endpointPair (completedSections A)
private abbrev target := SignatureSimplicialLiteralPaths.endpointPair (completedSections (B A u))
private abbrev next := completedSectionPair (B A u) (pullMember u a) (pullMember u b)
private abbrev prior := completedSectionPair A a b

private theorem endpointsCommute : (move A u).thenMap (target A u) = (source A).thenMap (both A u) := rfl

private theorem pointsCommute : (prior A a b).thenMap (both A u) = next A u a b :=
  Simplicial.Map.ext fun x => Prod.ext
    (congrArg (fun f => f.apply x) (reindexCompletedSections_point A u a))
    (congrArg (fun f => f.apply x) (reindexCompletedSections_point A u b))

/-- The actual moved Kan fibre of completed section endpoint
    evaluation, at the two named originally substituted members. -/
def reindexCompletedPathFibre : Simplicial.Map (fibre (source A) (prior A a b)) (fibre (target A u) (next A u a b)) :=
  fibreNamed (source A) (target A u) (move A u) (both A u) (endpointsCommute A u)
    (prior A a b) (next A u a b) (pointsCommute A u a b)

private theorem strictNamed_exact :
    strictNamed (source A) (target A u) (move A u) (both A u) (endpointsCommute A u)
      (prior A a b) (next A u a b) (pointsCommute A u a b) = reindexLiteralSectionPaths A u a b := by
  apply Simplicial.Map.ext
  intro n x
  apply Subtype.ext
  exact Prod.ext (strictNamed_reads (source A) (target A u) (move A u) (both A u)
    (endpointsCommute A u) (prior A a b) (next A u a b) (pointsCommute A u a b) x)
    (show (_ : PUnit) = _ from Subsingleton.elim _ _)

/-- The literal Δ¹ path presentation of the selected completed-path
    fibre is natural under arbitrary quotient base substitution, up to
    a homotopy over the same two exact original moved endpoints. -/
def reindexLiteralToCompleted : Simplicial.Homotopy
    ((reindexLiteralSectionPaths A u a b).thenMap
      (literalToCompletedPathFibre (B A u) (pullMember u a) (pullMember u b)))
    ((literalToCompletedPathFibre A a b).thenMap (reindexCompletedPathFibre A u a b)) :=
  (strictNamed_exact A u a b) ▸ comparisonNamed (source A) (target A u) (move A u) (both A u)
    (endpointsCommute A u) (prior A a b) (next A u a b) (pointsCommute A u a b)

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
