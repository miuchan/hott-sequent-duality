import SyntacticCwFHoTTJudgmentalIdentityEndpointComma
import SyntacticCwFHammockRoofPostNaturality
import CubicalSignatureSimplicialNamedHomotopyFibre

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open SyntacticCwF.Hammock (mappingSpace forward postPoint)
open HammockRoofWords (sliceMarking sliceAcyclicRefinement_marked sectionToHammock graphSection_reads)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureMarkedRoofTargetChange (post)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialHomotopyCategory.Homotopy (postcompose)
open NatCubical.Glue.Sections.SignatureSimplicialNamedHomotopyFibre

variable {Γ : TelescopeContext}

private abbrev base (Γ : TelescopeContext) := FibrantSlice.terminal Γ
private abbrev marks {X Y : FibrantSlice.Object Γ} (f : FibrantSlice.Arrow X Y) : Prop := FibrantSlice.Marked f

private noncomputable abbrev maps (E : FibrantSlice.Object Γ) := mappingSpace (sliceMarking Γ) (base Γ) E
private abbrev roofs (E : FibrantSlice.Object Γ) := Simplicial.nerve (Cocycle.category (D := FibrantSlice.category Γ) marks (base Γ) E)

/-- Postcomposition by the actual written endpoint projection on
    the full hammock mapping simplicial set. -/
noncomputable def endpointHammock (A : TypeAt Γ) :
    Simplicial.Map (maps (wholePathObject A)) (maps (endpointObject A)) :=
  postPoint (sliceMarking Γ) (base Γ) (forward (sliceMarking Γ) (writtenEnds A))

/-- The actual graph boundary is the value of its original forward
    hammock, including both written coordinates. -/
noncomputable def boundaryHammock (A : Family Γ) (a b : Member A) :
    Simplicial.Map Simplicial.Point (maps (endpointObject (familyRepresentative A))) :=
  forward (sliceMarking Γ) (writtenBoundary A a b)

private noncomputable def wholePost (A : Family Γ) (a b : Member A) :=
  post (C := FibrantSlice.category Γ) marks (base Γ) (writtenEndpointPullback A a b).right

/-- A section of the literal fixed-endpoint identity display carries
    the original whole path at its original roof apex. -/
noncomputable def wholeHammock (A : Family Γ) (a b : Member A) :
    Simplicial.Map (roofs (fixedEndpointObject A a b)) (maps (wholePathObject (familyRepresentative A))) :=
  (Simplicial.nerveMap (wholePost A a b)).thenMap (sectionToHammock (wholePathObject (familyRepresentative A)))

/-- The strict endpoint comparison of original roofs gives the actual
    simplicial homotopy from endpoint evaluation of the whole path to
    the fixed graph, in the full reduced hammock mapping space. -/
noncomputable def endpointHammockHomotopy (A : Family Γ) (a b : Member A) :
    Simplicial.Homotopy ((wholeHammock A a b).thenMap (endpointHammock (familyRepresentative A)))
      ((Simplicial.point (roofs (fixedEndpointObject A a b))).thenMap (boundaryHammock A a b)) := by
  let type := familyRepresentative A
  let choice := writtenEnds type
  let entrance := sectionToHammock (endpointObject type)
  let homotopy := Simplicial.nerveHomotopy (identityEndpointHomotopy A a b)
  have fusion :=
    SyntacticCwF.Hammock.RoofWords.toHammock_post (sliceMarking Γ) marks (X := base Γ)
      sliceAcyclicRefinement_marked sliceAcyclicRefinement_marked (fun _ marked => marked.2) choice
  have lower : (Simplicial.nerveMap ((wholePost A a b).comp (post (C := FibrantSlice.category Γ) marks (base Γ) choice))).thenMap entrance =
      (wholeHammock A a b).thenMap (endpointHammock type) :=
    congrArg (fun map => (Simplicial.nerveMap (wholePost A a b)).thenMap map) fusion
  have upper := congrArg (fun map => (Simplicial.point (roofs (fixedEndpointObject A a b))).thenMap map)
    (graphSection_reads (writtenBoundary A a b))
  exact lower ▸ upper ▸ postcompose homotopy entrance

/-- The chosen Kan fibre of the endpoint map over the exact boundary
    point is an actual simplicial set. -/
noncomputable abbrev EndpointFibre (A : Family Γ) (a b : Member A) :=
  fibre (endpointHammock (familyRepresentative A)) (boundaryHammock A a b)

noncomputable def endpointFibreKan (A : Family Γ) (a b : Member A) :
    NatCubical.Glue.Sections.SignatureSimplicialHorn.Kan (Simplicial.point (EndpointFibre A a b)) :=
  fibreKan (endpointHammock (familyRepresentative A)) (boundaryHammock A a b)

/-- The literal section roof nerve maps to the genuine Kan model of
    the homotopy fibre by lifting its chosen boundary homotopy. -/
noncomputable def identityHammockFibre (A : Family Γ) (a b : Member A) :
    Simplicial.Map (roofs (fixedEndpointObject A a b)) (EndpointFibre A a b) :=
  enterFibre (endpointHammock (familyRepresentative A)) (boundaryHammock A a b)
    (wholeHammock A a b) (endpointHammockHomotopy A a b)

end SyntacticCwF.HoTTComprehension.Judgmental.Identities
