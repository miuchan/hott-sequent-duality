import SyntacticCwFHoTTJudgmentalIdentityHammockFibre
import SyntacticCwFHoTTJudgmentalRoofQuillenBFiniteSimplex

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open SyntacticCwF.Hammock.RoofEndpointComma
open FibrantSlice (Object WeakRoof weakRoofs)
open FibrantSlice.RoofEndpointTransport
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureMarkedRoofTargetChange (post)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

variable {Γ : TelescopeContext}

private abbrev base (Γ : TelescopeContext) := FibrantSlice.terminal Γ

/-- The same exact graph boundary, now read in the weak roof category
    used by the endpoint over-comma resolution. -/
noncomputable def weakBoundaryGraph (A : Family Γ) (a b : Member A) :
    WeakRoof (base Γ) (endpointObject (familyRepresentative A)) :=
  graph (C := FibrantSlice.category Γ) FibrantSlice.Weak (base Γ) (writtenBoundary A a b)
    (FibrantSlice.marked_identity (base Γ)).2

private theorem terminalUnique {R : Object Γ} (first next : FibrantSlice.Arrow R (base Γ)) : first = next :=
  (FibrantSlice.toTerminal_unique first).trans (FibrantSlice.toTerminal_unique next).symm

private noncomputable def weakIdentityToComma (A : Family Γ) (a b : Member A) :=
  sectionsToComma (C := FibrantSlice.category Γ) FibrantSlice.Weak (base Γ) (writtenBoundary A a b)
    (FibrantSlice.marked_identity (base Γ)).2 (writtenEndpointPullback A a b) terminalUnique

private noncomputable def weakIdentityCommaIso (A : Family Γ) (a b : Member A) :
    Inverse (E := Simplicial.category) (Simplicial.nerveMap (weakIdentityToComma A a b)) :=
  sectionNerveIso (C := FibrantSlice.category Γ) FibrantSlice.Weak (base Γ) (writtenBoundary A a b)
    (FibrantSlice.marked_identity (base Γ)).2 (writtenEndpointPullback A a b) terminalUnique

private def changeVertex {X A D : Object Γ} {d : FibrantSlice.Arrow A D} {first next : WeakRoof X D}
    (same : first = next) :
    Simplicial.Map (Simplicial.nerve (Hammock.RoofEndpointComma.category (C := FibrantSlice.category Γ) FibrantSlice.Weak d first))
      (Simplicial.nerve (Hammock.RoofEndpointComma.category (C := FibrantSlice.category Γ) FibrantSlice.Weak d next)) := by
  cases same
  exact Simplicial.Map.identity _

private def changeVertexInverse {X A D : Object Γ} {d : FibrantSlice.Arrow A D} {first next : WeakRoof X D}
    (same : first = next) :
    Inverse (E := Simplicial.category) (changeVertex (d := d) same) := by
  cases same
  exact ⟨Simplicial.Map.identity _, rfl, rfl⟩

variable (A : Family Γ) (a b : Member A)

private noncomputable abbrev endpointPost :=
  post (C := FibrantSlice.category Γ) FibrantSlice.Weak (base Γ) (writtenEnds (familyRepresentative A))

variable {n : Nat} (simplex : Nerve.Simplex (weakRoofs (base Γ) (endpointObject (familyRepresentative A))) n)
  (i : Fin (n+1)) (named : simplex.obj i = weakBoundaryGraph A a b)

/-- The original marked section roofs of the literal identity display
    enter the strict preimage of any actual finite endpoint-roof simplex
    whose specified vertex is the original two-endpoint graph. -/
noncomputable def identityIntoFiniteFibre :
    Simplicial.Map
      (Simplicial.nerve (HammockRoofWords.sliceAcyclicRoofs (base Γ) (fixedEndpointObject A a b)))
      (QuillenB.simplexPullback (endpointPost A) simplex) :=
  (((Simplicial.nerveMap (FibrantSlice.FunctionalReplacement.includeAcyclic (base Γ) (fixedEndpointObject A a b))).thenMap
    (Simplicial.nerveMap (weakIdentityToComma A a b))).thenMap
      (changeVertex (d := writtenEnds (familyRepresentative A)) named.symm)).thenMap
      (vertexOverCommaIntoSimplex (d := writtenEnds (familyRepresentative A)) simplex i)

/-- The whole comparison with the finite simplex inverse image is
    inverted by native realization. It preserves the original
    endpoint pair and every actual refinement of the identity roof. -/
noncomputable def realizedIdentityIntoFiniteFibre :
    Inverse (nativeRealization.functor.map (identityIntoFiniteFibre A a b simplex i named)) := by
  let chart := weakIdentityCommaIso A a b
  let reindex := changeVertexInverse (d := writtenEnds (familyRepresentative A)) named.symm
  exact nativeRealization.composed
    (nativeRealization.composed
      (nativeRealization.composed
        (FibrantSlice.FunctionalReplacement.realizedAcyclicInclusionInverse (base Γ) (fixedEndpointObject A a b))
        (nativeRealization.strictInverse _ chart.inv chart.forward_inv chart.inv_forward))
      (nativeRealization.strictInverse _ reindex.inv reindex.forward_inv reindex.inv_forward))
    (realizedVertexOverCommaIntoSimplex (writtenEnds_display (familyRepresentative A)) simplex i)

end SyntacticCwF.HoTTComprehension.Judgmental.Identities
