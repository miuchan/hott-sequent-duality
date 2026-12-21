import SyntacticCwFQuillenBGlobal
import SyntacticCwFHoTTJudgmentalRoofQuillenBFiniteSimplex
import SyntacticCwFHoTTJudgmentalIdentityEndpointComma
import SyntacticCwFHoTTJudgmentalFibrantSliceAcyclicRoofs

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.RoofEndpointTransport

open SyntacticCwF.Hammock.RoofEndpointComma
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.SignatureMarkedRoofTargetChange (post)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open NatCubical.Glue.Sections.SignatureSimplicialNamedHomotopyFibre (fibre)
open NatCubical.Glue.Sections.SignatureSimplicialFibreFromBaseVertex (strictToHomotopy)

variable {B : TelescopeContext} {X A D : Object B} (d : Arrow A D)
private abbrev posting := post (C := category B) Weak X d

/-- The actual Kan model of the fibre of the global weak-roof comma
    resolution over the original named boundary roof. -/
noncomputable abbrev ResolvedFibre (boundary : WeakRoof X D) :=
  fibre (QuillenB.baseNerve (posting (X := X) d)) (Simplicial.vertex boundary)

/-- Compare the whole original over-comma nerve to the actual chosen
    Kan fibre, preserving the old apex and its two original legs. -/
noncomputable def overCommaToResolvedFibre (boundary : WeakRoof X D) :
    Simplicial.Map (Simplicial.nerve (Hammock.RoofEndpointComma.category (C := category B) Weak d boundary))
      (ResolvedFibre d boundary) :=
  ((Simplicial.nerveMap (toQuillenFibre d boundary)).thenMap
    (QuillenB.strictVertexChart (posting (X := X) d) boundary)).thenMap
    (strictToHomotopy (QuillenB.baseNerve (posting (X := X) d)) (Simplicial.vertex boundary))

/-- Actual Quillen B for the weak-roof endpoint comparison along any
    slice display. No external fibrewise or simplicial recognition
    theorem is assumed. -/
noncomputable def realizedOverCommaFibre (display : Display d) (boundary : WeakRoof X D) :
    Inverse (nativeRealization.functor.map (overCommaToResolvedFibre d boundary)) := by
  let first := Simplicial.nerveMap (toQuillenFibre d boundary)
  let next := (QuillenB.strictVertexChart (posting (X := X) d) boundary).thenMap
    (strictToHomotopy (QuillenB.baseNerve (posting (X := X) d)) (Simplicial.vertex boundary))
  change Inverse (nativeRealization.functor.map (first.thenMap next))
  exact nativeRealization.composed (realizedQuillenFibre d boundary)
    (QuillenB.realizedCommaFibre (posting (X := X) d) boundary
      (fun edge => realizedQuillenTransition display edge))

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.RoofEndpointTransport

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open SyntacticCwF.Hammock.RoofEndpointComma
open FibrantSlice.RoofEndpointTransport
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

variable {Γ : TelescopeContext} (A : Family Γ) (a b : Member A)

private abbrev base (Γ : TelescopeContext) := FibrantSlice.terminal Γ
private abbrev weak {X Y : FibrantSlice.Object Γ} (f : FibrantSlice.Arrow X Y) := FibrantSlice.Weak f

/-- The exact original endpoint graph, reclassified as a weak roof. -/
noncomputable def resolvedBoundary :
    FibrantSlice.WeakRoof (base Γ) (endpointObject (familyRepresentative A)) :=
  graph (C := FibrantSlice.category Γ) weak (base Γ) (writtenBoundary A a b)
    (FibrantSlice.marked_identity (base Γ)).2

private theorem terminalUnique {R : FibrantSlice.Object Γ} (first next : FibrantSlice.Arrow R (base Γ)) : first = next :=
  (FibrantSlice.toTerminal_unique first).trans (FibrantSlice.toTerminal_unique next).symm

private noncomputable def toComma :=
  sectionsToComma (C := FibrantSlice.category Γ) weak (base Γ) (writtenBoundary A a b)
    (FibrantSlice.marked_identity (base Γ)).2 (writtenEndpointPullback A a b) terminalUnique

/-- The canonical map from the original acyclic section roofs of the
    literal identity display into the global resolved Kan fibre at
    the exact written two-endpoint graph. -/
noncomputable def identityToResolvedFibre :=
  ((Simplicial.nerveMap (FibrantSlice.FunctionalReplacement.includeAcyclic (base Γ) (fixedEndpointObject A a b))).thenMap
    (Simplicial.nerveMap (toComma A a b))).thenMap
    (overCommaToResolvedFibre (writtenEnds (familyRepresentative A)) (resolvedBoundary A a b))

/-- The actual iterated identity display presents the global Kan
    homotopy fibre of the weak-roof endpoint comma resolution. -/
noncomputable def realizedIdentityResolvedFibre :
    Inverse (nativeRealization.functor.map (identityToResolvedFibre A a b)) := by
  let iso := sectionNerveIso (C := FibrantSlice.category Γ) weak (base Γ) (writtenBoundary A a b)
    (FibrantSlice.marked_identity (base Γ)).2 (writtenEndpointPullback A a b) terminalUnique
  exact nativeRealization.composed
    (nativeRealization.composed
      (FibrantSlice.FunctionalReplacement.realizedAcyclicInclusionInverse (base Γ) (fixedEndpointObject A a b))
      (nativeRealization.strictInverse _ iso.inv iso.forward_inv iso.inv_forward))
    (realizedOverCommaFibre (writtenEnds (familyRepresentative A)) (writtenEnds_display (familyRepresentative A))
      (resolvedBoundary A a b))

end SyntacticCwF.HoTTComprehension.Judgmental.Identities
