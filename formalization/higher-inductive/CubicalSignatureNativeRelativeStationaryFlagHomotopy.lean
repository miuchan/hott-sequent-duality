import CubicalSignatureNativeRelativeStationaryDiagram
import CubicalSignatureSubdivisionBoundaryCatalogue
import CubicalSignatureInverseFlagFunctors

namespace NatCubical.Glue.Sections.SignatureNativeRelativeStationaryFlagHomotopy

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureSubdivisionBoundaryAnchor (Flag OnBoundary)
open SignatureSubdivisionBoundaryCatalogue (shape)
open SignatureNativeRelativeStationaryDiagram (common endpoints evaluation_natural)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open GuardedHomotopyZigzags (SimplicialZigzag)
open RoofNerves

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {V : Type (u+1)} (precedes : V → V → Prop) (boundary : V → Bool)
  (input : Functor (SignatureSubdivisionBoundaryAnchor.category precedes) (category arity cell X Y))
  (cut : Nat) (boundaryBound : ∀ i : Flag precedes, OnBoundary boundary i → i.vertices.length < cut)
  (D : SignatureNativeRelativeStationaryDiagram.Data arity cell (shape arity cell precedes boundary input cut boundaryBound))

def endpointData (side : Bool) : SignatureInverseFlagFunctors.Data precedes (category arity cell X Y) :=
  ⟨(endpoints D side).sort, (endpoints D side).arrow, (endpoints D side).arrow_compose⟩

def commonData : SignatureInverseFlagFunctors.Data precedes (category arity cell X Y) :=
  ⟨(common D).sort, (common D).arrow, (common D).arrow_compose⟩

abbrev endpointFunctor (side : Bool) := SignatureInverseFlagFunctors.functor
  (endpointData arity cell precedes boundary input cut boundaryBound D side)

abbrev commonFunctor := SignatureInverseFlagFunctors.functor (commonData arity cell precedes boundary input cut boundaryBound D)

def evaluates (side : Bool) : Transformation (commonFunctor arity cell precedes boundary input cut boundaryBound D)
    (endpointFunctor arity cell precedes boundary input cut boundaryBound D side) :=
  SignatureInverseFlagFunctors.transformation (commonData arity cell precedes boundary input cut boundaryBound D)
    (endpointData arity cell precedes boundary input cut boundaryBound D side)
    (SignatureNativeRelativeStationaryDiagram.evaluation D side) (fun edge => evaluation_natural D edge side)

theorem evaluations_marked (side : Bool) (i : Flag precedes) :
    Marked (attachment arity cell) ((evaluates arity cell precedes boundary input cut boundaryBound D side).component i).value :=
  SignatureNativeRelativeStationaryDiagram.evaluation_marked D side i

/-- The genuine simplicial zigzag on the full nerves of the two flag
    diagrams, with the original strict degeneracy and face operations. -/
theorem homotopy : SimplicialZigzag (endpointFunctor arity cell precedes boundary input cut boundaryBound D false)
    (endpointFunctor arity cell precedes boundary input cut boundaryBound D true) :=
  .trans (.reverse (.step (Nerve.transformationHomotopy (evaluates arity cell precedes boundary input cut boundaryBound D false))))
    (.step (Nerve.transformationHomotopy (evaluates arity cell precedes boundary input cut boundaryBound D true)))

end
end NatCubical.Glue.Sections.SignatureNativeRelativeStationaryFlagHomotopy
