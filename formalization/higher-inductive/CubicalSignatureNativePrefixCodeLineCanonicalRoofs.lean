import CubicalSignatureNativePrefixCodeLineCanonicalArrows
import CubicalSignatureNativePrefixCodeLineCanonicalCollapse
import CubicalSignatureNativeCodeLineCanonicalMarking
import CubicalSignatureNativeCheckedEndpointMatchingUniform
import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureRoofPostLocalization

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineCanonicalRoofs

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model category forget)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativePrefixCodeLineCanonicalTables (model)
open SignatureNativePrefixCodeLineCanonicalArrows (into_ext sectionFunctor collapse collapse_old)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)
open GuardedCarrierReflection
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Transformation Inverse)
open RoofNerves
open SignatureCocycleNerveInitiality (InitialAt)
open SignatureGraphRoofPostcomparison (render)
open SignatureMarkedRoofTargetChange (post)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (fills : ∀ X : P.models.Obj, ∀ side,
    UniformFillers (over := ((ends side).family X).family.projection) Cofibrations.original)
  (preserves : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    P.Marked f → Marked P ends ((sectionFunctor fills).map f))

private abbrev selected (X : P.models.Obj) := model X (fills X)

variable (source target : P.models.Obj)

private abbrev restrict := render (forget ends) (Marked P ends) P.Marked (fun _ proof => proof.1)
  (selected fills source) (selected fills target)

private abbrev extend := render (sectionFunctor fills) P.Marked (Marked P ends) preserves source target

/-- Applying the canonical section to a roof's old data compares to the
    original roof over the identity of its actual earlier apex. -/
def comparison : Transformation
    (Nerve.identity (Cocycle.category (D := category ends) (Marked P ends) (selected fills source) (selected fills target)))
    ((restrict fills source target).comp (extend fills preserves source target)) where
  component roof :=
    ⟨(collapse fills).component roof.apex, into_ext (fills := fills source) (P.models.id_then _),
      into_ext (fills := fills target) (P.models.id_then _)⟩
  natural move := Cocycle.Refinement.ext (D := category ends) (Marked P ends) ((collapse fills).natural move.value)

variable {source} in
/-- It suffices that the canonical comparison to each target become
    invertible in the ordinary marked localization. The result contracts
    the actual outgoing roof nerve, including all higher simplices. -/
def initialOfInverse (covers : HypercoverSystem (D := category ends) (Marked P ends))
    (unit : ∀ X, Inverse ((Localization.includeMaps (D := category ends) (Marked P ends)).map
      ((collapse fills).component X))) (prior : InitialAt (C := P.models) P.Marked source) :
    InitialAt (C := category ends) (Marked P ends) (selected fills source) := by
  intro X
  let before := restrict fills source X.old
  let after := extend fills preserves source X.old
  let restored := (prior X.old).retractAlong before after
    (.reverse (.step (Nerve.transformationHomotopy (comparison fills preserves source X.old))))
  let changed := SignatureRoofPostLocalization.ofInverse (Marked P ends) (selected fills source)
    covers ((collapse fills).component X) (unit X)
  exact restored.retractAlong (post (Marked P ends) (selected fills source) ((collapse fills).component X))
    changed.back changed.before

omit preserves in
theorem collapse_marked (X : Model ends) : Marked P ends ((collapse fills).component X) :=
  SignatureNativePrefixCodeLineCanonicalCollapse.marked X (fills X.old) ((collapse fills).component X)
    (collapse_old fills X)

variable {source} in
def initial (covers : HypercoverSystem (D := category ends) (Marked P ends))
    (prior : InitialAt (C := P.models) P.Marked source) :
    InitialAt (C := category ends) (Marked P ends) (selected fills source) :=
  initialOfInverse fills preserves (source := source) covers
    (fun X => Localization.inverts (Marked P ends) ((collapse fills).component X) (collapse_marked fills X)) prior

omit preserves in
theorem section_marked (relative : ∀ side, Preserves (P := P) (ends side))
    {X Y : P.models.Obj} (move : P.models.Hom X Y) (marked : P.Marked move) :
    Marked P ends ((sectionFunctor fills).map move) :=
  SignatureNativeCodeLineCanonicalMarking.marked fills move marked
    (fun side => Classical.choice (relative side move marked))

omit preserves in
/-- Uniform endpoint projections and relative uniformity along old marks
    imply homotopy initiality for the exact signed code-line category.
    The endpoint fibres may contain many distinct cubes. -/
def initialFromEndpoints (relative : ∀ side, Preserves (P := P) (ends side))
    (covers : HypercoverSystem (D := category ends) (Marked P ends))
    (prior : InitialAt (C := P.models) P.Marked source) :
    InitialAt (C := category ends) (Marked P ends) (selected fills source) :=
  initial fills (section_marked fills relative) (source := source) covers prior

omit fills preserves in
def fillsOfContracted (contracted : ∀ X : P.models.Obj, ∀ side,
    ContractedFibres ((ends side).family X).family.projection) : ∀ X : P.models.Obj, ∀ side,
    UniformFillers (over := ((ends side).family X).family.projection) Cofibrations.original :=
  fun X side => (contracted X side).toUniformFillers ((ends side).family X).kan

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineCanonicalRoofs
