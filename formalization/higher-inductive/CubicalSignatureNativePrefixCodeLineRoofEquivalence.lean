import CubicalSignatureNativePrefixCodeLineCanonicalRoofs
import CubicalSignatureMarkedRoofSourceChange
import CubicalSignatureNativeSmallAttachmentRoofRealizationComparison

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineRoofEquivalence

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model category forget)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativePrefixCodeLineCanonicalArrows (sectionFunctor collapse)
open SignatureNativePrefixCodeLineCanonicalRoofs (comparison section_marked collapse_marked)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Transformation)
open RoofNerves
open SignatureGraphRoofPostcomparison (render)
open SignatureNativeSmallAttachmentRoofRealizationComparison (NerveEquivalence)
open GuardedHomotopyZigzags (SimplicialZigzag)
open SignatureCocycleNerveInitiality (InitialAt)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (fills : ∀ X : P.models.Obj, ∀ side,
    UniformFillers (over := ((ends side).family X).family.projection) Cofibrations.original)
  (relative : ∀ side, Preserves (P := P) (ends side))
  (covers : HypercoverSystem (D := category ends) (Marked P ends))
  (source target : Model ends)

/-- Read both legs and every refinement in the actual earlier model
    category. The inherited part of the left mark is unchanged. -/
def reading := render (forget ends) (Marked P ends) P.Marked (fun _ proof => proof.1) source target

private abbrev canonical (X : Model ends) := (sectionFunctor fills).obj X.old

private abbrev push := SignatureMarkedRoofSourceChange.push (Marked P ends) covers ((collapse fills).component source)
  (collapse_marked fills source) target

private abbrev post := SignatureMarkedRoofTargetChange.post (Marked P ends) (canonical fills source)
  ((collapse fills).component target)

private def sourceEquivalence : NerveEquivalence (push fills covers source target) where
  back := SignatureMarkedRoofSourceChange.pull (Marked P ends) covers ((collapse fills).component source) target
  before := .reverse (.step (Nerve.transformationHomotopy (SignatureMarkedRoofSourceChange.unit (Marked P ends) covers
    ((collapse fills).component source) (collapse_marked fills source) target)))
  after := .step (Nerve.transformationHomotopy (SignatureMarkedRoofSourceChange.counit (Marked P ends) covers
    ((collapse fills).component source) (collapse_marked fills source) target))

private def targetEquivalence : NerveEquivalence (post fills source target) where
  back := SignatureMarkedRoofTargetChange.pull (Marked P ends) covers ((collapse fills).component target)
    (collapse_marked fills target) (canonical fills source)
  before := .reverse (.step (SignatureMarkedRoofTargetChange.sourceHomotopy (Marked P ends) covers
    ((collapse fills).component target) (collapse_marked fills target) (canonical fills source)))
  after := .step (SignatureMarkedRoofTargetChange.targetHomotopy (Marked P ends) covers
    ((collapse fills).component target) (collapse_marked fills target) (canonical fills source))

private abbrev lift := render (sectionFunctor fills) P.Marked (Marked P ends) (section_marked fills relative)
  source.old target.old

private theorem lift_read : (lift fills relative source target).comp
    (reading (canonical fills source) (canonical fills target)) =
    Nerve.identity (Cocycle.category (D := P.models) P.Marked source.old target.old) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

private def canonicalEquivalence : NerveEquivalence (reading (canonical fills source) (canonical fills target)) where
  back := lift fills relative source target
  before := .reverse (.step (Nerve.transformationHomotopy
    (comparison fills (section_marked fills relative) source.old target.old)))
  after := (lift_read fills relative source target).symm ▸ .refl _

private abbrev throughCanonical := (push fills covers source target).comp
  ((post fills source target).comp (reading (canonical fills source) (canonical fills target)))

private def readComparison : Transformation (throughCanonical fills covers source target) (reading source target) where
  component roof := ⟨P.models.id roof.apex.old, (P.models.id_then _).trans (P.models.then_id _).symm,
    (P.models.id_then _).trans (P.models.then_id _).symm⟩
  natural move := Cocycle.Refinement.ext (D := P.models) P.Marked
    ((P.models.then_id move.value.native.old).trans (P.models.id_then _).symm)

/-- The original reading functor is an equivalence on the realized
    marked roof nerves for every pair of actual code-line models.
    Its endpoints are the original chosen whole lines. -/
def equivalence : NerveEquivalence (reading source target) := by
  let canonical := (sourceEquivalence fills covers source target).comp
    ((targetEquivalence fills covers source target).comp (canonicalEquivalence fills relative source target))
  let homotopy := SimplicialZigzag.step (Nerve.transformationHomotopy (readComparison fills covers source target))
  let readBack := SimplicialZigzag.reverse homotopy
  exact ⟨canonical.back, .trans (readBack.whiskerAfter canonical.back) canonical.before,
    .trans (readBack.whiskerBefore canonical.back) canonical.after⟩

omit target in
/-- Each original signed line over an earlier homotopy-initial model
    inherits its complete outgoing nerve contractions. -/
def initialOver (prior : InitialAt (C := P.models) P.Marked source.old) :
    InitialAt (C := category ends) (Marked P ends) source :=
  fun target =>
    let compares := equivalence fills relative covers source target
    (prior target.old).retractAlong (reading source target) compares.back compares.before

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineRoofEquivalence
