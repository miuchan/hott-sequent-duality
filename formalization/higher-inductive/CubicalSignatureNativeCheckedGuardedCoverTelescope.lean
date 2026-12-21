import CubicalSignatureNativeCheckedGuardedTelescope
import CubicalSignatureNativeCheckedOpeningUniformity
import CubicalSignatureNativePositiveMarkerObstruction

namespace NatCubical.Glue.Sections.SignatureNativeCheckedGuardedCoverTelescope

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawSignature checkSignature)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (Stage CheckedHead ResultGeometry Continuation rule installed checked)
open SignatureNativeCheckedOpeningCartesian (openedSmall ofLift)
open SignatureNativeCheckedOpeningUniformity (Uniform thenMap opening toCell)
open SignatureNativeGuardedAttachmentCandidates (attachment small)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeGuardedMatchingContraction (relative)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total}
  (head : CheckedHead.{u,v} host site written formed)

/-- Before opening the declaration, retain the original result and
    seed geometry. The initial input projection needs uniform relative
    lifts, and the original marks then provide all the positive tests. -/
structure Admission where
  result : ResultGeometry head.result
  beforeSmall : ∀ X, Small.{u} (site.input.space X)
  beforeUniform : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → Uniform f head.originalIndex
  seed : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → (head.seed.change f).Lift

variable (ready : Admission head)

include ready in
theorem inputSmall (X : P.models.Obj) : Small.{u} ((rule head).input.space X) :=
  openedSmall X head.opened (ready.beforeSmall X)

/-- The actual original nested opening supplies the exact relative
    matching lift on each terminal constructor input. -/
def cells {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f) :
    UniformFillers (over := (relative (rule head) f).cell) Cofibrations.original := by
  apply toCell f (rule head)
  change Uniform f head.named.index
  exact head.retainedIndex ▸ thenMap f head.opened.arityProjection head.originalIndex
    (opening f marked head.opened) (ready.beforeUniform f marked)

private abbrev seedSmall (X : P.models.Obj) : Small.{u} (head.seed.family X).family.total :=
  displayedSmall (head.seed.family X).family (ready.result.small X)

/-- The installed prefix and its actual accepted clauses are the same
    selectable attachment as before, with a weaker initiality criterion. -/
def install (stage : Stage (B := B)) (current : stage.old = P) : Stage (B := B) := by
  subst P
  exact {
    old := installed head
    center := candidate ready.result.small (small (rule head) (seedSmall head ready stage.center) (inputSmall head ready stage.center))
    initial := SignatureNativeGuardedCoverInitiality.localizedInitial (rule head)
      ready.result.small (seedSmall head ready) (inputSmall head ready) stage.initial
      (fun f marked => (ready.result.uniform f marked).kan)
      (fun f marked => ofLift (head.seed.change f) (ready.seed f marked)) (cells head ready) }

set_option genSizeOf false in
/-- Run the original position-dependent checked tape with no separate
    Cartesian premise for either kind of positive binder. -/
inductive Tape {B : Context.{u}} (host : Host.{u}) :
    {first : Stage (B := B)} → {starting : Scope.{u}} → Site first.old.paths starting →
      RawSignature → Stage (B := B) → Scope.{u} → Type (max (u+3) (v+1)) where
  | finish {first : Stage (B := B)} {starting : Scope.{u}} (site : Site first.old.paths starting) :
    Tape host site [] first starting
  | next {first last : Stage (B := B)} {starting ending : Scope.{u}} {site : Site first.old.paths starting}
      {written : RawType} {rest : RawSignature} {formed : TypeForm starting.total}
      (head : CheckedHead.{u,v} host site written formed) (ready : Admission head)
      (opens : Continuation first site head)
      (tail : Tape host (first := install head ready first rfl) opens.site rest last ending) :
    Tape host site (written :: rest) last ending

namespace Tape

variable {first last : Stage (B := B)} {starting ending : Scope.{u}} {site : Site first.old.paths starting}
  {written : RawSignature} (tape : Tape.{u,v} host site written last ending)

include tape in
theorem checks : checkSignature host starting written = some ending := by
  apply (SignatureKaposiKovacsSyntax.checkSignature_iff host).mpr
  induction tape with
  | finish _ => exact .empty _
  | next head _ _ _ tail => exact .extend head.recipe.derives tail

def certified :
    {_initial : Initial (D := Localization.category (D := last.old.models) last.old.Marked) last.center //
      checkSignature host starting written = some ending} :=
  ⟨last.initial, tape.checks⟩

end Tape

section ActualCollapse

open SignatureNativePositiveMarkerObstruction (base collapse collapse_marked codeRead checked_positive_not_cartesian)
open SignatureNativeMixedRecipeCompiler (Positive)
open SignatureNativeCheckedOpeningCartesian (Cartesian)

variable (host : Host.{0})

/-- At the original accepted positive variable, the concrete marked
    collapse supplies the uniform matching test and fails the previous
    Cartesian test on the very same input. -/
def collapse_example :
    Uniform (P := (Prefix.native base).paths) collapse (Positive.prior (.fibre (codeRead host))) ×
      PLift (¬ Nonempty (Cartesian (P := (Prefix.native base).paths) collapse (Positive.prior (.fibre (codeRead host))))) :=
  ⟨SignatureNativeCheckedOpeningUniformity.positive (P := Prefix.native base)
    collapse collapse_marked (.fibre (codeRead host)), ⟨checked_positive_not_cartesian host⟩⟩

end ActualCollapse

end
end NatCubical.Glue.Sections.SignatureNativeCheckedGuardedCoverTelescope
