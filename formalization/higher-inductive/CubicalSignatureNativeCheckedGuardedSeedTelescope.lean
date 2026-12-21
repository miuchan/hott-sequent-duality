import CubicalSignatureNativeCheckedGuardedCoverTelescope
import CubicalSignatureNativeGuardedSeedCoverInitiality

namespace NatCubical.Glue.Sections.SignatureNativeCheckedGuardedSeedTelescope

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawSignature checkSignature)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (Stage CheckedHead ResultGeometry Continuation rule installed)
open SignatureNativeCheckedOpeningCartesian (openedSmall)
open SignatureNativeCheckedOpeningUniformity (Uniform thenMap opening toCell)
open SignatureNativeGuardedAttachmentCandidates (attachment small)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeGuardedMatchingContraction (relative)
open SignatureNativeGuardedSeedCoverInitiality (SeedBoundaryCartesian ofBoundary)
open SignatureNativeGuardedCompatibleContractions (Compatible)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres UniformFillers)
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total}
  (head : CheckedHead.{u,v} host site written formed)

/-- Every reached marked arrow need only carry compatible contraction
    data on the actual selected guard, seed and input. -/
structure Admission where
  result : ResultGeometry head.result
  inputSmall : ∀ X, Small.{u} ((rule head).input.space X)
  matching : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → Compatible (relative (rule head) f)

section Opening

variable (beforeUniform : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → Uniform f head.originalIndex)

private def cells {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f) :
    UniformFillers (over := (relative (rule head) f).cell) Cofibrations.original := by
  apply toCell f (rule head)
  change Uniform f head.named.index
  exact head.retainedIndex ▸ thenMap f head.opened.arityProjection head.originalIndex
    (opening f marked head.opened) (beforeUniform f marked)

/-- All binder-level input conditions still follow from the reached
    original checker opening. Seed uniqueness is replaced by the
    contracted seed and the exact boundary square. -/
def Admission.ofBoundary (result : ResultGeometry head.result)
    (beforeSmall : ∀ X, Small.{u} (site.input.space X))
    (seeds : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      ContractedFibres (relative (rule head) f).seed)
    (boundary : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      SeedBoundaryCartesian (rule head) f) :
    Admission head where
  result := result
  inputSmall X := openedSmall X head.opened (beforeSmall X)
  matching f marked := SignatureNativeGuardedSeedCoverInitiality.ofBoundary (rule head) f (seeds f marked) (cells head beforeUniform f marked) (boundary f marked)

end Opening

variable (ready : Admission head)

private abbrev seedSmall (X : P.models.Obj) : Small.{u} (head.seed.family X).family.total :=
  displayedSmall (head.seed.family X).family (ready.result.small X)

/-- Adjoin the same checked constructor with the contracted matching
    criterion on its earlier seed, preserving every original face. -/
def install (stage : Stage (B := B)) (current : stage.old = P) : Stage (B := B) := by
  subst P
  exact {
    old := installed head
    center := candidate ready.result.small (small (rule head) (seedSmall head ready stage.center) (ready.inputSmall stage.center))
    initial := SignatureNativeGuardedSeedCoverInitiality.localizedInitial (rule head)
      ready.result.small (seedSmall head ready) ready.inputSmall stage.initial
      (fun f marked => (ready.result.uniform f marked).kan) ready.matching }

set_option genSizeOf false in
/-- The same original written tape can run with this local criterion
    at any of its admitted guarded declarations. -/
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
  | next head _ _ _ prior => exact .extend head.recipe.derives prior

def certified :
    {_initial : Initial (D := Localization.category (D := last.old.models) last.old.Marked) last.center //
      checkSignature host starting written = some ending} :=
  ⟨last.initial, tape.checks⟩

end Tape
end
end NatCubical.Glue.Sections.SignatureNativeCheckedGuardedSeedTelescope
