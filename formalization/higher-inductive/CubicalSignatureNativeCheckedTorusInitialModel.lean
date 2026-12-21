import CubicalSignatureNativeCheckedTorusCategoricalEquivalence
import CubicalSignatureNativeTorusCommonRoofInitiality

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusInitialModel

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentProducts (attachment restrictModel)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativeSmallAttachmentInitiality (localizedInitial)
open SignatureNativeSmallAttachmentInitialTransport (restrictInitial)
open SignatureNativeTorusCommonInitialModel (Common commonSmall globular globularLifts)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusMarkedReplacement (normalized presentModel normalizationComparison normalizationInverse)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth Marked)
open SignatureNativeCheckedTorusCategoricalEquivalence (intoSelected)
open SignatureNativeCheckedTorusRecordedFactors (fromChecks)
open SignatureNativeCheckedTorusGraphSelectedFactor (selected_packet)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection
open LocalizedEquivalence (fullImage reverse)
open RoofLocalization (Inverse)

universe u v w x y

noncomputable section

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
variable (host : Host.{u}) (converts : Reflexive host)
variable (small : ∀ X : P.models.Obj, Small.{u} (site.input.space X))

abbrev Native := Localization.category (D := fifth site host converts) (@Marked B P scope site host (@converts))

private def sourceOfInitial {C : SortCategory.{v,w}} {start final : C.Obj}
    (arrow : C.Hom start final) (inverse : Inverse arrow) (initial : Initial (D := C) final) : Initial (D := C) start where
  arrow goal := C.thenDo arrow (initial.arrow goal)
  unique goal other := by
    let back : Inverse inverse.inv := ⟨arrow, inverse.inv_forward, inverse.forward_inv⟩
    apply Inverse.cancel_left back
    exact (initial.unique goal _).trans (initial.unique goal _).symm

private def reverseEquivalence {C : SortCategory.{v,w}} {D : SortCategory.{x,y}}
    (e : LocalizedEquivalence.Data C D) : LocalizedEquivalence.Data D C where
  forward := e.backward
  backward := e.forward
  unit := reverse e.counit e.counitInverse
  counit := reverse e.unit e.unitInverse
  unitInverse X := ⟨e.counit.component X, (e.counitInverse X).inv_forward, (e.counitInverse X).forward_inv⟩
  counitInverse X := ⟨e.unit.component X, (e.unitInverse X).inv_forward, (e.unitInverse X).forward_inv⟩

private def backInitial {C : SortCategory.{v,w}} {D : SortCategory.{x,y}} (e : LocalizedEquivalence.Data C D)
    {start : D.Obj} (initial : Initial (D := D) start) : (X : C.Obj) × Initial (D := C) X :=
  ⟨e.backward.obj start, (reverseEquivalence e).initialForward initial⟩

variable {start : P.models.Obj}

private abbrev bigSize := SignatureNativeSmallAttachmentProducts.small site.input Common.{u} (small start) commonSmall

/-- The globular name on the actual checked torus comes from restricting
the same chosen two-sweep completed carrier used by the raw presentation. -/
abbrev globularModel (start : P.models.Obj) :=
  restrictModel site.input globular (candidate (attached := attachment site.input Common.{u}) small
    (bigSize site small (start := start)))

/-- Replace the two recorded horns by the actual checker-selected whole
horns and return the native fifth member, retaining its checked prefix. -/
def selectedModel (start : P.models.Obj) : (fifth site host converts).Obj :=
  normalized site host converts (globularModel site small start)

private def initialGlobular (earlier : Initial (D := P.models) start) :
    Initial (D := Localized (attachment site.input Globular.{u})) (globularModel site small start) :=
  restrictInitial site.input globular small commonSmall (fun X => globularLifts (site.input.space X))
    (localizedInitial (attachment site.input Common.{u}) small (bigSize site small (start := start)) earlier)

private abbrev present := presentModel site host converts

private def initialPresented (earlier : Initial (D := P.models) start) :
    Initial (D := Localized (attachment site.input Globular.{u})) ((present site host converts) (selectedModel site host converts small start)) :=
  sourceOfInitial (normalizationComparison site host converts (globularModel site small start))
    (normalizationInverse site host converts (globularModel site small start)) (initialGlobular site small earlier)

private abbrev Image := fullImage (C := Localized (attachment site.input Globular.{u})) (present site host converts)

private def comparison : LocalizedEquivalence.Data (Native site host converts) (Image site host converts) :=
  (@intoSelected B P scope site host (@converts) small
    (@fromChecks B P scope site host (@converts) small (@selected_packet B P scope site host (@converts)))).val

/-- Read the selected globular name at the native fifth declaration. -/
def model (start : P.models.Obj) : (fifth site host converts).Obj :=
  (comparison site host converts small).backward.obj (selectedModel site host converts small start)

private def selectedInitial (earlier : Initial (D := P.models) start) :
    Initial (D := Image site host converts) (selectedModel site host converts small start) := by
  let selected := selectedModel site host converts small start
  exact ⟨fun target => (initialPresented site host converts small earlier).arrow ((present site host converts) target),
    fun target arrow => (initialPresented site host converts small earlier).unique ((present site host converts) target) arrow⟩

/-- The normalized fifth model is initial in the ordinary marked native
localization, by the full, faithful comparison with its globular name. -/
def initial (earlier : Initial (D := P.models) start) :
    (X : (Native site host converts).Obj) × Initial (D := Native site host converts) X :=
  @backInitial (Native site host converts) (Image site host converts) (comparison site host converts small)
    (selectedModel site host converts small start) (selectedInitial site host converts small earlier)

include small in
/-- The original written higher identity passes the source checker and
the chosen completed interpretation yields an initial native model. -/
theorem checked_initial (earlier : Initial (D := P.models) start) :
    ∃ final, checkSignature host scope SignatureNativeCheckedTorus.written = some final ∧
      Nonempty ((X : (Native site host converts).Obj) × Initial (D := Native site host converts) X) := by
  obtain ⟨_, _, checked⟩ := SignatureNativeCheckedTorus.checks scope host converts
  exact ⟨_, checked, ⟨initial site host converts small earlier⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusInitialModel
