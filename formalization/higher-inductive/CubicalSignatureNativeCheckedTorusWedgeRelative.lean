import CubicalSignatureNativeCheckedTorusWedge
import CubicalSignatureNativeTorusWedgeEquivalences

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusWedgeRelative

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeCheckedTorusWedge (attached readFunctor)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeRawTorusProduct (Wedge wedge)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofLocalization (Functor Inverse)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)

private def swap (A B : Context.{u}) : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

private abbrev readShape := attachment site.input Wedge.{u}

private def parameterFirst (X : Model (attached site)) : Model (readShape site) where
  display := X.display
  name := ⟨(swap (site.input.space X.old) Wedge).thenMap X.name.value, fun x => X.name.over x.swap⟩

private def wedgeFirst (X : Model (readShape site)) : Model (attached site) where
  display := X.display
  name := ⟨(swap Wedge (site.input.space X.old)).thenMap X.name.value, fun x => X.name.over x.swap⟩

/-- Switch only the written order of the parameter and the wedge.
    The checked display, the old arrow and the markedness are literal. -/
def parameterFirstFunctor : Functor (category (attached site)) (category (readShape site)) where
  obj := parameterFirst site
  map {X _} f := ⟨f.display, congrArg (swap (site.input.space X.old) Wedge).thenMap f.reads⟩
  map_id _ := Arrow.ext rfl rfl
  map_comp _ _ := Arrow.ext rfl rfl

def wedgeFirstFunctor : Functor (category (readShape site)) (category (attached site)) where
  obj := wedgeFirst site
  map {X _} f := ⟨f.display, congrArg (swap Wedge (site.input.space X.old)).thenMap f.reads⟩
  map_id _ := Arrow.ext rfl rfl
  map_comp _ _ := Arrow.ext rfl rfl

theorem parameterThenWedge : (parameterFirstFunctor site).comp (wedgeFirstFunctor site) =
    RoofNerves.Nerve.identity (category (attached site)) := by
  apply Functor.ext <;> rfl

theorem wedgeThenParameter : (wedgeFirstFunctor site).comp (parameterFirstFunctor site) =
    RoofNerves.Nerve.identity (category (readShape site)) := by
  apply Functor.ext <;> rfl

theorem mark_agrees {X Y : Model (attached site)} (f : Arrow X Y) :
    Marked (readShape site) ((parameterFirstFunctor site).map f) ↔ Marked (attached site) f := Iff.rfl

variable (host : Host.{u}) (converts : Reflexive host) (X : (installed site host converts).models.Obj)
  (base : ∀ Y : P.models.Obj, Small.{u} (site.input.space Y))

abbrev chosen := ((readFunctor site host converts).comp (parameterFirstFunctor site)).obj X

/-- The named wedge in this comparison is the actual reading of the
    chosen native four-declaration model. -/
def equivalence := SignatureNativeTorusWedgeEquivalences.equivalence site.input base (chosen site host converts X)

def compareFreeInverse : Inverse
    (SignatureNativeTorusWedgeEquivalences.compareFree site.input base (chosen site host converts X)) :=
  SignatureNativeTorusWedgeEquivalences.compareFreeInverse site.input base (chosen site host converts X)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusWedgeRelative
