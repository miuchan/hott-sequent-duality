import CubicalSignatureMarkedCommaBaseChange
import CubicalSignatureNativeCheckedTorusWedgeRelative

namespace NatCubical.Glue.Sections

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeRawTorusProduct (Wedge Torus wedge)
open SignatureNativeTorusCommonInitialModel (Common original globular commonSmall originalLifts globularLifts)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusWedgeEquivalences (under originalEquivalence globularEquivalence equivalence
  globularWedge commonWedge original_wedge globular_wedge)
open SignatureNativeSmallAttachmentProducts (attachment restrict marked)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeKanLeftLifting (Lifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofLocalization (Functor)
open LocalizedEquivalence (FunctorIso)

universe u

noncomputable section

namespace SignatureNativeTorusWedgeBaseChange

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths)
  (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))
  {first next : Model (attachment arity Wedge.{u})}

/-- Any strict wedge arrow induces change of the entire chosen route. -/
def change {Cell : Context.{u}} (reads : Map Wedge.{u} Cell) (f : Arrow first next) :
    Functor (under arity next reads) (under arity first reads) :=
  MarkedComma.localizedPrecompose (restrict arity reads) (Marked (attachment arity Cell)) f

private theorem originalObservation : (restrict arity original.{u}).comp (restrict arity wedge) =
    restrict arity commonWedge :=
  (show _ = restrict arity (wedge.thenMap original) from rfl).trans (congrArg (restrict arity) original_wedge)

private theorem globularObservation : (restrict arity globular.{u}).comp (restrict arity globularWedge) =
    restrict arity commonWedge :=
  (show _ = restrict arity (globularWedge.thenMap globular) from rfl).trans
    (congrArg (restrict arity) globular_wedge)

private abbrev underComparison {Cell : Context.{u}} (reads : Map Wedge.{u} Cell) (along : Map Cell Common.{u})
    (lifts : ∀ X : P.models.Obj, Lifts (tensor (Map.identityMap (arity.space X)) along))
    (chosen : Model (attachment arity Wedge.{u})) :=
  SignatureNativeSmallAttachmentNamedEquivalence.equivalence arity along base commonSmall lifts (restrict arity reads) chosen

private theorem under_comparison_natural {Cell : Context.{u}} (reads : Map Wedge.{u} Cell) (along : Map Cell Common.{u})
    (lifts : ∀ X : P.models.Obj, Lifts (tensor (Map.identityMap (arity.space X)) along))
    (observed : (restrict arity along).comp (restrict arity reads) = restrict arity commonWedge)
    (f : Arrow first next) :
    (change arity commonWedge f).comp
        (MarkedComma.transportObservation _ (Marked (attachment arity Common)) observed first
          (underComparison arity base reads along lifts first)).backward =
      (MarkedComma.transportObservation _ (Marked (attachment arity Common)) observed next
          (underComparison arity base reads along lifts next)).backward.comp (change arity reads f) :=
  MarkedComma.transported_restrict_precompose (restrict arity reads) (Marked (attachment arity Cell))
    (restrict arity along) (Marked (attachment arity Common)) (fun g weak => (marked arity along g).2 weak)
    observed (underComparison arity base reads along lifts first) (underComparison arity base reads along lifts next) rfl rfl f

theorem original_restriction (f : Arrow first next) :
    (change arity commonWedge f).comp (originalEquivalence arity base first).backward =
      (originalEquivalence arity base next).backward.comp (change arity wedge f) :=
  under_comparison_natural arity base wedge original (fun X => originalLifts (arity.space X)) (originalObservation arity) f

theorem globular_restriction (f : Arrow first next) :
    (change arity commonWedge f).comp (globularEquivalence arity base first).backward =
      (globularEquivalence arity base next).backward.comp (change arity globularWedge f) :=
  under_comparison_natural arity base globularWedge globular (fun X => globularLifts (arity.space X)) (globularObservation arity) f

def original_extension (f : Arrow first next) :
    FunctorIso ((originalEquivalence arity base next).forward.comp (change arity commonWedge f))
      ((change arity wedge f).comp (originalEquivalence arity base first).forward) :=
  LocalizedEquivalence.extensionComparison (originalEquivalence arity base first) (originalEquivalence arity base next)
    (change arity wedge f) (change arity commonWedge f) (original_restriction arity base f)

def globular_extension (f : Arrow first next) :
    FunctorIso ((globularEquivalence arity base next).forward.comp (change arity commonWedge f))
      ((change arity globularWedge f).comp (globularEquivalence arity base first).forward) :=
  LocalizedEquivalence.extensionComparison (globularEquivalence arity base first) (globularEquivalence arity base next)
    (change arity globularWedge f) (change arity commonWedge f) (globular_restriction arity base f)

/-- The raw-to-globular comparison over a named wedge commutes up to
    natural isomorphism with every strict change of that wedge. -/
def comparison (f : Arrow first next) :
    FunctorIso ((equivalence arity base next).forward.comp (change arity globularWedge f))
      ((change arity wedge f).comp (equivalence arity base first).forward) := by
  change FunctorIso ((originalEquivalence arity base next).forward.comp
      ((globularEquivalence arity base next).backward.comp (change arity globularWedge f)))
    ((change arity wedge f).comp ((originalEquivalence arity base first).forward.comp
      (globularEquivalence arity base first).backward))
  rw [← globular_restriction arity base f]
  exact (original_extension arity base f).postcomp (globularEquivalence arity base first).backward

end SignatureNativeTorusWedgeBaseChange

namespace SignatureNativeCheckedTorusWedgeBaseChange

open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativePrefixLexicalSites (Site)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusWedge (readFunctor)
open SignatureNativeCheckedTorusWedgeRelative (chosen parameterFirstFunctor)

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  {X Y : (installed site host converts).models.Obj}
  (f : (installed site host converts).models.Hom X Y)

/-- Read the original strict four-declaration arrow as the arrow between
    the two named wedges used by the relative comparisons. -/
def chosenArrow : Arrow (chosen site host converts X) (chosen site host converts Y) :=
  ((readFunctor site host converts).comp (parameterFirstFunctor site)).map f

theorem chosen_mark : Marked (attachment site.input Wedge.{u}) (chosenArrow site host converts f) ↔
    (installed site host converts).Marked f := Iff.rfl

variable (base : ∀ X : P.models.Obj, Small.{u} (site.input.space X))

abbrev original_restriction := SignatureNativeTorusWedgeBaseChange.original_restriction site.input base (chosenArrow site host converts f)
abbrev globular_restriction := SignatureNativeTorusWedgeBaseChange.globular_restriction site.input base (chosenArrow site host converts f)
abbrev comparison := SignatureNativeTorusWedgeBaseChange.comparison site.input base (chosenArrow site host converts f)

end SignatureNativeCheckedTorusWedgeBaseChange
end
end NatCubical.Glue.Sections
