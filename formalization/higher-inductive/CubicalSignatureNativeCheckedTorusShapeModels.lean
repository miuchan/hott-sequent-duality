import CubicalSignatureNativeCheckedTorusWedgeRelative
import CubicalSignatureNativeTorusShapeEquivalences
import CubicalSignatureMarkedCommaBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusShapeModels

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusWedge (readFunctor writeFunctor read_then_write write_then_read write_mark_agrees)
open SignatureNativeCheckedTorusWedgeRelative (wedgeFirstFunctor)
open SignatureNativeSmallAttachmentModels (category Marked)
open SignatureNativeSmallAttachmentProducts (attachment restrict localized)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativeRawTorusProduct (Wedge Torus wedge)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusCommonInitialModel (Common original globular)
open SignatureNativeTorusWedgeEquivalences (globularWedge commonWedge original_wedge globular_wedge)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed

private theorem composeRead {C E N W : SortCategory} (shapes : Functor C E) (prior : Functor C N)
    (observe : Functor E W) (read : Functor N W) (write : Functor W N)
    (roundTrip : read.comp write = RoofNerves.Nerve.identity N) (agrees : prior.comp read = shapes.comp observe) :
    prior = shapes.comp (observe.comp write) :=
  (congrArg prior.comp roundTrip.symm).trans (congrArg (fun observed => observed.comp write) agrees)

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

abbrev prefixModels := (installed site host converts).models
abbrev shapeModels (A : Context.{u}) := category (attachment site.input A)

variable {A : Context.{u}} (boundary : Map Wedge.{u} A)

def geometricBoundary := (restrict site.input boundary).comp (wedgeFirstFunctor site)

/-- A larger shape model carries its actual native four-declaration
    prefix, by strict restriction followed by the inverse wedge reader. -/
def forgetPrefix : Functor (shapeModels site A) (prefixModels site host converts) :=
  (geometricBoundary site boundary).comp (writeFunctor site host converts)

theorem forget_reads : (forgetPrefix site host converts boundary).comp (readFunctor site host converts) =
    geometricBoundary site boundary :=
  congrArg (geometricBoundary site boundary).comp (write_then_read site host converts)

/-- This is the strict pullback over the geometric wedge: any shape
    functor with a compatible actual prefix already has this prefix. -/
theorem unique_prefix {C : SortCategory} (shapes : Functor C (shapeModels site A))
    (prior : Functor C (prefixModels site host converts))
    (agrees : prior.comp (readFunctor site host converts) = shapes.comp (geometricBoundary site boundary)) :
    prior = shapes.comp (forgetPrefix site host converts boundary) :=
  composeRead shapes prior (geometricBoundary site boundary) (readFunctor site host converts) (writeFunctor site host converts)
    (read_then_write site host converts) agrees

theorem marked_prefix {X Y : (shapeModels site A).Obj} (f : (shapeModels site A).Hom X Y) :
    (installed site host converts).Marked ((forgetPrefix site host converts boundary).map f) ↔
      Marked (attachment site.input A) f :=
  write_mark_agrees site host converts ((wedgeFirstFunctor site).map ((restrict site.input boundary).map f))

abbrev markedPrefix := Localization.category (installed site host converts).Marked

def forgetLocalized : Functor (Localized (attachment site.input A)) (markedPrefix site host converts) :=
  MarkedRestrictionComparison.restriction (C := prefixModels site host converts) (D := shapeModels site A)
    (installed site host converts).Marked (Marked (attachment site.input A))
    (forgetPrefix site host converts boundary) fun f => (marked_prefix site host converts boundary f).mpr

variable {D : Context.{u}} (change : Map A D) (nextBoundary : Map Wedge.{u} D)

theorem restriction_over (same : boundary.thenMap change = nextBoundary) :
    (restrict site.input change).comp (forgetPrefix site host converts boundary) =
      forgetPrefix site host converts nextBoundary := by
  have strict : (restrict site.input change).comp (restrict site.input boundary) = restrict site.input nextBoundary :=
    congrArg (restrict site.input) same
  exact congrArg (fun view => (view.comp (wedgeFirstFunctor site)).comp (writeFunctor site host converts)) strict

theorem localized_restriction_over (same : boundary.thenMap change = nextBoundary) :
    (localized site.input change).comp (forgetLocalized site host converts boundary) =
      forgetLocalized site host converts nextBoundary := by
  apply Localization.descend_ext (C := shapeModels site D) (D := markedPrefix site host converts)
    (Marked (attachment site.input D))
  let Q := Localization.includeMaps (installed site host converts).Marked
  exact congrArg (fun prior => prior.comp Q) (restriction_over site host converts boundary change nextBoundary same)

variable (base : ∀ X : P.models.Obj, Small.{u} (site.input.space X))

def rawComparison := SignatureNativeTorusShapeEquivalences.originalEquivalence site.input base
def recordedComparison := SignatureNativeTorusShapeEquivalences.globularEquivalence site.input base

theorem raw_over_prefix :
    (rawComparison site base).backward.comp (forgetLocalized site host converts wedge) =
      forgetLocalized site host converts commonWedge :=
  localized_restriction_over site host converts wedge original commonWedge original_wedge

theorem recorded_over_prefix :
    (recordedComparison site base).backward.comp (forgetLocalized site host converts globularWedge) =
      forgetLocalized site host converts commonWedge :=
  localized_restriction_over site host converts globularWedge globular commonWedge globular_wedge

def geometricToRecorded : LocalizedEquivalence.Data (Localized (attachment site.input Torus.{u}))
    (Localized (attachment site.input Globular.{u})) :=
  (rawComparison site base).through (recordedComparison site base)

private def comparisonOver {A B Common Base : SortCategory} (first : LocalizedEquivalence.Data A Common)
    (next : LocalizedEquivalence.Data B Common) (viewFirst : Functor A Base) (viewNext : Functor B Base)
    (viewCommon : Functor Common Base) (firstOver : first.backward.comp viewFirst = viewCommon)
    (nextOver : next.backward.comp viewNext = viewCommon) :
    LocalizedEquivalence.FunctorIso viewFirst ((first.through next).forward.comp viewNext) := by
  change LocalizedEquivalence.FunctorIso viewFirst (first.forward.comp (next.backward.comp viewNext))
  rw [nextOver, ← firstOver]
  exact LocalizedEquivalence.FunctorIso.postcomp ⟨first.unit, first.unitInverse⟩ viewFirst

/-- The global geometric-to-recorded equivalence commutes with the
    actual marked native prefix, through a natural isomorphism. -/
def comparisonOverPrefix : LocalizedEquivalence.FunctorIso (forgetLocalized site host converts wedge)
    ((geometricToRecorded site base).forward.comp (forgetLocalized site host converts globularWedge)) :=
  comparisonOver (rawComparison site base) (recordedComparison site base) (forgetLocalized site host converts wedge)
    (forgetLocalized site host converts globularWedge) (forgetLocalized site host converts commonWedge)
    (raw_over_prefix site host converts base) (recorded_over_prefix site host converts base)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusShapeModels
