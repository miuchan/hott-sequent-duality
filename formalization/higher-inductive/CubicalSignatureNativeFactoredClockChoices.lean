import CubicalSignatureNativeSplitLabelClocked
import CubicalSignatureNativePrescribedChoiceCubes

namespace NatCubical.Glue.Sections.SignatureNativeFactoredClockChoices

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellFilling (faceContext inclusion extend extend_over extend_on_face)
open SignatureNativePrescribedChoiceCubes (choices uniformChoices forgetChoice)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePiClockReindex (originalClock)
open SignatureNativeSplitLabelClocked (eraseClock eraseClock_uniform clockMatching_factor)
open SignatureNativeSplitLabelClock (base forget targetId)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open DependentProduct (ArgumentSection matchingArgument)

universe u

noncomputable section

section Factored

variable {A D E F V : Context.{u}} {upperSource : Map E A} {lowerSource : Map F A}
  {targetProjection : Map V D} {change : Map A D}
  (source : FamilyMap upperSource targetProjection change) (target : FamilyMap lowerSource targetProjection change)
  (erase : Map E F) (factor : matchingArgument source = erase.thenMap (matchingArgument target))
  (targetSelection : ArgumentSection target)
  {cof : Cofibrations} (face : CofibrantParameterFace cof (targetProjection.pullback change))
  (prescribed : Map (faceContext face) E)
  (agrees : prescribed.thenMap erase = (inclusion face).thenMap targetSelection.choose)
  (uniformErase : UniformFillers (over := erase) cof)

/-- Use the relative filler of the first factor to lift one given
    matching section through the whole prescribed source face. -/
def raiseChoice : ArgumentSection source where
  choose := extend face uniformErase targetSelection.choose prescribed agrees
  reads := (congrArg (extend face uniformErase targetSelection.choose prescribed agrees).thenMap factor).trans
    ((congrArg (fun first => first.thenMap (matchingArgument target))
      (extend_over face uniformErase targetSelection.choose prescribed agrees)).trans targetSelection.reads)

theorem raiseChoice_target : (raiseChoice source target erase factor targetSelection face prescribed agrees uniformErase).choose.thenMap
    erase = targetSelection.choose :=
  extend_over face uniformErase targetSelection.choose prescribed agrees

theorem raiseChoice_prescribed : (inclusion face).thenMap
    (raiseChoice source target erase factor targetSelection face prescribed agrees uniformErase).choose = prescribed :=
  extend_on_face face uniformErase targetSelection.choose prescribed agrees

/-- All higher choices of the lift may be taken over the same target
    selection, keeping the prescribed source cap fixed. -/
def choiceCubes : UniformFillers (over := forgetChoice (projection := erase) face targetSelection.choose prescribed) cof :=
  uniformChoices face targetSelection.choose prescribed agrees uniformErase

end Factored

section Split

variable {B : Context.{0}} (I : Fibrant.{1,0} B)

private abbrev display := native (base (B := B)).paths
private abbrev sourceClock := originalClock (display (B := B)).endpoint (display (B := B)).motions (forget I)
private abbrev targetClock := originalClock (display (B := B)).endpoint (display (B := B)).motions (targetId I)
private abbrev SourceClockTotal :=
  (SignatureNativePiClockComparison.clocked ((display (B := B)).family (SignatureNativeSplitLabelClock.sourcePath I).apex)).family.total

variable (targetSelection : ArgumentSection (targetClock I))
  {cof : Cofibrations} (face : CofibrantParameterFace cof (SignatureNativeMovingIndexClockTable.ClockRequests I))
  (prescribed : Map (faceContext face) (SourceClockTotal I))
  (agrees : prescribed.thenMap (eraseClock I) = (inclusion face).thenMap targetSelection.choose)

/-- Any given choice for the actual target identity arrow lifts through
    the nonidentity split-label clock with prescribed compatible caps. -/
def splitChoice : ArgumentSection (sourceClock I) :=
  raiseChoice (sourceClock I) (targetClock I) (eraseClock I) (clockMatching_factor I)
    targetSelection face prescribed agrees (eraseClock_uniform I cof)

theorem splitChoice_retains_target : (splitChoice I targetSelection face prescribed agrees).choose.thenMap (eraseClock I) =
    targetSelection.choose :=
  raiseChoice_target (sourceClock I) (targetClock I) (eraseClock I) (clockMatching_factor I)
    targetSelection face prescribed agrees (eraseClock_uniform I cof)

theorem splitChoice_prescribed : (inclusion face).thenMap (splitChoice I targetSelection face prescribed agrees).choose = prescribed :=
  raiseChoice_prescribed (sourceClock I) (targetClock I) (eraseClock I) (clockMatching_factor I)
    targetSelection face prescribed agrees (eraseClock_uniform I cof)

end Split
end
end NatCubical.Glue.Sections.SignatureNativeFactoredClockChoices
