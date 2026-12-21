import CubicalSignatureNativePrefixMovingCodeBeta
import CubicalSignatureNativePrefixFillerEvaluationComparisons
import CubicalSignatureNativeUniqueMemberFillers

namespace NatCubical.Glue.Sections.SignatureNativeMovingCodeBetaCoherence

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism constantMorphism)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center arity opened refl)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixRawCodeElimination (Computation)
open SignatureNativePrefixMovingCodeBeta (input forget whole atModel valueRead KernelSelection)
open SignatureNativeUniqueMemberFillers (UniqueLower chosenSection)
open SignatureNativePrefixFillerEvaluationComparisons (betaArrow betaArrow_end betaMotion betaMotion_end)
open SignatureNativePrefixFillerArities (reverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {U : Universe P} {start motive method : RawTerm}
  (source : Computation host scope start motive method) (center : Center host site U start source.point)
  (meaning : Meaning host (opened center) motive) (motion : Motions meaning.endpoint)
  (methodRead : ValueRead motion host site method) (atRefl : methodRead.index = refl center)

private abbrev over := projection meaning.endpoint motion
private abbrev trace := (refl center).thenMap (constantMorphism (arity center))

include atRefl in
private theorem starts : methodRead.native.thenMap (over source center meaning motion) = (trace source center).thenMap
    (endpointMorphism (arity center) false) :=
  atRefl.trans ((Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    restrict_weaken_close ((arity center).space X) ((refl center).map X |>.apply point) false)).symm)

private abbrev kan (X : P.models.Obj) := (meaning.endpoint.family X).kan
private abbrev reversed := (trace source center).thenMap (reverse (arity center))

abbrev chosenLine (X : P.models.Obj) := (atModel source center meaning motion methodRead atRefl X).thenMap
  ((whole source center meaning motion methodRead atRefl).map X)

variable {X Y : P.models.Obj} (f : P.models.Hom X Y)

/-- For the actual raw moving code beta, the transported line and the
    target's chosen line agree up to a path over the entire result line. -/
def arrow : RelativeMapHomotopy ((site.input.change f).thenMap ((reversed source center).map Y))
    (applyPaths ((over source center meaning motion).map Y)) :=
  betaArrow (over source center meaning motion) methodRead.native (trace source center)
    (starts source center meaning motion methodRead atRefl) (kan source center meaning) f

theorem arrow_end (side : Bool) : ((arrow source center meaning motion methodRead atRefl f).atEnd side).value =
    if side then (site.input.change f).thenMap (chosenLine source center meaning motion methodRead atRefl Y)
    else (chosenLine source center meaning motion methodRead atRefl X).thenMap (applyPaths ((total meaning.endpoint motion).change f)) :=
  betaArrow_end (over source center meaning motion) methodRead.native (trace source center)
    (starts source center meaning motion methodRead atRefl) (kan source center meaning) f side

/-- Transport across whole model motion retains the full original
    code-beta line and has its own independent comparison axis. -/
def motionAlong : RelativeMapHomotopy ((site.input.motion f).thenMap (applyPaths ((reversed source center).map Y)))
    (applyPaths (applyPaths ((over source center meaning motion).map Y))) :=
  betaMotion (over source center meaning motion) methodRead.native (trace source center)
    (starts source center meaning motion methodRead atRefl) (kan source center meaning) f

theorem motion_end (side : Bool) : ((motionAlong source center meaning motion methodRead atRefl f).atEnd side).value =
    if side then (site.input.motion f).thenMap (applyPaths (chosenLine source center meaning motion methodRead atRefl Y))
    else (chosenLine source center meaning motion methodRead atRefl (P.paths f).apex).thenMap
      ((pathShape (total meaning.endpoint motion)).motion f) :=
  betaMotion_end (over source center meaning motion) methodRead.native (trace source center)
    (starts source center meaning motion methodRead atRefl) (kan source center meaning) f side

/-- When lower relative paths are uniquely determined, the original
    compact beta observation needs no separate strict selection input. -/
def selectionOfUnique (unique : UniqueLower (over source center meaning motion)) : KernelSelection source center meaning motion methodRead atRefl :=
  ⟨chosenSection (over source center meaning motion) methodRead.native (trace source center)
    (starts source center meaning motion methodRead atRefl) (kan source center meaning) unique, fun _ => rfl⟩

abbrev strictRead (unique : UniqueLower (over source center meaning motion)) :=
  valueRead source center meaning motion methodRead atRefl (selectionOfUnique source center meaning motion methodRead atRefl unique)

end
end NatCubical.Glue.Sections.SignatureNativeMovingCodeBetaCoherence
