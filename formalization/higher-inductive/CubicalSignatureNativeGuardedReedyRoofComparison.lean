import CubicalSignatureNativeGuardedReedyChoiceFibres
import CubicalSignatureNativeGuardedChoiceBaseChange
import CubicalSignatureNativeRoofResolutionGeometry
import CubicalSignatureNativeGuardedOneClockComparison

namespace NatCubical.Glue.Sections.SignatureNativeGuardedReedyRoofComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model TerminalFibres)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixPathSquareAction (Square)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeRoofResolutionGeometry (Geometry ambientRight reflexiveSquare identities)
open SignatureNativeJointRoofMarkedFactor (commaContraction)
open SignatureNativeJointRoofReplacement (Reedy replace forgetReedy originalUnit reedyUnit)
open SignatureNativeGuardedReedyChoiceFibres (EarlierMarked earlierRead GuardedMarked clocked clockAction clockAmbientRight clockIdentityFib)
open SignatureNativeGuardedChoiceProjection (stationaryFunctor)
open SignatureNativeGuardedChoiceBaseChange (stationaryContracted)
open SignatureNativeGuardedRankedRules (constant)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres UniformFillers)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule)
  (names : Naming entry motion) (terminal : TerminalFibres rule P.terminal.obj)
  (base : P.Supported D) (support : EndpointSupport P entry)
  (geometry : Geometry P)

/-- Replacing an earlier roof by a jointly fibrant one compares the
    original nerve on all simplices via its two strict units. -/
def earlierReplacement := replace (X := source.old) (Y := target.old) (geometry.joint target.old)

def earlierOriginalUnit := originalUnit (X := source.old) (Y := target.old) (geometry.joint target.old)

def earlierReedyUnit := reedyUnit (X := source.old) (Y := target.old) (geometry.joint target.old)

/-- The actual marked inclusion on jointly fibrant earlier roofs has
    the strict comma contraction needed for the comparison of nerves. -/
def earlierComma (receiving : Reedy P source.old target.old) :=
  commaContraction geometry.square (ambientRight geometry) receiving

variable (input : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    Compatible f g square.target (geometry.square.map square) rule.input)
  (resultSquare : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    Compatible f g square.target (geometry.square.map square) (total entry motion))

/-- The same source and target refinements occur at each clock rank;
    the installed rule has the original joint fibration. -/
def guardedReplacement (rank : Nat) :=
  replace (P := clocked names terminal base support rank) (X := constant rule rank source) (Y := constant rule rank target)
    (clockIdentityFib names terminal base support rank geometry.joint (constant rule rank target))

def guardedOriginalUnit (rank : Nat) :=
  originalUnit (P := clocked names terminal base support rank) (X := constant rule rank source) (Y := constant rule rank target)
    (clockIdentityFib names terminal base support rank geometry.joint (constant rule rank target))

def guardedReedyUnit (rank : Nat) :=
  reedyUnit (P := clocked names terminal base support rank) (X := constant rule rank source) (Y := constant rule rank target)
    (clockIdentityFib names terminal base support rank geometry.joint (constant rule rank target))

/-- For each rank the original marked Reedy guarded roofs have their
    own strict comma contraction, with all chosen fields retained. -/
def guardedComma (rank : Nat)
    (receiving : Reedy (clocked names terminal base support rank) (constant rule rank source) (constant rule rank target)) :=
  commaContraction (clockAction names terminal base support geometry.square input resultSquare rank)
    (clockAmbientRight names terminal base support rank (ambientRight geometry)) receiving

/-- The original strict-to-exterior comparison uses the same actual
    identity-path action supplied by the full resolution geometry. -/
def strictComparison := SignatureNativeGuardedOneClockComparison.allRanks rule source target names base support
  (show SignatureNativeGuardedWholeFieldPathMaps.Actions rule from
    ⟨fun f => ⟨(identities geometry).move f, (identities geometry).left f, (identities geometry).right f,
        input (reflexiveSquare f), resultSquare (reflexiveSquare f)⟩,
      (identities geometry).identity, (identities geometry).compose, (identities geometry).upperMarked⟩)

variable (output : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
    UniformFillers (over := matchingMap (interpretedArrow entry f)) Cofibrations.original)
  (result : ContractedFibres (entry.family target.old).family.projection)

/-- The synchronized completion over marked jointly fibrant earlier
    roofs needs endpoint lifting only on original marked arrows. -/
def completedProjection (length : Nat) : ContractedFibres
    (SignatureNativeGuardedChoiceBaseChange.projection (earlierRead source target) (stationaryFunctor source target) length) :=
  stationaryContracted (earlierRead source target) base support names (fun f => f.property)
    output output result length

open SignatureNativeGuardedReedyChoiceFibres (totalIso strictOrdinal totalIso_ordinal)

private abbrev earlier := earlierRead source target
private abbrev stationary := stationaryFunctor source target

/-- Put the original marked clocked simplex into the synchronized
    completion over its literal earlier marked Reedy simplex. -/
def liftActual (length : Nat) := (totalIso source target names terminal base support length).forward.thenMap
  (SignatureNativeGuardedChoiceBaseChange.lift (earlier source target) base support names length)

theorem liftActual_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    (strictOrdinal source target names terminal base support shape).thenMap (liftActual source target names terminal base support n) =
      (liftActual source target names terminal base support m).thenMap
        (SignatureNativeGuardedChoiceBaseChange.ordinal (earlier source target) (stationary source target) shape) := by
  apply Map.equal_of_apply_eq
  intro rank point
  exact (congrArg (SignatureNativeGuardedChoiceBaseChange.lift (earlier source target) base support names n).apply
    (congrArg (fun map => map.apply point) (totalIso_ordinal source target names terminal base support shape))).trans
      (congrArg (fun map => map.apply ((totalIso source target names terminal base support m).forward.apply point))
        (SignatureNativeGuardedChoiceBaseChange.lift_ordinal (earlier source target) base support names shape)).symm

theorem liftActual_projects (length : Nat) : (liftActual source target names terminal base support length).thenMap
    (SignatureNativeGuardedChoiceBaseChange.projection (earlier source target) (stationary source target) length) =
      (totalIso source target names terminal base support length).forward.thenMap
        (SignatureNativeGuardedChoiceBaseChange.projection (earlier source target) (Nerve.identity _) length) :=
  congrArg (totalIso source target names terminal base support length).forward.thenMap
    (SignatureNativeGuardedChoiceBaseChange.lift_projects (earlier source target) base support names length)

/-- Reading the lift in the full exterior diagram is the original
    stationary completion of the same clocked fields and refinements. -/
theorem liftActual_reads (length : Nat) : (liftActual source target names terminal base support length).thenMap
    (SignatureNativeGuardedChoiceBaseChange.lifted (earlier source target) (stationary source target) length) =
      ((totalIso source target names terminal base support length).forward.thenMap
        (SignatureNativeGuardedChoiceBaseChange.lifted (earlier source target) (Nerve.identity _) length)).thenMap
        ((SignatureNativeGuardedRankedStationaryCompletion.stationaryDiagram (source := source) (target := target)
          base support names).nerveMap length) :=
  congrArg (totalIso source target names terminal base support length).forward.thenMap
    (SignatureNativeGuardedChoiceBaseChange.lift_reads (earlier source target) base support names length)

end
end NatCubical.Glue.Sections.SignatureNativeGuardedReedyRoofComparison
