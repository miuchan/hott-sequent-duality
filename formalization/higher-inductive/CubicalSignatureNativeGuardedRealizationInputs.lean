import CubicalSignatureNativeGuardedReedyRoofComparison

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRealizationInputs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model TerminalFibres)
open SignatureNativeGuardedChoiceNerve (category nerve forget)
open SignatureNativeGuardedChoiceProjection (choices stationaryFunctor compareStationary rankedProjection completed earlierOrdinal)
open SignatureNativeGuardedReedyChoiceFibres (EarlierMarked earlierRead GuardedMarked readClocked strictNerve strictOrdinal totalIso totalIso_ordinal)
open SignatureNativeGuardedReedyRoofComparison (liftActual liftActual_ordinal liftActual_projects liftActual_reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule) (names : Naming entry motion)
  (terminal : TerminalFibres rule P.terminal.obj) (base : P.Supported D) (support : EndpointSupport P entry)

abbrev Full := nerve source target
abbrev Marked := strictNerve source target names terminal base support
abbrev Earlier := SignatureNativeGuardedChoiceProjection.Base source target
abbrev MarkedEarlier := SignatureNativeGuardedChoiceBaseChange.Base (EarlierMarked source target)
abbrev Completed := SignatureNativeGuardedChoiceBaseChange.total (earlierRead source target) (stationaryFunctor source target)

private abbrev along := earlierRead source target
private abbrev stationary := stationaryFunctor source target

abbrev fullOrdinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :=
  SignatureRankedRoofDiagram.CubicalDiagram.ordinal (choices source target) shape

abbrev markedOrdinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :=
  strictOrdinal source target names terminal base support shape

abbrev completedOrdinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :=
  SignatureNativeGuardedChoiceBaseChange.ordinal (along source target) (stationary source target) shape

def earlierRestriction {m n : Nat} (shape : Nerve.OrdinalMap n m) : Map (Earlier source target m) (Earlier source target n) :=
  earlierOrdinal shape

def markedEarlierRestriction {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    Map (MarkedEarlier source target m) (MarkedEarlier source target n) :=
  ⟨fun simplex => Nerve.restrict simplex shape, fun _ _ => rfl⟩

def projectEarlier (length : Nat) : Map (Full source target length) (Earlier source target length) := rankedProjection length

def includeEarlier (length : Nat) : Map (MarkedEarlier source target length) (Earlier source target length) :=
  SignatureNativeGuardedChoiceBaseChange.olderRead (along source target) length

def includeGuarded (length : Nat) : Map (Marked source target names terminal base support length) (Full source target length) :=
  (totalIso source target names terminal base support length).forward.thenMap
    (SignatureNativeGuardedChoiceBaseChange.lifted (along source target) (Nerve.identity _) length)

def projectCompleted (length : Nat) : Map (Completed source target length) (MarkedEarlier source target length) :=
  SignatureNativeGuardedChoiceBaseChange.projection (along source target) (stationary source target) length

def completeGuarded (length : Nat) : Map (Marked source target names terminal base support length) (Completed source target length) :=
  liftActual source target names terminal base support length

def readCompleted (length : Nat) : Map (Completed source target length) (Full source target length) :=
  SignatureNativeGuardedChoiceBaseChange.lifted (along source target) (stationary source target) length

def completeEarlier (length : Nat) : Map (Earlier source target length) (Earlier source target length) :=
  completed (stationary source target) length

/-- The marked strict simplex retains its complete earlier simplex. -/
def projectMarked (length : Nat) : Map (Marked source target names terminal base support length) (MarkedEarlier source target length) :=
  (totalIso source target names terminal base support length).forward.thenMap
    (SignatureNativeGuardedChoiceBaseChange.projection (along source target) (Nerve.identity _) length)

theorem completeGuarded_projects (length : Nat) :
    (completeGuarded source target names terminal base support length).thenMap (projectCompleted source target length) =
      projectMarked source target names terminal base support length :=
  liftActual_projects source target names terminal base support length

theorem readCompleted_projects (length : Nat) :
    (readCompleted source target length).thenMap (projectEarlier source target length) =
      (projectCompleted source target length).thenMap
        ((includeEarlier source target length).thenMap (completeEarlier source target length)) :=
  SignatureNativeGuardedChoiceBaseChange.lifted_reads (along source target) (stationary source target) length

theorem includeGuarded_projects (length : Nat) :
    (includeGuarded source target names terminal base support length).thenMap (projectEarlier source target length) =
      (projectMarked source target names terminal base support length).thenMap (includeEarlier source target length) := by
  apply Map.equal_of_apply_eq
  intro rank point
  exact (totalIso source target names terminal base support length).forward.apply point |>.2.property

theorem includeGuarded_atRank {length rank : Nat}
    (point : (Marked source target names terminal base support length).At rank) :
    (includeGuarded source target names terminal base support length).apply point =
      Nerve.map (readClocked names terminal base support rank) point := rfl

theorem includeGuarded_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    (markedOrdinal source target names terminal base support shape).thenMap (includeGuarded source target names terminal base support n) =
      (includeGuarded source target names terminal base support m).thenMap (fullOrdinal source target shape) :=
  Map.equal_of_apply_eq fun point => Nerve.map_restrict (readClocked names terminal base support _) point shape

theorem completeGuarded_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    (markedOrdinal source target names terminal base support shape).thenMap (completeGuarded source target names terminal base support n) =
      (completeGuarded source target names terminal base support m).thenMap (completedOrdinal source target shape) :=
  liftActual_ordinal source target names terminal base support shape

theorem readCompleted_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    (completedOrdinal source target shape).thenMap (readCompleted source target n) =
      (readCompleted source target m).thenMap (fullOrdinal source target shape) := rfl

theorem projectCompleted_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    (completedOrdinal source target shape).thenMap (projectCompleted source target n) =
      (projectCompleted source target m).thenMap (markedEarlierRestriction source target shape) := rfl

theorem projectEarlier_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    (fullOrdinal source target shape).thenMap (projectEarlier source target n) =
      (projectEarlier source target m).thenMap (earlierRestriction source target shape) :=
  Map.equal_of_apply_eq fun point => Nerve.map_restrict (forget _) point shape

theorem includeEarlier_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    (markedEarlierRestriction source target shape).thenMap (includeEarlier source target n) =
      (includeEarlier source target m).thenMap (earlierRestriction source target shape) :=
  Map.equal_of_apply_eq fun point => Nerve.map_restrict (along source target) point shape

abbrev fullHomotopy (rank : Nat) :=
  SignatureNativeGuardedRankedStationaryCompletion.comparison source target base support names rank

/-- The original graph homotopy on clocked fields, precomposed by
    the actual marked inclusion in both dimensions. -/
def compared {length : Nat} (time : Nerve.OrdinalMap length 1) :
    Map (Marked source target names terminal base support length) (Full source target length) where
  apply {rank} point := (fullHomotopy source target names base support rank).value
    ((includeGuarded source target names terminal base support length).apply point) time
  natural point sub :=
    (SignatureNativeGuardedRankedStationaryCompletion.comparison_restrict source target base support names sub
      ((includeGuarded source target names terminal base support length).apply point) time).trans
      (congrArg (fun simplex => (fullHomotopy source target names base support _).value simplex time)
        ((includeGuarded source target names terminal base support length).natural point sub))

theorem compared_zero (length : Nat) : compared source target names terminal base support (Nerve.constantTime length false) =
    includeGuarded source target names terminal base support length :=
  Map.equal_of_apply_eq fun _point => (fullHomotopy source target names base support _).atZero _

theorem compared_one (length : Nat) : compared source target names terminal base support (Nerve.constantTime length true) =
    (completeGuarded source target names terminal base support length).thenMap (readCompleted source target length) :=
  Map.equal_of_apply_eq fun point => ((fullHomotopy source target names base support _).atOne _).trans
    (congrArg (fun route => route.apply point) (liftActual_reads source target names terminal base support length)).symm

theorem compared_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) (time : Nerve.OrdinalMap m 1) :
    (markedOrdinal source target names terminal base support shape).thenMap
      (compared source target names terminal base support (shape.comp time)) =
    (compared source target names terminal base support time).thenMap (fullOrdinal source target shape) := by
  apply Map.equal_of_apply_eq
  intro rank point
  let compare := fullHomotopy source target names base support rank
  let initial := includeGuarded source target names terminal base support m
  let restricted := includeGuarded source target names terminal base support n
  let incoming := markedOrdinal source target names terminal base support shape
  have same : restricted.apply (incoming.apply point) = Nerve.restrict (initial.apply point) shape :=
    congrArg (fun route : Map (Marked source target names terminal base support m) (Full source target n) => route.apply point)
      (includeGuarded_ordinal source target names terminal base support shape)
  change compare.value (restricted.apply (incoming.apply point)) (shape.comp time) =
    Nerve.restrict (compare.value (initial.apply point) time) shape
  exact (congrArg (fun simplex => compare.value simplex (shape.comp time)) same).trans
    (compare.natural (initial.apply point) time shape)

/-- The original earlier graph homotopy for stationary completion. -/
def earlierHomotopy := Nerve.transformationHomotopy (compareStationary source target)

end
end NatCubical.Glue.Sections.SignatureNativeGuardedRealizationInputs
