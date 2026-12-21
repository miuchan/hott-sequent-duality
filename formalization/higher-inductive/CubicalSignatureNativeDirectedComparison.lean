import CubicalSignatureNativePrefixDirectedWeakClosure
import CubicalSignatureNativePrefixAttachmentTestMaps

namespace NatCubical.Glue.Sections.SignatureNativeDirectedComparison

open SignatureIdentityCompiler (Context)
open PrincipalMatching (DirectedStages)
open SignatureNativePrefixRecursiveCellTower (Move)
open SignatureNativePrefixRecursiveCellTower.Directed (Diagram Maps ClosedUnderDirectedColimits)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixRelativeMapSpaces (Space restrict)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion restriction_lifts pullback_lifts contraction_weak)
open SignatureNativePrefixCoherentLoopLifting (contractedOfLifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (ContractedFibres)

universe u

noncomputable section

variable {A : Context.{u}} {I : DirectedStages.{u}} {source target : Diagram A I}

/-- A compatible family of actual maps in the common original slice. -/
structure Arrow (source target : Diagram A I) where
  atStage : ∀ a, Move (source.objects a) (target.objects a)
  commutes : ∀ {a b} (step : I.reaches a b), (source.move step).thenDo (atStage b) = (atStage a).thenDo (target.move step)

namespace Arrow

variable (change : Arrow source target)

def carriers : Maps source.chain target.chain where
  atStage := fun a => (change.atStage a).val
  commutes step := congrArg Subtype.val (change.commutes step)

theorem colimit_reads (a : I.Stage) :
    (source.leg a).val.thenMap change.carriers.colimit = (change.atStage a).val.thenMap (target.leg a).val := rfl

def colimit : Move source.colimit target.colimit :=
  ⟨change.carriers.colimit, source.chain.ext fun a =>
    (congrArg (fun f => f.thenMap target.colimit.project) (change.colimit_reads a)).trans
      ((congrArg (change.atStage a).val.thenMap (target.leg a).property).trans (change.atStage a).property)⟩

theorem colimit_leg (a : I.Stage) : (source.leg a).thenDo change.colimit = (change.atStage a).thenDo (target.leg a) :=
  Subtype.ext (change.colimit_reads a)

/-- A directed colimit of degreewise monomorphisms is monic. The
    original transition maps need not themselves be monomorphisms. -/
theorem colimit_mono (mono : ∀ a, Mono (change.atStage a).val) : Mono change.colimit.val := by
  intro d first next same
  obtain ⟨a, x, rfl⟩ := source.chain.represented first
  obtain ⟨b, y, rfl⟩ := source.chain.represented next
  have after : (target.leg a).val.apply ((change.atStage a).val.apply x) =
      (target.leg b).val.apply ((change.atStage b).val.apply y) :=
    (congrArg (fun f => f.apply x) (change.colimit_reads a)).symm.trans
      (same.trans (congrArg (fun f => f.apply y) (change.colimit_reads b)))
  obtain ⟨c, fromA, fromB, sameInTarget⟩ := (target.chain.inclusion_equal_iff _ _).mp after
  have reads {a : I.Stage} (step : I.reaches a c) (value : (source.objects a).total.At d) :
      (change.atStage c).val.apply ((source.move step).val.apply value) =
        (target.move step).val.apply ((change.atStage a).val.apply value) :=
    congrArg (fun f => f.val.apply value) (change.commutes step)
  exact (source.chain.inclusion_equal_iff x y).mpr
    ⟨c, fromA, fromB, mono c d ((reads fromA x).trans (sameInTarget.trans (reads fromB y).symm))⟩

theorem colimit_weak {test : Tests.{u}} (closed : ClosedUnderDirectedColimits test.weak)
    (weak : ∀ a, test.weak (change.atStage a).val) : test.weak change.colimit.val :=
  closed change.carriers weak

end Arrow

variable (change : Arrow source target) {E P : Context.{u}} (overE : Map E A)

abbrev restrictColimit := restrict source.colimit.project overE target.colimit.project change.colimit.val change.colimit.property

/-- Test-trivial comparisons at all stages give a contraction on the
    entire extension space of their actual colimits, even after a named
    change of parameters in the original slice. -/
def contracts {test : Tests.{u}} (closed : ClosedUnderDirectedColimits test.weak)
    (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (mono : ∀ a, Mono (change.atStage a).val) (weak : ∀ a, test.weak (change.atStage a).val)
    (fibrant : test.relative overE) (request : Map P (Space source.colimit.project overE)) :
    ContractedFibres ((restrictColimit change overE).pullbackProjection request) :=
  contractedOfLifts _ (pullback_lifts _ request
    (restriction_lifts source.colimit.project target.colimit.project overE change.colimit.val change.colimit.property
      lifting cartesian (change.colimit_mono mono) (change.colimit_weak closed weak) fibrant))

theorem weak_restriction {test : Tests.{u}} (closed : ClosedUnderDirectedColimits test.weak)
    (laws : SignatureNativePrefixSliceTestHomotopies.Laws test)
    (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (mono : ∀ a, Mono (change.atStage a).val) (weak : ∀ a, test.weak (change.atStage a).val)
    (fibrant : test.relative overE) (request : Map P (Space source.colimit.project overE)) :
    test.weak ((restrictColimit change overE).pullbackProjection request) :=
  contraction_weak laws _ (contracts change overE closed lifting cartesian mono weak fibrant request)

end
end NatCubical.Glue.Sections.SignatureNativeDirectedComparison
