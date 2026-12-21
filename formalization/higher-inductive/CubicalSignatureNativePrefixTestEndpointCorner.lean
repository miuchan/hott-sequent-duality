import CubicalSignatureNativePrefixCompatibleTestArity
import CubicalSignatureNativePrefixLoopPairLifting
import CubicalSignatureNativeClockEndpoints

namespace NatCubical.Glue.Sections.SignatureNativePrefixTestEndpointCorner

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixLoopPairLifting
  (Mono LiftsMonos Union inclusion inclusionMono fromX fromK glue glue_left glue_right)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePathInputRule (Clock clockGuard newestClock evaluateCube evaluateCube_natural
  evaluateCube_generic evaluateCube_endpoint evaluateCube_map)
open SignatureNativeClockEndpoints (readSign readSign_restrict readSign_end readSign_recovers newestClock_close newestClock_lift
  clockGuard_iff)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (relativeEnds relativeEndsMap RelativeEnds)
open SignatureNativeGuardedCellFilling (faceContext)

universe u x y

noncomputable section

abbrev Signed : Context.{u} := faceContext clockGuard.{u}

def signedInclusion : Map Signed.{u} Clock.{u} := ⟨Subtype.val, fun _ _ => rfl⟩

theorem signed_mono : Mono signedInclusion.{u} := fun _ _ _ same => Subtype.ext same

variable {S T U V : Context.{u}}

def LiftsAlong (boundary : Map S T) (over : Map U V) : Prop :=
  ∀ (prescribed : Map S U) (target : Map T V), prescribed.thenMap over = boundary.thenMap target →
    ∃ lift : Map T U, boundary.thenMap lift = prescribed ∧ lift.thenMap over = target

private def evaluate (line : Map S (paths U)) : Map (Product S Clock) U where
  apply point := evaluateCube U (line.apply point.1) point.2.down
  natural point sub := (evaluateCube_natural U (line.apply point.1) point.2.down sub).trans
    (congrArg (fun next => evaluateCube U next ((representable 1).restrict point.2.down sub))
      (line.natural point.1 sub))

private def transpose (named : Map (Product S Clock) U) : Map S (paths U) where
  apply {d} point := named.apply (S.restrict point CubeSub.weaken, ⟨newestClock d⟩)
  natural point sub := (named.natural _ sub.lift).trans
    (congrArg named.apply (Prod.ext (restrict_weaken_lift S point sub) (congrArg ULift.up (newestClock_lift sub))))

private theorem evaluate_on_weaken {d : Nat} (line : Map S (paths U)) (point : S.At d) :
    (evaluate line).apply (S.restrict point CubeSub.weaken, ⟨newestClock d⟩) = line.apply point :=
  (congrArg (fun next => evaluateCube U next (newestClock d)) (line.natural point CubeSub.weaken).symm).trans
    (evaluateCube_generic U (line.apply point))

private theorem transpose_end {d : Nat} (named : Map (Product S Clock) U) (point : S.At d) (side : Bool) :
    U.restrict ((transpose named).apply point) (CubeSub.close side) = named.apply (point, ⟨endPosition side⟩) :=
  (named.natural _ (CubeSub.close side)).trans
    (congrArg named.apply (Prod.ext (restrict_weaken_close S point side) (congrArg ULift.up (newestClock_close d side))))

private theorem union_ext (boundary : Map S T)
    {first next : Map (Union boundary signedInclusion.{u}) U}
    (overLeft : (fromX boundary signedInclusion).thenMap first = (fromX boundary signedInclusion).thenMap next)
    (overRight : (fromK boundary signedInclusion).thenMap first = (fromK boundary signedInclusion).thenMap next) :
    first = next := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point.property with ⟨left, reads⟩ | ⟨right, reads⟩
  · let whole := (left, point.val.2)
    have same : (fromX boundary signedInclusion).apply whole = point := Subtype.ext (Prod.ext reads rfl)
    exact (congrArg first.apply same).symm.trans
      ((congrArg (fun map => map.apply whole) overLeft).trans (congrArg next.apply same))
  · let whole := (point.val.1, right)
    have same : (fromK boundary signedInclusion).apply whole = point := Subtype.ext (Prod.ext rfl reads)
    exact (congrArg first.apply same).symm.trans
      ((congrArg (fun map => map.apply whole) overRight).trans (congrArg next.apply same))

section Lifting

variable (boundary : Map S T) (mono : Mono boundary) (over : Map U V)
  (prescribed : Map S (paths U)) (target : Map T (relativeEnds over))
  (same : prescribed.thenMap (relativeEndsMap over) = boundary.thenMap target)

private def whole : Map T (paths V) where
  apply point := (target.apply point).named
  natural point sub := congrArg RelativeEnds.named (target.natural point sub)

private def sides : Map (Product T Signed) U where
  apply point := (target.apply point.1).point (readSign point.2.val.down)
  natural point sub := by
    have sign := readSign_restrict.{u} point.2.val.down point.2.property sub
    change U.restrict ((target.apply point.1).point (readSign point.2.val.down)) sub =
      (target.apply (T.restrict point.1 sub)).point (readSign ((representable 1).restrict point.2.val.down sub))
    rw [sign]
    exact congrArg (fun names => names.point (readSign point.2.val.down)) (target.natural point.1 sub)

include same in
private theorem instructions_agree :
    (tensor (Map.identityMap S) signedInclusion).thenMap (evaluate prescribed) =
      (tensor boundary (Map.identityMap Signed)).thenMap (sides over target) := by
  apply Map.equal_of_apply_eq
  intro d point
  let side := readSign point.2.val.down
  have clock := readSign_recovers.{u} point.2.val.down point.2.property
  exact (congrArg (evaluateCube U (prescribed.apply point.1)) clock).trans
    ((evaluateCube_endpoint U (prescribed.apply point.1) side).trans
      (congrArg (fun map => (map.apply point.1).point side) same))

private abbrev assigned :=
  glue boundary signedInclusion (evaluate prescribed) (sides over target)
    (instructions_agree boundary over prescribed target same) mono signed_mono

include same in
private theorem left_over :
    (evaluate prescribed).thenMap over = (tensor boundary (Map.identityMap Clock)).thenMap (evaluate (whole over target)) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (evaluateCube_map over (prescribed.apply point.1) point.2.down).trans
    (congrArg (fun line => evaluateCube V line point.2.down)
      (congrArg (fun map => (map.apply point.1).named) same))

private theorem right_over :
    (sides over target).thenMap over = (tensor (Map.identityMap T) signedInclusion).thenMap (evaluate (whole over target)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let named := target.apply point.1
  let side := readSign point.2.val.down
  have read : over.apply (named.point side) = V.restrict named.named (CubeSub.close side) := named.atEnd side
  exact read.trans ((evaluateCube_endpoint V named.named side).symm.trans
    (congrArg (evaluateCube V named.named) (readSign_recovers.{u} point.2.val.down point.2.property).symm))

private theorem extends_over :
    (assigned boundary mono over prescribed target same).thenMap over =
      (inclusion boundary signedInclusion).thenMap (evaluate (whole over target)) := by
  apply union_ext boundary
  · exact (congrArg (fun map => map.thenMap over) (glue_left boundary signedInclusion (evaluate prescribed)
      (sides over target) (instructions_agree boundary over prescribed target same) mono signed_mono)).trans
      (left_over boundary over prescribed target same)
  · exact (congrArg (fun map => map.thenMap over) (glue_right boundary signedInclusion (evaluate prescribed)
      (sides over target) (instructions_agree boundary over prescribed target same) mono signed_mono)).trans
      (right_over over target)

include mono same in
/-- Lifting the ordinary interval corner provides the actual pullback
    request for both signed endpoints and the same whole target line. -/
theorem relativeEnds_lifts
    (chosen : LiftsAlong (inclusion boundary signedInclusion.{u}) over) :
    ∃ lift : Map T (paths U), boundary.thenMap lift = prescribed ∧ lift.thenMap (relativeEndsMap over) = target := by
  obtain ⟨completed, agrees, onBase⟩ :=
    chosen (assigned boundary mono over prescribed target same) (evaluate (whole over target))
      (extends_over boundary mono over prescribed target same)
  have readsLeft : (tensor boundary (Map.identityMap Clock)).thenMap completed = evaluate prescribed :=
    (congrArg (fromX boundary signedInclusion).thenMap agrees).trans
      (glue_left boundary signedInclusion (evaluate prescribed) (sides over target)
        (instructions_agree boundary over prescribed target same) mono signed_mono)
  have readsRight : (tensor (Map.identityMap T) signedInclusion).thenMap completed = sides over target :=
    (congrArg (fromK boundary signedInclusion).thenMap agrees).trans
      (glue_right boundary signedInclusion (evaluate prescribed) (sides over target)
        (instructions_agree boundary over prescribed target same) mono signed_mono)
  refine ⟨transpose completed, ?_, ?_⟩
  · apply Map.equal_of_apply_eq
    intro d point
    let sample := (S.restrict point CubeSub.weaken, (⟨newestClock d⟩ : Clock.At (d+1)))
    let image : (Product T Clock).At (d+1) :=
      (T.restrict (boundary.apply point) CubeSub.weaken, ⟨newestClock d⟩)
    have paired : image = (tensor boundary (Map.identityMap Clock)).apply sample :=
      Prod.ext (boundary.natural point CubeSub.weaken) rfl
    change completed.apply image = prescribed.apply point
    exact (congrArg completed.apply paired).trans
      ((congrArg (fun map => map.apply sample) readsLeft).trans (evaluate_on_weaken prescribed point))
  · apply Map.equal_of_apply_eq
    intro d point
    apply RelativeEnds.ext over
    · let sample := (T.restrict point CubeSub.weaken, (⟨newestClock d⟩ : Clock.At (d+1)))
      exact (congrArg (fun map => map.apply sample) onBase).trans (evaluate_on_weaken (whole over target) point)
    · funext side
      let tick : Signed.At d := ⟨⟨endPosition side⟩, (clockGuard_iff.{u} _).mpr ⟨side, rfl⟩⟩
      exact (transpose_end completed point side).trans
        ((congrArg (fun map => map.apply (point, tick)) readsRight).trans
          (congrArg (target.apply point).point (readSign_end side)))

end Lifting

/-- Test trivial fibrations are stable under the joint endpoint corner:
    the proof uses actual lifts against every degreewise mono. -/
theorem relativeEnds_liftsMonos (over : Map U V) (lifts : LiftsMonos over) :
    LiftsMonos (relativeEndsMap over) := by
  intro S T boundary mono prescribed target same
  exact relativeEnds_lifts boundary mono over prescribed target same
    (lifts _ (inclusionMono boundary signedInclusion))

/-- Characterize test-relative maps through their ordinary model lifting
    property, together with the actual interval pushout-product law.
    These hypotheses do not identify test fibrancy with original Kan. -/
structure TestLifting (test : Tests.{u}) where
  relative_iff : ∀ {S T : Context.{u}} (over : Map S T), test.relative over ↔
    ∀ {A B : Context.{u}} (boundary : Map A B), Mono boundary → test.weak boundary → LiftsAlong boundary over
  interval_product : ∀ {S T : Context.{u}} (boundary : Map S T), Mono boundary → test.weak boundary →
    test.weak (inclusion boundary signedInclusion.{u})

/-- In a Cartesian presheaf test model the actual relative endpoint
    corner of a test fibration is again a test fibration. -/
theorem relativeEnds_test {test : Tests.{u}} (model : TestLifting test)
    (over : Map U V) (fib : test.relative over) : test.relative (relativeEndsMap over) := by
  apply (model.relative_iff _).mpr
  intro S T boundary mono weak prescribed target same
  exact relativeEnds_lifts boundary mono over prescribed target same
    ((model.relative_iff _).mp fib _ (inclusionMono boundary signedInclusion)
      (model.interval_product boundary mono weak))

section LiteralCorner

open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixTestArities (DisplayFibration)
open SignatureNativePrefixRelativeIdentityRequests (observe projectEnds requestsIso observe_reads)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

variable {test : Tests.{u}} (model : TestLifting test)

include model in
private theorem relative_of_right_iso {S W Z : Context.{u}} {first : Map S W} {next : Map S Z}
    (chart : Iso W Z) (compares : first.thenMap chart.forward = next) (relative : test.relative next) :
    test.relative first := by
  apply (model.relative_iff _).mpr
  intro A B boundary mono weak specified target commutes
  have transported : specified.thenMap next = boundary.thenMap (target.thenMap chart.forward) :=
    (congrArg specified.thenMap compares).symm.trans
      (congrArg (fun move => move.thenMap chart.forward) commutes)
  obtain ⟨lift, atTop, atBase⟩ := (model.relative_iff next).mp relative boundary mono weak
    specified (target.thenMap chart.forward) transported
  refine ⟨lift, atTop, ?_⟩
  apply Map.equal_of_apply_eq
  intro d point
  let source := first.apply (lift.apply point)
  let fixed := target.apply point
  have known : chart.forward.apply source = chart.forward.apply fixed :=
    (congrArg (fun f => f.apply (lift.apply point)) compares).trans
      (congrArg (fun f => f.apply point) atBase)
  exact (chart.backward_forward source).symm.trans
    ((congrArg chart.backward.apply known).trans (chart.backward_forward fixed))

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {E I : Shape P} (over : Morphism E I) (fibration : DisplayFibration test over)

include model fibration in
/-- The literal pair of endpoint projections in the relative identity
    compiler has the actual test lifting property, coordinate by coordinate. -/
theorem shape_pairProjection : DisplayFibration test (projectEnds over) := by
  intro X
  apply (model.relative_iff _).mpr
  intro S T boundary mono weak specified target commutes
  have each (slot : ULift.{u} Bool) :
      ∃ chosen : Map T (E.space X),
        boundary.thenMap chosen = (⟨fun point => specified.apply point slot,
          fun point sub => congrFun (specified.natural point sub) slot⟩ : Map S (E.space X)) ∧
          chosen.thenMap (over.map X) = ⟨fun point => target.apply point slot, fun point sub => congrFun (target.natural point sub) slot⟩ :=
    let inSlot : Map S (E.space X) := ⟨fun point => specified.apply point slot,
      fun point sub => congrFun (specified.natural point sub) slot⟩
    let outSlot : Map T (I.space X) := ⟨fun point => target.apply point slot,
      fun point sub => congrFun (target.natural point sub) slot⟩
    have fits : inSlot.thenMap (over.map X) = boundary.thenMap outSlot :=
      Map.equal_of_apply_eq fun point => congrFun (congrArg (fun map => map.apply point) commutes) slot
    (model.relative_iff (over.map X)).mp (fibration X) boundary mono weak inSlot outSlot fits
  let lift := fun slot => Classical.choose (each slot)
  refine ⟨⟨fun point slot => (lift slot).apply point,
    fun point sub => funext fun slot => (lift slot).natural point sub⟩, ?_, ?_⟩
  · exact Map.equal_of_apply_eq fun point => funext fun slot =>
      congrArg (fun map => map.apply point) (Classical.choose_spec (each slot)).1
  · exact Map.equal_of_apply_eq fun point => funext fun slot =>
      congrArg (fun map => map.apply point) (Classical.choose_spec (each slot)).2

include model fibration in
/-- Use the verified reordering of the actual request coordinates to
    transfer the joint test endpoint lift to the interpreted arity. -/
theorem shape_endpointCorner : DisplayFibration test (observe over) :=
  fun X => relative_of_right_iso model (requestsIso over X) (observe_reads over X)
    (relativeEnds_test model (over.map X) (fibration X))

end LiteralCorner

end
end NatCubical.Glue.Sections.SignatureNativePrefixTestEndpointCorner
