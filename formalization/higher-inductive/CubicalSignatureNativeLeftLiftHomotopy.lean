import CubicalSignatureNativeKanLeftLifting
import CubicalSignatureNativeGuardedCellFilling
import CubicalSignatureMixedFramePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeLeftLiftHomotopy

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeGuardedCellFilling (pathRequest)
open ConstructorIdentityIntegration (NamedLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant constant_endpoint)
open BrownMappingPathFibration (RelativeEnds relativeEndsMap relativeEndsKan)

universe u

noncomputable section

variable {S T E K : Context.{u}} (inclusion : Map S T) {overT : Map T K} {overE : Map E K}
  (first next : FamilyMap overT overE (Map.identityMap K))

structure FixedHomotopy where
  whole : RelativeMapHomotopy overT overE
  lower : (whole.atEnd false).value = first.value
  upper : (whole.atEnd true).value = next.value
  stationary : ∀ {d} (seed : S.At d), whole.line (inclusion.apply seed) =
    E.restrict (first.value.apply (inclusion.apply seed)) CubeSub.weaken

variable (same : inclusion.thenMap first.value = inclusion.thenMap next.value)

private def baseLine : NamedLine T K where
  value point := K.restrict (overT.apply point) CubeSub.weaken
  natural point sub := (restrict_weaken_lift K _ sub).trans (congrArg (fun value => K.restrict value CubeSub.weaken)
    (overT.natural point sub))
  endpoint _ := overT
  end_at _ side := restrict_weaken_close K _ side

private def ends (side : Bool) := if side then next.value else first.value

private theorem ends_over (side : Bool) : (ends first next side).thenMap overE = overT := by
  cases side
  · exact Map.equal_of_apply_eq first.over
  · exact Map.equal_of_apply_eq next.over

private abbrev goal := pathRequest overE (baseLine (overT := overT)) (ends first next) (ends_over first next)

private abbrev start := (inclusion.thenMap first.value).thenMap (constant E)

include same in
private theorem fits : (start inclusion first).thenMap (relativeEndsMap overE) = inclusion.thenMap (goal first next) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply RelativeEnds.ext
  · exact (overE.natural (first.value.apply (inclusion.apply point)) CubeSub.weaken).symm.trans
      (congrArg (fun value => K.restrict value CubeSub.weaken) (first.over (inclusion.apply point)))
  · funext side
    have read := congrArg (fun map => map.apply (first.value.apply (inclusion.apply point))) (constant_endpoint E side)
    cases side
    · exact read
    · exact read.trans (congrArg (fun map => map.apply point) same)

variable (lifts : Lifts inclusion) (kan : Kan Cofibrations.original overE)

include same lifts kan in
private theorem exists_line : ∃ line : Map T (paths E), inclusion.thenMap line = start inclusion first ∧
    line.thenMap (relativeEndsMap overE) = goal first next :=
  lifts (relativeEndsMap overE) (relativeEndsKan overE kan) (start inclusion first) (goal first next) (fits inclusion first next same)

/-- Two maps agreeing on the left-lifting subobject are joined by a
    whole relative path stationary there. -/
def connect : FixedHomotopy inclusion first next :=
  let line := Classical.choose (exists_line inclusion first next same lifts kan)
  let reads := Classical.choose_spec (exists_line inclusion first next same lifts kan)
  ⟨⟨line.apply, fun point => congrArg (fun map => (map.apply point).named) reads.2, line.natural⟩,
    Map.equal_of_apply_eq (fun point => congrArg (fun map => (map.apply point).point false) reads.2),
    Map.equal_of_apply_eq (fun point => congrArg (fun map => (map.apply point).point true) reads.2),
    fun point => congrArg (fun map => map.apply point) reads.1⟩

end
end NatCubical.Glue.Sections.SignatureNativeLeftLiftHomotopy
