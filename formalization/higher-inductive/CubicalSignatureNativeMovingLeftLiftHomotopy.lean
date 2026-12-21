import CubicalSignatureNativeLeftLiftHomotopy

namespace NatCubical.Glue.Sections.SignatureNativeMovingLeftLiftHomotopy

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeGuardedCellFilling (pathRequest)
open ConstructorIdentityIntegration (NamedLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)
open BrownMappingPathFibration (RelativeEnds relativeEndsMap relativeEndsKan)

universe u

noncomputable section

variable {S T E K : Context.{u}} {atS : Map S K} {atT : Map T K} {atE : Map E K}
  (inclusion : FamilyMap atS atT (Map.identityMap K))
  (lower upper : FamilyMap atT atE (Map.identityMap K))
  (prescribed : RelativeMapHomotopy atS atE)

private def base : NamedLine T K where
  value point := K.restrict (atT.apply point) CubeSub.weaken
  natural point sub := (restrict_weaken_lift K _ sub).trans (congrArg (fun value => K.restrict value CubeSub.weaken)
    (atT.natural point sub))
  endpoint _ := atT
  end_at _ side := restrict_weaken_close K _ side

private def ends (side : Bool) := if side then upper.value else lower.value

private theorem ends_over (side : Bool) : (ends lower upper side).thenMap atE = atT := by
  cases side
  · exact Map.equal_of_apply_eq lower.over
  · exact Map.equal_of_apply_eq upper.over

private abbrev goal := pathRequest atE (base (atT := atT)) (ends lower upper) (ends_over lower upper)
private abbrev start : Map S (paths E) := ⟨prescribed.line, prescribed.natural⟩

variable (beginning : (prescribed.atEnd false).value = inclusion.value.thenMap lower.value)
  (ending : (prescribed.atEnd true).value = inclusion.value.thenMap upper.value)

include beginning ending in
private theorem fits : (start prescribed).thenMap (relativeEndsMap atE) = inclusion.value.thenMap (goal lower upper) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply RelativeEnds.ext
  · exact (prescribed.lineAt point).trans
      (congrArg (fun value => K.restrict value CubeSub.weaken) (inclusion.over point)).symm
  · funext side
    cases side
    · exact congrArg (fun map => map.apply point) beginning
    · exact congrArg (fun map => map.apply point) ending

/-- Selection of a whole extension, retaining both prescribed maps
    and the actual moving path on the left-lifting name. -/
structure Extension where
  path : RelativeMapHomotopy atT atE
  lower_exact : (path.atEnd false).value = lower.value
  upper_exact : (path.atEnd true).value = upper.value
  agrees : ∀ {d} (point : S.At d), path.line (inclusion.value.apply point) = prescribed.line point

variable (lifts : Lifts inclusion.value) (kan : Kan Cofibrations.original atE)

include beginning ending lifts kan in
private theorem exists_line : ∃ line : Map T (paths E), inclusion.value.thenMap line = start prescribed ∧
    line.thenMap (relativeEndsMap atE) = goal lower upper :=
  lifts (relativeEndsMap atE) (relativeEndsKan atE kan) (start prescribed) (goal lower upper)
    (fits inclusion lower upper prescribed beginning ending)

def extend : Extension inclusion lower upper prescribed :=
  let line := Classical.choose (exists_line inclusion lower upper prescribed beginning ending lifts kan)
  let exact := Classical.choose_spec (exists_line inclusion lower upper prescribed beginning ending lifts kan)
  ⟨⟨line.apply, fun point => congrArg (fun map => (map.apply point).named) exact.2, line.natural⟩,
    Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).point false) exact.2,
    Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).point true) exact.2,
    fun point => congrArg (fun map => map.apply point) exact.1⟩

end
end NatCubical.Glue.Sections.SignatureNativeMovingLeftLiftHomotopy
