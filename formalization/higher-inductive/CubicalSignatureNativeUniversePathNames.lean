import CubicalSignatureNativePrefixCodeLinePathLegs

namespace NatCubical.Glue.Sections.SignatureNativeUniversePathNames

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow)
open SignatureNativePrefixUniversePaths
  (apex apex_ext sourceFamily readSource line lowerCap lowerCap_over lowerCap_reads lifted trajectory left)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths endpoint)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {S : Shape P}
  {X Y : Model S} (f : Arrow X Y)

/-- A natural request for the whole universe path, with its actual original source member. -/
structure Name (A : Context.{u}) where
  base : Map A (S.space (P f.old).apex)
  source : Map A X.total
  whole : Map A (paths Y.total)
  source_over : source.thenMap X.projection = base.thenMap (S.change (P f.old).left)
  whole_over : whole.thenMap (applyPaths Y.projection) = base.thenMap (S.motion f.old)
  starts : whole.thenMap (endpoint Y.total false) = source.thenMap f.value.value

variable {A : Context.{u}} (data : Name f A)

private abbrev sourceLift := X.family.family.reindexLift (S.change (P f.old).left)

private theorem sourceOver {d : Nat} (point : A.At d) :
    X.projection.apply (data.source.apply point) = (S.change (P f.old).left).apply (data.base.apply point) :=
  congrArg (fun map => map.apply point) data.source_over

private def stage : Map A (sourceFamily f).family.total :=
  liftMap (sourceLift f) data.base data.source (sourceOver f data)

private theorem stage_base {d : Nat} (point : A.At d) :
    ((stage f data).apply point).1 = data.base.apply point :=
  (sourceLift f).lift_parameter _ _ (sourceOver f data point)

private theorem stage_source {d : Nat} (point : A.At d) :
    (readSource f).apply ((stage f data).apply point) = data.source.apply point :=
  (sourceLift f).lift_value _ _ (sourceOver f data point)

private theorem wholeOver {d : Nat} (point : A.At d) :
    (data.whole.apply point).1 = (line f).line ((stage f data).apply point) :=
  (congrArg (fun map => map.apply point) data.whole_over).trans
    (congrArg (S.motion f.old).apply (stage_base f data point)).symm

private theorem startsAt {d : Nat} (point : A.At d) :
    (endpoint Y.total false).apply (data.whole.apply point) =
      ((line f).endInclude Y.family false).value.apply ((lowerCap f).apply ((stage f data).apply point)) :=
  (congrArg (fun map => map.apply point) data.starts).trans
    ((congrArg f.value.value.apply (stage_source f data point)).symm.trans
      (lowerCap_reads f ((stage f data).apply point)).symm)

private abbrev full := SignatureNativeMovingLowerPaths.nameMap (line f) Y.family (lowerCap f) (lowerCap_over f)
  (stage f data) data.whole (wholeOver f data) (startsAt f data)

def name : Map A (apex f).total where
  apply point := let lift := (full f data).value.apply point
    ⟨lift.1.1, ⟨lift.1.2, lift.2⟩⟩
  natural {_ e} point sub :=
    congrArg (fun lift : (lifted f).family.total.At e =>
      (⟨lift.1.1, ⟨lift.1.2, lift.2⟩⟩ : (apex f).total.At e)) ((full f data).value.natural point sub)

theorem name_base : (name f data).thenMap (apex f).projection = data.base :=
  Map.equal_of_apply_eq (stage_base f data)

theorem name_source : (name f data).thenMap (left f).value.value = data.source :=
  Map.equal_of_apply_eq (stage_source f data)

theorem name_whole : (name f data).thenMap (trajectory f) = data.whole :=
  Map.equal_of_apply_eq fun point => SignatureNativeMovingLowerPaths.nameMap_trajectory
    (line f) Y.family (lowerCap f) (lowerCap_over f) (stage f data) data.whole
    (wholeOver f data) (startsAt f data) point

/-- The original arity, original source value and whole target path determine the name. -/
theorem maps_ext {one next : Map A (apex f).total}
    (base : one.thenMap (apex f).projection = next.thenMap (apex f).projection)
    (source : one.thenMap (left f).value.value = next.thenMap (left f).value.value)
    (whole : one.thenMap (trajectory f) = next.thenMap (trajectory f)) : one = next :=
  Map.equal_of_apply_eq fun point => apex_ext f
    (congrArg (fun map => map.apply point) base) (congrArg (fun map => map.apply point) source)
    (congrArg (fun map => map.apply point) whole)

end
end NatCubical.Glue.Sections.SignatureNativeUniversePathNames
