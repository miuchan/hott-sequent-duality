import CubicalSignatureNativePrefixGuardedCellAttachment

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedCellFree

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model)
open SignatureNativePrefixGuardedCellAttachment (base includeGuard guardValue seedOver index fits
  oldLeg newLeg request request_seed request_cell oldLeg_mono)
open SignatureNativePrefixCellAttachment (Cocone)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion)
  (X : C.Obj)

/-- A fibrant representative of the original attachment. The section
    and seed are represented by their actual composite names. -/
structure Replacement where
  family : Fibrant.{u+1,u} (D.space X)
  unitMap : FamilyMap (base rule X) family.family.projection (Map.identityMap _)
  monic : Mono unitMap.value

variable (replacement : Replacement rule X)

abbrev seedUnit := (oldLeg rule X).thenMap replacement.unitMap.value
abbrev cellUnit := (newLeg rule X).thenMap replacement.unitMap.value

theorem seedUnit_monic : Mono (seedUnit rule X replacement) :=
  fun d _ _ same => oldLeg_mono rule X d (replacement.monic d same)

private theorem unit_cell_boundary :
    (includeGuard rule X).thenMap (cellUnit rule X replacement) =
      (guardValue rule X).thenMap (seedUnit rule X replacement) :=
  (congrArg (fun map => map.thenMap replacement.unitMap.value)
    (SignatureNativePrefixCellAttachment.glue (includeGuard rule X) (guardValue rule X))).symm

variable (target : Model rule) (f : C.Hom X target.old)

abbrev targetFibre := (entry.family target.old).reindex (D.change f)
private abbrev liftAt := (entry.family target.old).family.reindexLift (D.change f)
private abbrev readTarget := ((entry.family target.old).family.reindexFamilyMap (D.change f)).value

/-- Use the actual earlier arrow to pull the target request into the
    same slice as the original attachment. -/
def pulledRequest : FamilyMap (base rule X) (targetFibre rule X target f).family.projection (Map.identityMap _) where
  value := liftMap (liftAt rule X target f) (base rule X) (request rule X target f).value (request rule X target f).over
  over point := (liftAt rule X target f).lift_parameter _ _ ((request rule X target f).over point)

theorem pulledRequest_reads :
    (pulledRequest rule X target f).value.thenMap (readTarget rule X target f) = (request rule X target f).value :=
  Map.equal_of_apply_eq fun point => (liftAt rule X target f).lift_value _ _ ((request rule X target f).over point)

private abbrev pair := Cocone.read (includeGuard rule X) (guardValue rule X) (fits rule X) (pulledRequest rule X target f)

variable (lifts : SignatureNativePrefixLoopPairLifting.PairLifts replacement.family.family.projection
  (targetFibre rule X target f).family.projection replacement.unitMap.value)

/-- The whole relative extension comparison for an arbitrary checked
    guard at a prescribed earlier arrow. The pair lifts are on the
    actual product union of its monic replacement. -/
def coherentComparison :=
  SignatureNativePrefixCellFreeComparison.contract (includeGuard rule X) (guardValue rule X)
    (seedOver (entry := entry) X) (index rule X) (fits rule X) replacement.family.family.projection
    (targetFibre rule X target f).family.projection replacement.unitMap replacement.monic lifts

private abbrev chosen :=
  SignatureNativePrefixCellFreeComparison.extend (includeGuard rule X) (guardValue rule X)
    (seedOver (entry := entry) X) (index rule X) (fits rule X) replacement.family.family.projection
    (targetFibre rule X target f).family.projection replacement.unitMap replacement.monic lifts (pair rule X target f)

/-- The centre represents an ordinary map into the actual target
    display; only its arity map comes from the earlier model. -/
def extension : FamilyMap replacement.family.family.projection (entry.family target.old).family.projection (D.change f) :=
  let selected := chosen rule X replacement target f lifts
  ⟨selected.val.thenMap (readTarget rule X target f), fun point =>
    (((entry.family target.old).family.reindexFamilyMap (D.change f)).over (selected.val.apply point)).trans
      (congrArg (D.change f).apply (congrArg (fun move => move.apply point) selected.property))⟩

theorem extension_seed :
    (seedUnit rule X replacement).thenMap (extension rule X replacement target f lifts).value = (entry.change f).value :=
  (congrArg (fun map => map.thenMap (readTarget rule X target f))
    (SignatureNativePrefixCellFreeComparison.extends_seed (includeGuard rule X) (guardValue rule X) (seedOver (entry := entry) X)
      (index rule X) (fits rule X) replacement.family.family.projection (targetFibre rule X target f).family.projection
      replacement.unitMap replacement.monic lifts (pair rule X target f))).trans
    ((congrArg (oldLeg rule X).thenMap (pulledRequest_reads rule X target f)).trans (request_seed rule X target f))

theorem extension_cell :
    (cellUnit rule X replacement).thenMap (extension rule X replacement target f lifts).value =
      (rule.input.change f).thenMap target.value :=
  (congrArg (fun map => map.thenMap (readTarget rule X target f))
    (SignatureNativePrefixCellFreeComparison.extends_cell (includeGuard rule X) (guardValue rule X) (seedOver (entry := entry) X)
      (index rule X) (fits rule X) replacement.family.family.projection (targetFibre rule X target f).family.projection
      replacement.unitMap replacement.monic lifts (pair rule X target f))).trans
    ((congrArg (newLeg rule X).thenMap (pulledRequest_reads rule X target f)).trans (request_cell rule X target f))

end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedCellFree
