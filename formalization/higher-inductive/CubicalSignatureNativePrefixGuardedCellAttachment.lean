import CubicalSignatureNativePrefixCellFreeComparison
import CubicalSignatureNativePrefixGuardedMappingSections

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedCellAttachment

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow)
open SignatureNativePrefixCellAttachment (pushout seed cell descend Cocone)
open SignatureNativePrefixCellFreeComparison (attachmentOver)
open SignatureNativePrefixGuardedMappingSections (pushSource pullTarget boundary_over)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion)
  (X : C.Obj)

abbrev includeGuard := rule.includeGuard.map X
abbrev guardValue := rule.boundary.map X
abbrev seedOver := (entry.family X).family.projection
abbrev index := rule.result.map X

theorem fits : (guardValue rule X).thenMap (seedOver (entry := entry) X) =
    (includeGuard rule X).thenMap (index rule X) :=
  congrArg (fun map => map.map X) rule.describes

/-- Attach the actual guarded arity to the original total result
    family, with the original guard and boundary. -/
abbrev attached := pushout (includeGuard rule X) (guardValue rule X)

abbrev base :=
  attachmentOver (includeGuard rule X) (guardValue rule X) (seedOver (entry := entry) X) (index rule X) (fits rule X)

abbrev oldLeg := seed (includeGuard rule X) (guardValue rule X)
abbrev newLeg := cell (includeGuard rule X) (guardValue rule X)

theorem guard_mono : SignatureNativePrefixLoopPairLifting.Mono (includeGuard rule X) :=
  fun _ _ _ agrees => Subtype.ext agrees

theorem oldLeg_mono : SignatureNativePrefixLoopPairLifting.Mono (oldLeg rule X) :=
  SignatureNativePrefixCellAttachment.seed_mono (includeGuard rule X) (guardValue rule X) (guard_mono rule X)

/-- The seed meets the attached cell exactly at the actual written guard. -/
theorem old_meets_new {d : Nat} (retained : (entry.family X).family.total.At d)
    (added : (rule.input.space X).At d) :
    (oldLeg rule X).apply retained = (newLeg rule X).apply added ↔
      ∃ probe : (rule.guard.space X).At d, (includeGuard rule X).apply probe = added ∧ (guardValue rule X).apply probe = retained :=
  SignatureNativePrefixCellAttachment.seed_cell_iff (includeGuard rule X) (guardValue rule X) (guard_mono rule X) retained added

variable (target : Model rule) (f : C.Hom X target.old)

private theorem agrees :
    (guardValue rule X).thenMap (entry.change f).value =
      (includeGuard rule X).thenMap ((rule.input.change f).thenMap target.value) :=
  ((congrArg (fun map => map.thenMap target.value) (rule.includeGuard.natural f)).symm.trans
    ((congrArg (rule.guard.change f).thenMap target.onBoundary).trans (rule.boundary.natural f).symm)).symm

/-- A target guarded model gives the exact request on the source
    attachment over an arbitrary earlier arrow. -/
def request : FamilyMap (base rule X) (entry.family target.old).family.projection (D.change f) where
  value := descend (includeGuard rule X) (guardValue rule X)
    (entry.change f).value ((rule.input.change f).thenMap target.value) (agrees rule X target f)
  over point := by
    have readOld : (entry.change f).value.thenMap (entry.family target.old).family.projection =
        (seedOver (entry := entry) X).thenMap (D.change f) :=
      Map.equal_of_apply_eq (entry.change f).over
    have readNew : ((rule.input.change f).thenMap target.value).thenMap (entry.family target.old).family.projection =
        (index rule X).thenMap (D.change f) :=
      (congrArg (rule.input.change f).thenMap target.over).trans (rule.result.natural f).symm
    have square : (descend (includeGuard rule X) (guardValue rule X) (entry.change f).value
        ((rule.input.change f).thenMap target.value) (agrees rule X target f)).thenMap
            (entry.family target.old).family.projection = (base rule X).thenMap (D.change f) :=
      SignatureNativePrefixCellAttachment.ext (includeGuard rule X) (guardValue rule X) readOld readNew
    exact congrArg (fun map => map.apply point) square

theorem request_seed : (oldLeg rule X).thenMap (request rule X target f).value = (entry.change f).value := rfl

theorem request_cell : (newLeg rule X).thenMap (request rule X target f).value =
    (rule.input.change f).thenMap target.value := rfl

/-- The target request is strictly compatible with subsequent actual
    guarded arrows, on both the original seed and the whole cell. -/
theorem request_comp {next : Model rule} (later : Arrow target next) :
    (request rule X target f).value.thenMap (entry.change later.old).value =
      (request rule X next (C.thenDo f later.old)).value := by
  apply SignatureNativePrefixCellAttachment.ext (includeGuard rule X) (guardValue rule X)
  · exact (entry.map_comp f later.old).symm
  · exact (congrArg (rule.input.change f).thenMap later.preserves).trans
      (congrArg (fun map => map.thenMap next.value) (rule.input.change_comp f later.old).symm)

section Strict

variable (source : Model rule) (arrow : C.Hom source.old target.old)

/-- Reading the existing source value names the source model's
    attachment, with the identity on the old total result family. -/
def sourceRead : FamilyMap (base rule source.old) (entry.family source.old).family.projection (Map.identityMap _) :=
  Cocone.name (includeGuard rule source.old) (guardValue rule source.old) (fits rule source.old)
    ⟨Map.identityMap _, source.value, rfl, source.over, source.onBoundary.symm⟩

theorem preserves_iff :
    (source.value.thenMap (entry.change arrow).value = (rule.input.change arrow).thenMap target.value) ↔
      ((sourceRead rule source).value.thenMap (entry.change arrow).value =
        (request rule source.old target arrow).value) := by
  constructor
  · intro preserved
    exact SignatureNativePrefixCellAttachment.ext (includeGuard rule source.old) (guardValue rule source.old) rfl preserved
  · intro square
    exact congrArg (newLeg rule source.old).thenMap square

/-- The actual strict model arrow is read back from the relative
    attachment triangle, over the specified earlier arrow. -/
def ofTriangle (square : (sourceRead rule source).value.thenMap (entry.change arrow).value =
    (request rule source.old target arrow).value) : Arrow source target :=
  ⟨arrow, (preserves_iff rule target source arrow).2 square⟩

end Strict
end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedCellAttachment
