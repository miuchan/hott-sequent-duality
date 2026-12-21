import CubicalSignatureNativeIndexedCompiledTower
import CubicalSignatureNativeFixedCompiledBatches

namespace NatCubical.Glue.Sections.SignatureNativeIndexedCompiledPushouts

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixRecursiveCellTower (Move)
open SignatureNativeCompiledAttachmentTower (rawSeed rawAttached rawInclusion rawBoundary)
open SignatureNativeIndexedCompiledRules (joined guardIso)
open SignatureNativeIndexedCompiledTower (originalCell)
open SignatureNativeFixedCompiledBatches (fixedRules compiledFree originalSeed joint)
open SignatureNativeFixedCompiledCells (unit operation boundary)
open SignatureNativePrefixCellAttachment (descend ext glue)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u x y

noncomputable section

variable {I : Type (u+1)} {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (rules : I → Rule entry motion) (X : C.Obj)

abbrev native := rawAttached (joined rules) X
abbrev seeded := (compiledFree rules X).old.carrier
private abbrev fixed := joint (fixedRules rules X)
private abbrev start := originalSeed (entry := entry) X

private theorem enter_agrees :
    (rawBoundary (joined rules) X).val.thenMap (unit (fixed rules X) (start X)).val =
      (rawInclusion (joined rules) X).val.thenMap (operation (fixed rules X) (start X)).val :=
  congrArg (guardIso rules X).forward.thenMap
    (glue (fixed rules X).includeGuard.val (boundary (fixed rules X) (start X)).val)

/-- The joined presentation and the joint seeded free cell use the same
    named components. The only guard conversion groups their labels. -/
def enter : Move (native rules X) (seeded rules X) where
  val := descend (rawInclusion (joined rules) X).val (rawBoundary (joined rules) X).val
    (unit (fixed rules X) (start X)).val (operation (fixed rules X) (start X)).val (enter_agrees rules X)
  property := ext (rawInclusion (joined rules) X).val (rawBoundary (joined rules) X).val rfl rfl

private abbrev nativeSeed := SignatureNativeCompiledAttachmentTower.seedLeg (joined rules) X
private abbrev nativeCell := SignatureNativeCompiledAttachmentTower.cellLeg (joined rules) X

private theorem leave_agrees :
    (boundary (fixed rules X) (start X)).val.thenMap (nativeSeed rules X).val =
      (fixed rules X).includeGuard.val.thenMap (nativeCell rules X).val :=
  congrArg (guardIso rules X).backward.thenMap
    (glue (rawInclusion (joined rules) X).val (rawBoundary (joined rules) X).val)

def leave : Move (seeded rules X) (native rules X) where
  val := descend (fixed rules X).includeGuard.val (boundary (fixed rules X) (start X)).val
    (nativeSeed rules X).val (nativeCell rules X).val (leave_agrees rules X)
  property := ext (fixed rules X).includeGuard.val (boundary (fixed rules X) (start X)).val rfl rfl

theorem enter_seed : (nativeSeed rules X).thenDo (enter rules X) =
    SignatureNativeFixedCompiledBatches.seedLeg (fixedRules rules X) (start X) := rfl

theorem enter_cell (i : I) : (originalCell rules X i).thenDo (enter rules X) =
    SignatureNativeFixedCompiledBatches.cellLeg (fixedRules rules X) (start X) i := rfl

theorem leave_seed : (SignatureNativeFixedCompiledBatches.seedLeg (fixedRules rules X) (start X)).thenDo (leave rules X) =
    nativeSeed rules X := rfl

theorem leave_cell (i : I) : (SignatureNativeFixedCompiledBatches.cellLeg (fixedRules rules X) (start X) i).thenDo (leave rules X) =
    originalCell rules X i := rfl

/-- The single literal compiled attachment is precisely the joint fixed
    free carrier under the original seed, with its result projection and
    every named cell preserved by the two slice maps. -/
def attachmentIso : Iso (native rules X).total (seeded rules X).total where
  forward := (enter rules X).val
  backward := (leave rules X).val
  backward_forward point := congrArg (fun map => map.apply point)
    (ext (rawInclusion (joined rules) X).val (rawBoundary (joined rules) X).val
      (first := (enter rules X).val.thenMap (leave rules X).val) (next := Map.identityMap _) rfl rfl)
  forward_backward point := congrArg (fun map => map.apply point)
    (ext (fixed rules X).includeGuard.val (boundary (fixed rules X) (start X)).val
      (first := (leave rules X).val.thenMap (enter rules X).val) (next := Map.identityMap _) rfl rfl)

end
end NatCubical.Glue.Sections.SignatureNativeIndexedCompiledPushouts
