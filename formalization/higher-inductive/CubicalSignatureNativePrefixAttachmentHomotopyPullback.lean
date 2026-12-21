import CubicalSignatureNativePrefixAttachmentTestMaps
import CubicalSignatureNativePrefixCellAttachmentCubes
import CubicalSignatureNativePrefixDerivedArityBrown

namespace NatCubical.Glue.Sections.SignatureNativePrefixAttachmentHomotopyPullback

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCodeLineEmptyArity (emptyContext)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixDerivedArityReplacement (Model)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion restriction_fibration)
open SignatureNativePrefixRelativeMapSpaces (Space restrict)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixCellAttachment (over)
open SignatureNativePrefixCellAttachmentCubes (CubeBoundary cubeBoundaries relativeIso)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixDerivedPathArity (WithPath)
open SignatureNativePrefixDerivedArityBrown (strictInclusion include_weak)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

def toPoint (X : Context.{u}) : Map X onePoint.{u+1} := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

private def asObject (X : Context.{u}) : Object onePoint.{u+1} := ⟨X, toPoint X⟩

private def asMove {S T : Context.{u}} (map : Map S T) : Move (asObject S) (asObject T) := ⟨map, rfl⟩

private def fromEmpty (A : Context.{u}) : Map emptyContext A := ⟨fun point => point.elim, fun point _ => point.elim⟩

private def emptyCube {A E : Context.{u}} (target : Map E A) (rank : Nat) : (Space (fromEmpty A) target).At rank :=
  ⟨⟨fun point => point.1.elim, fun point _ => point.1.elim⟩, Map.equal_of_apply_eq fun point => point.1.elim⟩

private theorem emptyCube_eq {A E : Context.{u}} (target : Map E A) {rank : Nat}
    (first next : (Space (fromEmpty A) target).At rank) : first = next :=
  Subtype.ext (Map.equal_of_apply_eq fun point => point.1.elim)

/-- A test-fibrant target in a fixed slice gives test-fibrant spaces
    of relative maps from any raw source. -/
theorem space_fibrant {A X E : Context.{u}} {test : Tests.{u}}
    (lifting : TestLifting test) (cartesian : CartesianUnion test) (source : Map X A) (target : Map E A)
    (fibrant : test.relative target) : test.relative (toPoint (Space source target)) := by
  have agrees : (fromEmpty X).thenMap source = fromEmpty A := Map.equal_of_apply_eq fun point => point.elim
  let emptyRestriction := restrict (fromEmpty A) target source (fromEmpty X) agrees
  have emptyRelative := restriction_fibration (fromEmpty A) source target (fromEmpty X) agrees
    lifting cartesian (fun _ point _ _ => point.elim) fibrant
  apply (lifting.relative_iff _).mpr
  intro K L border mono weak specified goal _
  let unique : Map L (Space (fromEmpty A) target) :=
    ⟨fun {rank} _ => emptyCube target rank, fun _ _ => emptyCube_eq target _ _⟩
  have reads : specified.thenMap emptyRestriction = border.thenMap unique :=
    Map.equal_of_apply_eq fun _ => emptyCube_eq target _ _
  obtain ⟨complete, onBorder, _⟩ := (lifting.relative_iff _).mp emptyRelative border mono weak specified unique reads
  exact ⟨complete, onBorder, Map.equal_of_apply_eq fun point => by cases goal.apply point; rfl⟩

section Attaching

variable {A K D S E : Context.{u}} (includeGuard : Map K D) (boundary : Map K S)
  (overS : Map S A) (overD : Map D A) (fits : boundary.thenMap overS = includeGuard.thenMap overD)
  (target : Map E A)

private abbrev overK := includeGuard.thenMap overD

abbrev overAttachment := over includeGuard boundary overS overD fits

def left : Map (Space overS target) (Space (overK includeGuard overD) target) :=
  restrict _ target overS boundary fits

def right : Map (Space overD target) (Space (overK includeGuard overD) target) :=
  restrict _ target overD includeGuard rfl

private abbrev chart := cubeBoundaries includeGuard boundary overS overD target

private def pullbackChart : Iso (chart includeGuard boundary overS overD target)
    ((right includeGuard overD target).pullback (left includeGuard boundary overS overD fits target)) where
  forward := ⟨fun data => ⟨(data.old, data.added), Subtype.ext data.agrees.symm⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point => ⟨point.val.1, point.val.2, (congrArg Subtype.val point.property).symm⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- An actual parameterized map out of the attachment retains both
    legs and their original guard equation, in every cubical degree. -/
def strictChart : Iso (Space (overAttachment includeGuard boundary overS overD fits) target)
    ((right includeGuard overD target).pullback (left includeGuard boundary overS overD fits target)) where
  forward := (relativeIso includeGuard boundary overS overD fits target).forward.thenMap
    (pullbackChart includeGuard boundary overS overD fits target).forward
  backward := (pullbackChart includeGuard boundary overS overD fits target).backward.thenMap
    (relativeIso includeGuard boundary overS overD fits target).backward
  backward_forward point := (congrArg (relativeIso includeGuard boundary overS overD fits target).backward.apply
    ((pullbackChart includeGuard boundary overS overD fits target).backward_forward _)).trans
      ((relativeIso includeGuard boundary overS overD fits target).backward_forward point)
  forward_backward point := (congrArg (pullbackChart includeGuard boundary overS overD fits target).forward.apply
    ((relativeIso includeGuard boundary overS overD fits target).forward_backward _)).trans
      ((pullbackChart includeGuard boundary overS overD fits target).forward_backward point)

/-- The whole path comparator retains both mapping cubes and their
    constant compatibility path on the original guard. -/
def toHomotopyPullback : Map (Space (overAttachment includeGuard boundary overS overD fits) target)
    (WithPath (asMove (left includeGuard boundary overS overD fits target)) (asMove (right includeGuard overD target))) :=
  (strictChart includeGuard boundary overS overD fits target).forward.thenMap
    (strictInclusion (asMove (right includeGuard overD target)) (asMove (left includeGuard boundary overS overD fits target)))

theorem toHomotopyPullback_weak {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (laws : Laws test) (proper : RightProper test) (model : Model test)
    (mono : Mono includeGuard) (fibrant : test.relative target) :
    test.weak (toHomotopyPullback includeGuard boundary overS overD fits target) := by
  let comparison := strictChart includeGuard boundary overS overD fits target
  have leftIdent : comparison.forward.thenMap comparison.backward = Map.identityMap _ :=
    Map.equal_of_apply_eq comparison.backward_forward
  have rightIdent : comparison.backward.thenMap comparison.forward = Map.identityMap _ :=
    Map.equal_of_apply_eq comparison.forward_backward
  have chartWeak := laws.inverseWeak comparison.forward comparison.backward
    (leftIdent.symm ▸ laws.identity _) (rightIdent.symm ▸ laws.identity _)
  have rightFib : test.relative (right includeGuard overD target) :=
    restriction_fibration _ overD target includeGuard rfl lifting cartesian mono fibrant
  have commonFib := space_fibrant lifting cartesian (overK includeGuard overD) target fibrant
  exact proper.compose _ _ chartWeak (include_weak (asMove (right includeGuard overD target))
    (asMove (left includeGuard boundary overS overD fits target)) laws proper lifting model rightFib commonFib)

end Attaching
end
end NatCubical.Glue.Sections.SignatureNativePrefixAttachmentHomotopyPullback
