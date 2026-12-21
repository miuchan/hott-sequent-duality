import CubicalSignatureNativeRaisedStructuralRecursiveKan
import CubicalSignatureNativePrefixVerticalPathTower

namespace NatCubical.Glue.Sections.SignatureNativeRaisedStructuralPathRules

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (WrittenTable)
open SignatureNativeRaisedStructuralCharts (carrier)
open SignatureNativeRaisedStructuralGuards (ComparisonMatch faceUp guardChart parameter_product_matches)
open SignatureNativeRaisedStructuralComparisons
  (thenComparison composition_reads forgetParameter forgetParameter_reads inclusion inclusion_reads endpoint endpoint_reads)
open SignatureNativeRaisedGeneratedSupport (Promotion)
open SignatureNativeRaisedStructuralRule (Rule)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (guard)
open SignatureNativePrefixRawArityMonos (Comparison variableArity vertical parameterArity parameter)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (readSign readSign_restrict)
open SignatureNativePathInputExactness (verticalEndpoint verticalEndpoint_over_at)
open SignatureNativeGeneratedRawArities (Generated)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u v

noncomputable section

section External

variable {A K : Context.{u}} {F : Endofunctor A} {original : Generated F} (body : Promotion original)
  (face : CofibrantParameterFace Cofibrations.original K)
  (lower : Comparison F (variableArity A)) (upper : Comparison body.upper (variableArity (raised A)))
  (exactBoundary : ComparisonMatch body.chart (carrier A) lower upper)

/-- A written external guard can prescribe any promoted structural
observation of the actual recursive body. Its boundary is that
observation after inclusion and forgetting the external argument. -/
def externalObservation : Rule A where
  input := parameterArity F K
  generated := .parameter original K
  promote := body.external K
  profile := K
  parameter := parameter F K
  nextParameter := parameter body.upper (raised K)
  parameterReads := parameter_product_matches body.chart K
  face := face
  boundary := thenComparison (inclusion (parameter F K) face) (thenComparison (forgetParameter F K) lower)
  nextBoundary := thenComparison (inclusion (parameter body.upper (raised K)) (faceUp face))
    (thenComparison (forgetParameter body.upper (raised K)) upper)
  boundaryReads := composition_reads
    (inclusion_reads (body.external K).chart (parameter F K) (parameter body.upper (raised K))
      (parameter_product_matches body.chart K) face)
    (composition_reads (forgetParameter_reads body.chart K) exactBoundary)

end External

section Signed

variable {A K : Context.{u}} (readClock : Map K Clock.{v})
  (face : CofibrantParameterFace Cofibrations.original K)
  (signed : ∀ {d} (point : K.At d), face.Holds point → clockGuard.Holds (readClock.apply point))

private abbrev withClock := parameterArity (vertical (A := A)) K
private abbrev clockParameter := parameter (vertical (A := A)) K
private abbrev guardedInput := guard (withClock (A := A) (K := K)) clockParameter face

private abbrev sign {X : Object A} {d : Nat} (point : ((guardedInput (A := A) face).obj X).total.At d) :=
  readSign (readClock.apply point.val.2).down

/-- The actual guarded line is specialized at the sign of its original
clock. The held recursive input is its entire vertical path. -/
def signedBoundary : Comparison (guardedInput (A := A) face) (variableArity A) where
  value X := ⟨⟨fun point => (verticalEndpoint X.project (sign readClock face point)).apply point.val.1,
    fun point sub => by
      have clock := (readSign_restrict.{v} (readClock.apply point.val.2).down
        (signed point.val.2 point.property) sub).symm.trans
        (congrArg (fun value => readSign value.down) (readClock.natural point.val.2 sub))
      exact ((verticalEndpoint X.project (sign readClock face point)).natural point.val.1 sub).trans
        (congrArg (fun side => (verticalEndpoint X.project side).apply _) clock)⟩,
    Map.equal_of_apply_eq fun point => verticalEndpoint_over_at X.project point.val.1 _⟩
  natural f := Subtype.ext (Map.equal_of_apply_eq fun point =>
    (f.val.natural point.val.1.val.2 (CubeSub.close (sign readClock face point))).symm)

/-- Both written signed faces of the vertical-path constructor carry
their own selected endpoint. The lifted rule uses the same clock and
the same whole path, before and after the original guard. -/
def signedPath (A : Context.{u}) : Rule A where
  input := withClock (A := A) (K := Clock.{u})
  generated := .parameter .path Clock.{u}
  promote := (Promotion.path A).external Clock.{u}
  profile := Clock.{u}
  parameter := clockParameter
  nextParameter := clockParameter
  parameterReads := parameter_product_matches (SignatureNativeRaisedStructuralCharts.path A) Clock.{u}
  face := clockGuard
  boundary := signedBoundary (Map.identityMap Clock.{u}) clockGuard (fun _ proof => proof)
  nextBoundary := signedBoundary WrittenTable.down (faceUp clockGuard.{u}) (fun _ proof => proof)
  boundaryReads := fun _ => rfl

theorem signedPath_reads {X : Object A} {d : Nat}
    (point : (((signedPath A).original.guard.obj X).total).At d) :
    ((signedPath A).original.boundary X).val.apply point =
      (SignatureNativePrefixVerticalPathTower.boundary X).val.apply
        (point.val.1, ⟨point.val.2, point.property⟩) := rfl

/-- The original guarded whole-path input and the native signed product
of whole paths and clock faces have exactly the same cubes. -/
def signedGuardIso (X : Object A) :
    Iso ((signedPath A).original.guard.obj X).total (SignatureNativePrefixVerticalPathTower.Guard X).total where
  forward := ⟨fun point => (point.val.1, ⟨point.val.2, point.property⟩), fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨(point.1, point.2.val), point.2.property⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

end Signed

end
end NatCubical.Glue.Sections.SignatureNativeRaisedStructuralPathRules
