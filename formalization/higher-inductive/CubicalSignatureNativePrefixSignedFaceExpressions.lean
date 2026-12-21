import CubicalSignatureNativePrefixSignedClockSystems
import CubicalSignatureNativePrefixExternalBindings

namespace NatCubical.Glue.Sections.SignatureNativePrefixSignedFaceExpressions

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external indices totals projection)
open SignatureNativePrefixArityLimits (product productProjection productLift)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixBoundarySystems (Piece active)
open SignatureNativePrefixSignedClockSystems (ClockCube face insert deleteAxis insert_signed insert_omit_on_face omit_insert)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} (S : Shape P)

inductive Coordinate : Type u where
  | argument
  | clocks

abbrev inputs (rank : Nat) : Coordinate.{u} → Shape P
  | .argument => S
  | .clocks => external P (ClockCube.{u} rank)

abbrev clocked (rank : Nat) : Shape P := product (inputs S rank)

abbrev argument (rank : Nat) : Morphism (clocked S rank) S := productProjection (inputs S rank) .argument

abbrev profile (rank : Nat) : Morphism (clocked S rank) (external P (ClockCube.{u} rank)) :=
  productProjection (inputs S rank) .clocks

def generated (rank : Nat) (arguments : Generated P S) : Generated P (clocked S rank) :=
  .products (inputs S rank) fun
    | .argument => arguments
    | .clocks => .fixed _

variable {n : Nat} (axis : Fin (n+1)) (sign : Bool)

abbrev faceShape := guardShape (clocked S (n+1)) (profile S (n+1)) (face axis sign)

/-- Put the chosen sign back at its original coordinate. The other
    coordinates and the original argument keep their order. -/
def insertFace : Morphism (clocked S n) (clocked S (n+1)) :=
  productLift (inputs S (n+1)) fun
    | .argument => argument S n
    | .clocks => (profile S n).thenMap (externalMap (insert axis sign))

/-- The original signed face is the lower-rank arity as a whole-motion
    expression, also on the exterior axis of a prefix mapping path. -/
def intoFace : Morphism (clocked S n) (faceShape S axis sign) where
  map X := ⟨fun point => ⟨((insertFace S axis sign).map X).apply point, insert_signed axis sign (point .clocks)⟩,
    fun point sub => Subtype.ext (((insertFace S axis sign).map X).natural point sub)⟩
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point) ((insertFace S axis sign).natural f))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point) ((insertFace S axis sign).preserves f))

private abbrev faceInclusion := guardInclusion (clocked S (n+1)) (profile S (n+1)) (face axis sign)

def fromFace : Morphism (faceShape S axis sign) (clocked S n) :=
  productLift (inputs S n) fun
    | .argument => (faceInclusion S axis sign).thenMap (argument S (n+1))
    | .clocks => ((faceInclusion S axis sign).thenMap (profile S (n+1))).thenMap (externalMap (deleteAxis axis))

theorem into_inclusion : (intoFace S axis sign).thenMap (faceInclusion S axis sign) = insertFace S axis sign :=
  Morphism.ext (funext fun _ => rfl)

theorem into_from : (intoFace S axis sign).thenMap (fromFace S axis sign) = Morphism.id (clocked S n) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  funext coord
  cases coord with
  | argument => rfl
  | clocks =>
    exact congrArg (fun (map : Map (ClockCube.{u} n) (ClockCube.{u} n)) => map.apply (point .clocks))
      (omit_insert axis sign)

theorem from_into : (fromFace S axis sign).thenMap (intoFace S axis sign) = Morphism.id (faceShape S axis sign) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  funext coord
  cases coord with
  | argument => rfl
  | clocks => exact insert_omit_on_face axis sign (point.val .clocks) point.property

variable (result : Morphism (clocked S (n+1)) (indices P))
  (body : Morphism (clocked S n) (totals P))

/-- A lower-dimensional face term supplies a boundary clause in the
    larger cube. Its declared index is checked on the true insertion. -/
def piece (typed : body.thenMap (projection P) = (insertFace S axis sign).thenMap result) :
    Piece (profile S (n+1)) result (face axis sign) where
  value := (fromFace S axis sign).thenMap body
  over X := by
    apply Map.equal_of_apply_eq
    intro d probe
    let reduced := ((fromFace S axis sign).map X).apply probe
    exact (congrArg (fun move => (move.map X).apply reduced) typed).trans
      (congrArg (result.map X).apply (congrArg Subtype.val
        (congrArg (fun move => (move.map X).apply probe) (from_into S axis sign))))

theorem piece_reads
    (typed : body.thenMap (projection P) = (insertFace S axis sign).thenMap result)
    (X : C.Obj) {d : Nat} (point : ((clocked S n).space X).At d) :
    (piece S axis sign result body typed).read X (((insertFace S axis sign).map X).apply point)
      (insert_signed axis sign (point .clocks)) = (body.map X).apply point :=
  congrArg (body.map X).apply (congrArg (fun move => (move.map X).apply point) (into_from S axis sign))

end
end NatCubical.Glue.Sections.SignatureNativePrefixSignedFaceExpressions
